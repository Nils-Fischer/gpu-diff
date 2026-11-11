# git's xdiffi.c (Myers search, compaction with the indent heuristic, build
# script). The Myers search (xdl_recs_cmp: trimming, xdl_split, recursion)
# runs on the GPU for every case: one persistent kernel, one warp per box,
# boxes in a device-side queue. Compaction and the script run on the host.
# Input and output are the format of bench/core.c and fuzz/oracle.c, so
# `cmp` against them is the gate.
#   mojo build gpu/xdiff.mojo -o build/xdiff_mojo && build/xdiff_mojo cases
# stdout: the scripts. stderr: "ms <diff> threads <n>", "gpu_cases <n> of
# <m>", then a stats line.
from std.sys import argv, num_physical_cores
from std.os import getenv
from std.time import perf_counter_ns
from std.atomic import Atomic
from std.bit import count_trailing_zeros
from std.ffi import external_call
from max.algorithm import parallelize
from max.gpu import WARP_SIZE, block_idx, thread_idx, lane_id
from max.gpu.sync import syncwarp, barrier
from std.atomic import fence
from max.gpu.memory import AddressSpace
from std.memory import stack_allocation
from max.gpu.primitives import warp
from max.gpu.primitives.warp import vote
from max.gpu.host import DeviceContext

comptime W = Int32(WARP_SIZE)
comptime TPB = 256  # threads per threadgroup
comptime WPB = TPB // WARP_SIZE  # warps per threadgroup
comptime GKW = 4032  # a threadgroup's K vector width in threadgroup memory
comptime SKW = GKW // WPB  # a warp's K vector width in threadgroup memory
comptime BQ = 4096  # slots of the big ring
comptime WCAP = 8192  # widest K window a warp worker takes
comptime QW = 8  # ring slot: case off1 lim1 off2 lim2 need_min (each + 1; 0 = empty)
comptime MW = 8  # case meta: b1 b2 c1 c2 n1 n2 mxcost need_min
comptime NEG = Int32(-2147483647) - 1
comptime LINE_MAX = Int32(2147483647)
comptime SNAKE_CNT = 20
comptime HEUR_MIN = 256
comptime K_HEUR = 4
comptime RU = 4  # W-id blocks one run step compares
comptime SNP = 4  # snake ids a lane compares alone before the warp takes over

comptime DP = UnsafePointer[Int32, MutAnyOrigin]
comptime SP = UnsafePointer[Int32, MutAnyOrigin, address_space=AddressSpace.SHARED]


@always_inline
def aload(p: DP) -> Int32:
    return Atomic.fetch_add(p, Int32(0))


# Max over a group of G threads: a warp, or the whole threadgroup. A group
# reduction is one barrier; two halves of red alternate, so a slow thread
# still reading one half never sees the next reduction's writes.
@always_inline
def gmax[G: Int](x: Int32, red: SP, mut par: Int) -> Int32:
    var m = warp.max(x)
    comptime if G == WARP_SIZE:
        return m
    else:
        comptime NW = G // WARP_SIZE
        var t = Int(thread_idx.x)
        var base = red + par * NW
        if t % WARP_SIZE == 0:
            base[t // WARP_SIZE] = m
        # K vectors may live in device memory: make their writes visible too.
        fence()
        barrier()
        var l = t % WARP_SIZE
        var v = base[l] if l < NW else NEG
        par ^= 1
        return warp.max(v)


# Length of the common run of a and b from (x1, x2) up (fwd) or from
# (x1 - 1, x2 - 1) down, at most n; it looks at RU * W ids, so a result of
# RU * W means "maybe longer". All loads go out before the first vote.
@always_inline
def run_step[fwd: Bool](a: DP, b: DP, x1: Int32, x2: Int32, n: Int32) -> Int32:
    var lane = Int32(lane_id())
    var k: Int32 = 0
    var done = False
    comptime for j in range(RU):
        var i = Int32(j) * W + lane
        var eq: Bool
        comptime if fwd:
            eq = i < n and a[Int(x1 + i)] == b[Int(x2 + i)]
        else:
            eq = i < n and a[Int(x1 - 1 - i)] == b[Int(x2 - 1 - i)]
        var t = Int32(count_trailing_zeros(~vote[DType.uint32](eq)))
        if not done:
            k += t
            done = t < W
    return k


# Extends the snakes of the lanes in `pend`, one at a time, W ids per step.
# fwd: from (i1, i2) up to (lim1, lim2); else down to (off1, off2).
@always_inline
def coop_snake[fwd: Bool](
    a: DP, b: DP, lane: Int32, pend: Bool, mut i1: Int32, mut i2: Int32,
    off1: Int32, lim1: Int32, off2: Int32, lim2: Int32,
):
    var mask = vote[DType.uint32](pend)
    while mask != 0:
        var l = count_trailing_zeros(mask)
        mask &= mask - 1
        var x1 = warp.shuffle_idx(i1, l)
        var x2 = warp.shuffle_idx(i2, l)
        while True:
            var k: Int32
            comptime if fwd:
                k = run_step[True](a, b, x1, x2, min(lim1 - x1, lim2 - x2))
                x1 += k
                x2 += k
            else:
                k = run_step[False](a, b, x1, x2, min(x1 - off1, x2 - off2))
                x1 -= k
                x2 -= k
            if k < RU * W:
                break
        if UInt32(lane) == l:
            i1 = x1
            i2 = x2


# xdl_split for one box on a group of G threads (a warp or a threadgroup).
# Threads take diagonals in the scan order of xdl_split; group reductions
# pick the diagonal the C loop would pick. K entries just outside the last
# round's range read as the -1 / LINE_MAX that xdl_split writes there.
# fl: bit 0 min_lo, bit 1 min_hi; -1: gave up after escr rounds (esc only).
@always_inline
def split[G: Int, sp: AddressSpace](
    a: DP, b: DP,
    kf: UnsafePointer[Int32, MutAnyOrigin, address_space=sp],
    kb: UnsafePointer[Int32, MutAnyOrigin, address_space=sp],
    gl: Int32, red: SP,
    off1: Int32, lim1: Int32, off2: Int32, lim2: Int32,
    need_min: Bool, mxcost: Int32, esc: Bool, escr: Int32, ctrl: DP, blmax: Int32,
    mut si1: Int32, mut si2: Int32, mut fl: Int32,
):
    comptime GS = Int32(2 * G)
    var lane = gl % W
    var par = 0
    var dmin = off1 - lim2
    var dmax = lim1 - off2
    var fmid = off1 - off2
    var bmid = lim1 - lim2
    var odd = ((fmid - bmid) & 1) != 0
    var fmin = fmid
    var fmax = fmid
    var bmin = bmid
    var bmax_ = bmid
    var ec: Int32 = 0
    # Register rounds: while both K windows have at most W diagonals, the
    # lane (d >> 1) % W keeps K of diagonal d in a register and reads its
    # neighbours with one shuffle. No K memory, no heuristics (they need
    # more than 256 rounds; such a box has at most 2 * W - 2 lines). In a
    # threadgroup every warp runs the same rounds.
    var kfr = off1
    var kbr = lim1
    while True:
        var nfmin = fmin - 1 if fmin > dmin else fmin + 1
        var nfmax = fmax + 1 if fmax < dmax else fmax - 1
        var nbmin = bmin - 1 if bmin > dmin else bmin + 1
        var nbmax = bmax_ + 1 if bmax_ < dmax else bmax_ - 1
        if nfmax - nfmin > 2 * W - 2 or nbmax - nbmin > 2 * W - 2:
            break
        ec += 1
        var pmin = fmin
        var pmax = fmax
        fmin = nfmin
        fmax = nfmax
        var p = (fmin & 1) != 0
        var d = fmin + 2 * ((lane - (fmin >> 1)) & (W - 1))
        var act = d <= fmax
        var nb = warp.shuffle_idx(kfr, UInt32((lane + (1 if p else W - 1)) & (W - 1)))
        var x = (kfr if p else nb) if d - 1 >= pmin else -1
        var y = (nb if p else kfr) if d + 1 <= pmax else -1
        var i1 = x + 1 if x >= y else y
        var prev1 = i1
        var i2 = i1 - d
        var pend = False
        if act:
            for _ in range(SNP):
                if i1 >= lim1 or i2 >= lim2 or a[Int(i1)] != b[Int(i2)]:
                    break
                i1 += 1
                i2 += 1
            pend = i1 - prev1 == SNP
        coop_snake[True](a, b, lane, pend, i1, i2, off1, lim1, off2, lim2)
        var hit = NEG
        if act:
            kfr = i1
            if odd and bmin <= d and d <= bmax_ and kbr <= i1:
                hit = d
        hit = warp.max(hit)
        if hit != NEG:
            si1 = warp.shuffle_idx(kfr, UInt32((hit >> 1) & (W - 1)))
            si2 = si1 - hit
            fl = 3
            return
        pmin = bmin
        pmax = bmax_
        bmin = nbmin
        bmax_ = nbmax
        p = (bmin & 1) != 0
        d = bmin + 2 * ((lane - (bmin >> 1)) & (W - 1))
        act = d <= bmax_
        nb = warp.shuffle_idx(kbr, UInt32((lane + (1 if p else W - 1)) & (W - 1)))
        x = (kbr if p else nb) if d - 1 >= pmin else LINE_MAX
        y = (nb if p else kbr) if d + 1 <= pmax else LINE_MAX
        i1 = x if x < y else y - 1
        prev1 = i1
        i2 = i1 - d
        pend = False
        if act:
            for _ in range(SNP):
                if i1 <= off1 or i2 <= off2 or a[Int(i1) - 1] != b[Int(i2) - 1]:
                    break
                i1 -= 1
                i2 -= 1
            pend = prev1 - i1 == SNP
        coop_snake[False](a, b, lane, pend, i1, i2, off1, lim1, off2, lim2)
        hit = NEG
        if act:
            kbr = i1
            if not odd and fmin <= d and d <= fmax and i1 <= kfr:
                hit = d
        hit = warp.max(hit)
        if hit != NEG:
            si1 = warp.shuffle_idx(kbr, UInt32((hit >> 1) & (W - 1)))
            si2 = si1 - hit
            fl = 3
            return
    # The windows grew past W: the registers go to the K vectors.
    var fd = fmin + 2 * ((lane - (fmin >> 1)) & (W - 1))
    if fd <= fmax:
        kf[Int(fd)] = kfr
    var bd0 = bmin + 2 * ((lane - (bmin >> 1)) & (W - 1))
    if bd0 <= bmax_:
        kb[Int(bd0)] = kbr
    comptime if G != WARP_SIZE:
        fence()
        barrier()
    while True:
        ec += 1
        comptime if G == WARP_SIZE:
            if esc and ec == escr + 1:
                # Hand the box on only while the group workers keep up.
                var bl: Int32 = 0
                if gl == 0:
                    bl = aload(ctrl + 5) - aload(ctrl + 4)
                bl = warp.shuffle_idx(bl, 0)
                if bl < blmax:
                    fl = -1
                    return
        var snake: Int32 = 0
        # Forward pass.
        var pmin = fmin
        var pmax = fmax
        if fmin > dmin:
            fmin -= 1
        else:
            fmin += 1
        if fmax < dmax:
            fmax += 1
        else:
            fmax -= 1
        var hit = NEG
        var d0 = fmax
        while d0 >= fmin:
            var d = d0 - 2 * gl
            var act = d >= fmin
            var i1: Int32 = 0
            var i2: Int32 = 0
            var prev1: Int32 = 0
            var pend = False
            if act:
                var x = kf[Int(d) - 1] if d - 1 >= pmin else -1
                var y = kf[Int(d) + 1] if d + 1 <= pmax else -1
                i1 = x + 1 if x >= y else y
                prev1 = i1
                i2 = i1 - d
                for _ in range(SNP):
                    if i1 >= lim1 or i2 >= lim2 or a[Int(i1)] != b[Int(i2)]:
                        break
                    i1 += 1
                    i2 += 1
                pend = i1 - prev1 == SNP
            coop_snake[True](a, b, lane, pend, i1, i2, off1, lim1, off2, lim2)
            if act:
                if i1 - prev1 > SNAKE_CNT:
                    snake = 1
                kf[Int(d)] = i1
                if odd and bmin <= d and d <= bmax_ and kb[Int(d)] <= i1:
                    hit = max(hit, d)
            d0 -= GS
        hit = gmax[G](hit, red, par)
        if hit != NEG:
            si1 = kf[Int(hit)]
            si2 = si1 - hit
            fl = 3
            return

        # Backward pass.
        pmin = bmin
        pmax = bmax_
        if bmin > dmin:
            bmin -= 1
        else:
            bmin += 1
        if bmax_ < dmax:
            bmax_ += 1
        else:
            bmax_ -= 1
        hit = NEG
        d0 = bmax_
        while d0 >= bmin:
            var d = d0 - 2 * gl
            var act = d >= bmin
            var i1: Int32 = 0
            var i2: Int32 = 0
            var prev1: Int32 = 0
            var pend = False
            if act:
                var x = kb[Int(d) - 1] if d - 1 >= pmin else LINE_MAX
                var y = kb[Int(d) + 1] if d + 1 <= pmax else LINE_MAX
                i1 = x if x < y else y - 1
                prev1 = i1
                i2 = i1 - d
                for _ in range(SNP):
                    if i1 <= off1 or i2 <= off2 or a[Int(i1) - 1] != b[Int(i2) - 1]:
                        break
                    i1 -= 1
                    i2 -= 1
                pend = prev1 - i1 == SNP
            coop_snake[False](a, b, lane, pend, i1, i2, off1, lim1, off2, lim2)
            if act:
                if prev1 - i1 > SNAKE_CNT:
                    snake = 1
                kb[Int(d)] = i1
                if not odd and fmin <= d and d <= fmax and i1 <= kf[Int(d)]:
                    hit = max(hit, d)
            d0 -= GS
        hit = gmax[G](hit, red, par)
        if hit != NEG:
            si1 = kb[Int(hit)]
            si2 = si1 - hit
            fl = 3
            return

        if need_min:
            continue

        # Heuristic: a good snake far from the corner.
        var d: Int32 = 0
        if ec > HEUR_MIN and gmax[G](snake, red, par) != 0:
            var bv: Int32 = 0
            var bd = NEG
            d = fmax - 2 * gl
            while d >= fmin:
                var dd = d - fmid if d > fmid else fmid - d
                var i1 = kf[Int(d)]
                var i2 = i1 - d
                var v = (i1 - off1) + (i2 - off2) - dd
                if (
                    v > K_HEUR * ec
                    and off1 + SNAKE_CNT <= i1
                    and i1 < lim1
                    and off2 + SNAKE_CNT <= i2
                    and i2 < lim2
                ):
                    var ok = True
                    for k in range(1, SNAKE_CNT + 1):
                        if a[Int(i1) - k] != b[Int(i2) - k]:
                            ok = False
                            break
                    if ok and (v > bv or (v == bv and d > bd)):
                        bv = v
                        bd = d
                d -= GS
            var vm = gmax[G](bv, red, par)
            if vm > 0:
                var ds = gmax[G](bd if bv == vm else NEG, red, par)
                si1 = kf[Int(ds)]
                si2 = si1 - ds
                fl = 1
                return

            bv = 0
            bd = NEG
            d = bmax_ - 2 * gl
            while d >= bmin:
                var dd = d - bmid if d > bmid else bmid - d
                var i1 = kb[Int(d)]
                var i2 = i1 - d
                var v = (lim1 - i1) + (lim2 - i2) - dd
                if (
                    v > K_HEUR * ec
                    and off1 < i1
                    and i1 <= lim1 - SNAKE_CNT
                    and off2 < i2
                    and i2 <= lim2 - SNAKE_CNT
                ):
                    var ok = True
                    for k in range(SNAKE_CNT):
                        if a[Int(i1) + k] != b[Int(i2) + k]:
                            ok = False
                            break
                    if ok and (v > bv or (v == bv and d > bd)):
                        bv = v
                        bd = d
                d -= GS
            vm = gmax[G](bv, red, par)
            if vm > 0:
                var ds = gmax[G](bd if bv == vm else NEG, red, par)
                si1 = kb[Int(ds)]
                si2 = si1 - ds
                fl = 2
                return

        # Cost cutoff: take the furthest reaching path.
        if ec >= mxcost:
            var fs = NEG
            var fd = NEG
            d = fmax - 2 * gl
            while d >= fmin:
                var i1 = min(kf[Int(d)], lim1)
                var i2 = i1 - d
                if lim2 < i2:
                    i1 = lim2 + d
                    i2 = lim2
                if i1 + i2 > fs or (i1 + i2 == fs and d > fd):
                    fs = i1 + i2
                    fd = d
                d -= GS
            var fbest = gmax[G](fs, red, par)
            var fdsel = gmax[G](fd if fs == fbest else NEG, red, par)
            var bs = NEG  # holds -(i1 + i2)
            var bd2 = NEG
            d = bmax_ - 2 * gl
            while d >= bmin:
                var i1 = max(off1, kb[Int(d)])
                var i2 = i1 - d
                if i2 < off2:
                    i1 = off2 + d
                    i2 = off2
                if -(i1 + i2) > bs or (-(i1 + i2) == bs and d > bd2):
                    bs = -(i1 + i2)
                    bd2 = d
                d -= GS
            var bbest = -gmax[G](bs, red, par)
            var bdsel = gmax[G](bd2 if bs == -bbest else NEG, red, par)
            if (lim1 + lim2) - bbest < fbest - (off1 + off2):
                var i1 = min(kf[Int(fdsel)], lim1)
                if lim2 < i1 - fdsel:
                    i1 = lim2 + fdsel
                si1 = i1
                si2 = fbest - i1
                fl = 1
            else:
                var i1 = max(off1, kb[Int(bdsel)])
                if i1 - bdsel < off2:
                    i1 = off2 + bdsel
                si1 = i1
                si2 = bbest - i1
                fl = 2
            return


# The K index windows of a trimmed box: forward from flo, backward from blo,
# both at most wid wide.
@always_inline
def kwindow(
    off1: Int32, lim1: Int32, off2: Int32, lim2: Int32, need_min: Bool, mxcost: Int32,
    mut flo: Int32, mut blo: Int32, mut wid: Int32,
):
    var dmin = off1 - lim2
    var dmax = lim1 - off2
    var fmid = off1 - off2
    var bmid = lim1 - lim2
    flo = dmin - 1
    blo = dmin - 1
    var fhi = dmax + 1
    var bhi = dmax + 1
    if not need_min:
        flo = max(flo, fmid - mxcost - 1)
        blo = max(blo, bmid - mxcost - 1)
        fhi = min(fhi, fmid + mxcost + 1)
        bhi = min(bhi, bmid + mxcost + 1)
    wid = max(fhi - flo, bhi - blo) + 1


# Field f (0..5) of a box: case off1 lim1 off2 lim2 need_min.
@always_inline
def field(f: Int32, c: Int32, o1: Int32, l1: Int32, o2: Int32, l2: Int32, nm: Int32) -> Int32:
    if f == 1:
        return o1
    if f == 2:
        return l1
    if f == 3:
        return o2
    if f == 4:
        return l2
    if f == 5:
        return nm
    return c


# Writes field f of a box into ring slot p (stored + 1; 0 means empty).
@always_inline
def put(p: DP, f: Int32, v: Int32):
    var q = p + Int(f)
    while aload(q) != 0:
        pass
    _ = Atomic.store(q, v + 1)


# Reads field f of ring slot p, waiting for the writer, and frees it.
@always_inline
def take(p: DP, f: Int32) -> Int32:
    var q = p + Int(f)
    var v: Int32 = 0
    while True:
        v = aload(q)
        if v != 0:
            break
    _ = Atomic.store(q, Int32(0))
    return v - 1


# One try at the main queue: >= 0 a slot (below ncase a case, else a ring
# slot), -1 no work is left, -2 nothing now, -3 lost a race. Queued boxes
# go before new cases: so the ring holds few boxes at a time and never
# fills while every worker waits to push.
@always_inline
def try_main(ctrl: DP, ncase: Int32) -> Int32:
    var rh = aload(ctrl + 3)
    if rh < aload(ctrl + 1):
        var e = rh
        if Atomic.compare_exchange[DType.int32, weak=True](ctrl + 3, e, rh + 1):
            return rh
        return -3
    var h = aload(ctrl)
    if h < ncase:
        var e = h
        if Atomic.compare_exchange[DType.int32, weak=True](ctrl, e, h + 1):
            return h
        return -3
    if aload(ctrl + 2) == 0:
        return -1
    return -2


# Takes a queue slot: >= 0 a slot, -1 no work is left. Spins until one is free.
@always_inline
def pop(ctrl: DP, ncase: Int32, spin: Int32) -> Int32:
    while True:
        var r = try_main(ctrl, ncase)
        if r >= -1:
            return r
        if r == -2:
            backoff(ctrl, r, spin)


# Waits about spin steps without touching memory, so idle workers do not
# slow the atomics of busy ones.
@always_inline
def backoff(ctrl: DP, seed: Int32, spin: Int32):
    var x = seed
    for _ in range(spin):
        x = x * 1664525 + 1013904223
    if x == 12345:
        ctrl[7] = x


# xdl_recs_cmp for all cases: a persistent grid. Threadgroups below nbig are
# group workers: all their threads split one box. The rest are warp workers:
# each warp splits its own boxes. A worker trims a box, marks it or splits
# it, pushes the second child to the queue and goes on with the first. A warp
# that needs more than escr rounds on a box wider than ewin diagonals gives
# the box to the group workers through the big ring. Queue slots
# 0..ncase-1 are the cases (largest first); later slots live in the ring.
# ctrl: head, tail, pending boxes, -, big head, big tail.
def search_kernel(
    ids: DP,
    chg: UnsafePointer[UInt8, MutAnyOrigin],
    meta: DP,
    ordv: DP,
    ring: DP,
    ctrl: DP,
    kv: DP,
    bring: DP,
    ncase: Int32,
    qmask: Int32,
    bmask: Int32,
    kwin: Int32,
    kwk: Int32,
    nbig: Int32,
    escr: Int32,
    ewin: Int32,
    escd: Int32,
    blmax: Int32,
    ewind: Int32,
    spin: Int32,
):
    comptime assert WARP_SIZE <= 32, "vote masks are 32 bits"
    var tid = Int32(thread_idx.x)
    var lane = Int32(lane_id())
    var wl = Int(thread_idx.x) // WARP_SIZE
    var wid = Int(block_idx.x) * WPB + wl
    var shk = stack_allocation[2 * GKW, Int32, address_space=AddressSpace.SHARED]()
    var shr = stack_allocation[2 * WPB + 8, Int32, address_space=AddressSpace.SHARED]()
    var red = shr.unsafe_origin_cast[MutAnyOrigin]()
    var bx = red + 2 * WPB
    var group = Int32(block_idx.x) < nbig
    var have = False
    var c: Int32 = 0
    var off1: Int32 = 0
    var lim1: Int32 = 0
    var off2: Int32 = 0
    var lim2: Int32 = 0
    var nm: Int32 = 0
    if group:
        # Group worker. Thread 0 picks the next box: a box from the big ring
        # first, else the current box's first child, else the queue.
        var gk = kv + Int(block_idx.x) * 2 * Int(kwin)
        var gsh = shk.unsafe_origin_cast[MutAnyOrigin]()
        while True:
            if tid == 0:
                var cmd: Int32 = 0  # 0 go on, 1 box in bx, 2 exit
                var p = ring
                var usep = False
                while True:
                    var bh = aload(ctrl + 4)
                    if bh < aload(ctrl + 5):
                        var e = bh
                        if Atomic.compare_exchange[DType.int32, weak=True](ctrl + 4, e, bh + 1):
                            p = bring + Int(bh & bmask) * QW
                            usep = True
                            cmd = 1
                            break
                        continue
                    if have:
                        break
                    var h = try_main(ctrl, ncase)
                    if h >= 0:
                        if True:
                            if h < ncase:
                                var cc = ordv[Int(h)]
                                var m = meta + Int(cc) * MW
                                bx[0] = cc
                                bx[1] = 0
                                bx[2] = m[4]
                                bx[3] = 0
                                bx[4] = m[5]
                                bx[5] = m[7]
                            else:
                                p = ring + Int((h - ncase) & qmask) * QW
                                usep = True
                            cmd = 1
                            break
                    elif h == -1:
                        cmd = 2
                        break
                    elif h == -2:
                        backoff(ctrl, h, spin)
                if cmd == 1 and have:
                    # Queue the current box; the big one goes first.
                    var s = Atomic.fetch_add(ctrl + 1, Int32(1))
                    var q = ring + Int((s - ncase) & qmask) * QW
                    for f in range(6):
                        put(q, Int32(f), field(Int32(f), c, off1, lim1, off2, lim2, nm))
                if usep:
                    for f in range(6):
                        bx[f] = take(p, Int32(f))
                bx[6] = cmd
            barrier()
            var cmd = bx[6]
            if cmd == 2:
                return
            if cmd == 1:
                c = bx[0]
                off1 = bx[1]
                lim1 = bx[2]
                off2 = bx[3]
                lim2 = bx[4]
                nm = bx[5]
            barrier()
            have = False
            var m = meta + Int(c) * MW
            var a = ids + Int(m[0])
            var b = ids + Int(m[1])
            # Every warp trims the same box; they get the same result.
            while True:
                var n = min(lim1 - off1, lim2 - off2)
                if n == 0:
                    break
                var k = run_step[True](a, b, off1, off2, n)
                off1 += k
                off2 += k
                if k < RU * W:
                    break
            while True:
                var n = min(lim1 - off1, lim2 - off2)
                if n == 0:
                    break
                var k = run_step[False](a, b, lim1, lim2, n)
                lim1 -= k
                lim2 -= k
                if k < RU * W:
                    break
            if off1 == lim1 or off2 == lim2:
                var x = chg + Int(m[3])
                var i = off2 + tid
                var e = lim2
                if off2 == lim2:
                    x = chg + Int(m[2])
                    i = off1 + tid
                    e = lim1
                while i < e:
                    x[Int(i)] = 1
                    i += Int32(TPB)
                if tid == 0:
                    _ = Atomic.fetch_add(ctrl + 2, Int32(-1))
                continue
            var need_min = nm != 0
            var mxcost = m[6]
            var flo: Int32 = 0
            var blo: Int32 = 0
            var wd: Int32 = 0
            kwindow(off1, lim1, off2, lim2, need_min, mxcost, flo, blo, wd)
            var si1: Int32 = 0
            var si2: Int32 = 0
            var fl: Int32 = 0
            if wd <= Int32(GKW):
                split[TPB](
                    a, b, gsh - Int(flo), gsh + GKW - Int(blo), tid, red,
                    off1, lim1, off2, lim2, need_min, mxcost, False, escr, ctrl, blmax, si1, si2, fl,
                )
            else:
                split[TPB](
                    a, b, gk - Int(flo), gk + Int(kwin) - Int(blo), tid, red,
                    off1, lim1, off2, lim2, need_min, mxcost, False, escr, ctrl, blmax, si1, si2, fl,
                )
            if tid == 0:
                var s = Atomic.fetch_add(ctrl + 1, Int32(1))
                var q = ring + Int((s - ncase) & qmask) * QW
                for f in range(6):
                    put(q, Int32(f), field(Int32(f), c, si1, lim1, si2, lim2, (fl >> 1) & 1))
                _ = Atomic.fetch_add(ctrl + 2, Int32(1))
            lim1 = si1
            lim2 = si2
            nm = fl & 1
            have = True
        return

    # Warp worker.
    var kbase = kv + Int(nbig) * 2 * Int(kwin) + (wid - Int(nbig) * WPB) * 2 * Int(kwk)
    var sbase = (shk + wl * 2 * SKW).unsafe_origin_cast[MutAnyOrigin]()
    while True:
        if not have:
            var slot: Int32 = 0
            if lane == 0:
                slot = pop(ctrl, ncase, spin)
            slot = warp.shuffle_idx(slot, 0)
            if slot < 0:
                return
            if slot < ncase:
                c = ordv[Int(slot)]
                var m = meta + Int(c) * MW
                off1 = 0
                lim1 = m[4]
                off2 = 0
                lim2 = m[5]
                nm = m[7]
            else:
                var p = ring + Int((slot - ncase) & qmask) * QW
                var v: Int32 = 0
                if lane < 6:
                    v = take(p, lane)
                c = warp.shuffle_idx(v, 0)
                off1 = warp.shuffle_idx(v, 1)
                lim1 = warp.shuffle_idx(v, 2)
                off2 = warp.shuffle_idx(v, 3)
                lim2 = warp.shuffle_idx(v, 4)
                nm = warp.shuffle_idx(v, 5)
        have = False
        var m = meta + Int(c) * MW
        var a = ids + Int(m[0])
        var b = ids + Int(m[1])
        # Trim the common head and tail, W lines at a time.
        while True:
            var n = min(lim1 - off1, lim2 - off2)
            if n == 0:
                break
            var k = run_step[True](a, b, off1, off2, n)
            off1 += k
            off2 += k
            if k < RU * W:
                break
        while True:
            var n = min(lim1 - off1, lim2 - off2)
            if n == 0:
                break
            var k = run_step[False](a, b, lim1, lim2, n)
            lim1 -= k
            lim2 -= k
            if k < RU * W:
                break
        if off1 == lim1:
            var x = chg + Int(m[3])
            var i = off2 + lane
            while i < lim2:
                x[Int(i)] = 1
                i += W
        elif off2 == lim2:
            var x = chg + Int(m[2])
            var i = off1 + lane
            while i < lim1:
                x[Int(i)] = 1
                i += W
        else:
            var need_min = nm != 0
            var mxcost = m[6]
            var flo: Int32 = 0
            var blo: Int32 = 0
            var wd: Int32 = 0
            kwindow(off1, lim1, off2, lim2, need_min, mxcost, flo, blo, wd)
            # Minimal mode: boxes with many rounds; give the group workers
            # only the widest. Else: the widest boxes have at most 2 * mxcost
            # diagonals; give them the wider half.
            var esc = nbig > 0 and wd > (ewin if need_min else ewind)
            var er = escr if need_min else escd
            # Minimal-mode boxes can need very many rounds: always hand them on.
            var blm = LINE_MAX if need_min else blmax
            var si1: Int32 = 0
            var si2: Int32 = 0
            var fl: Int32 = -1
            if wd > kwk:
                pass  # wider than a warp's K vectors: straight to the group workers
            elif wd <= Int32(SKW):
                split[WARP_SIZE](
                    a, b, sbase - Int(flo), sbase + SKW - Int(blo), lane, red,
                    off1, lim1, off2, lim2, need_min, mxcost, esc, er, ctrl, blm, si1, si2, fl,
                )
            else:
                split[WARP_SIZE](
                    a, b, kbase - Int(flo), kbase + Int(kwk) - Int(blo), lane, red,
                    off1, lim1, off2, lim2, need_min, mxcost, esc, er, ctrl, blm, si1, si2, fl,
                )
            if fl < 0:
                # Too big for a warp: hand the box to the group workers.
                var s: Int32 = 0
                if lane == 0:
                    s = Atomic.fetch_add(ctrl + 5, Int32(1))
                s = warp.shuffle_idx(s, 0)
                if lane < 6:
                    put(bring + Int(s & bmask) * QW, lane, field(lane, c, off1, lim1, off2, lim2, nm))
                continue
            # Push (si1, lim1) x (si2, lim2), need_min = min_hi.
            var s: Int32 = 0
            if lane == 0:
                s = Atomic.fetch_add(ctrl + 1, Int32(1))
            s = warp.shuffle_idx(s, 0)
            if lane < 6:
                put(ring + Int((s - ncase) & qmask) * QW, lane, field(lane, c, si1, lim1, si2, lim2, (fl >> 1) & 1))
            if lane == 0:
                _ = Atomic.fetch_add(ctrl + 2, Int32(1))
            # Go on with (off1, si1) x (off2, si2), need_min = min_lo.
            lim1 = si1
            lim2 = si2
            nm = fl & 1
            have = True
            continue
        if lane == 0:
            _ = Atomic.fetch_add(ctrl + 2, Int32(-1))


# Busy work with no input: it brings the GPU clock up before the timer.
def spin_kernel(dst: DP, n: Int32):
    var x = Int32(thread_idx.x)
    for _ in range(n):
        x = x * 1664525 + 1013904223
    if x == 7:
        dst[0] = x


# ---- Host: compaction (xdl_change_compact) and xdl_build_script ----

@fieldwise_init
struct G(Copyable, Movable):
    var start: Int
    var end: Int


@always_inline
def group_next(ch: UnsafePointer[UInt8, MutUntrackedOrigin], n: Int, mut g: G) -> Bool:
    if g.end == n:
        return False
    g.start = g.end + 1
    g.end = g.start
    while ch[g.end] != 0:
        g.end += 1
    return True


@always_inline
def group_previous(ch: UnsafePointer[UInt8, MutUntrackedOrigin], mut g: G) -> Bool:
    if g.start == 0:
        return False
    g.end = g.start - 1
    g.start = g.end
    while ch[g.start - 1] != 0:
        g.start -= 1
    return True


@always_inline
def slide_down(
    ch: UnsafePointer[UInt8, MutUntrackedOrigin],
    ids: UnsafePointer[Int32, MutUntrackedOrigin],
    n: Int,
    mut g: G,
) -> Bool:
    if g.end < n and ids[g.start] == ids[g.end]:
        ch[g.start] = 0
        g.start += 1
        ch[g.end] = 1
        g.end += 1
        while ch[g.end] != 0:
            g.end += 1
        return True
    return False


@always_inline
def slide_up(
    ch: UnsafePointer[UInt8, MutUntrackedOrigin],
    ids: UnsafePointer[Int32, MutUntrackedOrigin],
    mut g: G,
) -> Bool:
    if g.start > 0 and ids[g.start - 1] == ids[g.end - 1]:
        g.start -= 1
        ch[g.start] = 1
        g.end -= 1
        ch[g.end] = 0
        while ch[g.start - 1] != 0:
            g.start -= 1
        return True
    return False


# Adds the score of a split above line `split` to (ei, pen).
def score_split(
    ind: UnsafePointer[Int32, MutUntrackedOrigin], n: Int, split: Int, mut ei: Int, mut pen: Int
):
    var eof = split >= n
    var indent = -1 if eof else Int(ind[split])
    var pre_blank = 0
    var pre_indent = -1
    var i = split - 1
    while i >= 0:
        pre_indent = Int(ind[i])
        if pre_indent != -1:
            break
        pre_blank += 1
        if pre_blank == 20:
            pre_indent = 0
            break
        i -= 1
    var post_blank = 0
    var post_indent = -1
    i = split + 1
    while i < n:
        post_indent = Int(ind[i])
        if post_indent != -1:
            break
        post_blank += 1
        if post_blank == 20:
            post_indent = 0
            break
        i += 1

    if pre_indent == -1 and pre_blank == 0:
        pen += 1
    if eof:
        pen += 21
    var pb = 1 + post_blank if indent == -1 else 0
    var total_blank = pre_blank + pb
    pen += -30 * total_blank
    pen += 6 * pb
    var ind2 = indent if indent != -1 else post_indent
    var any_blanks = total_blank != 0
    ei += ind2
    if ind2 == -1:
        pass
    elif pre_indent == -1:
        pass
    elif ind2 > pre_indent:
        pen += 10 if any_blanks else -4
    elif ind2 == pre_indent:
        pass
    else:
        if post_indent != -1 and post_indent > ind2:
            pen += 17 if any_blanks else 24
        else:
            pen += 17 if any_blanks else 23


def compact(
    ch: UnsafePointer[UInt8, MutUntrackedOrigin],
    ids: UnsafePointer[Int32, MutUntrackedOrigin],
    ind: UnsafePointer[Int32, MutUntrackedOrigin],
    n: Int,
    cho: UnsafePointer[UInt8, MutUntrackedOrigin],
    no: Int,
    indent_heur: Bool,
):
    var g = G(0, 0)
    while ch[g.end] != 0:
        g.end += 1
    var go = G(0, 0)
    while cho[go.end] != 0:
        go.end += 1
    while True:
        if g.end != g.start:
            var groupsize = 0
            var earliest_end = 0
            var end_matching_other = -1
            while True:
                groupsize = g.end - g.start
                end_matching_other = -1
                while slide_up(ch, ids, g):
                    _ = group_previous(cho, go)
                earliest_end = g.end
                if go.end > go.start:
                    end_matching_other = g.end
                while True:
                    if not slide_down(ch, ids, n, g):
                        break
                    _ = group_next(cho, no, go)
                    if go.end > go.start:
                        end_matching_other = g.end
                if groupsize == g.end - g.start:
                    break
            if g.end == earliest_end:
                pass
            elif end_matching_other != -1:
                while go.end == go.start:
                    _ = slide_up(ch, ids, g)
                    _ = group_previous(cho, go)
            elif indent_heur:
                var shift = earliest_end
                if g.end - groupsize - 1 > shift:
                    shift = g.end - groupsize - 1
                if g.end - 100 > shift:
                    shift = g.end - 100
                var best_shift = -1
                var best_ei = 0
                var best_pen = 0
                while shift <= g.end:
                    var ei = 0
                    var pen = 0
                    score_split(ind, n, shift, ei, pen)
                    score_split(ind, n, shift - groupsize, ei, pen)
                    var c = Int(ei > best_ei) - Int(ei < best_ei)
                    if best_shift == -1 or 60 * c + (pen - best_pen) <= 0:
                        best_ei = ei
                        best_pen = pen
                        best_shift = shift
                    shift += 1
                while g.end > best_shift:
                    _ = slide_up(ch, ids, g)
                    _ = group_previous(cho, go)
        if g.end == g.start and go.end == go.start:
            # Skip the steps over empty groups in both files at once.
            var p = g.end
            var q = go.end
            var lim = min(n - p, no - q)
            var k = 0
            while k + 16 <= lim:
                var v = (ch + p + 1 + k).load[width=16]() | (cho + q + 1 + k).load[width=16]()
                if v.reduce_or() != 0:
                    break
                k += 16
            while k < lim and ch[p + 1 + k] == 0 and cho[q + 1 + k] == 0:
                k += 1
            g.start = p + k
            g.end = p + k
            go.start = q + k
            go.end = q + k
        if not group_next(ch, n, g):
            break
        _ = group_next(cho, no, go)


# Writes (i1, i2, chg1, chg2) in reverse script order to out; returns the count.
def build_script(
    c1: UnsafePointer[UInt8, MutUntrackedOrigin],
    n1: Int,
    c2: UnsafePointer[UInt8, MutUntrackedOrigin],
    n2: Int,
    mut out: List[Int32],
):
    var i1 = n1
    var i2 = n2
    while i1 >= 0 or i2 >= 0:
        if c1[i1 - 1] != 0 or c2[i2 - 1] != 0:
            var l1 = i1
            while c1[i1 - 1] != 0:
                i1 -= 1
            var l2 = i2
            while c2[i2 - 1] != 0:
                i2 -= 1
            out.append(Int32(i1))
            out.append(Int32(i2))
            out.append(Int32(l1 - i1))
            out.append(Int32(l2 - i2))
        i1 -= 1
        i2 -= 1


def bogosqrt(n: Int) -> Int:
    var i = 1
    var m = n
    while m > 0:
        i <<= 1
        m >>= 2
    return i



comptime IP = UnsafePointer[Int32, MutUntrackedOrigin]
comptime KP = UnsafePointer[Int, MutUntrackedOrigin]
comptime CP = UnsafePointer[UInt8, MutUntrackedOrigin]


struct Job(Movable):
    var sp: UnsafePointer[List[Int32], MutUntrackedOrigin]
    var nx: UnsafePointer[Atomic[Int64], MutUntrackedOrigin]
    var chp: CP
    var hcq: CP
    var idp: IP
    var inp: IP
    var meta: KP
    var ordp: KP
    var ncase: Int

    def __init__(
        out self, sp: UnsafePointer[List[Int32], MutUntrackedOrigin],
        nx: UnsafePointer[Atomic[Int64], MutUntrackedOrigin], chp: CP, hcq: CP, idp: IP, inp: IP,
        meta: KP, ordp: KP, ncase: Int,
    ):
        self.sp = sp
        self.nx = nx
        self.chp = chp
        self.hcq = hcq
        self.idp = idp
        self.inp = inp
        self.meta = meta
        self.ordp = ordp
        self.ncase = ncase


# Copies bytes lo..hi-1 from the GPU's host buffer, which is uncached for
# CPU reads: wide loads wherever the alignment allows.
@always_inline
def copy_range(dst: CP, src: CP, lo: Int, hi: Int):
    var i = lo
    while i < hi and i % 16 != 0:
        dst[i] = src[i]
        i += 1
    while i + 16 <= hi and i % 64 != 0:
        (dst + i).store((src + i).load[width=16]())
        i += 16
    while i + 64 <= hi:
        (dst + i).store((src + i).load[width=64]())
        i += 64
    while i + 16 <= hi:
        (dst + i).store((src + i).load[width=16]())
        i += 16
    while i < hi:
        dst[i] = src[i]
        i += 1


# One worker thread: both compactions and the build script, one case at a time.
def cpu_thread(arg: UnsafePointer[Job, MutAnyOrigin]) abi("C") -> UnsafePointer[Job, MutAnyOrigin]:
    ref j = arg[]
    while True:
        var k = Int(j.nx[].fetch_add(1))
        if k >= j.ncase:
            break
        var c = j.ordp[k]
        var m = j.meta + c * 8
        var n1 = m[0]
        var n2 = m[1]
        var a = j.idp + m[2]
        var b = j.idp + m[3]
        var x1 = j.chp + m[4]
        var x2 = j.chp + m[5]
        var heur = m[6] != 0
        copy_range(j.chp, j.hcq, m[4] - 1, m[4] + n1 + 1)
        copy_range(j.chp, j.hcq, m[5] - 1, m[5] + n2 + 1)
        compact(x1, a, j.inp + m[2], n1, x2, n2, heur)
        compact(x2, b, j.inp + m[3], n2, x1, n1, heur)
        build_script(x1, n1, x2, n2, j.sp[c])
    return arg


def main() raises:
    var args = argv()
    var f = open(String(args[1]), "r")
    var data = f.read_bytes()
    f.close()

    # Parse.
    var pos = 0
    var nbytes = len(data)
    var dp = data.unsafe_ptr()

    def rd() {mut pos, imm dp, imm nbytes} -> Int:
        while pos < nbytes and (dp[pos] < 48 or dp[pos] > 57) and dp[pos] != 45:
            pos += 1
        var neg = False
        if dp[pos] == 45:
            neg = True
            pos += 1
        var v = 0
        while pos < nbytes and dp[pos] >= 48 and dp[pos] <= 57:
            v = v * 10 + Int(dp[pos] - 48)
            pos += 1
        return -v if neg else v

    var ncase = rd()
    if ncase >= 1 << 20:
        raise Error("too many cases")
    var cmin = List[Int](capacity=ncase)
    var cind = List[Int](capacity=ncase)
    var na = List[Int](capacity=ncase)
    var nb = List[Int](capacity=ncase)
    var ba = List[Int](capacity=ncase)  # line base of file a
    var bb = List[Int](capacity=ncase)
    var ca = List[Int](capacity=ncase)  # changed base of file a (index 0)
    var cb = List[Int](capacity=ncase)
    var ids = List[Int32]()
    var ind = List[Int32]()
    var nchg = 2
    for _ in range(ncase):
        cmin.append(rd())
        cind.append(rd())
        for side in range(2):
            var n = rd()
            if side == 0:
                na.append(n)
                ba.append(len(ids))
                ca.append(nchg + 1)
            else:
                nb.append(n)
                bb.append(len(ids))
                cb.append(nchg + 1)
            nchg += n + 2
            for _ in range(n):
                var id = rd()
                var iv = rd() - 1
                if id > 2147483647:
                    raise Error("id does not fit in Int32")
                ids.append(Int32(id))
                ind.append(Int32(min(iv, 200)))
    var nlines = len(ids)
    if nchg >= 2147483647:
        raise Error("too many lines for Int32 offsets")

    var ctx = DeviceContext()
    # One device buffer holds everything, so the timed region has one
    # allocation, one memset, one upload and one download. Its int32 layout:
    # ring, big ring, chg bytes (zeroed); ctrl, ids, meta, order (uploaded
    # from hst); K vectors.
    var nchg64 = (nchg + 63) // 64 * 64
    var nlr = (max(nlines, 1) + 15) // 16 * 16
    var ncr = (max(ncase, 1) + 15) // 16 * 16
    var s_ids = 16
    var s_meta = s_ids + nlr
    var s_ord = s_meta + ncr * MW
    var s_end = s_ord + ncr
    var hst = ctx.enqueue_create_host_buffer[DType.int32](s_end)
    var hback = ctx.enqueue_create_host_buffer[DType.int32](nchg64 // 4 + 16)
    ctx.synchronize()
    var hip = hst.unsafe_ptr() + s_ids
    for i in range(nlines):
        hip[i] = ids[i]
    var inp = alloc[Int32](max(nlines, 1))
    for i in range(nlines):
        inp[i] = ind[i]
    # Host buffers are uncached for CPU reads: the host works on copies.
    var idp = alloc[Int32](max(nlines, 1))
    for i in range(nlines):
        idp[i] = ids[i]
    var chp = alloc[UInt8](nchg64)
    var ntg = Int(getenv("NTG", "20"))
    var nbig = max(1, Int(getenv("NBIG", "10")))
    var escr = Int(getenv("ESC", "128"))
    var ewin = Int(getenv("EWIN", "1024"))
    var escd = Int(getenv("ESCD", "32"))
    var blmaxv = Int(getenv("BLMAX", "4"))
    var ewind = Int(getenv("EWIND", "256"))
    var spinr = Int(getenv("BACKOFF", "0"))
    # Before the timer, as gpu/core.c builds its records and zeroed change
    # arrays before its timer: buffers, the upload of ids and case fields.
    # Largest cases first: the GPU starts them first, the host compacts them first.
    var order = List[Int](capacity=ncase)
    for c in range(ncase):
        order.append(((na[c] + nb[c]) << 20) | c)
    sort(order)
    var ordp = alloc[Int](max(ncase, 1))
    for k in range(ncase):
        ordp[k] = order[ncase - 1 - k] & 0xFFFFF
    var kwin = 3
    var kwk = SKW  # a warp's global K width; wider boxes go to group workers
    var hmp = hst.unsafe_ptr() + s_meta
    var hop = hst.unsafe_ptr() + s_ord
    for c in range(ncase):
        var p = hmp + c * MW
        p[0] = Int32(ba[c])
        p[1] = Int32(bb[c])
        p[2] = Int32(ca[c])
        p[3] = Int32(cb[c])
        p[4] = Int32(na[c])
        p[5] = Int32(nb[c])
        p[6] = Int32(max(256, bogosqrt(na[c] + nb[c] + 3)))
        p[7] = Int32(cmin[c])
        kwin = max(kwin, na[c] + nb[c] + 3)
        var wb = na[c] + nb[c] + 3
        if cmin[c] == 0:
            wb = min(wb, 2 * Int(p[6]) + 4)
        kwk = max(kwk, min(wb, WCAP))
        hop[c] = Int32(ordp[c])
    # Every split adds a box and its split point lies strictly inside the
    # path, so no case has more than 2 * lines + 1 boxes. Past 2^16 slots
    # the ring wraps; a writer waits until the reader has freed its slot.
    var qcap = 1024
    while qcap < 2 * nlines + ncase and qcap < (1 << 16):
        qcap *= 2
    var hcp = hst.unsafe_ptr()
    hcp[0] = 0
    hcp[1] = Int32(ncase)
    hcp[2] = Int32(ncase)
    hcp[3] = Int32(ncase)
    for i in range(4, 16):
        hcp[i] = 0
    var o_bring = qcap * QW
    var o_chg = o_bring + BQ * QW
    var o_st = o_chg + nchg64 // 4
    var o_kv = o_st + s_end
    var nkv = nbig * 2 * kwin + (ntg - nbig) * WPB * 2 * kwk
    var dall = ctx.enqueue_create_buffer[DType.int32](o_kv + nkv)
    var dzero = dall.create_sub_buffer[DType.int32](0, o_st)
    var dst = dall.create_sub_buffer[DType.int32](o_st, s_end)
    var dback = dall.create_sub_buffer[DType.int32](o_chg, nchg64 // 4 + 16)
    var dring = dall.create_sub_buffer[DType.int32](0, qcap * QW)
    var dbring = dall.create_sub_buffer[DType.int32](o_bring, BQ * QW)
    var dchg = dall.create_sub_buffer[DType.uint8](o_chg * 4, nchg64)
    var dctrl = dall.create_sub_buffer[DType.int32](o_st, 16)
    var dids = dall.create_sub_buffer[DType.int32](o_st + s_ids, nlr)
    var dmeta = dall.create_sub_buffer[DType.int32](o_st + s_meta, ncr * MW)
    var dord = dall.create_sub_buffer[DType.int32](o_st + s_ord, ncr)
    var dkv = dall.create_sub_buffer[DType.int32](o_kv, max(nkv, 16))
    ctx.enqueue_memset(dzero, Int32(0))
    ctx.enqueue_copy(dst_buf=dst, src_buf=hst)
    ctx.synchronize()
    var kern = ctx.compile_function[search_kernel]()
    # Warm-up: one launch with no cases (the queue is empty, so every warp
    # exits at once). It readies the pipeline; it does no diff work.
    var wctrl = ctx.enqueue_create_buffer[DType.int32](8)
    ctx.enqueue_memset(wctrl, Int32(0))
    var wbuf = ctx.enqueue_create_buffer[DType.int32](16)
    var wchg = ctx.enqueue_create_buffer[DType.uint8](16)
    ctx.enqueue_function(
        kern, wbuf, wchg, wbuf, wbuf, wbuf, wctrl, wbuf, wbuf,
        Int32(0), Int32(0), Int32(0), Int32(0), Int32(0), Int32(1), Int32(0), Int32(0), Int32(0), Int32(0), Int32(0), Int32(0), grid_dim=2, block_dim=TPB,
    )
    ctx.synchronize()
    # The GPU idles at a low clock; a few ms of busy work, independent of
    # the input, raise it before the timer starts.
    var spin = ctx.compile_function[spin_kernel]()
    var nspin = Int(getenv("SPIN", "10"))
    var tw = perf_counter_ns()
    while nspin > 0 and Int(perf_counter_ns() - tw) < nspin * 1000000:
        ctx.enqueue_function(spin, wbuf, Int32(200000), grid_dim=64, block_dim=256)
        ctx.synchronize()

    # ---- Timed region: search kernel, download, compaction, script ----
    var t0 = perf_counter_ns()
    ctx.enqueue_function(
        kern, dids, dchg, dmeta, dord, dring, dctrl, dkv, dbring,
        Int32(ncase), Int32(qcap - 1), Int32(BQ - 1), Int32(kwin), Int32(kwk), Int32(nbig), Int32(escr), Int32(ewin), Int32(escd), Int32(blmaxv), Int32(ewind), Int32(spinr),
        grid_dim=ntg, block_dim=TPB,
    )
    ctx.enqueue_copy(dst_buf=hback, src_buf=dback)
    ctx.synchronize()
    var t1 = perf_counter_ns()
    var nboxes = Int(hback.unsafe_ptr()[nchg64 // 4 + 1])
    var hcq = hback.unsafe_ptr().bitcast[UInt8]().unsafe_origin_cast[MutUntrackedOrigin]()
    var t2 = perf_counter_ns()

    # Compaction and script, one case per task.
    var scripts = List[List[Int32]]()
    for _ in range(ncase):
        scripts.append(List[Int32]())
    # Per-case fields for the worker threads: na nb ba bb ca cb indent minimal.
    var meta = alloc[Int](max(ncase, 1) * 8)
    for c in range(ncase):
        var m = meta + c * 8
        m[0] = na[c]
        m[1] = nb[c]
        m[2] = ba[c]
        m[3] = bb[c]
        m[4] = ca[c]
        m[5] = cb[c]
        m[6] = cind[c]
        m[7] = cmin[c]
    var nxc = Atomic[Int64](0)
    var job = Job(
        scripts.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin](),
        UnsafePointer(to=nxc).unsafe_origin_cast[MutUntrackedOrigin](), chp, hcq, idp, inp, meta, ordp, ncase
    )
    # parallelize uses only the 4 performance cores here; pthreads use all.
    var nth = num_physical_cores()
    var tids = alloc[UInt64](nth)
    var jp = UnsafePointer(to=job)
    for i in range(nth):
        _ = external_call["pthread_create", Int32](tids + i, Int(0), cpu_thread, jp)
    for i in range(nth):
        _ = external_call["pthread_join", Int32](tids[i], Int(0))
    _ = nxc.load()  # keep the counter and the job alive until the joins
    _ = job.ncase
    var t3 = perf_counter_ns()

    var out = String()
    for c in range(ncase):
        var s = scripts[c].copy()
        var k = len(s) // 4
        out += String(k) + " 0 0\n"
        var j = k - 1
        while j >= 0:
            out += String(s[4 * j]) + " " + String(s[4 * j + 1]) + " " + String(s[4 * j + 2]) + " " + String(s[4 * j + 3]) + "\n"
            j -= 1
    print(out, end="")
    var ms = Float64(t3 - t0) / 1e6
    var err = open("/dev/stderr", "w")
    err.write("ms ", ms, " threads ", num_physical_cores(), "\n")
    # Every case's search ran in search_kernel; the host has no search code.
    err.write("gpu_cases ", ncase, " of ", ncase, "\n")
    err.write(
        "stats boxes ", nboxes, " qcap ", qcap, " kwin ", kwin, " kwk ", kwk, " gpu_ms ", Float64(t1 - t0) / 1e6,
        " copy_ms ", Float64(t2 - t1) / 1e6, " host_ms ", Float64(t3 - t2) / 1e6, "\n",
    )
    err.close()
