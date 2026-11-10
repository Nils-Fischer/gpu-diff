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
from max.gpu.sync import syncwarp
from max.gpu.memory import AddressSpace
from std.memory import stack_allocation
from max.gpu.primitives import warp
from max.gpu.primitives.warp import vote
from max.gpu.host import DeviceContext

comptime W = Int32(WARP_SIZE)
comptime TPB = 128  # threads per threadgroup
comptime SKW = 1024  # K vector width in threadgroup memory
comptime WPB = TPB // WARP_SIZE  # warps per threadgroup
comptime NTG = 32  # threadgroups in the persistent grid
comptime NWARP = NTG * WPB
comptime QW = 8  # ring slot: case off1 lim1 off2 lim2 need_min (each + 1; 0 = empty)
comptime MW = 8  # case meta: b1 b2 c1 c2 n1 n2 mxcost need_min
comptime NEG = Int32(-2147483647) - 1
comptime LINE_MAX = Int32(2147483647)
comptime SNAKE_CNT = 20
comptime HEUR_MIN = 256
comptime K_HEUR = 4
comptime SNP = 4  # snake ids a lane compares alone before the warp takes over

comptime DP = UnsafePointer[Int32, MutAnyOrigin]


@always_inline
def aload(p: DP) -> Int32:
    return Atomic.fetch_add(p, Int32(0))


# xdl_split for one box on one warp. Lanes take diagonals in the scan order
# of xdl_split; warp reductions pick the diagonal the C loop would pick.
@always_inline
def warp_split[sp: AddressSpace](
    a: DP, b: DP,
    kf: UnsafePointer[Int32, MutAnyOrigin, address_space=sp],
    kb: UnsafePointer[Int32, MutAnyOrigin, address_space=sp],
    lane: Int32,
    off1: Int32, lim1: Int32, off2: Int32, lim2: Int32,
    need_min: Bool, mxcost: Int32,
    mut si1: Int32, mut si2: Int32, mut fl: Int32,
):
    var dmin = off1 - lim2
    var dmax = lim1 - off2
    var fmid = off1 - off2
    var bmid = lim1 - lim2
    var odd = ((fmid - bmid) & 1) != 0
    var fmin = fmid
    var fmax = fmid
    var bmin = bmid
    var bmax_ = bmid
    if lane == 0:
        kf[Int(fmid)] = off1
        kb[Int(bmid)] = lim1
    var ec: Int32 = 0
    while True:
        ec += 1
        var snake: Int32 = 0
        # Forward pass.
        if fmin > dmin:
            fmin -= 1
            if lane == 0:
                kf[Int(fmin) - 1] = -1
        else:
            fmin += 1
        if fmax < dmax:
            fmax += 1
            if lane == 0:
                kf[Int(fmax) + 1] = -1
        else:
            fmax -= 1
        syncwarp()
        var hit = NEG
        var d0 = fmax
        while d0 >= fmin:
            var d = d0 - 2 * lane
            var act = d >= fmin
            var i1: Int32 = 0
            var i2: Int32 = 0
            var prev1: Int32 = 0
            var pend = False
            if act:
                var x = kf[Int(d) - 1]
                var y = kf[Int(d) + 1]
                i1 = x + 1 if x >= y else y
                prev1 = i1
                i2 = i1 - d
                for _ in range(SNP):
                    if i1 >= lim1 or i2 >= lim2 or a[Int(i1)] != b[Int(i2)]:
                        break
                    i1 += 1
                    i2 += 1
                pend = i1 - prev1 == SNP
            # Lanes with long snakes: the warp extends each one W ids at a time.
            var mask = vote[DType.uint32](pend)
            while mask != 0:
                var l = count_trailing_zeros(mask)
                mask &= mask - 1
                var x1 = warp.shuffle_idx(i1, l)
                var x2 = warp.shuffle_idx(i2, l)
                while True:
                    var n = min(lim1 - x1, lim2 - x2)
                    var eq = lane < n and a[Int(x1 + lane)] == b[Int(x2 + lane)]
                    var k = Int32(count_trailing_zeros(~vote[DType.uint32](eq)))
                    x1 += k
                    x2 += k
                    if k < W:
                        break
                if UInt32(lane) == l:
                    i1 = x1
            if act:
                if i1 - prev1 > SNAKE_CNT:
                    snake = 1
                kf[Int(d)] = i1
                if odd and bmin <= d and d <= bmax_ and kb[Int(d)] <= i1:
                    hit = max(hit, d)
            d0 -= 2 * W
        hit = warp.max(hit)
        if hit != NEG:
            si1 = kf[Int(hit)]
            si2 = si1 - hit
            fl = 3
            return

        # Backward pass.
        if bmin > dmin:
            bmin -= 1
            if lane == 0:
                kb[Int(bmin) - 1] = LINE_MAX
        else:
            bmin += 1
        if bmax_ < dmax:
            bmax_ += 1
            if lane == 0:
                kb[Int(bmax_) + 1] = LINE_MAX
        else:
            bmax_ -= 1
        syncwarp()
        hit = NEG
        d0 = bmax_
        while d0 >= bmin:
            var d = d0 - 2 * lane
            var act = d >= bmin
            var i1: Int32 = 0
            var i2: Int32 = 0
            var prev1: Int32 = 0
            var pend = False
            if act:
                var x = kb[Int(d) - 1]
                var y = kb[Int(d) + 1]
                i1 = x if x < y else y - 1
                prev1 = i1
                i2 = i1 - d
                for _ in range(SNP):
                    if i1 <= off1 or i2 <= off2 or a[Int(i1) - 1] != b[Int(i2) - 1]:
                        break
                    i1 -= 1
                    i2 -= 1
                pend = prev1 - i1 == SNP
            var mask = vote[DType.uint32](pend)
            while mask != 0:
                var l = count_trailing_zeros(mask)
                mask &= mask - 1
                var x1 = warp.shuffle_idx(i1, l)
                var x2 = warp.shuffle_idx(i2, l)
                while True:
                    var n = min(x1 - off1, x2 - off2)
                    var eq = lane < n and a[Int(x1 - 1 - lane)] == b[Int(x2 - 1 - lane)]
                    var k = Int32(count_trailing_zeros(~vote[DType.uint32](eq)))
                    x1 -= k
                    x2 -= k
                    if k < W:
                        break
                if UInt32(lane) == l:
                    i1 = x1
            if act:
                if prev1 - i1 > SNAKE_CNT:
                    snake = 1
                kb[Int(d)] = i1
                if not odd and fmin <= d and d <= fmax and i1 <= kf[Int(d)]:
                    hit = max(hit, d)
            d0 -= 2 * W
        hit = warp.max(hit)
        if hit != NEG:
            si1 = kb[Int(hit)]
            si2 = si1 - hit
            fl = 3
            return

        if need_min:
            continue
        syncwarp()

        # Heuristic: a good snake far from the corner.
        var d: Int32 = 0
        if ec > HEUR_MIN and warp.max(snake) != 0:
            var bv: Int32 = 0
            var bd = NEG
            d = fmax - 2 * lane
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
                d -= 2 * W
            var vm = warp.max(bv)
            if vm > 0:
                var ds = warp.max(bd if bv == vm else NEG)
                si1 = kf[Int(ds)]
                si2 = si1 - ds
                fl = 1
                return

            bv = 0
            bd = NEG
            d = bmax_ - 2 * lane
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
                d -= 2 * W
            vm = warp.max(bv)
            if vm > 0:
                var ds = warp.max(bd if bv == vm else NEG)
                si1 = kb[Int(ds)]
                si2 = si1 - ds
                fl = 2
                return

        # Cost cutoff: take the furthest reaching path.
        if ec >= mxcost:
            var fs = NEG
            var fd = NEG
            d = fmax - 2 * lane
            while d >= fmin:
                var i1 = min(kf[Int(d)], lim1)
                var i2 = i1 - d
                if lim2 < i2:
                    i1 = lim2 + d
                    i2 = lim2
                if i1 + i2 > fs or (i1 + i2 == fs and d > fd):
                    fs = i1 + i2
                    fd = d
                d -= 2 * W
            var fbest = warp.max(fs)
            var fdsel = warp.max(fd if fs == fbest else NEG)
            var bs = NEG  # holds -(i1 + i2)
            var bd2 = NEG
            d = bmax_ - 2 * lane
            while d >= bmin:
                var i1 = max(off1, kb[Int(d)])
                var i2 = i1 - d
                if i2 < off2:
                    i1 = off2 + d
                    i2 = off2
                if -(i1 + i2) > bs or (-(i1 + i2) == bs and d > bd2):
                    bs = -(i1 + i2)
                    bd2 = d
                d -= 2 * W
            var bbest = -warp.max(bs)
            var bdsel = warp.max(bd2 if bs == -bbest else NEG)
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


# xdl_recs_cmp for all cases: a persistent grid of warps. Each warp takes a
# box, trims it, marks it or splits it, pushes the second child to the queue
# and goes on with the first. Queue slots 0..ncase-1 are the cases (largest
# first); later slots live in the ring. ctrl: head, tail, pending boxes.
def search_kernel(
    ids: DP,
    chg: UnsafePointer[UInt8, MutAnyOrigin],
    meta: DP,
    ordv: DP,
    ring: DP,
    ctrl: DP,
    kv: DP,
    ncase: Int32,
    qmask: Int32,
    kwin: Int32,
):
    comptime assert WARP_SIZE <= 32, "vote masks are 32 bits"
    var lane = Int32(lane_id())
    var wid = Int(block_idx.x) * WPB + Int(thread_idx.x) // WARP_SIZE
    var kbase = kv + wid * 2 * Int(kwin)
    var sh = stack_allocation[WPB * 2 * SKW, Int32, address_space=AddressSpace.SHARED]()
    var sbase = (sh + (Int(thread_idx.x) // WARP_SIZE) * 2 * SKW).unsafe_origin_cast[MutAnyOrigin]()
    var have = False
    var c: Int32 = 0
    var off1: Int32 = 0
    var lim1: Int32 = 0
    var off2: Int32 = 0
    var lim2: Int32 = 0
    var nm: Int32 = 0
    while True:
        if not have:
            var slot: Int32 = 0
            if lane == 0:
                while True:
                    var h = aload(ctrl)
                    var t = aload(ctrl + 1)
                    if h < t:
                        var e = h
                        if Atomic.compare_exchange[DType.int32, weak=True](ctrl, e, h + 1):
                            slot = h
                            break
                    elif aload(ctrl + 2) == 0:
                        slot = -1
                        break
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
                    while True:
                        v = aload(p + Int(lane))
                        if v != 0:
                            break
                    _ = Atomic.store(p + Int(lane), Int32(0))
                v -= 1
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
            var eq = lane < n and a[Int(off1 + lane)] == b[Int(off2 + lane)]
            var k = Int32(count_trailing_zeros(~vote[DType.uint32](eq)))
            off1 += k
            off2 += k
            if k < W:
                break
        while True:
            var n = min(lim1 - off1, lim2 - off2)
            if n == 0:
                break
            var eq = lane < n and a[Int(lim1 - 1 - lane)] == b[Int(lim2 - 1 - lane)]
            var k = Int32(count_trailing_zeros(~vote[DType.uint32](eq)))
            lim1 -= k
            lim2 -= k
            if k < W:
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
            var dmin = off1 - lim2
            var fmid = off1 - off2
            var bmid = lim1 - lim2
            var dmax = lim1 - off2
            var flo = dmin - 1
            var blo = dmin - 1
            var fhi = dmax + 1
            var bhi = dmax + 1
            if not need_min:
                flo = max(flo, fmid - mxcost - 1)
                blo = max(blo, bmid - mxcost - 1)
                fhi = min(fhi, fmid + mxcost + 1)
                bhi = min(bhi, bmid + mxcost + 1)
            var si1: Int32 = 0
            var si2: Int32 = 0
            var fl: Int32 = 0
            if fhi - flo < Int32(SKW) and bhi - blo < Int32(SKW):
                warp_split(
                    a, b, sbase - Int(flo), sbase + SKW - Int(blo), lane,
                    off1, lim1, off2, lim2, need_min, mxcost, si1, si2, fl,
                )
            else:
                warp_split(
                    a, b, kbase - Int(flo), kbase + Int(kwin) - Int(blo), lane,
                    off1, lim1, off2, lim2, need_min, mxcost, si1, si2, fl,
                )
            # Push (si1, lim1) x (si2, lim2), need_min = min_hi.
            var s: Int32 = 0
            if lane == 0:
                s = Atomic.fetch_add(ctrl + 1, Int32(1))
            s = warp.shuffle_idx(s, 0)
            var p = ring + Int((s - ncase) & qmask) * QW
            if lane < 6:
                var v = c
                if lane == 1:
                    v = si1
                elif lane == 2:
                    v = lim1
                elif lane == 3:
                    v = si2
                elif lane == 4:
                    v = lim2
                elif lane == 5:
                    v = (fl >> 1) & 1
                while aload(p + Int(lane)) != 0:
                    pass
                _ = Atomic.store(p + Int(lane), v + 1)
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
    var idp: IP
    var inp: IP
    var meta: KP
    var ordp: KP
    var ncase: Int

    def __init__(
        out self, sp: UnsafePointer[List[Int32], MutUntrackedOrigin],
        nx: UnsafePointer[Atomic[Int64], MutUntrackedOrigin], chp: CP, idp: IP, inp: IP,
        meta: KP, ordp: KP, ncase: Int,
    ):
        self.sp = sp
        self.nx = nx
        self.chp = chp
        self.idp = idp
        self.inp = inp
        self.meta = meta
        self.ordp = ordp
        self.ncase = ncase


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
    var hids = ctx.enqueue_create_host_buffer[DType.int32](max(nlines, 1))
    var nchg64 = (nchg + 63) // 64 * 64
    var hchg = ctx.enqueue_create_host_buffer[DType.uint8](nchg64)
    var hmeta = ctx.enqueue_create_host_buffer[DType.int32](max(ncase, 1) * MW)
    var hord = ctx.enqueue_create_host_buffer[DType.int32](max(ncase, 1))
    var hctrl = ctx.enqueue_create_host_buffer[DType.int32](4)
    ctx.synchronize()
    var hip = hids.unsafe_ptr()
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
    var kern = ctx.compile_function[search_kernel]()
    # Warm-up: one launch with no cases (the queue is empty, so every warp
    # exits at once). It readies the pipeline; it does no diff work.
    var wctrl = ctx.enqueue_create_buffer[DType.int32](4)
    ctx.enqueue_memset(wctrl, Int32(0))
    var wbuf = ctx.enqueue_create_buffer[DType.int32](16)
    var wchg = ctx.enqueue_create_buffer[DType.uint8](16)
    ctx.enqueue_function(
        kern, wbuf, wchg, wbuf, wbuf, wbuf, wctrl, wbuf,
        Int32(0), Int32(0), Int32(0), grid_dim=1, block_dim=TPB,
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

    # ---- Timed region ----
    var ntg = Int(getenv("NTG", "32"))
    var t0 = perf_counter_ns()
    # Largest cases first: the GPU starts them first, the host compacts them first.
    var order = List[Int](capacity=ncase)
    for c in range(ncase):
        order.append(((na[c] + nb[c]) << 20) | c)
    sort(order)
    var ordp = alloc[Int](max(ncase, 1))
    for k in range(ncase):
        ordp[k] = order[ncase - 1 - k] & 0xFFFFF
    var kwin = 3
    var hmp = hmeta.unsafe_ptr()
    var hop = hord.unsafe_ptr()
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
        hop[c] = Int32(ordp[c])
    # Every split adds a box and its split point lies strictly inside the
    # path, so no case has more than 2 * lines + 1 boxes. Past 2^18 slots
    # the ring wraps; a writer waits until the reader has freed its slot.
    var qcap = 1024
    while qcap < 2 * nlines + ncase and qcap < (1 << 18):
        qcap *= 2
    var hcp = hctrl.unsafe_ptr()
    hcp[0] = 0
    hcp[1] = Int32(ncase)
    hcp[2] = Int32(ncase)
    hcp[3] = 0
    var dids = ctx.enqueue_create_buffer[DType.int32](max(nlines, 1))
    var dchg = ctx.enqueue_create_buffer[DType.uint8](nchg64)
    var dmeta = ctx.enqueue_create_buffer[DType.int32](max(ncase, 1) * MW)
    var dord = ctx.enqueue_create_buffer[DType.int32](max(ncase, 1))
    var dctrl = ctx.enqueue_create_buffer[DType.int32](4)
    var dring = ctx.enqueue_create_buffer[DType.int32](qcap * QW)
    var dkv = ctx.enqueue_create_buffer[DType.int32](ntg * WPB * 2 * kwin)
    ctx.enqueue_copy(dst_buf=dids, src_buf=hids)
    ctx.enqueue_memset(dchg, UInt8(0))
    ctx.enqueue_copy(dst_buf=dmeta, src_buf=hmeta)
    ctx.enqueue_copy(dst_buf=dord, src_buf=hord)
    ctx.enqueue_copy(dst_buf=dctrl, src_buf=hctrl)
    ctx.enqueue_memset(dring, Int32(0))
    ctx.enqueue_function(
        kern, dids, dchg, dmeta, dord, dring, dctrl, dkv,
        Int32(ncase), Int32(qcap - 1), Int32(kwin), grid_dim=ntg, block_dim=TPB,
    )
    ctx.enqueue_copy(dst_buf=hchg, src_buf=dchg)
    ctx.enqueue_copy(dst_buf=hctrl, src_buf=dctrl)
    ctx.synchronize()
    var t1 = perf_counter_ns()
    var nboxes = Int(hcp[1])
    var hcq = hchg.unsafe_ptr()
    var nblk = nchg64 // 64

    def cpy(i: Int) {imm hcq, imm chp, imm nblk}:
        var lo = i * nblk // 8
        var hi = (i + 1) * nblk // 8
        for b in range(lo, hi):
            (chp + b * 64).store((hcq + b * 64).load[width=64]())

    parallelize(cpy, 8)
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
        UnsafePointer(to=nxc).unsafe_origin_cast[MutUntrackedOrigin](), chp, idp, inp, meta, ordp, ncase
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
        "stats boxes ", nboxes, " qcap ", qcap, " kwin ", kwin, " gpu_ms ", Float64(t1 - t0) / 1e6,
        " copy_ms ", Float64(t2 - t1) / 1e6, " host_ms ", Float64(t3 - t2) / 1e6, "\n",
    )
    err.close()
