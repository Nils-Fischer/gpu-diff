# git's xdiffi.c (Myers split, compaction with the indent heuristic, build
# script) with the split on the GPU. Input and output are the format of
# bench/core.c and fuzz/oracle.c, so `cmp` against them is the gate.
#   mojo build gpu/xdiff.mojo -o build/xdiff_mojo && build/xdiff_mojo cases
# stdout: the scripts. stderr: "ms <diff> threads <n>", then a stats line.
# The time covers what core.c times: diff, both compactions, build script.
from std.sys import argv, num_physical_cores
from std.time import perf_counter_ns
from std.atomic import Atomic
from std.ffi import external_call
from std.memory import stack_allocation
from max.algorithm import parallelize
from max.gpu import WARP_SIZE, block_idx, thread_idx
from max.gpu.sync import barrier
from max.gpu.memory import AddressSpace
from max.gpu.primitives import warp
from max.gpu.host import DeviceContext

comptime T = 256  # threads per box
comptime NW = T // WARP_SIZE
comptime BW = 16  # box: b1 b2 c1 c2 off1 lim1 off2 lim2 need_min mxcost kvb len, pad
comptime RW = 8  # result: off1 lim1 off2 lim2 split i1 i2 flags
comptime NEG = Int32(-2147483647) - 1
comptime LINE_MAX = Int32(2147483647)
comptime SNAKE_CNT = 20
comptime HEUR_MIN = 256
comptime K_HEUR = 4


@always_inline
def bmax(
    x: Int32,
    red: UnsafePointer[Int32, MutUntrackedOrigin, address_space=AddressSpace.SHARED],
) -> Int32:
    var k = Int(thread_idx.x)
    var m = warp.max(x)
    if k % WARP_SIZE == 0:
        red[k // WARP_SIZE] = m
    barrier()
    var r = red[0]
    for w in range(1, NW):
        r = max(r, red[w])
    barrier()
    return r


def split_kernel(
    ids: UnsafePointer[Int32, MutAnyOrigin],
    chg: UnsafePointer[UInt8, MutAnyOrigin],
    boxes: UnsafePointer[Int32, MutAnyOrigin],
    res: UnsafePointer[Int32, MutAnyOrigin],
    kv: UnsafePointer[Int32, MutAnyOrigin],
):
    var red = stack_allocation[NW, Int32, address_space=AddressSpace.SHARED]()
    var sh = stack_allocation[4, Int32, address_space=AddressSpace.SHARED]()
    var t = Int(thread_idx.x)
    var bx = boxes + Int(block_idx.x) * BW
    var r = res + Int(block_idx.x) * RW
    var b1 = Int(bx[0])
    var b2 = Int(bx[1])
    var c1 = Int(bx[2])
    var c2 = Int(bx[3])
    if t == 0:
        var o1 = bx[4]
        var l1 = bx[5]
        var o2 = bx[6]
        var l2 = bx[7]
        while o1 < l1 and o2 < l2 and ids[b1 + Int(o1)] == ids[b2 + Int(o2)]:
            o1 += 1
            o2 += 1
        while o1 < l1 and o2 < l2 and ids[b1 + Int(l1) - 1] == ids[b2 + Int(l2) - 1]:
            l1 -= 1
            l2 -= 1
        sh[0] = o1
        sh[1] = l1
        sh[2] = o2
        sh[3] = l2
        r[0] = o1
        r[1] = l1
        r[2] = o2
        r[3] = l2
        r[4] = 0
    barrier()
    var off1 = sh[0]
    var lim1 = sh[1]
    var off2 = sh[2]
    var lim2 = sh[3]
    if off1 == lim1:
        for i in range(Int(off2) + t, Int(lim2), T):
            chg[c2 + i] = 1
        return
    if off2 == lim2:
        for i in range(Int(off1) + t, Int(lim1), T):
            chg[c1 + i] = 1
        return

    var need_min = bx[8] != 0
    var mxcost = bx[9]
    var kvb = Int(bx[10])
    var ln = Int(bx[11])
    var dmin = off1 - lim2
    var dmax = lim1 - off2
    var fmid = off1 - off2
    var bmid = lim1 - lim2
    var odd = ((fmid - bmid) & 1) != 0
    var fmin = fmid
    var fmax = fmid
    var bmin = bmid
    var bmax_ = bmid
    var kf = kv + (kvb + 1 - Int(dmin))
    var kb = kv + (kvb + ln + 1 - Int(dmin))
    if t == 0:
        kf[Int(fmid)] = off1
        kb[Int(bmid)] = lim1
    var ec: Int32 = 0
    while True:
        ec += 1
        var snake: Int32 = 0
        # Forward pass.
        if fmin > dmin:
            fmin -= 1
            if t == 0:
                kf[Int(fmin) - 1] = -1
        else:
            fmin += 1
        if fmax < dmax:
            fmax += 1
            if t == 0:
                kf[Int(fmax) + 1] = -1
        else:
            fmax -= 1
        barrier()
        var hit = NEG
        var cnt = Int((fmax - fmin) // 2) + 1
        for j in range(t, cnt, T):
            var d = fmax - Int32(2 * j)
            var i1: Int32
            if kf[Int(d) - 1] >= kf[Int(d) + 1]:
                i1 = kf[Int(d) - 1] + 1
            else:
                i1 = kf[Int(d) + 1]
            var prev1 = i1
            var i2 = i1 - d
            while i1 < lim1 and i2 < lim2 and ids[b1 + Int(i1)] == ids[b2 + Int(i2)]:
                i1 += 1
                i2 += 1
            if i1 - prev1 > SNAKE_CNT:
                snake = 1
            kf[Int(d)] = i1
            if odd and bmin <= d and d <= bmax_ and kb[Int(d)] <= i1:
                hit = max(hit, d)
        hit = bmax(hit, red)
        if hit != NEG:
            if t == 0:
                var i1 = kf[Int(hit)]
                r[4] = 1
                r[5] = i1
                r[6] = i1 - hit
                r[7] = 3
            return

        # Backward pass.
        if bmin > dmin:
            bmin -= 1
            if t == 0:
                kb[Int(bmin) - 1] = LINE_MAX
        else:
            bmin += 1
        if bmax_ < dmax:
            bmax_ += 1
            if t == 0:
                kb[Int(bmax_) + 1] = LINE_MAX
        else:
            bmax_ -= 1
        barrier()
        hit = NEG
        cnt = Int((bmax_ - bmin) // 2) + 1
        for j in range(t, cnt, T):
            var d = bmax_ - Int32(2 * j)
            var i1: Int32
            if kb[Int(d) - 1] < kb[Int(d) + 1]:
                i1 = kb[Int(d) - 1]
            else:
                i1 = kb[Int(d) + 1] - 1
            var prev1 = i1
            var i2 = i1 - d
            while i1 > off1 and i2 > off2 and ids[b1 + Int(i1) - 1] == ids[b2 + Int(i2) - 1]:
                i1 -= 1
                i2 -= 1
            if prev1 - i1 > SNAKE_CNT:
                snake = 1
            kb[Int(d)] = i1
            if not odd and fmin <= d and d <= fmax and i1 <= kf[Int(d)]:
                hit = max(hit, d)
        hit = bmax(hit, red)
        if hit != NEG:
            if t == 0:
                var i1 = kb[Int(hit)]
                r[4] = 1
                r[5] = i1
                r[6] = i1 - hit
                r[7] = 3
            return

        if need_min:
            continue

        # Heuristic: a good snake far from the corner.
        if ec > HEUR_MIN and bmax(snake, red) != 0:
            var bv: Int32 = 0
            var bd = NEG
            cnt = Int((fmax - fmin) // 2) + 1
            for j in range(t, cnt, T):
                var d = fmax - Int32(2 * j)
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
                        if ids[b1 + Int(i1) - k] != ids[b2 + Int(i2) - k]:
                            ok = False
                            break
                    if ok and (v > bv or (v == bv and d > bd)):
                        bv = v
                        bd = d
            var vm = bmax(bv, red)
            if vm > 0:
                var ds = bmax(bd if bv == vm else NEG, red)
                if t == 0:
                    var i1 = kf[Int(ds)]
                    r[4] = 1
                    r[5] = i1
                    r[6] = i1 - ds
                    r[7] = 1
                return

            bv = 0
            bd = NEG
            cnt = Int((bmax_ - bmin) // 2) + 1
            for j in range(t, cnt, T):
                var d = bmax_ - Int32(2 * j)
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
                        if ids[b1 + Int(i1) + k] != ids[b2 + Int(i2) + k]:
                            ok = False
                            break
                    if ok and (v > bv or (v == bv and d > bd)):
                        bv = v
                        bd = d
            vm = bmax(bv, red)
            if vm > 0:
                var ds = bmax(bd if bv == vm else NEG, red)
                if t == 0:
                    var i1 = kb[Int(ds)]
                    r[4] = 1
                    r[5] = i1
                    r[6] = i1 - ds
                    r[7] = 2
                return

        # Cost cutoff: take the furthest reaching path.
        if ec >= mxcost:
            var fs = NEG
            var fd = NEG
            cnt = Int((fmax - fmin) // 2) + 1
            for j in range(t, cnt, T):
                var d = fmax - Int32(2 * j)
                var i1 = min(kf[Int(d)], lim1)
                var i2 = i1 - d
                if lim2 < i2:
                    i1 = lim2 + d
                    i2 = lim2
                if i1 + i2 > fs or (i1 + i2 == fs and d > fd):
                    fs = i1 + i2
                    fd = d
            var fbest = bmax(fs, red)
            var fdsel = bmax(fd if fs == fbest else NEG, red)
            var bs = NEG  # holds -(i1 + i2)
            var bd2 = NEG
            cnt = Int((bmax_ - bmin) // 2) + 1
            for j in range(t, cnt, T):
                var d = bmax_ - Int32(2 * j)
                var i1 = max(off1, kb[Int(d)])
                var i2 = i1 - d
                if i2 < off2:
                    i1 = off2 + d
                    i2 = off2
                if -(i1 + i2) > bs or (-(i1 + i2) == bs and d > bd2):
                    bs = -(i1 + i2)
                    bd2 = d
            var bbest = -bmax(bs, red)
            var bdsel = bmax(bd2 if bs == -bbest else NEG, red)
            if t == 0:
                r[4] = 1
                if (lim1 + lim2) - bbest < fbest - (off1 + off2):
                    var i1 = min(kf[Int(fdsel)], lim1)
                    if lim2 < i1 - fdsel:
                        i1 = lim2 + fdsel
                    r[5] = i1
                    r[6] = fbest - i1
                    r[7] = 1
                else:
                    var i1 = max(off1, kb[Int(bdsel)])
                    if i1 - bdsel < off2:
                        i1 = off2 + bdsel
                    r[5] = i1
                    r[6] = bbest - i1
                    r[7] = 2
            return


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


# ---- Host: the Myers split (xdl_split, xdl_recs_cmp) for cases on the CPU ----

comptime IP = UnsafePointer[Int32, MutUntrackedOrigin]
comptime KP = UnsafePointer[Int, MutUntrackedOrigin]
comptime CP = UnsafePointer[UInt8, MutUntrackedOrigin]
comptime HUGE = 9223372036854775807


def split_cpu(
    a: IP, b: IP, off1: Int, lim1: Int, off2: Int, lim2: Int,
    kvdf: KP, kvdb: KP, need_min: Bool, mxcost: Int,
    mut si1: Int, mut si2: Int, mut min_lo: Bool, mut min_hi: Bool,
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
    kvdf[fmid] = off1
    kvdb[bmid] = lim1
    var ec = 0
    while True:
        ec += 1
        var got_snake = False
        if fmin > dmin:
            fmin -= 1
            kvdf[fmin - 1] = -1
        else:
            fmin += 1
        if fmax < dmax:
            fmax += 1
            kvdf[fmax + 1] = -1
        else:
            fmax -= 1
        var d = fmax
        while d >= fmin:
            var i1: Int
            if kvdf[d - 1] >= kvdf[d + 1]:
                i1 = kvdf[d - 1] + 1
            else:
                i1 = kvdf[d + 1]
            var prev1 = i1
            var i2 = i1 - d
            while i1 < lim1 and i2 < lim2 and a[i1] == b[i2]:
                i1 += 1
                i2 += 1
            if i1 - prev1 > SNAKE_CNT:
                got_snake = True
            kvdf[d] = i1
            if odd and bmin <= d and d <= bmax_ and kvdb[d] <= i1:
                si1 = i1
                si2 = i2
                min_lo = True
                min_hi = True
                return
            d -= 2

        if bmin > dmin:
            bmin -= 1
            kvdb[bmin - 1] = HUGE
        else:
            bmin += 1
        if bmax_ < dmax:
            bmax_ += 1
            kvdb[bmax_ + 1] = HUGE
        else:
            bmax_ -= 1
        d = bmax_
        while d >= bmin:
            var i1: Int
            if kvdb[d - 1] < kvdb[d + 1]:
                i1 = kvdb[d - 1]
            else:
                i1 = kvdb[d + 1] - 1
            var prev1 = i1
            var i2 = i1 - d
            while i1 > off1 and i2 > off2 and a[i1 - 1] == b[i2 - 1]:
                i1 -= 1
                i2 -= 1
            if prev1 - i1 > SNAKE_CNT:
                got_snake = True
            kvdb[d] = i1
            if not odd and fmin <= d and d <= fmax and i1 <= kvdf[d]:
                si1 = i1
                si2 = i2
                min_lo = True
                min_hi = True
                return
            d -= 2

        if need_min:
            continue

        if got_snake and ec > HEUR_MIN:
            var best = 0
            d = fmax
            while d >= fmin:
                var dd = d - fmid if d > fmid else fmid - d
                var i1 = kvdf[d]
                var i2 = i1 - d
                var v = (i1 - off1) + (i2 - off2) - dd
                if (
                    v > K_HEUR * ec and v > best
                    and off1 + SNAKE_CNT <= i1 and i1 < lim1
                    and off2 + SNAKE_CNT <= i2 and i2 < lim2
                ):
                    var k = 1
                    while a[i1 - k] == b[i2 - k]:
                        if k == SNAKE_CNT:
                            best = v
                            si1 = i1
                            si2 = i2
                            break
                        k += 1
                d -= 2
            if best > 0:
                min_lo = True
                min_hi = False
                return

            best = 0
            d = bmax_
            while d >= bmin:
                var dd = d - bmid if d > bmid else bmid - d
                var i1 = kvdb[d]
                var i2 = i1 - d
                var v = (lim1 - i1) + (lim2 - i2) - dd
                if (
                    v > K_HEUR * ec and v > best
                    and off1 < i1 and i1 <= lim1 - SNAKE_CNT
                    and off2 < i2 and i2 <= lim2 - SNAKE_CNT
                ):
                    var k = 0
                    while a[i1 + k] == b[i2 + k]:
                        if k == SNAKE_CNT - 1:
                            best = v
                            si1 = i1
                            si2 = i2
                            break
                        k += 1
                d -= 2
            if best > 0:
                min_lo = False
                min_hi = True
                return

        if ec >= mxcost:
            var fbest = -1
            var fbest1 = -1
            d = fmax
            while d >= fmin:
                var i1 = min(kvdf[d], lim1)
                var i2 = i1 - d
                if lim2 < i2:
                    i1 = lim2 + d
                    i2 = lim2
                if fbest < i1 + i2:
                    fbest = i1 + i2
                    fbest1 = i1
                d -= 2
            var bbest = HUGE
            var bbest1 = HUGE
            d = bmax_
            while d >= bmin:
                var i1 = max(off1, kvdb[d])
                var i2 = i1 - d
                if i2 < off2:
                    i1 = off2 + d
                    i2 = off2
                if i1 + i2 < bbest:
                    bbest = i1 + i2
                    bbest1 = i1
                d -= 2
            if (lim1 + lim2) - bbest < fbest - (off1 + off2):
                si1 = fbest1
                si2 = fbest - fbest1
                min_lo = True
                min_hi = False
            else:
                si1 = bbest1
                si2 = bbest - bbest1
                min_lo = False
                min_hi = True
            return


# xdl_recs_cmp with an explicit stack (worker threads have small stacks).
# Boxes are disjoint, so the order they run in does not change the result.
def recs_cmp(
    a: IP, b: IP, n1: Int, n2: Int, kvdf: KP, kvdb: KP, need_min: Bool,
    mxcost: Int, c1: CP, c2: CP,
):
    var st = List[Int](capacity=64)
    st.append(0)
    st.append(n1)
    st.append(0)
    st.append(n2)
    st.append(Int(need_min))
    while len(st) > 0:
        var nm = st.pop() != 0
        var lim2 = st.pop()
        var off2 = st.pop()
        var lim1 = st.pop()
        var off1 = st.pop()
        while off1 < lim1 and off2 < lim2 and a[off1] == b[off2]:
            off1 += 1
            off2 += 1
        while off1 < lim1 and off2 < lim2 and a[lim1 - 1] == b[lim2 - 1]:
            lim1 -= 1
            lim2 -= 1
        if off1 == lim1:
            for i in range(off2, lim2):
                c2[i] = 1
        elif off2 == lim2:
            for i in range(off1, lim1):
                c1[i] = 1
        else:
            var si1 = 0
            var si2 = 0
            var lo = False
            var hi = False
            split_cpu(a, b, off1, lim1, off2, lim2, kvdf, kvdb, nm, mxcost, si1, si2, lo, hi)
            st.append(si1)
            st.append(lim1)
            st.append(si2)
            st.append(lim2)
            st.append(Int(hi))
            st.append(off1)
            st.append(si1)
            st.append(off2)
            st.append(si2)
            st.append(Int(lo))


# Runs xdl_do_diff's Myers part for one case on the CPU.
def diff_cpu(a: IP, n1: Int, b: IP, n2: Int, need_min: Bool, c1: CP, c2: CP):
    var nd = n1 + n2 + 3
    var kv = alloc[Int](2 * nd + 2)
    var kvdf = kv + (n2 + 1)
    var kvdb = kv + (nd + n2 + 1)
    var mxcost = max(256, bogosqrt(nd))
    recs_cmp(a, b, n1, n2, kvdf, kvdb, need_min, mxcost, c1, c2)
    kv.free()


struct Job(Movable):
    var sp: UnsafePointer[List[Int32], MutUntrackedOrigin]
    var nx: UnsafePointer[Atomic[Int64], MutUntrackedOrigin]
    var chp: CP
    var idp: IP
    var inp: IP
    var ongpu: CP
    var meta: KP
    var ordp: KP
    var ncase: Int

    def __init__(
        out self, sp: UnsafePointer[List[Int32], MutUntrackedOrigin],
        nx: UnsafePointer[Atomic[Int64], MutUntrackedOrigin], chp: CP, idp: IP, inp: IP,
        ongpu: CP, meta: KP, ordp: KP, ncase: Int,
    ):
        self.sp = sp
        self.nx = nx
        self.chp = chp
        self.idp = idp
        self.inp = inp
        self.ongpu = ongpu
        self.meta = meta
        self.ordp = ordp
        self.ncase = ncase


# One worker thread: Myers (CPU cases), both compactions, build script.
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
        if j.ongpu[c] == 0:
            for i in range(-1, n1 + 1):
                x1[i] = 0
            for i in range(-1, n2 + 1):
                x2[i] = 0
            diff_cpu(a, n1, b, n2, m[7] != 0, x1, x2)
        var heur = m[6] != 0
        compact(x1, a, j.inp + m[2], n1, x2, n2, heur)
        compact(x2, b, j.inp + m[3], n2, x1, n1, heur)
        build_script(x1, n1, x2, n2, j.sp[c])
    return arg


def gpu_pick(n1: Int, n2: Int, need_min: Int) -> Bool:
    return True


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

    var ctx = DeviceContext()
    var hids = ctx.enqueue_create_host_buffer[DType.int32](max(nlines, 1))
    var nchg64 = (nchg + 63) // 64 * 64
    var hchg = ctx.enqueue_create_host_buffer[DType.uint8](nchg64)
    ctx.synchronize()
    var hip = hids.unsafe_ptr()
    for i in range(nlines):
        hip[i] = ids[i]
    var hcp = hchg.unsafe_ptr()
    for i in range(nchg):
        hcp[i] = 0
    var inp = alloc[Int32](max(nlines, 1))
    for i in range(nlines):
        inp[i] = ind[i]
    # Host buffers are uncached for CPU reads: the host works on copies.
    var idp = alloc[Int32](max(nlines, 1))
    for i in range(nlines):
        idp[i] = ids[i]
    var chp = alloc[UInt8](nchg64)
    var kern = ctx.compile_function[split_kernel]()

    # ---- Timed region ----
    var t0 = perf_counter_ns()
    # Box lists live in cached host memory; the host buffers only take
    # wide writes (boxes) and wide reads (results).
    var ccap = max(ncase, 1)
    var cur = alloc[Int32](ccap * BW)
    var ncap = 0
    var nxt = alloc[Int32](1)
    # Which cases the GPU splits; the CPU workers do the others.
    var ongpu = alloc[UInt8](max(ncase, 1))
    var nbox = 0
    for c in range(ncase):
        ongpu[c] = 1 if gpu_pick(na[c], nb[c], cmin[c]) else 0
        if ongpu[c] == 0:
            continue
        var p = cur + nbox * BW
        nbox += 1
        p[0] = Int32(ba[c])
        p[1] = Int32(bb[c])
        p[2] = Int32(ca[c])
        p[3] = Int32(cb[c])
        p[4] = 0
        p[5] = Int32(na[c])
        p[6] = 0
        p[7] = Int32(nb[c])
        p[8] = Int32(cmin[c])
        p[9] = Int32(max(256, bogosqrt(na[c] + nb[c] + 3)))
        for k in range(10, BW):
            p[k] = 0
    var ngpu = nbox
    var levels = 0
    var nbox_total = 0
    var t1 = perf_counter_ns()
    if ngpu > 0:
        var dids = ctx.enqueue_create_buffer[DType.int32](max(nlines, 1))
        var dchg = ctx.enqueue_create_buffer[DType.uint8](nchg64)
        ctx.enqueue_copy(dst_buf=dids, src_buf=hids)
        ctx.enqueue_copy(dst_buf=dchg, src_buf=hchg)
        var cap = 0
        var kvcap = 0
        var hbox = ctx.enqueue_create_host_buffer[DType.int32](1)
        var hres = ctx.enqueue_create_host_buffer[DType.int32](1)
        var dbox = ctx.enqueue_create_buffer[DType.int32](1)
        var dres = ctx.enqueue_create_buffer[DType.int32](1)
        var dkv = ctx.enqueue_create_buffer[DType.int32](1)
        while nbox > 0:
            levels += 1
            nbox_total += nbox
            if nbox > cap:
                cap = max(nbox, 2 * cap)
                hbox = ctx.enqueue_create_host_buffer[DType.int32](cap * BW)
                hres = ctx.enqueue_create_host_buffer[DType.int32](cap * RW)
                dbox = ctx.enqueue_create_buffer[DType.int32](cap * BW)
                dres = ctx.enqueue_create_buffer[DType.int32](cap * RW)
                ctx.synchronize()
            var hbp = hbox.unsafe_ptr()
            var kvn = 0
            for b in range(nbox):
                var p = cur + b * BW
                var ln = Int(p[5] - p[4]) + Int(p[7] - p[6]) + 3
                p[10] = Int32(kvn)
                p[11] = Int32(ln)
                kvn += 2 * ln
                (hbp + b * BW).store(p.load[width=BW]())
            if kvn > kvcap:
                kvcap = max(kvn, 2 * kvcap)
                dkv = ctx.enqueue_create_buffer[DType.int32](kvcap)
            ctx.enqueue_copy(dst_buf=dbox, src_buf=hbox)
            ctx.enqueue_function(kern, dids, dchg, dbox, dres, dkv, grid_dim=nbox, block_dim=T)
            ctx.enqueue_copy(dst_buf=hres, src_buf=dres)
            ctx.synchronize()
            if 2 * nbox > ncap:
                nxt.free()
                ncap = max(2 * nbox, 2 * ncap)
                nxt = alloc[Int32](ncap * BW)
            var hrp = hres.unsafe_ptr()
            var m = 0
            for b in range(nbox):
                var r = (hrp + b * RW).load[width=RW]()
                if r[4] == 0:
                    continue
                var p = cur + b * BW
                var fl = r[7]
                # Child 1: (off1, i1) x (off2, i2), need_min = min_lo.
                var q = nxt + m * BW
                q[0] = p[0]
                q[1] = p[1]
                q[2] = p[2]
                q[3] = p[3]
                q[4] = r[0]
                q[5] = r[5]
                q[6] = r[2]
                q[7] = r[6]
                q[8] = fl & 1
                q[9] = p[9]
                # Child 2: (i1, lim1) x (i2, lim2), need_min = min_hi.
                q += BW
                q[0] = p[0]
                q[1] = p[1]
                q[2] = p[2]
                q[3] = p[3]
                q[4] = r[5]
                q[5] = r[1]
                q[6] = r[6]
                q[7] = r[3]
                q[8] = (fl >> 1) & 1
                q[9] = p[9]
                m += 2
            var tmp = cur
            cur = nxt
            nxt = tmp
            var tc = ccap
            ccap = ncap
            ncap = tc
            nbox = m
        ctx.enqueue_copy(dst_buf=hchg, src_buf=dchg)
        ctx.synchronize()
        t1 = perf_counter_ns()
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
    # Largest cases first; the threads take cases from a counter.
    var order = List[Int](capacity=ncase)
    for c in range(ncase):
        order.append(((na[c] + nb[c]) << 20) | c)
    sort(order)
    var ordp = alloc[Int](max(ncase, 1))
    for k in range(ncase):
        ordp[k] = order[ncase - 1 - k] & 0xFFFFF
    var nxc = Atomic[Int64](0)
    var job = Job(
        scripts.unsafe_ptr().unsafe_origin_cast[MutUntrackedOrigin](),
        UnsafePointer(to=nxc).unsafe_origin_cast[MutUntrackedOrigin](), chp, idp, inp, ongpu, meta, ordp, ncase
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
    err.write("gpu_cases ", ngpu, " of ", ncase, "\n")
    err.write(
        "stats levels ", levels, " boxes ", nbox_total, " gpu_ms ", Float64(t1 - t0) / 1e6,
        " copy_ms ", Float64(t2 - t1) / 1e6, " host_ms ", Float64(t3 - t2) / 1e6, "\n",
    )
    err.close()
