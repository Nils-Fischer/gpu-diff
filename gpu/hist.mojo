# Histogram logic is derived from Git xhistogram.c; Myers primitives
# are derived from Git xdiffi.c and gpu/xdiff.mojo. Component notices:
# /*
#  * Copyright (C) 2010, Google Inc.
#  * and other copyright owners as documented in JGit's IP log.
#  *
#  * This program and the accompanying materials are made available
#  * under the terms of the Eclipse Distribution License v1.0 which
#  * accompanies this distribution, is reproduced below, and is
#  * available at http://www.eclipse.org/org/documents/edl-v10.php
#  *
#  * All rights reserved.
#  *
#  * Redistribution and use in source and binary forms, with or
#  * without modification, are permitted provided that the following
#  * conditions are met:
#  *
#  * - Redistributions of source code must retain the above copyright
#  *   notice, this list of conditions and the following disclaimer.
#  *
#  * - Redistributions in binary form must reproduce the above
#  *   copyright notice, this list of conditions and the following
#  *   disclaimer in the documentation and/or other materials provided
#  *   with the distribution.
#  *
#  * - Neither the name of the Eclipse Foundation, Inc. nor the
#  *   names of its contributors may be used to endorse or promote
#  *   products derived from this software without specific prior
#  *   written permission.
#  *
#  * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND
#  * CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES,
#  * INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES
#  * OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
#  * ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR
#  * CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
#  * SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT
#  * NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
#  * LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
#  * CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT,
#  * STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
#  * ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF
#  * ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
#  */
# 
# 
# /*
#  *  LibXDiff by Davide Libenzi ( File Differential Library )
#  *  Copyright (C) 2003	Davide Libenzi
#  *
#  *  This library is free software; you can redistribute it and/or
#  *  modify it under the terms of the GNU Lesser General Public
#  *  License as published by the Free Software Foundation; either
#  *  version 2.1 of the License, or (at your option) any later version.
#  *
#  *  This library is distributed in the hope that it will be useful,
#  *  but WITHOUT ANY WARRANTY; without even the implied warranty of
#  *  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the GNU
#  *  Lesser General Public License for more details.
#  *
#  *  You should have received a copy of the GNU Lesser General Public
#  *  License along with this library; if not, see
#  *  <http://www.gnu.org/licenses/>.
#  *
#  *  Davide Libenzi <davidel@xmailserver.org>
#  *
#  */
# 

# Git histogram on the GPU: occurrence scans, anchor selection, split tree,
# and all Myers fallback searches. Git C runs compaction and builds scripts;
# its fallback callback launches fallback_kernel. Never run this on the Mac.
# Build on cds2 with hist-climb-cds2.sh; gate against histogram references.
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
from max.gpu.host import DeviceContext, DeviceBuffer, HostBuffer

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
comptime STK = 48  # boxes of a worker's stack
comptime SW = 8  # ints of a stack entry: - off1 lim1 off2 lim2 need_min

comptime DP = UnsafePointer[Int32, MutAnyOrigin]
comptime SP = UnsafePointer[Int32, MutAnyOrigin, address_space=AddressSpace.SHARED]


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
                    bl = vload(ctrl + 5) - vload(ctrl + 4)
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



@always_inline
def vload(p: DP) -> Int32:
    return p.load[volatile=True]()

# One warp owns a case and its depth-first split tree. The occurrence lists
# are built in reverse 32-line tiles, with equal IDs combined in registers.
from std.bit import pop_count

@always_inline
def bsqrt(v: Int32) -> Int32:
    var n = v
    var i: Int32 = 1
    while n > 0:
        i <<= 1
        n >>= 2
    return i

@always_inline
def occurrences(ids: DP, cnt: DP, heads: DP, nxt: DP, base: Int32, lo: Int32, hi: Int32):
    var lane = Int32(lane_id())
    var top = hi
    while top > lo:
        var start = max(lo, top - W)
        var i = start + lane
        var key: Int32 = -1
        if i < top:
            key = ids[Int(i)]
        var mask = UInt32(0)
        comptime for j in range(WARP_SIZE):
            var other = warp.shuffle_idx(key, UInt32(j))
            if key >= 0 and key == other:
                mask |= UInt32(1) << UInt32(j)
        var old: Int32 = -1
        var count: Int32 = 0
        if i < top:
            old = heads[Int(key)]
            count = cnt[Int(key)]
        syncwarp()
        if i < top:
            var later = mask & ~(UInt32(0xFFFFFFFF) >> UInt32(31 - lane))
            nxt[Int(i - base)] = start + Int32(count_trailing_zeros(later)) if later != 0 else old
            if lane == Int32(count_trailing_zeros(mask)):
                heads[Int(key)] = i
                cnt[Int(key)] = count + Int32(pop_count(mask))
        syncwarp()
        top = start

@always_inline
def clean(action: DP, i: Int32, s: Int32, e: Int32) -> Bool:
    var start = max(s, i - 100)
    var end = min(e, i + 100)
    var d0: Int32 = 0
    var p0: Int32 = 1
    var j = i - 1
    while j >= start:
        var v = action[Int(j)]
        if v == 0:
            d0 += 1
        elif v == 2:
            p0 += 1
        else:
            break
        j -= 1
    if d0 == 0:
        return False
    var d1: Int32 = 0
    var p1: Int32 = 1
    j = i + 1
    while j <= end:
        var v = action[Int(j)]
        if v == 0:
            d1 += 1
        elif v == 2:
            p1 += 1
        else:
            break
        j += 1
    if d1 == 0:
        return False
    return (p0 + p1) * 4 < p0 + p1 + d0 + d1

@always_inline
def refs(ids: DP, other: DP, action: DP, refs_: DP, ch: DP, lo: Int32, hi: Int32, mlim: Int32) -> Int32:
    var lane = Int32(lane_id())
    var i = lo + lane
    while i < hi:
        var n = other[Int(ids[Int(i)])]
        action[Int(i - lo)] = Int32(0 if n == 0 else (2 if n >= mlim else 1))
        i += W
    syncwarp()
    var nr: Int32 = 0
    var start = lo
    while start < hi:
        i = start + lane
        var keep = False
        if i < hi:
            var v = action[Int(i - lo)]
            keep = v == 1 or (v == 2 and not clean(action, i - lo, 0, hi - lo - 1))
        var mask = vote[DType.uint32](keep)
        if i < hi:
            if keep:
                var before = mask & ((UInt32(1) << UInt32(lane)) - 1)
                refs_[Int(nr) + Int(pop_count(before))] = i
            else:
                ch[Int(i)] = 1
        nr += Int32(pop_count(mask))
        start += W
    syncwarp()
    return nr

# Exact Git fallback: count whole subfiles, trim ends, discard unmatched
# records and selected multimatches, then search the filtered records.
def fallback(ids: DP, ch: DP, m: DP, scratch: DP, ctrl: DP, red: SP,
             a0: Int32, a1: Int32, b0: Int32, b1: Int32):
    var lane = Int32(lane_id())
    var abase = m[0]
    var na = m[2]
    var nb = m[3]
    var nk = m[4]
    var ca = scratch
    var heads = ca + Int(nk)
    var cb = heads + Int(nk)
    var nxt = cb + Int(nk)
    var ra = nxt + Int(na)
    var rb = ra + Int(na)
    var fa = rb + Int(nb)
    var fb = fa + Int(na)
    var kf = fb + Int(nb)
    var kb = kf + Int(na + nb + 3)
    var stack = kb + Int(na + nb + 3)
    var i = lane
    while i < nk:
        ca[Int(i)] = 0
        cb[Int(i)] = 0
        heads[Int(i)] = -1
        i += W
    i = a0 + lane
    while i < a1:
        ch[Int(i)] = 0
        i += W
    i = b0 + lane
    while i < b1:
        ch[Int(i)] = 0
        i += W
    syncwarp()
    # B is also an occurrence scan; use rb as temporary next-pointer space.
    occurrences(ids, cb, heads, rb, b0, b0, b1)
    i = lane
    while i < nk:
        heads[Int(i)] = -1
        i += W
    syncwarp()
    occurrences(ids, ca, heads, nxt, abase, a0, a1)
    var x0 = a0
    var x1 = a1
    var y0 = b0
    var y1 = b1
    while x0 < x1 and y0 < y1:
        var k = run_step[True](ids, ids, x0, y0, min(x1-x0,y1-y0))
        x0 += k
        y0 += k
        if k < W * RU:
            break
    while x0 < x1 and y0 < y1:
        var k = run_step[False](ids, ids, x1, y1, min(x1-x0,y1-y0))
        x1 -= k
        y1 -= k
        if k < W * RU:
            break
    var nra = refs(ids, cb, fa, ra, ch, x0, x1, min(Int32(1024), bsqrt(a1-a0)))
    var nrb = refs(ids, ca, fb, rb, ch, y0, y1, min(Int32(1024), bsqrt(b1-b0)))
    i = lane
    while i < nra:
        fa[Int(i)] = ids[Int(ra[Int(i)])]
        i += W
    i = lane
    while i < nrb:
        fb[Int(i)] = ids[Int(rb[Int(i)])]
        i += W
    syncwarp()
    var mxcost = max(Int32(256), bsqrt(nra+nrb+3))
    var offa: Int32 = 0
    var offb: Int32 = 0
    var lima = nra
    var limb = nrb
    var needmin = False
    var sp = 0
    while True:
        while offa < lima and offb < limb:
            var k = run_step[True](fa, fb, offa, offb, min(lima-offa,limb-offb))
            offa += k
            offb += k
            if k < W * RU:
                break
        while offa < lima and offb < limb:
            var k = run_step[False](fa, fb, lima, limb, min(lima-offa,limb-offb))
            lima -= k
            limb -= k
            if k < W * RU:
                break
        if offa == lima or offb == limb:
            i = offa + lane
            while i < lima:
                ch[Int(ra[Int(i)])] = 1
                i += W
            i = offb + lane
            while i < limb:
                ch[Int(rb[Int(i)])] = 1
                i += W
        else:
            var sa: Int32 = 0
            var sb: Int32 = 0
            var flags: Int32 = 0
            split[WARP_SIZE](fa, fb, kf+Int(nrb+1), kb+Int(nrb+1), lane, red,
                offa,lima,offb,limb,needmin,mxcost,False,Int32(0),ctrl,Int32(0),sa,sb,flags)
            var left = sa-offa+sb-offb
            var right = lima-sa+limb-sb
            if lane == 0:
                stack[sp*6] = sa if left <= right else offa
                stack[sp*6+1] = lima if left <= right else sa
                stack[sp*6+2] = sb if left <= right else offb
                stack[sp*6+3] = limb if left <= right else sb
                stack[sp*6+4] = ((flags >> 1) & 1) if left <= right else (flags & 1)
            sp += 1
            syncwarp()
            if left <= right:
                lima = sa
                limb = sb
                needmin = (flags & 1) != 0
            else:
                offa = sa
                offb = sb
                needmin = (flags & 2) != 0
            continue
        syncwarp()
        if sp == 0:
            break
        sp -= 1
        offa = stack[sp*6]
        lima = stack[sp*6+1]
        offb = stack[sp*6+2]
        limb = stack[sp*6+3]
        needmin = stack[sp*6+4] != 0

# Minimum A-occurrence count in a matched extension.
@always_inline
def rarity(ids: DP, counts: DP, lo: Int32, hi: Int32, initial: Int32) -> Int32:
    var value = initial
    var i = lo + Int32(lane_id())
    while i < hi:
        value = min(value, counts[Int(ids[Int(i)])])
        i += W
    return warp.min(value)

@always_inline
def hist_step[fwd: Bool](ids: DP, x: Int32, y: Int32, n: Int32) -> Int32:
    var limit = min(n, W*RU)
    var k: Int32 = 0
    while k < min(limit, Int32(4)):
        var equal: Bool
        comptime if fwd:
            equal = ids[Int(x+k)] == ids[Int(y+k)]
        else:
            equal = ids[Int(x-1-k)] == ids[Int(y-1-k)]
        if not equal:
            return k
        k += 1
    if k == limit:
        return k
    comptime if fwd:
        return k+run_step[True](ids,ids,x+k,y+k,limit-k)
    else:
        return k+run_step[False](ids,ids,x-k,y-k,limit-k)


def histogram(ids: DP, ch: DP, m: DP, sc: DP, ctrl: DP, red: SP):
    var lane = Int32(lane_id())
    var abase = m[0]
    var bbase = m[1]
    var na = m[2]
    var nb = m[3]
    var nk = m[4]
    var counts = sc
    var heads = counts+Int(nk)
    var nxt = heads+Int(2*nk)
    # Stack comes after all fallback workspaces and K vectors.
    var stack = sc+Int(3*nk+5*(na+nb)+6+512)
    var a0 = abase
    var a1 = abase+na
    var b0 = bbase
    var b1 = bbase+nb
    var sp = 0
    while True:
        if a0 == a1 or b0 == b1:
            var i = a0+lane
            while i < a1:
                ch[Int(i)] = 1
                i += W
            i = b0+lane
            while i < b1:
                ch[Int(i)] = 1
                i += W
        else:
            var i = lane
            while i < nk:
                counts[Int(i)] = 0
                heads[Int(i)] = -1
                i += W
            syncwarp()
            occurrences(ids, counts, heads, nxt, abase, a0, a1)
            var cnt: Int32 = 65
            var common = False
            var best_a0: Int32 = -1
            var best_b0: Int32 = -1
            var best_a1: Int32 = -1
            var best_b1: Int32 = -1
            var bp = b0
            while bp < b1:
                # Git skips records whose A occurrence count exceeds cnt.
                # Test a warp of B positions at once, while keeping the
                # exact serial order of all eligible anchor candidates.
                var probe = bp+lane
                var pn: Int32 = 0
                if probe < b1:
                    pn = counts[Int(ids[Int(probe)])]
                var present = vote[DType.uint32](pn > 0)
                common = common or present != 0
                var eligible = vote[DType.uint32](pn > 0 and pn <= cnt)
                if eligible == 0:
                    bp += W
                    continue
                bp += Int32(count_trailing_zeros(eligible))
                var key = ids[Int(bp)]
                var n = counts[Int(key)]
                var bn = bp+1
                if n > cnt:
                    common = True
                elif n > 0:
                    common = True
                    var ap = heads[Int(key)]
                    while ap >= 0:
                        var next_ = nxt[Int(ap-abase)]
                        var aa = ap
                        var bb = bp
                        var ae = aa+1
                        var be = bb+1
                        while aa > a0 and bb > b0:
                            var k = hist_step[False](ids,aa,bb,min(aa-a0,bb-b0))
                            aa -= k
                            bb -= k
                            if k < W*RU:
                                break
                        while ae < a1 and be < b1:
                            var k = hist_step[True](ids,ae,be,min(a1-ae,b1-be))
                            ae += k
                            be += k
                            if k < W*RU:
                                break
                        var rc = rarity(ids,counts,aa,ae,n) if n > 1 else Int32(1)
                        bn = max(bn,be)
                        if (best_a1-best_a0-1 if best_a0 >= 0 else Int32(0)) < ae-aa-1 or rc < cnt:
                            best_a0 = aa
                            best_b0 = bb
                            best_a1 = ae
                            best_b1 = be
                            cnt = rc
                        while next_ >= 0 and next_ < ae:
                            next_ = nxt[Int(next_-abase)]
                        ap = next_
                bp = bn
            if common and cnt > 64:
                fallback(ids,ch,m,sc,ctrl,red,a0,a1,b0,b1)
            elif best_a0 < 0:
                i = a0+lane
                while i < a1:
                    ch[Int(i)] = 1
                    i += W
                i = b0+lane
                while i < b1:
                    ch[Int(i)] = 1
                    i += W
            else:
                # Save the larger child to bound stack space; children are independent.
                var left = best_a0-a0+best_b0-b0
                var right = a1-best_a1+b1-best_b1
                if lane == 0:
                    stack[sp*4] = best_a1 if left <= right else a0
                    stack[sp*4+1] = a1 if left <= right else best_a0
                    stack[sp*4+2] = best_b1 if left <= right else b0
                    stack[sp*4+3] = b1 if left <= right else best_b0
                sp += 1
                syncwarp()
                if left <= right:
                    a1 = best_a0
                    b1 = best_b0
                else:
                    a0 = best_a1
                    b0 = best_b1
                continue
        syncwarp()
        if sp == 0:
            break
        sp -= 1
        a0 = stack[sp*4]
        a1 = stack[sp*4+1]
        b0 = stack[sp*4+2]
        b1 = stack[sp*4+3]


def hist_kernel(ids: DP, ch: DP, meta: DP, scratch: DP, ctrl: DP, ncase: Int32):
    var lane = Int32(lane_id())
    var red = stack_allocation[16, Int32, address_space=AddressSpace.SHARED]().unsafe_origin_cast[MutAnyOrigin]()
    while True:
        var c: Int32 = 0
        if lane == 0:
            c = Atomic.fetch_add(ctrl, Int32(1))
        c = warp.shuffle_idx(c,0)
        if c >= ncase:
            return
        var m = meta+Int(c)*8
        histogram(ids,ch,m,scratch+Int(m[5]),ctrl,red)
        if lane == 0:
            _ = Atomic.fetch_add(ctrl+1, Int32(1))


def fallback_kernel(ids: DP, ch: DP, meta: DP, scratch: DP, ctrl: DP, output: DP,
                    c: Int32, a: Int32, na: Int32, b: Int32, nb: Int32, swap: Int32):
    var m = meta+Int(c)*8
    var red = stack_allocation[16, Int32, address_space=AddressSpace.SHARED]().unsafe_origin_cast[MutAnyOrigin]()
    if swap == 0:
        fallback(ids,ch,m,scratch+Int(m[5]),ctrl,red,m[0]+a,m[0]+a+na,m[1]+b,m[1]+b+nb)
    else:
        # Scratch A/B spaces must have the matching capacities. A local meta copy swaps them.
        var mm = stack_allocation[8, Int32]().unsafe_origin_cast[MutAnyOrigin]()
        mm[0]=m[1]
        mm[1]=m[0]
        mm[2]=m[3]
        mm[3]=m[2]
        mm[4]=m[4]
        fallback(ids,ch,mm,scratch+Int(m[5]),ctrl,red,m[1]+a,m[1]+a+na,m[0]+b,m[0]+b+nb)
    var lane = Int32(lane_id())
    var ao = (m[0] if swap == 0 else m[1])+a
    var bo = (m[1] if swap == 0 else m[0])+b
    var i = lane
    while i < na:
        output[Int(i)] = ch[Int(ao+i)]
        i += W
    i = lane
    while i < nb:
        output[Int(na+i)] = ch[Int(bo+i)]
        i += W


@fieldwise_init
struct CallbackState(Movable):
    var ctx: UnsafePointer[DeviceContext, MutUntrackedOrigin]
    var ids: UnsafePointer[DeviceBuffer[DType.int32], MutUntrackedOrigin]
    var ch: UnsafePointer[DeviceBuffer[DType.int32], MutUntrackedOrigin]
    var meta: UnsafePointer[DeviceBuffer[DType.int32], MutUntrackedOrigin]
    var scratch: UnsafePointer[DeviceBuffer[DType.int32], MutUntrackedOrigin]
    var ctrl: UnsafePointer[DeviceBuffer[DType.int32], MutUntrackedOrigin]
    var output: UnsafePointer[DeviceBuffer[DType.int32], MutUntrackedOrigin]
    var back: UnsafePointer[HostBuffer[DType.int32], MutUntrackedOrigin]
    var mp: UnsafePointer[Int32, MutUntrackedOrigin]


def gpu_callback(p: UnsafePointer[CallbackState, MutAnyOrigin], c: Int32, a: Int32, na: Int32,
                 b: Int32, nb: Int32, swap: Int32,
                 outa: UnsafePointer[UInt8, MutAnyOrigin], outb: UnsafePointer[UInt8, MutAnyOrigin]) abi("C") -> Int32:
    try:
        ref s = p[]
        s.ctx[].enqueue_function[fallback_kernel](s.ids[],s.ch[],s.meta[],s.scratch[],s.ctrl[],s.output[],c,a,na,b,nb,swap,grid_dim=1,block_dim=WARP_SIZE)
        s.ctx[].enqueue_copy(dst_buf=s.back[],src_buf=s.output[])
        s.ctx[].synchronize()
        var hp = s.back[].unsafe_ptr()
        for i in range(Int(na)):
            outa[i]=UInt8(hp[i])
        for i in range(Int(nb)):
            outb[i]=UInt8(hp[Int(na)+i])
        return 0
    except:
        return -1


def warm_kernel(p: DP):
    var x=Int32(thread_idx.x)+1
    for _ in range(100000):
        x=(x*1664525+1013904223)^Int32(block_idx.x)
    if thread_idx.x==0:
        p[Int(block_idx.x)]=x


def timed_run(mut ctx: DeviceContext, h: UnsafePointer[UInt8, MutUntrackedOrigin],
              hi: HostBuffer[DType.int32], hm: HostBuffer[DType.int32], back: HostBuffer[DType.int32],
              mp: UnsafePointer[Int32, MutUntrackedOrigin], n: Int, nl: Int, ns: Int,
              maxcase: Int, nt: Int, groups: Int) raises -> Tuple[Int, Int, Int]:
    # Algorithm buffers and their release are inside the caller's timer.
    var t0=perf_counter_ns()
    var ids=ctx.enqueue_create_buffer[DType.int32](max(1,nl))
    var ch=ctx.enqueue_create_buffer[DType.int32](max(1,nl))
    var meta=ctx.enqueue_create_buffer[DType.int32](max(8,n*8))
    var cbout=ctx.enqueue_create_buffer[DType.int32](maxcase)
    var cbback=ctx.enqueue_create_host_buffer[DType.int32](maxcase)
    var sc=ctx.enqueue_create_buffer[DType.int32](max(512,ns))
    var ctrl=ctx.enqueue_create_buffer[DType.int32](64)
    ctx.enqueue_memset(ch,Int32(0))
    ctx.enqueue_memset(ctrl,Int32(0))
    var state=CallbackState(UnsafePointer(to=ctx).unsafe_origin_cast[MutUntrackedOrigin](),
        UnsafePointer(to=ids).unsafe_origin_cast[MutUntrackedOrigin](),UnsafePointer(to=ch).unsafe_origin_cast[MutUntrackedOrigin](),
        UnsafePointer(to=meta).unsafe_origin_cast[MutUntrackedOrigin](),UnsafePointer(to=sc).unsafe_origin_cast[MutUntrackedOrigin](),
        UnsafePointer(to=ctrl).unsafe_origin_cast[MutUntrackedOrigin](),UnsafePointer(to=cbout).unsafe_origin_cast[MutUntrackedOrigin](),UnsafePointer(to=cbback).unsafe_origin_cast[MutUntrackedOrigin](),mp)
    ctx.enqueue_copy(dst_buf=ids,src_buf=hi)
    ctx.enqueue_copy(dst_buf=meta,src_buf=hm)
    ctx.enqueue_function[hist_kernel](ids,ch,meta,sc,ctrl,Int32(n),grid_dim=groups,block_dim=256)
    ctx.enqueue_copy(dst_buf=back,src_buf=ch)
    ctx.synchronize()
    var t1=perf_counter_ns()
    var calls=external_call["hist_post",Int](h,back.unsafe_ptr(),gpu_callback,UnsafePointer(to=state),Int32(nt))
    external_call["hist_keepalive",NoneType](UnsafePointer(to=ctx),UnsafePointer(to=ids),UnsafePointer(to=ch),
        UnsafePointer(to=meta),UnsafePointer(to=sc),UnsafePointer(to=ctrl),UnsafePointer(to=cbout),
        UnsafePointer(to=cbback),UnsafePointer(to=back),UnsafePointer(to=state))
    # The completion count comes from the device, not from the input count.
    var hc=ctx.enqueue_create_host_buffer[DType.int32](64)
    ctx.enqueue_copy(dst_buf=hc,src_buf=ctrl)
    ctx.synchronize()
    return (Int(t1-t0), calls, Int(hc.unsafe_ptr()[1]))


def main() raises:
    var args=argv()
    var path=String(args[1])
    var h=external_call["hist_open",UnsafePointer[UInt8,MutUntrackedOrigin]](path.unsafe_ptr())
    var n=external_call["hist_size",Int](h,Int32(0))
    var nl=external_call["hist_size",Int](h,Int32(1))
    var ns=external_call["hist_size",Int](h,Int32(2))
    var ip=external_call["hist_data",UnsafePointer[Int32,MutUntrackedOrigin]](h,Int32(0))
    var mp=external_call["hist_data",UnsafePointer[Int32,MutUntrackedOrigin]](h,Int32(1))
    var maxcase = 1
    for c in range(n):
        maxcase = max(maxcase,Int(mp[c*8+2])+Int(mp[c*8+3]))
    var ctx=DeviceContext()
    var hi=ctx.enqueue_create_host_buffer[DType.int32](max(1,nl))
    var hm=ctx.enqueue_create_host_buffer[DType.int32](max(8,n*8))
    var back=ctx.enqueue_create_host_buffer[DType.int32](max(1,nl))
    for i in range(nl):
        hi.unsafe_ptr()[i]=ip[i]
    for i in range(n*8):
        hm.unsafe_ptr()[i]=mp[i]
    var warm=ctx.enqueue_create_buffer[DType.int32](64)
    _ = ctx.compile_function[hist_kernel]()
    _ = ctx.compile_function[fallback_kernel]()
    var tw=perf_counter_ns()
    while Int(perf_counter_ns()-tw)<10000000:
        ctx.enqueue_function[warm_kernel](warm,grid_dim=64,block_dim=256)
        ctx.synchronize()
    var nt=Int(getenv("NTH","8"))
    if n > 256:
        nt=Int(getenv("NTH","32"))
    var groups=Int(getenv("NTG","144"))
    var t0=perf_counter_ns()
    var result=timed_run(ctx,h,hi,hm,back,mp,n,nl,ns,maxcase,nt,groups)
    var t2=perf_counter_ns()
    external_call["hist_emit",NoneType](h)
    var err=open("/dev/stderr","w")
    err.write("ms ",Float64(t2-t0)/1e6," threads ",nt,"\n")
    err.write("gpu_cases ",result[2]," of ",n,"\n")
    err.write("stats gpu_ms ",Float64(result[0])/1e6," host_ms ",Float64(Int(t2-t0)-result[0])/1e6," compact_callbacks ",result[1],"\n")
    err.close()
    external_call["hist_close",NoneType](h)
