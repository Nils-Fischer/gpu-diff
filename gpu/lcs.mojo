# LCS length of every case on the GPU. Design: gpu/lcs-results.md.
# 1. Trim the common prefix and suffix.            (one thread per line)
# 2. Drop the lines that occur on one side only.   (hash table, then pack)
# 3. Trim again.
# 4. Build the Eq words of a diagonal band.        (one warp per 32 columns)
# 5. Crochemore bit-parallel LCS in the band.      (one warp per case)
# In step 5 a lane holds R words of the column. Lane i is behind lane i-1 in
# time, so one shuffle hands over the carry. The Eq words of the next steps
# are loaded as a batch: the loads overlap, and the steps use registers only.
from std.sys import argv
from std.os import getenv
from std.ffi import external_call
from std.bit import pop_count, count_trailing_zeros
from std.atomic import Atomic
from max.gpu import block_idx, thread_idx, lane_id
from max.gpu.primitives import warp
from max.gpu.primitives.warp import vote
from max.gpu.host import DeviceContext
from max.gpu.sync import barrier
from max.gpu.memory import AddressSpace
from std.memory import stack_allocation
comptime P = UnsafePointer[Int32, MutAnyOrigin]
comptime HP = UnsafePointer[UInt8, MutUntrackedOrigin]
comptime BIG = 1 << 28
comptime NOBAND = 1 << 30

@always_inline
def amin(p: P, val: Int32):
    if val<p[0]:
        _=Atomic.min(p,val)

# (prefix, suffix) of the first trim.
@always_inline
def trim1(meta: P, c: Int) -> SIMD[DType.int32,2]:
    var mn=min(meta[c*8+1],meta[c*8+3])
    var p=min(meta[c*8+4],mn)
    return SIMD[DType.int32,2](p,min(meta[c*8+5],mn-p))

# After both trims: (row start, rows, column start, columns, lines trimmed).
@always_inline
def geo(meta3: P, c: Int) -> SIMD[DType.int32,8]:
    var n=meta3[c*8+1]
    var m=meta3[c*8+3]
    var mn=min(n,m)
    var p=min(meta3[c*8+4],mn)
    var s=min(meta3[c*8+5],mn-p)
    return SIMD[DType.int32,8](meta3[c*8]+p,n-p-s,meta3[c*8+2]+p,m-p-s,p+s,0,0,0)

# The band. A match (row i, column c) is in the band when i-c is in
# [-ins, del], with ins+del <= 1024*R-32. The window of 32*R words that
# starts at word max(0,c-ins)//32 covers it. Returns ins; BIG means that the
# window covers all rows; -1 means that no band fits.
@always_inline
def ins_limit(n: Int, m: Int, R: Int) -> Int:
    if (n+31)>>5<=32*R:
        return BIG
    var d=n-m
    var budget=1024*R-32-abs(d)
    if budget<0:
        return -1
    return budget//2+max(0,-d)

@always_inline
def slot_of(key: Int32, cap: Int) -> Int:
    return Int((UInt64(UInt32(key)*UInt32(2654435761))*UInt64(cap))>>32)

def k_trim(ids: P, owner: P, meta: P, rwords: Int32):
    var word=Int(block_idx.x)*32+Int(thread_idx.x)//32
    if word>=Int(rwords):
        return
    var lane=Int(lane_id())
    var c=Int(owner[word])
    var a0=Int(meta[c*8])
    var n=Int(meta[c*8+1])
    var b0=Int(meta[c*8+2])
    var m=Int(meta[c*8+3])
    var k=word*32+lane-a0
    var front=False
    var back=False
    if k<min(n,m):
        front=ids[a0+k]!=ids[b0+k]
        back=ids[a0+n-1-k]!=ids[b0+m-1-k]
    var fm=vote[DType.uint32](front)
    var bm=vote[DType.uint32](back)
    if lane==0:
        if fm!=0:
            amin(meta+c*8+4,Int32(word*32-a0+Int(count_trailing_zeros(fm))))
        if bm!=0:
            amin(meta+c*8+5,Int32(word*32-a0+Int(count_trailing_zeros(bm))))

# The table of a case holds (id, seen in columns) for each row id.
def k_insert(ids: P, owner: P, meta: P, tab: P, rwords: Int32):
    var word=Int(block_idx.x)*32+Int(thread_idx.x)//32
    if word>=Int(rwords):
        return
    var c=Int(owner[word])
    var a0=Int(meta[c*8])
    var t=trim1(meta,c)
    var k=word*32+Int(lane_id())-a0
    if k<Int(t[0]) or k>=Int(meta[c*8+1])-Int(t[1]):
        return
    var key=ids[a0+k]
    var off=Int(meta[c*8+6])
    var cap=Int(meta[c*8+7])
    var slot=slot_of(key,cap)
    while True:
        var q=tab+2*(off+slot)
        var cur=q[0]
        if cur==key:
            break
        if cur==0:
            var expected=Int32(0)
            if Atomic.compare_exchange(q,expected,key):
                break
            if Atomic.load(q)==key:
                break
        slot+=1
        if slot==cap:
            slot=0

# side 1: a column line stays if its id is in the table; it marks the id.
# side 0: a row line stays if its id has a mark.
def k_keep(ids: P, owner: P, meta: P, tab: P, keep: P, first: Int32, last: Int32, side: Int32, all: Int32):
    var word=Int(first)+Int(block_idx.x)*32+Int(thread_idx.x)//32
    if word>=Int(last):
        return
    var c=Int(owner[word])
    var base=Int(meta[c*8+2*Int(side)])
    var size=Int(meta[c*8+2*Int(side)+1])
    var t=trim1(meta,c)
    var k=word*32+Int(lane_id())-base
    var stay=False
    if all!=0:
        stay=k<size
    elif k>=Int(t[0]) and k<size-Int(t[1]):
        var key=ids[base+k]
        var off=Int(meta[c*8+6])
        var cap=Int(meta[c*8+7])
        var slot=slot_of(key,cap)
        while True:
            var q=tab+2*(off+slot)
            var cur=q[0]
            if cur==key:
                if side!=0:
                    q[1]=1
                    stay=True
                else:
                    stay=q[1]!=0
                break
            if cur==0:
                break
            slot+=1
            if slot==cap:
                slot=0
    var mask=vote[DType.uint32](stay)
    if Int(lane_id())==0:
        keep[word]=Int32(mask)

# The second plan, on the GPU. Ranks of the kept lines: a count per
# 1024-line block, an exclusive scan of the counts (base has blocks+1 entries),
# then the packed place of each side.
def k_bcount(keep: P, base: P, words: Int32, blocks: Int32):
    var blk=Int(block_idx.x)*32+Int(thread_idx.x)//32
    if blk>=Int(blocks):
        return
    var w=blk*32+Int(lane_id())
    var x=warp.sum(Int32(pop_count(UInt32(keep[w]))) if w<Int(words) else Int32(0))
    if Int(lane_id())==0:
        base[blk]=x

def k_scan(base: P, blocks: Int32):
    var t=Int(thread_idx.x)
    var nb=Int(blocks)
    var per=(nb+1023)//1024
    var lo=min(nb,t*per)
    var hi=min(nb,lo+per)
    var s=Int32(0)
    for i in range(lo,hi):
        s+=base[i]
    var sh=stack_allocation[1024,Int32,address_space=AddressSpace.SHARED]()
    sh[t]=s
    barrier()
    var off=1
    while off<1024:
        var x=sh[t-off] if t>=off else Int32(0)
        barrier()
        sh[t]+=x
        barrier()
        off*=2
    var run=sh[t]-s
    for i in range(lo,hi):
        var x=base[i]
        base[i]=run
        run+=x
    if t==1023:
        base[nb]=sh[1023]

@always_inline
def rank_at(keep: P, base: P, w: Int, lane: Int) -> Int:
    var b=w>>5
    var x=Int32(pop_count(UInt32(keep[b*32+lane]))) if lane<(w&31) else Int32(0)
    return Int(base[b])+Int(warp.sum(x))

# meta3: row start, rows, column start, columns, prefix, suffix (after the drop).
# pm: the first Eq column of the case. scal[0]: the number of Eq columns.
def k_meta3(keep: P, base: P, meta: P, meta3: P, pm: P, scal: P, count: Int32, rwords: Int32, words: Int32, noreduce: Int32):
    var c=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if c>=Int(count):
        return
    var lane=Int(lane_id())
    var rw=Int(meta[c*8])>>5
    var cw=Int(meta[c*8+2])>>5
    var r0=rank_at(keep,base,rw,lane)
    var r1=rank_at(keep,base,rw+((Int(meta[c*8+1])+31)>>5),lane)
    var c0=rank_at(keep,base,cw,lane)
    var c1=rank_at(keep,base,cw+((Int(meta[c*8+3])+31)>>5),lane)
    var rc=rank_at(keep,base,Int(rwords),lane)
    if lane==0:
        var q=meta3+c*8
        q[0]=Int32(r0)
        q[1]=Int32(r1-r0)
        q[2]=Int32(c0)
        q[3]=Int32(c1-c0)
        q[4]=0 if noreduce!=0 else Int32(min(r1-r0,c1-c0))
        q[5]=q[4]
        q[6]=0
        q[7]=0
        pm[c]=Int32(c0-rc)
    if c==Int(count)-1:
        var total=rank_at(keep,base,Int(words),lane)
        if lane==0:
            scal[0]=Int32(total-rc)

# Pack the lines that stay. blockbase holds the rank of each 1024-line block.
def k_pack(ids: P, keep: P, blockbase: P, cid: P, words: Int32):
    var blk=Int(block_idx.x)
    var wi=Int(thread_idx.x)//32
    if blk*32+wi>=Int(words):
        return
    var lane=Int(lane_id())
    var kw=UInt32(0)
    if blk*32+lane<Int(words):
        kw=UInt32(keep[blk*32+lane])
    var before=warp.sum(Int32(pop_count(kw)) if lane<wi else Int32(0))
    var mask=warp.shuffle_idx(kw,UInt32(wi))
    if ((mask>>UInt32(lane))&1)!=0:
        var below=mask&((UInt32(1)<<UInt32(lane))-1)
        cid[Int(blockbase[blk])+Int(before)+Int(pop_count(below))]=ids[(blk*32+wi)*32+lane]

def k_trim2(cid: P, owner: P, meta: P, meta3: P, rwords: Int32):
    var word=Int(block_idx.x)*32+Int(thread_idx.x)//32
    if word>=Int(rwords):
        return
    var lane=Int(lane_id())
    var c=Int(owner[word])
    var a=Int(meta3[c*8])
    var n=Int(meta3[c*8+1])
    var b=Int(meta3[c*8+2])
    var m=Int(meta3[c*8+3])
    var first=word*32-Int(meta[c*8])
    var k=first+lane
    var front=False
    var back=False
    if k<min(n,m):
        front=cid[a+k]!=cid[b+k]
        back=cid[a+n-1-k]!=cid[b+m-1-k]
    var fm=vote[DType.uint32](front)
    var bm=vote[DType.uint32](back)
    if lane==0:
        if fm!=0:
            amin(meta3+c*8+4,Int32(first+Int(count_trailing_zeros(fm))))
        if bm!=0:
            amin(meta3+c*8+5,Int32(first+Int(count_trailing_zeros(bm))))

# Eq words of 32 columns for the window words x, x+32*R, ... (x = r*32+lane).
# The lane keeps the 32 row ids of its word in registers and compares.
@always_inline
def eq_build(cid: P, meta3: P, e: P, pm: P, c: Int, c0: Int, r: Int, R: Int):
    var g=geo(meta3,c)
    var n=Int(g[1])
    var m=Int(g[3])
    if c0>=m or n<=0:
        return
    var lim=ins_limit(n,m,R)
    if lim<0:
        return
    var abase=Int(g[0])
    var bbase=Int(g[2])
    var x=r*32+Int(lane_id())
    var row=Int(pm[c])
    var lane=Int(lane_id())
    var colkey=cid[bbase+c0+lane] if c0+lane<m else Int32(0)
    var mine=SIMD[DType.int32,32](0)
    var cur=-1
    for k in range(32):
        var col=c0+k
        if col>=m:
            break
        var key=warp.shuffle_idx(colkey,UInt32(k))
        var lo=max(0,col-lim)>>5
        var w=lo+((x-lo)&(32*R-1))
        if w*32<n:
            if w!=cur:
                comptime for b in range(32):
                    mine[b]=cid[abase+w*32+b] if w*32+b<n else Int32(0)
                cur=w
            var eq=UInt32(0)
            comptime for b in range(32):
                eq|=(UInt32(1)<<UInt32(b)) if mine[b]==key else UInt32(0)
            e[(row+col)*32*R+x]=Int32(eq)

def k_eq1(cid: P, owner: P, meta: P, meta3: P, e: P, pm: P, first: Int32, last: Int32):
    var word=Int(first)+Int(block_idx.x)*8+Int(thread_idx.x)//32
    if word>=Int(last):
        return
    var c=Int(owner[word])
    eq_build(cid,meta3,e,pm,c,word*32-Int(meta[c*8+2]),0,1)

def k_eqw(cid: P, meta3: P, e: P, pm: P, tasks: P, count: Int32, R: Int32):
    var g=Int(block_idx.x)*8+Int(thread_idx.x)//32
    var t=g//Int(R)
    if t>=Int(count):
        return
    eq_build(cid,meta3,e,pm,Int(tasks[t*2]),Int(tasks[t*2+1]),g%Int(R),Int(R))

@always_inline
def zeros(v: UInt32, valid: Int) -> Int32:
    var k=max(0,min(32,valid))
    var mask=~UInt32(0) if k==32 else (UInt32(1)<<UInt32(k))-1
    return Int32(pop_count(~v&mask))

# The window words and the Eq words of the batch at t0. A lane slides a word
# when it leaves the window (at most once a batch); slide marks this. The
# gate mask says in which steps the carry counts: the lowest word of the
# window takes no carry, as the lane below then holds its top word.
@always_inline
def plan[R: Int, B: Int](e: P, row: Int, lim: Int, m: Int, nw: Int, lane: Int, t0: Int,
        w: SIMD[DType.int32,R], mut wn: SIMD[DType.int32,R], mut slide: SIMD[DType.uint32,R],
        mut gate: SIMD[DType.uint32,R], mut q: SIMD[DType.uint32,R*B]):
    comptime for r in range(R):
        var wr=Int(w[r])
        var c0=t0-wr
        slide[r]=0
        if c0>=lim+32*(wr+1):
            slide[r]=1
            wr+=32*R
            c0-=32*R
        wn[r]=Int32(wr)
        var cs=0 if wr<32*R else lim+32*(wr-32*R+1)
        var ce=min(lim+32*(wr+1)-1,m-1)
        var klo=max(0,cs-c0)
        var khi=min(B,ce+1-c0)
        var kg=min(khi,lim+32*wr-c0)
        var am=UInt32(0)
        var gm=UInt32(0)
        if khi>klo and wr<nw:
            am=(~UInt32(0)>>UInt32(32-(khi-klo)))<<UInt32(klo)
            if wr>0 and kg>klo:
                gm=(~UInt32(0)>>UInt32(32-(kg-klo)))<<UInt32(klo)
        gate[r]=gm
        var base=(row+c0)*32*R+r*32+lane
        comptime for k in range(B):
            q[r*B+k]=UInt32(e[base+k*32*R]) if ((am>>UInt32(k))&1)!=0 else UInt32(0)

# Word w runs column c at time c+w. It gets the carry of word w-1, which the
# lane below made one step earlier. A lane holds the words w = x mod 32*R that
# are in the window; when a word leaves the window, the lane saves its zero
# count and starts the word 32*R higher. B steps make one batch. The loads of
# the next batch are in flight while this batch computes.
@always_inline
def dp[R: Int, B: Int](meta: P, meta3: P, e: P, pm: P, result: P, c: Int):
    var lane=Int(lane_id())
    var t1=trim1(meta,c)
    var g=geo(meta3,c)
    var n=Int(g[1])
    var m=Int(g[3])
    var fixed=Int(t1[0])+Int(t1[1])+Int(g[4])
    if n<=0 or m<=0:
        if lane==0:
            result[c]=Int32(fixed)
        return
    var lim=ins_limit(n,m,R)
    if lim<0:
        if lane==0:
            result[c]=Int32(-1-NOBAND)
        return
    var nw=(n+31)>>5
    var row=Int(pm[c])
    var w=SIMD[DType.int32,R](0)
    var v=SIMD[DType.uint32,R](~UInt32(0))
    var cout=SIMD[DType.uint32,R](0)
    comptime for r in range(R):
        w[r]=Int32(r*32+lane)
    var acc=Int32(0)
    var total=m+min(nw-1,(max(0,m-1-lim)>>5)+32*R-1)
    var src=UInt32((lane+31)&31)
    var wn=w
    var slide=SIMD[DType.uint32,R](0)
    var gn=SIMD[DType.uint32,R](0)
    var qn=SIMD[DType.uint32,R*B](0)
    plan[R,B](e,row,lim,m,nw,lane,0,w,wn,slide,gn,qn)
    for t0 in range(0,total,B):
        comptime for r in range(R):
            if slide[r]!=0:
                acc+=zeros(v[r],n-32*Int(w[r]))
                v[r]=~UInt32(0)
        w=wn
        var gate=gn
        var q=qn
        if t0+B<total:
            plan[R,B](e,row,lim,m,nw,lane,t0+B,w,wn,slide,gn,qn)
        comptime for k in range(B):
            var sh=SIMD[DType.uint32,R](0)
            comptime for r in range(R):
                sh[r]=warp.shuffle_idx(cout[r],src)
            comptime for r in range(R):
                var cin=sh[(r+R-1)%R] if lane==0 else sh[r]
                cin&=gate[r]>>UInt32(k)
                var old=v[r]
                var eq=q[r*B+k]
                var s1=old+(old&eq)
                var s2=s1+cin
                v[r]=s2|(old&~eq)
                cout[r]=(UInt32(1) if s1<old else UInt32(0))|(UInt32(1) if s2<s1 else UInt32(0))
    comptime for r in range(R):
        acc+=zeros(v[r],n-32*Int(w[r]))
    var length=Int(warp.sum(acc))
    if lane==0:
        result[c]=Int32(fixed+length) if (lim>=BIG or m-length<=lim) else Int32(-1-(m-length))

def k_dp1(meta: P, meta3: P, e: P, pm: P, result: P, count: Int32):
    var c=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if c<Int(count):
        dp[1,32](meta,meta3,e,pm,result,c)

def k_dp2(meta: P, meta3: P, e: P, pm: P, result: P, list: P, count: Int32):
    var i=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if i<Int(count):
        dp[2,16](meta,meta3,e,pm,result,Int(list[i]))

def k_dp4(meta: P, meta3: P, e: P, pm: P, result: P, list: P, count: Int32):
    var i=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if i<Int(count):
        dp[4,8](meta,meta3,e,pm,result,Int(list[i]))

def k_dp8(meta: P, meta3: P, e: P, pm: P, result: P, list: P, count: Int32):
    var i=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if i<Int(count):
        dp[8,4](meta,meta3,e,pm,result,Int(list[i]))

def k_dp16(meta: P, meta3: P, e: P, pm: P, result: P, list: P, count: Int32):
    var i=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if i<Int(count):
        dp[16,2](meta,meta3,e,pm,result,Int(list[i]))

def k_dp32(meta: P, meta3: P, e: P, pm: P, result: P, list: P, count: Int32):
    var i=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if i<Int(count):
        dp[32,1](meta,meta3,e,pm,result,Int(list[i]))

def k_dp64(meta: P, meta3: P, e: P, pm: P, result: P, list: P, count: Int32):
    var i=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if i<Int(count):
        dp[64,1](meta,meta3,e,pm,result,Int(list[i]))

def now() -> Float64:
    return external_call["lcs_ms",Float64]()

# LCS_TRACE=1: wait after each phase and print its time. Not for timing runs.
def mark(ctx: DeviceContext, trace: Bool, label: StringLiteral, mut last: Float64) raises:
    if trace:
        ctx.synchronize()
        var t=now()
        print(label,t-last)
        last=t

def main() raises:
    var args=argv()
    var path=String(args[1])
    var h=external_call["lcs_load",HP](path.unsafe_ptr())
    var n=external_call["lcs_size",Int](h,Int32(0))
    var words=external_call["lcs_size",Int](h,Int32(1))
    var rwords=external_call["lcs_size",Int](h,Int32(2))
    var slots=external_call["lcs_size",Int](h,Int32(3))
    var blocks=(words+31)//32
    var ctx=DeviceContext()
    _=ctx.compile_function[k_trim]()
    _=ctx.compile_function[k_insert]()
    _=ctx.compile_function[k_keep]()
    _=ctx.compile_function[k_pack]()
    _=ctx.compile_function[k_bcount]()
    _=ctx.compile_function[k_scan]()
    _=ctx.compile_function[k_meta3]()
    _=ctx.compile_function[k_trim2]()
    _=ctx.compile_function[k_eq1]()
    _=ctx.compile_function[k_eqw]()
    _=ctx.compile_function[k_dp1]()
    _=ctx.compile_function[k_dp2]()
    _=ctx.compile_function[k_dp4]()
    _=ctx.compile_function[k_dp8]()
    _=ctx.compile_function[k_dp16]()
    _=ctx.compile_function[k_dp32]()
    _=ctx.compile_function[k_dp64]()
    ctx.synchronize()
    # Host buffers, and the parsed ids in the upload buffer: not timed.
    # One upload region (ids, owner, meta) and one for the second plan
    # (base, meta3, pm): one copy each. The device arena has the same order.
    var o_owner=max(32,words*32)
    var o_meta=o_owner+max(1,words)
    var up1=o_meta+max(8,n*8)
    # Second region (base, meta3, pm, result, scal): made on the GPU.
    var o_meta3=blocks+1
    var o_pm=o_meta3+max(8,n*8)
    var o_res=o_pm+max(1,n)
    var o_scal=o_res+max(1,n)
    var up2=o_scal+8
    var h_up1=ctx.enqueue_create_host_buffer[DType.int32](up1)
    var h_up2=ctx.enqueue_create_host_buffer[DType.int32](up2)
    var h_ids=h_up1.create_sub_buffer[DType.int32](0,o_owner)
    var h_owner=h_up1.create_sub_buffer[DType.int32](o_owner,o_meta-o_owner)
    var h_meta=h_up1.create_sub_buffer[DType.int32](o_meta,up1-o_meta)
    var h_meta3=h_up2.create_sub_buffer[DType.int32](o_meta3,o_pm-o_meta3)
    var h_pm=h_up2.create_sub_buffer[DType.int32](o_pm,o_res-o_pm)
    var h_result=h_up2.create_sub_buffer[DType.int32](o_res,o_scal-o_res)
    var h_scal=h_up2.create_sub_buffer[DType.int32](o_scal,8)
    var h_back=h_up2.create_sub_buffer[DType.int32](o_meta3,o_scal-o_meta3)
    ctx.synchronize()
    var s0=now()
    external_call["lcs_stage",NoneType](h,h_ids.unsafe_ptr())
    var stage=now()-s0
    # Load the compiled GPU modules before the timer, with no input cases.
    var warm=ctx.enqueue_create_buffer[DType.int32](64)
    ctx.enqueue_function[k_trim](warm,warm,warm,Int32(0),grid_dim=1,block_dim=1024)
    ctx.enqueue_function[k_insert](warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=1024)
    ctx.enqueue_function[k_keep](warm,warm,warm,warm,warm,Int32(0),Int32(0),Int32(0),Int32(0),grid_dim=1,block_dim=1024)
    ctx.enqueue_function[k_pack](warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=1024)
    ctx.enqueue_function[k_bcount](warm,warm,Int32(0),Int32(0),grid_dim=1,block_dim=1024)
    ctx.enqueue_function[k_scan](warm,Int32(0),grid_dim=1,block_dim=1024)
    ctx.enqueue_function[k_meta3](warm,warm,warm,warm,warm,warm,Int32(0),Int32(0),Int32(0),Int32(0),grid_dim=1,block_dim=256)
    ctx.enqueue_function[k_trim2](warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=1024)
    ctx.enqueue_function[k_eq1](warm,warm,warm,warm,warm,warm,Int32(0),Int32(0),grid_dim=1,block_dim=256)
    ctx.enqueue_function[k_eqw](warm,warm,warm,warm,warm,Int32(0),Int32(1),grid_dim=1,block_dim=256)
    ctx.enqueue_function[k_dp1](warm,warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=256)
    ctx.enqueue_function[k_dp2](warm,warm,warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=256)
    ctx.enqueue_function[k_dp4](warm,warm,warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=256)
    ctx.enqueue_function[k_dp8](warm,warm,warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=256)
    ctx.enqueue_function[k_dp16](warm,warm,warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=256)
    ctx.enqueue_function[k_dp32](warm,warm,warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=256)
    ctx.enqueue_function[k_dp64](warm,warm,warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=256)
    ctx.enqueue_memset(warm,Int32(0))
    ctx.synchronize()
    # The idle PCIe link runs at gen 1. One untimed copy through separate
    # buffers brings it to full speed, as in a busy diff server.
    var wh=ctx.enqueue_create_host_buffer[DType.int32](8<<20)
    var wd=ctx.enqueue_create_buffer[DType.int32](8<<20)
    ctx.enqueue_copy(dst_buf=wd,src_buf=wh)
    ctx.enqueue_copy(dst_buf=wh,src_buf=wd)
    ctx.synchronize()

    var alloc=Float64(0)
    var upload=Float64(0)
    var download=Float64(0)
    var trace=String(getenv("LCS_TRACE","0"))=="1"
    var noreduce=external_call["lcs_noreduce",Int32]()
    var t0=now()
    var tl=t0
    var o_tab=up1+up2
    var o_keep=o_tab+max(2,slots*2)
    var o_cid=o_keep+max(1,words)
    var o_end=o_cid+max(32,words*32)
    var arena=ctx.enqueue_create_buffer[DType.int32](o_end)
    var d_up1=arena.create_sub_buffer[DType.int32](0,up1)
    var d_back=arena.create_sub_buffer[DType.int32](up1+o_meta3,o_scal-o_meta3)
    var scal=arena.create_sub_buffer[DType.int32](up1+o_scal,8)
    var ids=arena.create_sub_buffer[DType.int32](0,o_owner)
    var owner=arena.create_sub_buffer[DType.int32](o_owner,o_meta-o_owner)
    var meta=arena.create_sub_buffer[DType.int32](o_meta,up1-o_meta)
    var base=arena.create_sub_buffer[DType.int32](up1,o_meta3)
    var meta3=arena.create_sub_buffer[DType.int32](up1+o_meta3,o_pm-o_meta3)
    var pm=arena.create_sub_buffer[DType.int32](up1+o_pm,o_res-o_pm)
    var tab=arena.create_sub_buffer[DType.int32](o_tab,o_keep-o_tab)
    var keep=arena.create_sub_buffer[DType.int32](o_keep,o_cid-o_keep)
    var cid=arena.create_sub_buffer[DType.int32](o_cid,o_end-o_cid)
    var result=arena.create_sub_buffer[DType.int32](up1+o_res,o_scal-o_res)
    ctx.synchronize()
    var t=now()
    alloc+=t-t0
    mark(ctx,trace,"alloc",tl)
    external_call["lcs_plan1",NoneType](h,h_owner.unsafe_ptr(),h_meta.unsafe_ptr())
    mark(ctx,trace,"plan1",tl)
    ctx.enqueue_copy(dst_buf=d_up1,src_buf=h_up1)
    mark(ctx,trace,"up1",tl)
    ctx.synchronize()
    upload+=now()-t
    var rb=(rwords+31)//32
    var cb=(words-rwords+31)//32
    ctx.enqueue_memset(tab,Int32(0))
    mark(ctx,trace,"memset",tl)
    ctx.enqueue_function[k_trim](ids,owner,meta,Int32(rwords),grid_dim=max(1,rb),block_dim=1024)
    mark(ctx,trace,"k_trim",tl)
    ctx.enqueue_function[k_insert](ids,owner,meta,tab,Int32(rwords),grid_dim=max(1,rb),block_dim=1024)
    mark(ctx,trace,"k_insert",tl)
    ctx.enqueue_function[k_keep](ids,owner,meta,tab,keep,Int32(rwords),Int32(words),Int32(1),noreduce,grid_dim=max(1,cb),block_dim=1024)
    mark(ctx,trace,"k_keep cols",tl)
    ctx.enqueue_function[k_keep](ids,owner,meta,tab,keep,Int32(0),Int32(rwords),Int32(0),noreduce,grid_dim=max(1,rb),block_dim=1024)
    mark(ctx,trace,"k_keep rows",tl)
    ctx.enqueue_function[k_bcount](keep,base,Int32(words),Int32(blocks),grid_dim=max(1,(blocks+31)//32),block_dim=1024)
    ctx.enqueue_function[k_scan](base,Int32(blocks),grid_dim=1,block_dim=1024)
    ctx.enqueue_function[k_meta3](keep,base,meta,meta3,pm,scal,Int32(n),Int32(rwords),Int32(words),noreduce,grid_dim=max(1,(n+7)//8),block_dim=256)
    mark(ctx,trace,"plan2 gpu",tl)
    ctx.synchronize()
    t=now()
    ctx.enqueue_copy(dst_buf=h_scal,src_buf=scal)
    ctx.synchronize()
    download+=now()-t
    mark(ctx,trace,"down scal",tl)
    var ecols=Int(h_scal.unsafe_ptr()[0])
    t=now()
    var e=ctx.enqueue_create_buffer[DType.int32](max(32,ecols*32))
    mark(ctx,trace,"alloc e",tl)
    ctx.synchronize()
    alloc+=now()-t
    ctx.enqueue_function[k_pack](ids,keep,base,cid,Int32(words),grid_dim=max(1,blocks),block_dim=1024)
    mark(ctx,trace,"k_pack",tl)
    ctx.enqueue_function[k_trim2](cid,owner,meta,meta3,Int32(rwords),grid_dim=max(1,rb),block_dim=1024)
    mark(ctx,trace,"k_trim2",tl)
    ctx.enqueue_function[k_eq1](cid,owner,meta,meta3,e,pm,Int32(rwords),Int32(words),grid_dim=max(1,(words-rwords+7)//8),block_dim=256)
    mark(ctx,trace,"k_eq1",tl)
    ctx.enqueue_function[k_dp1](meta,meta3,e,pm,result,Int32(n),grid_dim=max(1,(n+7)//8),block_dim=256)
    mark(ctx,trace,"k_dp1",tl)
    ctx.synchronize()
    t=now()
    ctx.enqueue_copy(dst_buf=h_back,src_buf=d_back)
    ctx.synchronize()
    download+=now()-t
    var wide=0
    while True:
        var fail=external_call["lcs_wide_plan_gpu",Int32](h,h_result.unsafe_ptr(),h_meta3.unsafe_ptr())
        if fail==0:
            break
        wide+=Int(fail)
        for k in range(1,7):
            var nc=external_call["lcs_wide_size",Int](h,Int32(k),Int32(0))
            if nc==0:
                continue
            var nt=external_call["lcs_wide_size",Int](h,Int32(k),Int32(1))
            var wcols=external_call["lcs_wide_size",Int](h,Int32(k),Int32(2))
            var R=1<<k
            t=now()
            var h_list=ctx.enqueue_create_host_buffer[DType.int32](nc)
            var h_tasks=ctx.enqueue_create_host_buffer[DType.int32](max(2,nt*2))
            var list=ctx.enqueue_create_buffer[DType.int32](nc)
            var tasks=ctx.enqueue_create_buffer[DType.int32](max(2,nt*2))
            var ew=ctx.enqueue_create_buffer[DType.int32](max(32,wcols*32*R))
            ctx.synchronize()
            alloc+=now()-t
            t=now()
            external_call["lcs_wide_fill",NoneType](h,Int32(k),h_list.unsafe_ptr(),h_tasks.unsafe_ptr(),h_pm.unsafe_ptr())
            ctx.enqueue_copy(dst_buf=list,src_buf=h_list)
            ctx.enqueue_copy(dst_buf=tasks,src_buf=h_tasks)
            ctx.enqueue_copy(dst_buf=pm,src_buf=h_pm)
            ctx.synchronize()
            upload+=now()-t
            ctx.enqueue_function[k_eqw](cid,meta3,ew,pm,tasks,Int32(nt),Int32(R),grid_dim=max(1,(nt*R+7)//8),block_dim=256)
            var grid=(nc+7)//8
            if k==1:
                ctx.enqueue_function[k_dp2](meta,meta3,ew,pm,result,list,Int32(nc),grid_dim=grid,block_dim=256)
            elif k==2:
                ctx.enqueue_function[k_dp4](meta,meta3,ew,pm,result,list,Int32(nc),grid_dim=grid,block_dim=256)
            elif k==3:
                ctx.enqueue_function[k_dp8](meta,meta3,ew,pm,result,list,Int32(nc),grid_dim=grid,block_dim=256)
            elif k==4:
                ctx.enqueue_function[k_dp16](meta,meta3,ew,pm,result,list,Int32(nc),grid_dim=grid,block_dim=256)
            elif k==5:
                ctx.enqueue_function[k_dp32](meta,meta3,ew,pm,result,list,Int32(nc),grid_dim=grid,block_dim=256)
            else:
                ctx.enqueue_function[k_dp64](meta,meta3,ew,pm,result,list,Int32(nc),grid_dim=grid,block_dim=256)
            ctx.synchronize()
        t=now()
        ctx.enqueue_copy(dst_buf=h_result,src_buf=result)
        ctx.synchronize()
        download+=now()-t
    mark(ctx,trace,"wide",tl)
    var total=now()-t0
    external_call["lcs_emit",NoneType](h,h_result.unsafe_ptr())
    var err=open("/dev/stderr","w")
    err.write("ms ",total," alloc ",alloc," upload ",upload," kernel ",total-alloc-upload-download," download ",download,"\n")
    err.write("stage_ms ",stage," wide_runs ",wide," eq_columns ",ecols,"\n")
    err.close()
