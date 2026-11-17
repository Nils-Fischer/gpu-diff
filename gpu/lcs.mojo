# Full-table Crochemore LCS. One warp per case, state in registers.
# Each lane owns one word in each 1024-line stripe. Ballots solve carry.
from std.sys import argv
from std.os import getenv
from std.time import perf_counter_ns
from std.ffi import external_call
from std.bit import pop_count
from std.atomic import Atomic
from max.gpu import block_idx, thread_idx, lane_id
from max.gpu.sync import syncwarp
from max.gpu.primitives import warp
from max.gpu.primitives.warp import vote
from max.gpu.host import DeviceContext
comptime P = UnsafePointer[Int32, MutAnyOrigin]

@always_inline
def slot_for(key: UInt32) -> Int:
    return Int((key * UInt32(2654435761)) & 63)

def masks(ids: P, meta: P, keys: P, bits: P, count: Int32):
    var c=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if c>=Int(count):
        return
    var lane=Int(lane_id())
    var a=Int(meta[c*8])
    var n=Int(meta[c*8+2])
    var words=Int(meta[c*8+4])
    var base=Int(meta[c*8+5])
    var fb=Int(meta[c*8+6])
    var fm=UInt32(meta[c*8+7])
    for s in range(lane,Int(fm+1)//32,32):
        bits[fb+s]=0
    syncwarp()
    for w in range(lane,words,32):
        var t=base+w*64
        for s in range(64):
            keys[t+s]=0
            bits[t+s]=0
        for i in range(w*32,min(n,w*32+32)):
            var key=ids[a+i]
            var bit=(UInt32(key)*UInt32(2654435761))&fm
            var bp=bits+fb+Int(bit>>5)
            var bm=Int32(UInt32(1)<<(bit&31))
            var expected=Atomic.load(bp)
            while (expected&bm)==0:
                if Atomic.compare_exchange(bp,expected,expected|bm):
                    break
            var s=slot_for(UInt32(key))
            while keys[t+s]!=0 and keys[t+s]!=key:
                s=(s+1)&63
            keys[t+s]=key
            bits[t+s]=Int32(UInt32(bits[t+s]) | (UInt32(1)<<UInt32(i&31)))

@always_inline
def solve[R: Int](ids: P, meta: P, keys: P, bits: P, result: P, c: Int):
    var lane=Int(lane_id())
    var n=Int(meta[c*8+2])
    var m=Int(meta[c*8+3])
    var words=Int(meta[c*8+4])
    var base=Int(meta[c*8+5])
    var b=Int(meta[c*8+1])
    var fb=Int(meta[c*8+6])
    var fm=UInt32(meta[c*8+7])
    var v=SIMD[DType.uint32,R](~UInt32(0))
    for j in range(m):
        var key=ids[b+j]
        var bit=(UInt32(key)*UInt32(2654435761))&fm
        if (UInt32(bits[fb+Int(bit>>5)])&(UInt32(1)<<(bit&31)))==0:
            continue
        var carry=UInt32(0)
        comptime for r in range(R):
            var w=r*32+lane
            var eq=UInt32(0)
            if w<words:
                var t=base+w*64
                var s=slot_for(UInt32(key))
                while keys[t+s]!=0 and keys[t+s]!=key:
                    s=(s+1)&63
                if keys[t+s]==key:
                    eq=UInt32(bits[t+s])
            var old=v[r]
            var sum=old+(old&eq)
            var g=vote[DType.uint32](sum<old)
            var p=vote[DType.uint32](sum==~UInt32(0))
            var cs=(p+(g<<1)+carry)^p
            v[r]=(sum+((cs>>UInt32(lane))&1))|(old&~eq)
            carry=(g>>31)|((p>>31)&(cs>>31))
    var length=Int32(0)
    comptime for r in range(R):
        var w=r*32+lane
        var valid=max(0,min(32,n-w*32))
        var mask=~UInt32(0) if valid==32 else (UInt32(1)<<UInt32(valid))-1
        length+=Int32(pop_count(~v[r]&mask))
    length=warp.sum(length)
    if lane==0:
        result[c]=length

def lcs(ids: P, meta: P, keys: P, bits: P, result: P, count: Int32):
    var c=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if c>=Int(count):
        return
    var words=Int(meta[c*8+4])
    if words<=32:
        solve[1](ids,meta,keys,bits,result,c)
    elif words<=64:
        solve[2](ids,meta,keys,bits,result,c)
    elif words<=128:
        solve[4](ids,meta,keys,bits,result,c)
    elif words<=256:
        solve[8](ids,meta,keys,bits,result,c)
    elif words<=512:
        solve[16](ids,meta,keys,bits,result,c)
    elif words<=1024:
        solve[32](ids,meta,keys,bits,result,c)
    else:
        solve[64](ids,meta,keys,bits,result,c)

# Shared-memory carry pipeline: neighbouring warps work on different columns.
from std.memory import stack_allocation
from std.atomic import Ordering
from max.gpu.memory import AddressSpace
from max.gpu.sync import barrier
comptime SP=UnsafePointer[Int32,MutAnyOrigin,address_space=AddressSpace.SHARED]

@always_inline
def pipe_solve[R: Int](ids: P,meta: P,keys: P,bits: P,c: Int,mail: SP,progress: SP,partial: SP):
    var wi=Int(thread_idx.x)//32
    var lane=Int(lane_id())
    var n=Int(meta[c*8+2])
    var m=Int(meta[c*8+3])
    var words=Int(meta[c*8+4])
    var nw=(words+R*32-1)//(R*32)
    if wi>=nw:
        return
    var base=Int(meta[c*8+5])
    var b=Int(meta[c*8+1])
    var fb=Int(meta[c*8+6])
    var fm=UInt32(meta[c*8+7])
    var v=SIMD[DType.uint32,R](~UInt32(0))
    for j in range(m):
        var key=ids[b+j]
        var bit=(UInt32(key)*UInt32(2654435761))&fm
        if (UInt32(bits[fb+Int(bit>>5)])&(UInt32(1)<<(bit&31)))==0:
            if lane==0:
                Atomic.store[ordering=Ordering.RELAXED](progress+wi,Int32(j+1))
            continue
        var carry=UInt32(0)
        if wi>0:
            var p=mail+(wi-1)*64+(j&63)
            var tag=Int32(0)
            while True:
                if lane==0:
                    tag=Atomic.load[ordering=Ordering.RELAXED](p)
                tag=warp.shuffle_idx(tag,0)
                if Int(tag>>1)==j+1:
                    break
            carry=UInt32(tag&1)
        comptime for r in range(R):
            var w=(wi*R+r)*32+lane
            var eq=UInt32(0)
            if w<words:
                var t=base+w*64
                var s=slot_for(UInt32(key))
                while keys[t+s]!=0 and keys[t+s]!=key:
                    s=(s+1)&63
                if keys[t+s]==key:
                    eq=UInt32(bits[t+s])
            var old=v[r]
            var sum=old+(old&eq)
            var g=vote[DType.uint32](sum<old)
            var p=vote[DType.uint32](sum==~UInt32(0))
            var cs=(p+(g<<1)+carry)^p
            v[r]=(sum+((cs>>UInt32(lane))&1))|(old&~eq)
            carry=(g>>31)|((p>>31)&(cs>>31))
        if wi+1<nw:
            if lane==0:
                while Int(Atomic.load[ordering=Ordering.RELAXED](progress+wi+1))<j-63:
                    pass
                Atomic.store[ordering=Ordering.RELAXED](mail+wi*64+(j&63),Int32((j+1)*2)+Int32(carry))
            syncwarp()
        if lane==0:
            Atomic.store[ordering=Ordering.RELAXED](progress+wi,Int32(j+1))
    var length=Int32(0)
    comptime for r in range(R):
        var w=(wi*R+r)*32+lane
        var valid=max(0,min(32,n-w*32))
        var mask=~UInt32(0) if valid==32 else (UInt32(1)<<UInt32(valid))-1
        length+=Int32(pop_count(~v[r]&mask))
    length=warp.sum(length)
    if lane==0:
        partial[wi]=length

def pipeline(ids: P,meta: P,keys: P,bits: P,result: P,count: Int32,only_missing: Int32):
    var c=Int(block_idx.x)
    if c>=Int(count):
        return
    var words=Int(meta[c*8+4])
    if words<=32 or (only_missing!=0 and result[c]>=0):
        return
    var mail=stack_allocation[512,Int32,address_space=AddressSpace.SHARED]().unsafe_origin_cast[MutAnyOrigin]()
    var progress=stack_allocation[8,Int32,address_space=AddressSpace.SHARED]().unsafe_origin_cast[MutAnyOrigin]()
    var partial=stack_allocation[8,Int32,address_space=AddressSpace.SHARED]().unsafe_origin_cast[MutAnyOrigin]()
    var t=Int(thread_idx.x)
    for i in range(t,512,256):
        mail[i]=0
    if t<8:
        progress[t]=0
        partial[t]=0
    barrier()
    if words<=256:
        pipe_solve[1](ids,meta,keys,bits,c,mail,progress,partial)
    elif words<=512:
        pipe_solve[2](ids,meta,keys,bits,c,mail,progress,partial)
    elif words<=1024:
        pipe_solve[4](ids,meta,keys,bits,c,mail,progress,partial)
    else:
        pipe_solve[8](ids,meta,keys,bits,c,mail,progress,partial)
    barrier()
    if t<32:
        var length=partial[t] if t<8 else Int32(0)
        length=warp.sum(length)
        if t==0:
            result[c]=length

@always_inline
def band_solve[R: Int](ids: P, meta: P, keys: P, bits: P, result: P, c: Int):
    var lane=Int(lane_id())
    var n=Int(meta[c*8+2])
    var m=Int(meta[c*8+3])
    var words=Int(meta[c*8+4])
    var base=Int(meta[c*8+5])
    var b=Int(meta[c*8+1])
    var fb=Int(meta[c*8+6])
    var fm=UInt32(meta[c*8+7])
    var radius=max(32,m-n)
    if radius>=n//2:
        radius=n+m
    while True:
        var v=SIMD[DType.uint32,R](~UInt32(0))
        for j in range(m):
            var key=ids[b+j]
            var bit=(UInt32(key)*UInt32(2654435761))&fm
            if (UInt32(bits[fb+Int(bit>>5)])&(UInt32(1)<<(bit&31)))==0:
                continue
            var carry=UInt32(0)
            comptime for r in range(R):
                if r*1024>j+radius or (r+1)*1024<=j-radius:
                    continue
                var w=r*32+lane
                var eq=UInt32(0)
                if w<words:
                    var t=base+w*64
                    var s=slot_for(UInt32(key))
                    while keys[t+s]!=0 and keys[t+s]!=key:
                        s=(s+1)&63
                    if keys[t+s]==key:
                        eq=UInt32(bits[t+s])
                var lo=max(0,j-radius-w*32)
                var hi=min(32,j+radius-w*32+1)
                if lo>=32 or hi<=0:
                    eq=0
                else:
                    var lm=~UInt32(0)<<UInt32(lo)
                    var hm=~UInt32(0) if hi==32 else (UInt32(1)<<UInt32(hi))-1
                    eq &= lm&hm
                var old=v[r]
                var sum=old+(old&eq)
                var g=vote[DType.uint32](sum<old)
                var p=vote[DType.uint32](sum==~UInt32(0))
                var cs=(p+(g<<1)+carry)^p
                v[r]=(sum+((cs>>UInt32(lane))&1))|(old&~eq)
                carry=(g>>31)|((p>>31)&(cs>>31))
        var length=Int32(0)
        comptime for r in range(R):
            var w=r*32+lane
            var valid=max(0,min(32,n-w*32))
            var mask=~UInt32(0) if valid==32 else (UInt32(1)<<UInt32(valid))-1
            length+=Int32(pop_count(~v[r]&mask))
        length=warp.sum(length)
        if n+m-2*Int(length)<=radius or radius>=n+m:
            if lane==0:
                result[c]=length
            return
        radius*=2
        if radius>=n//2:
            radius=n+m

def band_lcs(ids: P, meta: P, keys: P, bits: P, result: P, count: Int32):
    var c=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if c>=Int(count):
        return
    var words=Int(meta[c*8+4])
    if words<=32:
        band_solve[1](ids,meta,keys,bits,result,c)
    elif words<=64:
        band_solve[2](ids,meta,keys,bits,result,c)
    elif words<=128:
        band_solve[4](ids,meta,keys,bits,result,c)
    elif words<=256:
        band_solve[8](ids,meta,keys,bits,result,c)
    elif words<=512:
        band_solve[16](ids,meta,keys,bits,result,c)
    elif words<=1024:
        band_solve[32](ids,meta,keys,bits,result,c)
    else:
        band_solve[64](ids,meta,keys,bits,result,c)

def small_lcs(ids: P,meta: P,keys: P,bits: P,result: P,count: Int32,only_missing: Int32):
    var c=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if c<Int(count) and meta[c*8+4]<=32 and (only_missing==0 or result[c]<0):
        solve[1](ids,meta,keys,bits,result,c)

# A 1024-bit rolling band. Bits below the window are frozen; bits above
# it are still 1. Save the zero count of each word that leaves the window.
# D <= radius certifies exactness. Otherwise widen, then use the full table.
def rolling(ids: P,meta: P,keys: P,bits: P,result: P,count: Int32):
    var c=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if c>=Int(count):
        return
    var lane=Int(lane_id())
    if lane==0:
        result[c]=-1
    var n=Int(meta[c*8+2])
    var m=Int(meta[c*8+3])
    if n<128 or m-n>256:
        return
    var words=Int(meta[c*8+4])
    var base=Int(meta[c*8+5])
    var b=Int(meta[c*8+1])
    var fb=Int(meta[c*8+6])
    var fm=UInt32(meta[c*8+7])
    var radius=max(32,m-n)
    while radius<=256:
        var v=~UInt32(0)
        var low=0
        var prefix=Int32(0)
        for j in range(m):
            var newlow=max(0,j-radius)//32
            if newlow>low:
                prefix+=warp.shuffle_idx(Int32(pop_count(~v)),0)
                var shifted=warp.shuffle_idx(v,UInt32((lane+1)&31))
                v=shifted if lane<31 else ~UInt32(0)
                low=newlow
            var key=ids[b+j]
            var bit=(UInt32(key)*UInt32(2654435761))&fm
            if (UInt32(bits[fb+Int(bit>>5)])&(UInt32(1)<<(bit&31)))==0:
                continue
            var w=low+lane
            var eq=UInt32(0)
            if w<words and w*32<=j+radius and w*32+31>=j-radius:
                var t=base+w*64
                var s=slot_for(UInt32(key))
                while keys[t+s]!=0 and keys[t+s]!=key:
                    s=(s+1)&63
                if keys[t+s]==key:
                    eq=UInt32(bits[t+s])
                var lo=max(0,j-radius-w*32)
                var hi=min(32,j+radius-w*32+1)
                var lm=~UInt32(0)<<UInt32(lo)
                var hm=~UInt32(0) if hi==32 else (UInt32(1)<<UInt32(hi))-1
                eq &= lm&hm
            var sum=v+(v&eq)
            var g=vote[DType.uint32](sum<v)
            var p=vote[DType.uint32](sum==~UInt32(0))
            var cs=(p+(g<<1))^p
            v=(sum+((cs>>UInt32(lane))&1))|(v&~eq)
        var valid=max(0,min(32,n-(low+lane)*32))
        var mask=~UInt32(0) if valid==32 else (UInt32(1)<<UInt32(valid))-1
        var length=prefix+warp.sum(Int32(pop_count(~v&mask)))
        if n+m-2*Int(length)<=radius:
            if lane==0:
                result[c]=length
            return
        radius*=2

def main() raises:
    var args=argv()
    var path=String(args[1])
    var h=external_call["lcs_load",UnsafePointer[UInt8,MutUntrackedOrigin]](path.unsafe_ptr())
    var n=external_call["lcs_size",Int](h,Int32(0))
    var nl=external_call["lcs_size",Int](h,Int32(1))
    var ns=external_call["lcs_size",Int](h,Int32(2))
    var ip=external_call["lcs_data",UnsafePointer[Int32,MutUntrackedOrigin]](h,Int32(0))
    var mp=external_call["lcs_data",UnsafePointer[Int32,MutUntrackedOrigin]](h,Int32(1))
    var ctx=DeviceContext()
    _=ctx.compile_function[masks]()
    var mode=String(getenv("LCS_MODE","rolling"))
    if mode=="rolling":
        _=ctx.compile_function[rolling]()
        _=ctx.compile_function[pipeline]()
        _=ctx.compile_function[small_lcs]()
    elif mode=="band":
        _=ctx.compile_function[band_lcs]()
    elif mode=="pipeline":
        _=ctx.compile_function[pipeline]()
        _=ctx.compile_function[small_lcs]()
    elif mode=="warp":
        _=ctx.compile_function[lcs]()
    else:
        raise Error("LCS_MODE must be warp, pipeline, band or rolling")
    # Context and kernel compilation excluded. All algorithm buffers timed.
    ctx.synchronize()
    var hi=ctx.enqueue_create_host_buffer[DType.int32](max(1,nl))
    var hm=ctx.enqueue_create_host_buffer[DType.int32](max(8,n*8))
    var back=ctx.enqueue_create_host_buffer[DType.int32](max(1,n))
    # Load the compiled GPU modules before timing, using no input cases.
    var warm=ctx.enqueue_create_buffer[DType.int32](8)
    ctx.enqueue_function[masks](warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=256)
    if mode=="rolling":
        ctx.enqueue_function[rolling](warm,warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=256)
        ctx.enqueue_function[pipeline](warm,warm,warm,warm,warm,Int32(0),Int32(0),grid_dim=1,block_dim=256)
        ctx.enqueue_function[small_lcs](warm,warm,warm,warm,warm,Int32(0),Int32(0),grid_dim=1,block_dim=256)
    elif mode=="band":
        ctx.enqueue_function[band_lcs](warm,warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=256)
    elif mode=="pipeline":
        ctx.enqueue_function[pipeline](warm,warm,warm,warm,warm,Int32(0),Int32(0),grid_dim=1,block_dim=256)
        ctx.enqueue_function[small_lcs](warm,warm,warm,warm,warm,Int32(0),Int32(0),grid_dim=1,block_dim=256)
    else:
        ctx.enqueue_function[lcs](warm,warm,warm,warm,warm,Int32(0),grid_dim=1,block_dim=256)
    ctx.synchronize()
    var t0=perf_counter_ns()
    var di=ctx.enqueue_create_buffer[DType.int32](max(1,nl))
    var dm=ctx.enqueue_create_buffer[DType.int32](max(8,n*8))
    var keys=ctx.enqueue_create_buffer[DType.int32](max(1,ns))
    var bits=ctx.enqueue_create_buffer[DType.int32](max(1,ns))
    var result=ctx.enqueue_create_buffer[DType.int32](max(1,n))
    ctx.synchronize()
    var t1=perf_counter_ns()
    for i in range(nl):
        hi.unsafe_ptr()[i]=ip[i]
    for i in range(n*8):
        hm.unsafe_ptr()[i]=mp[i]
    ctx.enqueue_copy(dst_buf=di,src_buf=hi)
    ctx.enqueue_copy(dst_buf=dm,src_buf=hm)
    ctx.synchronize()
    var t2=perf_counter_ns()
    ctx.enqueue_function[masks](di,dm,keys,bits,Int32(n),grid_dim=(n+7)//8,block_dim=256)
    if mode=="rolling":
        ctx.enqueue_function[rolling](di,dm,keys,bits,result,Int32(n),grid_dim=(n+7)//8,block_dim=256)
        ctx.enqueue_function[small_lcs](di,dm,keys,bits,result,Int32(n),Int32(1),grid_dim=(n+7)//8,block_dim=256)
        ctx.enqueue_function[pipeline](di,dm,keys,bits,result,Int32(n),Int32(1),grid_dim=n,block_dim=256)
    elif mode=="band":
        ctx.enqueue_function[band_lcs](di,dm,keys,bits,result,Int32(n),grid_dim=(n+7)//8,block_dim=256)
    elif mode=="pipeline":
        ctx.enqueue_function[small_lcs](di,dm,keys,bits,result,Int32(n),Int32(0),grid_dim=(n+7)//8,block_dim=256)
        ctx.enqueue_function[pipeline](di,dm,keys,bits,result,Int32(n),Int32(0),grid_dim=n,block_dim=256)
    else:
        ctx.enqueue_function[lcs](di,dm,keys,bits,result,Int32(n),grid_dim=(n+7)//8,block_dim=256)
    ctx.synchronize()
    var t3=perf_counter_ns()
    ctx.enqueue_copy(dst_buf=back,src_buf=result)
    ctx.synchronize()
    var t4=perf_counter_ns()
    external_call["lcs_emit",NoneType](h,back.unsafe_ptr())
    var err=open("/dev/stderr","w")
    err.write("ms ",Float64(t4-t0)/1e6," alloc ",Float64(t1-t0)/1e6," upload ",Float64(t2-t1)/1e6," kernel ",Float64(t3-t2)/1e6," download ",Float64(t4-t3)/1e6,"\n")
    err.write("gpu_cases ",n," of ",n,"\n")
    err.close()
    external_call["lcs_release",NoneType](h)
