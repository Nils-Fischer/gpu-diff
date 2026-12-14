# Latency probe for one bit-parallel LCS column step. Not a test.
# One warp holds a 1024-bit column: one 32-bit word in each lane.
# Variants differ in the carry method and in the source of the Eq word.
from std.sys import argv
from std.time import perf_counter_ns
from std.bit import pop_count
from max.gpu import block_idx, thread_idx, lane_id
from max.gpu.primitives import warp
from max.gpu.primitives.warp import vote
from max.gpu.host import DeviceContext
comptime P = UnsafePointer[Int32, MutAnyOrigin]

@always_inline
def synth(c: Int, lane: Int) -> UInt32:
    var h=UInt32(c)*UInt32(2654435761)
    return (UInt32(1)<<((h>>20)&31)) if Int(h>>27)==lane else UInt32(0)

def fill(e: P, rec: P, cols: Int32):
    var c=Int(block_idx.x)*8+Int(thread_idx.x)//32
    if c>=Int(cols):
        return
    var lane=Int(lane_id())
    e[c*32+lane]=Int32(synth(c,lane))
    if lane<4:
        var h=UInt32(c)*UInt32(2654435761)
        var x=Int32(h>>27)
        if lane==1:
            x=Int32(UInt32(1)<<((h>>20)&31))
        elif lane==2:
            x=-1
        elif lane==3:
            x=0
        rec[c*4+lane]=x

@always_inline
def ballot_step(v: UInt32, eq: UInt32, lane: Int) -> UInt32:
    var sum=v+(v&eq)
    var g=vote[DType.uint32](sum<v)
    var p=vote[DType.uint32](sum==~UInt32(0))
    var cs=(p+(g<<1))^p
    return (sum+((cs>>UInt32(lane))&1))|(v&~eq)

@always_inline
def finish(v: UInt32, result: P):
    var length=warp.sum(Int32(pop_count(~v)))
    if Int(thread_idx.x)==0:
        result[Int(block_idx.x)]=length

# 0: ballot carry, Eq from arithmetic. The bare step.
def k_ballot_reg(e: P, rec: P, result: P, cols: Int32):
    var lane=Int(lane_id())
    var v=~UInt32(0)
    for c in range(Int(cols)):
        v=ballot_step(v,synth(c,lane),lane)
    finish(v,result)

# 1: ballot carry, one coalesced global load in each column.
def k_ballot_load(e: P, rec: P, result: P, cols: Int32):
    var lane=Int(lane_id())
    var v=~UInt32(0)
    for c in range(Int(cols)):
        v=ballot_step(v,UInt32(e[c*32+lane]),lane)
    finish(v,result)

# 2: ballot carry, 32 loads first, then 32 steps in registers.
def k_ballot_batch(e: P, rec: P, result: P, cols: Int32):
    var lane=Int(lane_id())
    var v=~UInt32(0)
    for c0 in range(0,Int(cols),32):
        var q=SIMD[DType.uint32,32](0)
        comptime for k in range(32):
            q[k]=UInt32(e[(c0+k)*32+lane])
        comptime for k in range(32):
            v=ballot_step(v,q[k],lane)
    finish(v,result)

# 3: ballot carry, two broadcast loads (word, mask) in each column.
def k_ballot_rec(e: P, rec: P, result: P, cols: Int32):
    var lane=Int(lane_id())
    var v=~UInt32(0)
    for c in range(Int(cols)):
        var eq=UInt32(rec[c*4+1]) if Int(rec[c*4])==lane else UInt32(0)
        eq|=UInt32(rec[c*4+3]) if Int(rec[c*4+2])==lane else UInt32(0)
        v=ballot_step(v,eq,lane)
    finish(v,result)

@always_inline
def skew_step(v: UInt32, eq: UInt32, cin: UInt32) -> SIMD[DType.uint32,2]:
    var s1=v+(v&eq)
    var s2=s1+cin
    var c1=UInt32(1) if s1<v else UInt32(0)
    var c2=UInt32(1) if s2<s1 else UInt32(0)
    return SIMD[DType.uint32,2](s2|(v&~eq),c1|c2)

# 4: skewed lanes. Lane i is i columns behind; one shuffle hands over the carry.
def k_skew_reg(e: P, rec: P, result: P, cols: Int32):
    var lane=Int(lane_id())
    var m=Int(cols)
    var v=~UInt32(0)
    var cout=UInt32(0)
    for t in range(m+31):
        var c=t-lane
        var cin=warp.shuffle_idx(cout,UInt32((lane+31)&31))
        if lane==0:
            cin=0
        var r=skew_step(v,synth(c,lane),cin)
        if c>=0 and c<m:
            v=r[0]
            cout=r[1]
        else:
            cout=0
    finish(v,result)

# 5: skewed lanes, one global load in each step.
def k_skew_load(e: P, rec: P, result: P, cols: Int32):
    var lane=Int(lane_id())
    var m=Int(cols)
    var v=~UInt32(0)
    var cout=UInt32(0)
    for t in range(m+31):
        var c=t-lane
        var cin=warp.shuffle_idx(cout,UInt32((lane+31)&31))
        if lane==0:
            cin=0
        if c>=0 and c<m:
            var r=skew_step(v,UInt32(e[c*32+lane]),cin)
            v=r[0]
            cout=r[1]
        else:
            cout=0
    finish(v,result)

# 6: skewed lanes, a (word, mask) record of the lane's own column.
def k_skew_rec(e: P, rec: P, result: P, cols: Int32):
    var lane=Int(lane_id())
    var m=Int(cols)
    var v=~UInt32(0)
    var cout=UInt32(0)
    for t in range(m+31):
        var c=t-lane
        var cin=warp.shuffle_idx(cout,UInt32((lane+31)&31))
        if lane==0:
            cin=0
        if c>=0 and c<m:
            var eq=UInt32(rec[c*4+1]) if Int(rec[c*4])==lane else UInt32(0)
            eq|=UInt32(rec[c*4+3]) if Int(rec[c*4+2])==lane else UInt32(0)
            var r=skew_step(v,eq,cin)
            v=r[0]
            cout=r[1]
        else:
            cout=0
    finish(v,result)

# 7: skewed lanes, 8 steps of loads first, then 8 steps in registers.
def k_skew_batch(e: P, rec: P, result: P, cols: Int32):
    var lane=Int(lane_id())
    var m=Int(cols)
    var v=~UInt32(0)
    var cout=UInt32(0)
    for t0 in range(0,m+31,8):
        var q=SIMD[DType.uint32,8](0)
        comptime for k in range(8):
            var c=t0+k-lane
            if c>=0 and c<m:
                q[k]=UInt32(e[c*32+lane])
        comptime for k in range(8):
            var c=t0+k-lane
            var cin=warp.shuffle_idx(cout,UInt32((lane+31)&31))
            if lane==0:
                cin=0
            var r=skew_step(v,q[k],cin)
            if c>=0 and c<m:
                v=r[0]
                cout=r[1]
            else:
                cout=0
    finish(v,result)

# 8: no carry between lanes at all: the floor for one word step.
def k_nocarry(e: P, rec: P, result: P, cols: Int32):
    var lane=Int(lane_id())
    var v=~UInt32(0)
    for c in range(Int(cols)):
        var eq=synth(c,lane)
        v=(v+(v&eq))|(v&~eq)
    finish(v,result)

def main() raises:
    var args=argv()
    var cols=Int(String(args[1]))
    var ctx=DeviceContext()
    _=ctx.compile_function[fill]()
    _=ctx.compile_function[k_ballot_reg]()
    _=ctx.compile_function[k_ballot_load]()
    _=ctx.compile_function[k_ballot_batch]()
    _=ctx.compile_function[k_ballot_rec]()
    _=ctx.compile_function[k_skew_reg]()
    _=ctx.compile_function[k_skew_load]()
    _=ctx.compile_function[k_skew_rec]()
    _=ctx.compile_function[k_skew_batch]()
    _=ctx.compile_function[k_nocarry]()
    var e=ctx.enqueue_create_buffer[DType.int32](cols*32+2048)
    var rec=ctx.enqueue_create_buffer[DType.int32](cols*4+256)
    var result=ctx.enqueue_create_buffer[DType.int32](4096)
    var back=ctx.enqueue_create_host_buffer[DType.int32](4096)
    ctx.enqueue_function[fill](e,rec,Int32(cols),grid_dim=(cols+7)//8,block_dim=256)
    ctx.synchronize()
    print("variant\twarps\tns_per_col\tcells_per_s\tlcs")
    for variant in range(9):
        for load in range(3):
            # 1 warp alone; 288 warps; 2304 warps (all 72 SMs full).
            var grid=1 if load==0 else 288
            var block=32 if load<2 else 256
            var warps=grid*block//32
            var best=Float64(1e30)
            for rep in range(4):
                var t0=perf_counter_ns()
                if variant==0:
                    ctx.enqueue_function[k_ballot_reg](e,rec,result,Int32(cols),grid_dim=grid,block_dim=block)
                elif variant==1:
                    ctx.enqueue_function[k_ballot_load](e,rec,result,Int32(cols),grid_dim=grid,block_dim=block)
                elif variant==2:
                    ctx.enqueue_function[k_ballot_batch](e,rec,result,Int32(cols),grid_dim=grid,block_dim=block)
                elif variant==3:
                    ctx.enqueue_function[k_ballot_rec](e,rec,result,Int32(cols),grid_dim=grid,block_dim=block)
                elif variant==4:
                    ctx.enqueue_function[k_skew_reg](e,rec,result,Int32(cols),grid_dim=grid,block_dim=block)
                elif variant==5:
                    ctx.enqueue_function[k_skew_load](e,rec,result,Int32(cols),grid_dim=grid,block_dim=block)
                elif variant==6:
                    ctx.enqueue_function[k_skew_rec](e,rec,result,Int32(cols),grid_dim=grid,block_dim=block)
                elif variant==7:
                    ctx.enqueue_function[k_skew_batch](e,rec,result,Int32(cols),grid_dim=grid,block_dim=block)
                else:
                    ctx.enqueue_function[k_nocarry](e,rec,result,Int32(cols),grid_dim=grid,block_dim=block)
                ctx.synchronize()
                var dt=Float64(perf_counter_ns()-t0)
                if rep>0 and dt<best:
                    best=dt
            ctx.enqueue_copy(dst_buf=back,src_buf=result)
            ctx.synchronize()
            var ns=best/Float64(cols)
            print(variant,"\t",warps,"\t",ns,"\t",Float64(warps)*1024.0*1e9/ns,"\t",back.unsafe_ptr()[0])
