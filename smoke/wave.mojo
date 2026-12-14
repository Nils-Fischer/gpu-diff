# Smoke test: the same program as smoke/wave.cu, in Mojo.
#   mojo build smoke/wave.mojo -o wave_mojo && ./wave_mojo
from std.time import perf_counter_ns
from std.memory import stack_allocation
from std.bit import pop_count
from max.gpu import WARP_SIZE, block_idx, thread_idx
from max.gpu.sync import barrier
from max.gpu.memory import AddressSpace
from max.gpu.primitives import warp
from max.gpu.host import DeviceContext

comptime W = 256
comptime N = 1 << 22
comptime BLOCKS = 288
comptime ROUNDS = 4096
comptime ALPHA = 4
# A warp vote gives one bit per lane: 64 lanes on AMD CDNA, 32 elsewhere.
comptime MASK = DType.uint64 if WARP_SIZE == 64 else DType.uint32


def wave(
    a: UnsafePointer[UInt32, MutAnyOrigin],
    b: UnsafePointer[UInt32, MutAnyOrigin],
    res: UnsafePointer[UInt32, MutAnyOrigin],
):
    var v0 = stack_allocation[W + 2, UInt32, address_space=AddressSpace.SHARED]()
    var v1 = stack_allocation[W + 2, UInt32, address_space=AddressSpace.SHARED]()
    var wmax = stack_allocation[W // WARP_SIZE, UInt32, address_space=AddressSpace.SHARED]()
    var wcnt = stack_allocation[W // WARP_SIZE, UInt32, address_space=AddressSpace.SHARED]()
    var k = Int(thread_idx.x)
    var lane = k % WARP_SIZE
    var wid = k // WARP_SIZE
    var o = UInt32(128) + (UInt32(block_idx.x) * 4099) % (N // 2)
    v0[k + 1] = 0
    if k == 0:
        v0[0] = 0
        v0[W + 1] = 0
        v1[0] = 0
        v1[W + 1] = 0
    barrier()
    var acc: UInt32 = 0
    var cur = v0
    var nxt = v1
    for r in range(ROUNDS):
        var x = max(cur[k] + 1, cur[k + 2])
        var xi = o + x
        var yi = o + x + UInt32(k) - W // 2
        var s = 0
        while s < 64 and xi < N and yi < N and a[Int(xi)] == b[Int(yi)]:
            xi += 1
            yi += 1
            x += 1
            s += 1
        nxt[k + 1] = x
        var m = warp.max(x)
        var c = pop_count(warp.vote[MASK](x > UInt32(r)))
        if lane == 0:
            wmax[wid] = m
            wcnt[wid] = UInt32(c)
        barrier()
        if k == 0:
            var bm: UInt32 = 0
            var bc: UInt32 = 0
            for w in range(W // WARP_SIZE):
                bm = max(bm, wmax[w])
                bc += wcnt[w]
            acc = acc * 31 + bm + bc
        var t = cur
        cur = nxt
        nxt = t
        barrier()
    if k == 0:
        res[Int(block_idx.x)] = acc


def main() raises:
    var ctx = DeviceContext()
    var ha = ctx.enqueue_create_host_buffer[DType.uint32](N)
    var hb = ctx.enqueue_create_host_buffer[DType.uint32](N)
    var hout = ctx.enqueue_create_host_buffer[DType.uint32](BLOCKS)
    ctx.synchronize()
    var rng: UInt32 = 12345
    for i in range(N):
        rng ^= rng << 13
        rng ^= rng >> 17
        rng ^= rng << 5
        ha[i] = rng % ALPHA
    for i in range(N):
        rng ^= rng << 13
        rng ^= rng >> 17
        rng ^= rng << 5
        hb[i] = rng % ALPHA
    var a = ctx.enqueue_create_buffer[DType.uint32](N)
    var b = ctx.enqueue_create_buffer[DType.uint32](N)
    var dres = ctx.enqueue_create_buffer[DType.uint32](BLOCKS)
    ctx.enqueue_copy(dst_buf=a, src_buf=ha)
    ctx.enqueue_copy(dst_buf=b, src_buf=hb)
    var k = ctx.compile_function[wave]()
    ctx.enqueue_function(k, a, b, dres, grid_dim=BLOCKS, block_dim=W)
    ctx.synchronize()
    comptime reps = 10
    var t0 = perf_counter_ns()
    for _ in range(reps):
        ctx.enqueue_function(k, a, b, dres, grid_dim=BLOCKS, block_dim=W)
    ctx.synchronize()
    var t1 = perf_counter_ns()
    ctx.enqueue_copy(dst_buf=hout, src_buf=dres)
    ctx.synchronize()
    var sum: UInt64 = 0
    for i in range(BLOCKS):
        sum = sum * 1000003 + UInt64(hout[i])
    print("mojo checksum", sum, "kernel_ms", Float64(t1 - t0) / 1e6 / reps)
