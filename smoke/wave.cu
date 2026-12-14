// Smoke test: one block runs `rounds` Myers-like rounds over W diagonals.
// Each thread is a diagonal: x = max(left + 1, right), then a snake over
// line ids in global memory (at most 64 steps), stored in shared memory.
// Per round: a block barrier, a warp max, a warp vote, a block max.
// Prints a checksum of all blocks and the kernel time. smoke/wave.mojo is
// the same program; the checksums must agree.
//
//   nvcc -O3 -arch=sm_75 smoke/wave.cu -o wave && ./wave
#include <cstdio>
#include <cstdint>
#include <chrono>

#define W 256
#define N (1 << 22)
#define BLOCKS 288
#define ROUNDS 4096
#define ALPHA 4

__global__ void wave(const uint32_t *a, const uint32_t *b, uint32_t *out) {
  __shared__ uint32_t v[2][W + 2];
  __shared__ uint32_t wmax[W / 32];
  __shared__ uint32_t wcnt[W / 32];
  int k = threadIdx.x, lane = k % 32, wid = k / 32;
  uint32_t o = 128 + (blockIdx.x * 4099u) % (N / 2);
  v[0][k + 1] = 0;
  if (k == 0) { v[0][0] = 0; v[0][W + 1] = 0; v[1][0] = 0; v[1][W + 1] = 0; }
  __syncthreads();
  uint32_t acc = 0;
  int cur = 0;
  for (int r = 0; r < ROUNDS; r++) {
    uint32_t x = max(v[cur][k] + 1, v[cur][k + 2]);
    uint32_t xi = o + x, yi = o + x + k - W / 2;
    for (int s = 0; s < 64 && xi < N && yi < N && a[xi] == b[yi]; s++) { xi++; yi++; x++; }
    v[1 - cur][k + 1] = x;
    uint32_t m = x;
    for (int d = 16; d > 0; d /= 2) m = max(m, __shfl_down_sync(0xffffffffu, m, d));
    uint32_t c = __popc(__ballot_sync(0xffffffffu, x > (uint32_t)r));
    if (lane == 0) { wmax[wid] = m; wcnt[wid] = c; }
    __syncthreads();
    if (k == 0) {
      uint32_t bm = 0, bc = 0;
      for (int w = 0; w < W / 32; w++) { bm = max(bm, wmax[w]); bc += wcnt[w]; }
      acc = acc * 31u + bm + bc;
    }
    cur = 1 - cur;
    __syncthreads();
  }
  if (k == 0) out[blockIdx.x] = acc;
}

static uint32_t rng = 12345;
static uint32_t next() { rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5; return rng; }

int main() {
  uint32_t *ha = new uint32_t[N], *hb = new uint32_t[N], hout[BLOCKS];
  for (int i = 0; i < N; i++) ha[i] = next() % ALPHA;
  for (int i = 0; i < N; i++) hb[i] = next() % ALPHA;
  uint32_t *a, *b, *out;
  cudaMalloc(&a, N * 4); cudaMalloc(&b, N * 4); cudaMalloc(&out, BLOCKS * 4);
  cudaMemcpy(a, ha, N * 4, cudaMemcpyHostToDevice);
  cudaMemcpy(b, hb, N * 4, cudaMemcpyHostToDevice);
  wave<<<BLOCKS, W>>>(a, b, out);
  cudaDeviceSynchronize();
  const int reps = 10;
  auto t0 = std::chrono::steady_clock::now();
  for (int i = 0; i < reps; i++) wave<<<BLOCKS, W>>>(a, b, out);
  cudaDeviceSynchronize();
  auto t1 = std::chrono::steady_clock::now();
  cudaMemcpy(hout, out, BLOCKS * 4, cudaMemcpyDeviceToHost);
  uint64_t sum = 0;
  for (int i = 0; i < BLOCKS; i++) sum = sum * 1000003u + hout[i];
  double ms = std::chrono::duration<double, std::milli>(t1 - t0).count() / reps;
  printf("cuda checksum %llu kernel_ms %.3f err %s\n", (unsigned long long)sum, ms,
         cudaGetErrorString(cudaGetLastError()));
  return 0;
}
