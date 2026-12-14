// GPU line diff: minimal edit script of many file pairs at once.
//
//   gpudiff [--myers] [--check] [--script FILE] [--noreduce] [--cold]
//           [--streams S] [--chunks C] [--trace] CASES
//
// Pipeline (per group of cases, on its own stream, so the upload of the next
// group overlaps the kernels of this one):
//   1. k_reduce  one block per case: trim the common ends, drop the lines of
//                one side only (hash table), pack with a block scan, trim again.
//   2. k_eq      one warp per 32 columns: the Eq bit masks of the band.
//   3. k_dp      one warp per case: the bit-parallel LCS DP (Crochemore et
//                al.), lanes skewed in time, the carry passed by one shuffle
//                per step. Stores V of every column for the traceback.
//   4. k_trace   one warp per case: walks back from the end, marks the
//                matched lines unchanged. A warp vote takes up to 32
//                diagonal or left steps at once; one V word gives a run of
//                removed rows.
// With --myers, steps 2-4 are replaced by
//   2'. k_myers  one warp per case: Myers' algorithm in linear space (git's
//                xdl_recs_cmp / xdl_split, minimal mode), the diagonals of
//                each round spread over the 32 lanes (core.h, myers_warp).
// Then the marks go back to the host. Cases whose band was too narrow run
// again with R words per lane (R = 2 .. 64), all of one round together.
//
// Output: one changed-line count per case (as gpu/lcs-oracle.c, so `cmp`
// checks it), the hunks with --script, and a validity check with --check.
// The timer starts with the parsed ids in pinned memory and the GPU context
// ready; it includes device allocation, all copies, kernels and host steps.
#include <cuda_profiler_api.h>
#include <cuda_runtime.h>
#include "host.h"

using namespace gd;

#define CK(x)                                                                    \
  do {                                                                           \
    cudaError_t err_ = (x);                                                      \
    if (err_ != cudaSuccess) {                                                   \
      fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(err_)); \
      exit(1);                                                                   \
    }                                                                            \
  } while (0)

// Per case, in work order (k): where its data is.
struct Geo { long off, hoff; int N, M, cap, c; };
// One DP job: case k with R words per lane, its Eq/V area at eoff.
struct Item { int k, R; long eoff; };
// One Eq job: 32 columns from c0 of item `item`, window slots r*32 .. r*32+31.
struct Task { int item, c0, r, pad; };

// ---------------------------------------------------------------- k_reduce

// Exclusive block scan of one flag per thread. Returns the rank of the
// thread; *total gets the number of flags.
__device__ int block_scan(int flag, int *total) {
  __shared__ int warp_sum[32];
  int lane = threadIdx.x & 31, wid = threadIdx.x >> 5, nwarps = blockDim.x >> 5;
  unsigned ball = __ballot_sync(~0u, flag);
  int rank = __popc(ball & ((1u << lane) - 1));
  if (lane == 0) warp_sum[wid] = __popc(ball);
  __syncthreads();
  if (wid == 0) {
    int x = lane < nwarps ? warp_sum[lane] : 0;
    for (int d = 1; d < 32; d <<= 1) {
      int y = __shfl_up_sync(~0u, x, d);
      if (lane >= d) x += y;
    }
    if (lane < nwarps) warp_sum[lane] = x;  // inclusive
  }
  __syncthreads();
  int before = wid > 0 ? warp_sum[wid - 1] : 0;
  *total = warp_sum[nwarps - 1];
  __syncthreads();
  return before + rank;
}

// Common prefix and suffix of x[0..n) and y[0..m). p, s: shared.
__device__ void trim(const int32_t *x, int n, const int32_t *y, int m, int *p, int *s,
                     bool off) {
  int mn = min(n, m);
  if (threadIdx.x == 0) { *p = off ? 0 : mn; *s = off ? 0 : mn; }
  __syncthreads();
  if (!off)
    for (int i = threadIdx.x; i < mn; i += blockDim.x) {
      if (i < *p && x[i] != y[i]) atomicMin(p, i);
      if (i < *s && x[n - 1 - i] != y[m - 1 - i]) atomicMin(s, i);
    }
  __syncthreads();
}

__device__ void tab_insert(int2 *t, int cap, int32_t key) {
  int s = slot_of(key, cap);
  for (;;) {
    int prev = atomicCAS(&t[s].x, 0, key);
    if (prev == 0 || prev == key) return;
    s = s + 1 == cap ? 0 : s + 1;
  }
}

// The slot of key, or -1.
__device__ int tab_find(const int2 *t, int cap, int32_t key) {
  int s = slot_of(key, cap);
  for (;;) {
    int cur = t[s].x;
    if (cur == key) return s;
    if (cur == 0) return -1;
    s = s + 1 == cap ? 0 : s + 1;
  }
}

__global__ void k_reduce(const int32_t *ids, int32_t *cid, int32_t *cpos, uint8_t *marks,
                         int2 *tab, const Geo *geo, int *meta, int k0, int noreduce) {
  __shared__ int sp, ss;
  int k = k0 + blockIdx.x;
  Geo g = geo[k];
  int N = g.N, M = g.M, tid = threadIdx.x, bs = blockDim.x;
  const int32_t *a = ids + g.off, *b = a + N;
  bool off = noreduce != 0;

  // 1. first trim
  trim(a, N, b, M, &sp, &ss, off);
  int p = sp, s = min(ss, min(N, M) - p);
  for (int i = tid; i < N; i += bs) marks[g.off + i] = !(i < p || i >= N - s);
  for (int j = tid; j < M; j += bs) marks[g.off + N + j] = !(j < p || j >= M - s);

  // 2. drop the lines of one side only: a table of the row ids; a column
  // stays if its id is there (and marks it); a row stays if it is marked.
  int2 *t = tab + g.hoff;
  if (!off) {
    for (int i = tid; i < g.cap; i += bs) t[i] = make_int2(0, 0);
    __syncthreads();
    for (int i = p + tid; i < N - s; i += bs) tab_insert(t, g.cap, a[i]);
    __syncthreads();
  }
  int m1 = 0, n1 = 0, total;
  for (int j0 = p; j0 < M - s; j0 += bs) {
    int j = j0 + tid, keep = 0;
    if (j < M - s) {
      if (off) keep = 1;
      else {
        int f = tab_find(t, g.cap, b[j]);
        if (f >= 0) { t[f].y = 1; keep = 1; }
      }
    }
    int at = block_scan(keep, &total);
    if (keep) { cid[g.off + N + m1 + at] = b[j]; cpos[g.off + N + m1 + at] = j; }
    m1 += total;
  }
  __syncthreads();
  for (int i0 = p; i0 < N - s; i0 += bs) {
    int i = i0 + tid, keep = 0;
    if (i < N - s) {
      if (off) keep = 1;
      else {
        int f = tab_find(t, g.cap, a[i]);
        keep = f >= 0 && t[f].y;
      }
    }
    int at = block_scan(keep, &total);
    if (keep) { cid[g.off + n1 + at] = a[i]; cpos[g.off + n1 + at] = i; }
    n1 += total;
  }
  __syncthreads();

  // 3. second trim, on the packed lines
  trim(cid + g.off, n1, cid + g.off + N, m1, &sp, &ss, off);
  int p2 = sp, s2 = min(ss, min(n1, m1) - p2);
  for (int i = tid; i < n1; i += bs)
    if (i < p2 || i >= n1 - s2) marks[g.off + cpos[g.off + i]] = 0;
  for (int j = tid; j < m1; j += bs)
    if (j < p2 || j >= m1 - s2) marks[g.off + N + cpos[g.off + N + j]] = 0;
  if (tid == 0) {
    int *q = meta + (long)k * META;
    q[P1] = p; q[S1] = s; q[N1] = n1; q[M1] = m1; q[P2] = p2; q[S2] = s2; q[RES] = 0; q[RW] = 0;
  }
}

// Inner part of case k after the reductions: rows a (n), columns b (m).
struct Inner { const int32_t *a, *b; int n, m; };
__device__ Inner inner(const int32_t *cid, const Geo &g, const int *q) {
  Inner x;
  x.a = cid + g.off + q[P2];
  x.b = cid + g.off + g.N + q[P2];
  x.n = q[N1] - q[P2] - q[S2];
  x.m = q[M1] - q[P2] - q[S2];
  return x;
}

// ---------------------------------------------------------------- k_eq

__global__ void k_eq(const Task *tasks, int t0, int count, const Item *items, const Geo *geo,
                     const int *meta, const int32_t *cid, int32_t *E) {
  int t = t0 + (blockIdx.x * blockDim.x + threadIdx.x) / 32;
  if (t >= t0 + count) return;
  Task task = tasks[t];
  Item it = items[task.item];
  const int *q = meta + (long)it.k * META;
  Inner x = inner(cid, geo[it.k], q);
  if (x.n <= 0 || task.c0 >= erows(x.n, x.m, it.R)) return;
  int lim = ins_limit(x.n, x.m, it.R);
  if (lim < 0) return;
  eq_build(x.a, x.n, x.b, x.m, lim, it.R, E + it.eoff, task.c0, task.r * 32 + (threadIdx.x & 31));
}

// ---------------------------------------------------------------- k_dp

template <int R, int B>
__global__ void __launch_bounds__(256) k_dp(const Item *items, int i0, int count,
                                            const Geo *geo, int *meta, const int32_t *cid,
                                            int32_t *E) {
  int i = i0 + (blockIdx.x * blockDim.x + threadIdx.x) / 32, lane = threadIdx.x & 31;
  if (i >= i0 + count) return;
  Item it = items[i];
  int *q = meta + (long)it.k * META;
  Inner x = inner(cid, geo[it.k], q);
  int n = x.n, m = x.m;
  if (n <= 0 || m <= 0) {
    if (lane == 0) { q[RES] = 0; q[RW] = R; }
    return;
  }
  int lim = ins_limit(n, m, R);
  if (lim < 0) {
    if (lane == 0) { q[RES] = -1 - NOBAND; q[RW] = R; }
    return;
  }
  int32_t *e = E + it.eoff;
  int nw = (n + 31) / 32, total = dp_steps(n, m, lim, R);
  Lane<R, B> L;
  L.init(lane);
  L.prefetch(e, nw, m, lim, 0);
  for (int t0 = 0; t0 < total; t0 += B) {
    L.commit(n);
    if (t0 + B < total) L.prefetch(e, nw, m, lim, t0 + B);
#pragma unroll
    for (int k = 0; k < B; k++) {
      uint32_t sh[R];
#pragma unroll
      for (int r = 0; r < R; r++) sh[r] = __shfl_sync(~0u, L.cout[r], (lane + 31) & 31);
      L.step(k, lane, sh, e, t0);
    }
  }
  int len = L.finish(n);
  for (int d = 16; d > 0; d >>= 1) len += __shfl_xor_sync(~0u, len, d);
  if (lane == 0) {
    q[RES] = (lim >= BIG || m - len <= lim) ? len : -1 - (m - len);
    q[RW] = R;
  }
}

// ---------------------------------------------------------------- k_trace

__global__ void k_trace(const Item *items, int i0, int count, const Geo *geo, const int *meta,
                        const int32_t *cid, const int32_t *cpos, uint8_t *marks,
                        const int32_t *E) {
  int i = i0 + blockIdx.x * (blockDim.x / 32) + threadIdx.x / 32, lane = threadIdx.x & 31;
  if (i >= i0 + count) return;  // whole warp: one case per warp
  Item it = items[i];
  const int *q = meta + (long)it.k * META;
  if (q[RES] < 0) return;  // a wider pass follows
  Geo g = geo[it.k];
  Inner x = inner(cid, g, q);
  if (x.n <= 0 || x.m <= 0) return;
  int lim = ins_limit(x.n, x.m, it.R);
  const int32_t *pa = cpos + g.off + q[P2], *pb = cpos + g.off + g.N + q[P2];
  uint8_t *mr = marks + g.off, *mc = marks + g.off + g.N;
  traceback32(x.a, x.n, x.b, x.m, lim, it.R, E + it.eoff, lane,
              [&](int r, int c) { mr[pa[r]] = 0; mc[pb[c]] = 0; });
}

// ---------------------------------------------------------------- k_myers

// One warp per case. kv: 2 (N + M) + 6 ints per case, at 2 off + 6 k.
__global__ void k_myers(const Geo *geo, int *meta, const int32_t *cid, const int32_t *cpos,
                        uint8_t *marks, int *kv, int k0, int count) {
  int k = k0 + blockIdx.x * (blockDim.x / 32) + threadIdx.x / 32, lane = threadIdx.x & 31;
  if (k >= k0 + count) return;  // whole warp
  Geo g = geo[k];
  int *q = meta + (long)k * META;
  Inner x = inner(cid, g, q);
  int lcs = 0;
  bool ok = true;
  if (x.n > 0 && x.m > 0) {
    int *kf = kv + 2 * g.off + 6L * k, *kb = kf + x.n + x.m + 3;
    const int32_t *pa = cpos + g.off + q[P2], *pb = cpos + g.off + g.N + q[P2];
    uint8_t *mr = marks + g.off, *mc = marks + g.off + g.N;
    ok = myers_warp(x.a, x.n, x.b, x.m, kf, kb, lane,
                    [&](int r, int c) { mr[pa[r]] = 0; mc[pb[c]] = 0; lcs++; });
  }
  for (int d = 16; d > 0; d >>= 1) lcs += __shfl_xor_sync(~0u, lcs, d);
  if (lane == 0) { q[RES] = ok ? lcs : -1; q[RW] = 1; }
}

// ---------------------------------------------------------------- host

static void launch_dp(int R, const Item *items, int i0, int count, const Geo *geo, int *meta,
                      const int32_t *cid, int32_t *E, cudaStream_t st) {
  if (count <= 0) return;
  int grid = (count + 7) / 8;
  switch (R) {
    case 1: k_dp<1, 32><<<grid, 256, 0, st>>>(items, i0, count, geo, meta, cid, E); break;
    case 2: k_dp<2, 16><<<grid, 256, 0, st>>>(items, i0, count, geo, meta, cid, E); break;
    case 4: k_dp<4, 8><<<grid, 256, 0, st>>>(items, i0, count, geo, meta, cid, E); break;
    case 8: k_dp<8, 4><<<grid, 256, 0, st>>>(items, i0, count, geo, meta, cid, E); break;
    case 16: k_dp<16, 2><<<grid, 256, 0, st>>>(items, i0, count, geo, meta, cid, E); break;
    case 32: k_dp<32, 1><<<grid, 256, 0, st>>>(items, i0, count, geo, meta, cid, E); break;
    default: k_dp<64, 1><<<grid, 256, 0, st>>>(items, i0, count, geo, meta, cid, E); break;
  }
  CK(cudaGetLastError());
}

template <class T>
static T *dalloc(char *&arena, long count) {
  T *p = (T *)arena;
  arena += ((count * (long)sizeof(T)) + 255) / 256 * 256;
  return p;
}

// One diff operation: the cases of `in`, as one call would diff them, with the
// GPU context, kernels and link already warm. Prints the changed-line counts
// (and the script) of its cases; returns the times.
struct Opts { bool chk, noreduce, myers; int nstreams, nchunks; };
struct Res { double ms = 0, t_alloc = 0, t_first = 0; int rounds = 0, groups = 0; long wide_cases = 0, bad = 0; };

static Res run_op(const Input &in, const Opts &o, std::vector<cudaStream_t> &st, cudaEvent_t *ev, FILE *sf) {
  const bool myers = o.myers, noreduce = o.noreduce;
  const int nstreams = o.nstreams, nchunks = o.nchunks;
  // Before the timer: layout and pinned buffers.
  Layout L = make_layout(in);
  int count = L.count;
  long ntasks = 0;
  if (!myers)
    for (int c = 0; c < count; c++) ntasks += (erows(L.N[c], L.M[c], 1) + 31) / 32;
  int32_t *h_ids; uint8_t *h_marks; int *h_meta; Geo *h_geo; Item *h_items; Task *h_tasks;
  CK(cudaMallocHost(&h_ids, std::max(1L, L.lines) * 4));
  CK(cudaMallocHost(&h_marks, std::max(1L, L.lines)));
  CK(cudaMallocHost(&h_meta, std::max(1, count) * META * 4));
  CK(cudaMallocHost(&h_geo, std::max(1, count) * sizeof(Geo)));
  CK(cudaMallocHost(&h_items, std::max(1, count) * sizeof(Item)));
  CK(cudaMallocHost(&h_tasks, std::max(1L, ntasks) * sizeof(Task)));
  stage(in, L, h_ids);
  CK(cudaDeviceSynchronize());

  double t0 = now_ms();
  // Plan: per-case places, the first-pass items and Eq tasks, the groups.
  std::vector<long> tstart(count + 1, 0);
  for (int k = 0; k < count; k++) {
    int c = L.order[k];
    h_geo[k] = Geo{L.off[c], L.hoff[c], L.N[c], L.M[c], L.cap[c], c};
    h_items[k] = Item{k, 1, L.eoff[c]};
    tstart[k + 1] = tstart[k];
    if (!myers)
      for (int c0 = 0; c0 < erows(L.N[c], L.M[c], 1); c0 += 32) h_tasks[tstart[k + 1]++] = Task{k, c0, 0, 0};
  }
  std::vector<int> cut(1, 0);  // group boundaries in work order, equal lines
  for (int k = 0, s = 1; k < count; k++) {
    long end = L.off[L.order[k]] + L.N[L.order[k]] + L.M[L.order[k]];
    if (s < nchunks && end * nchunks >= L.lines * s) { cut.push_back(k + 1); s++; }
  }
  if (cut.back() != count) cut.push_back(count);

  // One device arena. The same carve runs twice: from address 0 to get the
  // size, then from the allocation.
  int32_t *d_ids, *d_cid, *d_cpos, *d_E;
  int *d_kv;
  uint8_t *d_marks;
  int2 *d_tab;
  int *d_meta;
  Geo *d_geo;
  Item *d_items;
  Task *d_tasks;
  auto carve = [&](char *arena) {
    d_ids = dalloc<int32_t>(arena, L.lines);
    d_cid = dalloc<int32_t>(arena, L.lines);
    d_cpos = dalloc<int32_t>(arena, L.lines);
    d_marks = dalloc<uint8_t>(arena, L.lines);
    d_tab = dalloc<int2>(arena, L.slots);
    d_E = dalloc<int32_t>(arena, myers ? 1 : L.eints);
    d_kv = dalloc<int>(arena, myers ? 2 * L.lines + 6L * count : 1);
    d_meta = dalloc<int>(arena, (long)count * META);
    d_geo = dalloc<Geo>(arena, count);
    d_items = dalloc<Item>(arena, count);
    d_tasks = dalloc<Task>(arena, ntasks);
    return arena;
  };
  long bytes = (long)(carve((char *)0) - (char *)0);
  char *arena0;
  CK(cudaMalloc(&arena0, std::max(256L, bytes)));
  carve(arena0);
  double t_alloc = now_ms() - t0;

  // First pass, group by group.
  CK(cudaEventRecord(ev[0], st[0]));
  CK(cudaMemcpyAsync(d_geo, h_geo, count * sizeof(Geo), cudaMemcpyHostToDevice, st[0]));
  CK(cudaMemcpyAsync(d_items, h_items, count * sizeof(Item), cudaMemcpyHostToDevice, st[0]));
  CK(cudaMemcpyAsync(d_tasks, h_tasks, ntasks * sizeof(Task), cudaMemcpyHostToDevice, st[0]));
  CK(cudaEventRecord(ev[1], st[0]));
  for (int s = 1; s < nstreams; s++) CK(cudaStreamWaitEvent(st[s], ev[1], 0));
  for (size_t gi = 0; gi + 1 < cut.size(); gi++) {
    cudaStream_t s = st[gi % nstreams];
    int k0 = cut[gi], k1 = cut[gi + 1], nk = k1 - k0;
    long l0 = h_geo[k0].off, l1 = h_geo[k1 - 1].off + h_geo[k1 - 1].N + h_geo[k1 - 1].M;
    CK(cudaMemcpyAsync(d_ids + l0, h_ids + l0, (l1 - l0) * 4, cudaMemcpyHostToDevice, s));
    k_reduce<<<nk, 256, 0, s>>>(d_ids, d_cid, d_cpos, d_marks, d_tab, d_geo, d_meta, k0, noreduce);
    CK(cudaGetLastError());
    if (myers) {
      k_myers<<<(nk + 7) / 8, 256, 0, s>>>(d_geo, d_meta, d_cid, d_cpos, d_marks, d_kv, k0, nk);
      CK(cudaGetLastError());
    }
    long nt = tstart[k1] - tstart[k0];
    if (!myers && nt > 0) {
      k_eq<<<(unsigned)((nt + 7) / 8), 256, 0, s>>>(d_tasks, (int)tstart[k0], (int)nt, d_items,
                                                     d_geo, d_meta, d_cid, d_E);
      CK(cudaGetLastError());
    }
    if (!myers) {
      launch_dp(1, d_items, k0, nk, d_geo, d_meta, d_cid, d_E, s);
      k_trace<<<(nk + 7) / 8, 256, 0, s>>>(d_items, k0, nk, d_geo, d_meta, d_cid, d_cpos,
                                               d_marks, d_E);
      CK(cudaGetLastError());
    }
    CK(cudaMemcpyAsync(h_marks + l0, d_marks + l0, l1 - l0, cudaMemcpyDeviceToHost, s));
    CK(cudaMemcpyAsync(h_meta + (long)k0 * META, d_meta + (long)k0 * META,
                       (long)nk * META * 4, cudaMemcpyDeviceToHost, s));
  }
  CK(cudaDeviceSynchronize());
  double t_first = now_ms() - t0;

  // Wide rounds: the cases whose band was too narrow, with R = 2 .. 64.
  int rounds = 0;
  long wide_cases = 0;
  std::vector<int32_t *> wide_bufs;
  if (myers)
    for (int k = 0; k < count; k++)
      if (h_meta[(long)k * META + RES] < 0) {
        fprintf(stderr, "case %d: Myers stack overflow\n", h_geo[k].c);
        exit(3);
      }
  for (; !myers;) {
    std::vector<int> fail[7];
    int nf = 0;
    for (int k = 0; k < count; k++) {
      int *q = h_meta + (long)k * META;
      if (q[RES] >= 0) continue;
      int n = q[N1] - q[P2] - q[S2], m = q[M1] - q[P2] - q[S2];
      int R = next_R(n, m, q[RW], q[RES]);
      if (!R) { fprintf(stderr, "case %d: full table without a result\n", h_geo[k].c); exit(3); }
      int lg = 0;
      while ((1 << lg) < R) lg++;
      fail[lg].push_back(k);
      nf++;
    }
    if (!nf) break;
    rounds++;
    wide_cases += nf;
    std::vector<Item> items;
    std::vector<Task> tasks;
    std::vector<int> gstart(8, 0);
    long eints = 0;
    for (int lg = 0; lg < 7; lg++) {
      gstart[lg] = (int)items.size();
      for (int k : fail[lg]) {
        int *q = h_meta + (long)k * META;
        int n = q[N1] - q[P2] - q[S2], m = q[M1] - q[P2] - q[S2], R = 1 << lg;
        for (int c0 = 0; c0 < erows(n, m, R); c0 += 32)
          for (int r = 0; r < R; r++) tasks.push_back(Task{(int)items.size(), c0, r, 0});
        items.push_back(Item{k, R, eints});
        eints += (long)erows(n, m, R) * 32 * R;
      }
    }
    gstart[7] = (int)items.size();
    Item *d_wi; Task *d_wt; int32_t *d_wE;
    CK(cudaMalloc(&d_wi, items.size() * sizeof(Item)));
    CK(cudaMalloc(&d_wt, std::max<size_t>(1, tasks.size()) * sizeof(Task)));
    CK(cudaMalloc(&d_wE, std::max(1L, eints) * 4));
    wide_bufs.push_back((int32_t *)d_wi);
    wide_bufs.push_back((int32_t *)d_wt);
    wide_bufs.push_back(d_wE);
    CK(cudaMemcpyAsync(d_wi, items.data(), items.size() * sizeof(Item), cudaMemcpyHostToDevice, st[0]));
    if (!tasks.empty())
      CK(cudaMemcpyAsync(d_wt, tasks.data(), tasks.size() * sizeof(Task), cudaMemcpyHostToDevice, st[0]));
    if (!tasks.empty()) {
      k_eq<<<(unsigned)((tasks.size() + 7) / 8), 256, 0, st[0]>>>(d_wt, 0, (int)tasks.size(), d_wi,
                                                                  d_geo, d_meta, d_cid, d_wE);
      CK(cudaGetLastError());
    }
    for (int lg = 0; lg < 7; lg++)
      launch_dp(1 << lg, d_wi, gstart[lg], gstart[lg + 1] - gstart[lg], d_geo, d_meta, d_cid, d_wE, st[0]);
    k_trace<<<((int)items.size() + 7) / 8, 256, 0, st[0]>>>(d_wi, 0, (int)items.size(), d_geo,
                                                              d_meta, d_cid, d_cpos, d_marks, d_wE);
    CK(cudaGetLastError());
    for (const Item &it : items) {
      const Geo &g = h_geo[it.k];
      long n = g.N + g.M;
      CK(cudaMemcpyAsync(h_marks + g.off, d_marks + g.off, n, cudaMemcpyDeviceToHost, st[0]));
      CK(cudaMemcpyAsync(h_meta + (long)it.k * META, d_meta + (long)it.k * META, META * 4,
                         cudaMemcpyDeviceToHost, st[0]));
    }
    CK(cudaStreamSynchronize(st[0]));
  }
  double ms = now_ms() - t0;
  Res r;
  r.ms = ms;
  r.t_alloc = t_alloc; r.t_first = t_first; r.rounds = rounds; r.wide_cases = wide_cases;
  r.groups = (int)cut.size() - 1;

  for (int32_t *p : wide_bufs) CK(cudaFree(p));
  CK(cudaFree(arena0));
  // Meta back to case order for the output.
  std::vector<int> meta((size_t)count * META);
  for (int k = 0; k < count; k++)
    memcpy(meta.data() + (long)L.order[k] * META, h_meta + (long)k * META, META * 4);
  emit(in, L, h_marks, meta.data(), stdout, sf);
  if (o.chk) r.bad = check(in, L, h_marks, meta.data());
  cudaFreeHost(h_ids); cudaFreeHost(h_marks); cudaFreeHost(h_meta);
  cudaFreeHost(h_geo); cudaFreeHost(h_items); cudaFreeHost(h_tasks);
  return r;
}

// Cases c0 .. c1-1 of `all`, as an input of their own.
static Input slice(const Input &all, int c0, int c1) {
  Input in;
  for (int c = c0; c < c1; c++) {
    Case x = all.cases[c];
    long a = (long)in.ids.size();
    in.ids.insert(in.ids.end(), all.ids.begin() + x.a, all.ids.begin() + x.a + x.na);
    long b = (long)in.ids.size();
    in.ids.insert(in.ids.end(), all.ids.begin() + x.b, all.ids.begin() + x.b + x.nb);
    in.cases.push_back(Case{a, b, x.na, x.nb});
  }
  return in;
}

int main(int argc, char **argv) {
  bool chk = false, noreduce = false, cold = false, trace = false, myers = false;
  int nstreams = 4, nchunks = 8;
  const char *path = nullptr, *script = nullptr;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--check")) chk = true;
    else if (!strcmp(argv[i], "--myers")) myers = true;
    else if (!strcmp(argv[i], "--noreduce")) noreduce = true;
    else if (!strcmp(argv[i], "--cold")) cold = true;
    else if (!strcmp(argv[i], "--trace")) trace = true;
    else if (!strcmp(argv[i], "--script") && i + 1 < argc) script = argv[++i];
    else if (!strcmp(argv[i], "--streams") && i + 1 < argc) nstreams = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--chunks") && i + 1 < argc) nchunks = atoi(argv[++i]);
    else path = argv[i];
  }
  if (!path) {
    fputs("usage: gpudiff [--myers] [--check] [--script FILE] [--noreduce] [--cold] [--streams S] "
          "[--chunks C] [--trace] CASES   (GD_GROUP=K or GD_SIZES=FILE: see op_cuts in host.h)\n", stderr);
    return 2;
  }
  nstreams = std::max(1, nstreams);
  nchunks = std::max(1, nchunks);

  // Before the timer: parse, GPU context, kernel modules, streams, link.
  Input all = read_input(path);
  int total = (int)all.cases.size();
  int K = getenv("GD_GROUP") ? atoi(getenv("GD_GROUP")) : 0;
  if (K <= 0 || K > total) K = std::max(1, total);
  std::vector<int> cuts = op_cuts(total, K);
  CK(cudaFree(0));
  cudaFuncAttributes fa;
  CK(cudaFuncGetAttributes(&fa, k_reduce));
  CK(cudaFuncGetAttributes(&fa, k_eq));
  CK(cudaFuncGetAttributes(&fa, k_trace));
  CK(cudaFuncGetAttributes(&fa, k_myers));
  CK(cudaFuncGetAttributes(&fa, k_dp<1, 32>));
  CK(cudaFuncGetAttributes(&fa, k_dp<2, 16>));
  CK(cudaFuncGetAttributes(&fa, k_dp<4, 8>));
  CK(cudaFuncGetAttributes(&fa, k_dp<8, 4>));
  CK(cudaFuncGetAttributes(&fa, k_dp<16, 2>));
  CK(cudaFuncGetAttributes(&fa, k_dp<32, 1>));
  CK(cudaFuncGetAttributes(&fa, k_dp<64, 1>));
  std::vector<cudaStream_t> st(nstreams);
  for (auto &s : st) CK(cudaStreamCreate(&s));
  if (!cold) {
    // An idle link drops to PCIe gen 1. One untimed 32 MB round trip brings
    // it up, as in a busy diff server (see gpu/lcs-results.md).
    void *wh, *wd;
    CK(cudaMallocHost(&wh, 32 << 20));
    CK(cudaMalloc(&wd, 32 << 20));
    CK(cudaMemcpy(wd, wh, 32 << 20, cudaMemcpyHostToDevice));
    CK(cudaMemcpy(wh, wd, 32 << 20, cudaMemcpyDeviceToHost));
    CK(cudaFree(wd));
    CK(cudaFreeHost(wh));
  }
  cudaEvent_t ev[4];
  for (auto &e : ev) CK(cudaEventCreate(&e));
  CK(cudaDeviceSynchronize());

  // The timed parts are also the profiler's capture range
  // (nsys profile --capture-range=cudaProfilerApi), so the warm-up stays out.
  FILE *sf = script ? fopen(script, "w") : nullptr;
  Opts o{chk, noreduce, myers, nstreams, nchunks};
  Res sum;
  int ops = 0;
  CK(cudaProfilerStart());
  for (size_t g = 0; g + 1 < cuts.size(); g++, ops++) {
    Input in = cuts.size() == 2 ? std::move(all) : slice(all, cuts[g], cuts[g + 1]);
    Res r = run_op(in, o, st, ev, sf);
    sum.ms += r.ms; sum.t_alloc += r.t_alloc; sum.t_first += r.t_first; sum.rounds += r.rounds;
    sum.wide_cases += r.wide_cases; sum.groups += r.groups; sum.bad += r.bad;
  }
  CK(cudaProfilerStop());
  if (sf) fclose(sf);
  fprintf(stderr, "gpudiff: %d cases, %.3f ms (alloc %.3f, first pass %.3f, %d wide rounds, "
          "%ld wide cases), %d groups, %d streams, %d operations%s%s\n",
          total, sum.ms, sum.t_alloc, sum.t_first, sum.rounds, sum.wide_cases, sum.groups, nstreams,
          ops, cold ? ", cold link" : "", myers ? ", myers" : "");
  if (trace) {
    int dev;
    cudaDeviceProp pr;
    CK(cudaGetDevice(&dev));
    CK(cudaGetDeviceProperties(&pr, dev));
    fprintf(stderr, "device: %s, %d SMs\n", pr.name, pr.multiProcessorCount);
  }
  int rc = 0;
  if (chk) {
    fprintf(stderr, "check: %s (%ld bad of %d)\n", sum.bad ? "FAIL" : "ok", sum.bad, total);
    rc = sum.bad ? 1 : 0;
  }
  for (auto &s : st) cudaStreamDestroy(s);
  return rc;
}
