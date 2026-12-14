// Shared core of the bit-parallel line diff.
//
// The functions here run both on the GPU (inside the kernels of gpudiff.cu)
// and on the CPU (cpudiff.cpp: the reference and the warp emulator), so the
// GPU logic can be checked on a machine without an NVIDIA GPU.
//
// Terms used everywhere:
//   rows    the longer side of a case. Row i is bit i%32 of word i/32.
//   columns the shorter side. The DP walks the columns one by one, so the
//           serial chain is as short as possible.
//   V       the DP column (Crochemore et al.). Bit i is 0 exactly when the
//           LCS grows at row i, so LCS(rows[0..i), cols[0..c]) is the number
//           of 0 bits below bit i after column c.
//   window  the 32*R words of V that a column updates (the band). A word
//           above the window keeps its value, a word below it is all ones.
//   slot    the place of word w in the 32*R words stored per column: w mod 32*R.
#pragma once
#include <stdint.h>

#ifdef __CUDACC__
#define HD __host__ __device__ __forceinline__
#else
#define HD inline
#endif

// Unrolled loops keep the per-slot arrays of Lane in registers on the GPU.
#ifdef __CUDA_ARCH__
#define UNROLL _Pragma("unroll")
#else
#define UNROLL
#endif

namespace gd {

// lim >= BIG: the window holds every word, there is no band.
constexpr int BIG = 1 << 28;

// Per-case results, 8 ints per case.
enum Meta { P1, S1, N1, M1, P2, S2, RES, RW, META };
// P1, S1  common prefix and suffix of the input (first trim)
// N1, M1  rows and columns after dropping the lines of one side only
// P2, S2  common prefix and suffix after the drop (second trim)
// RES     >= 0: LCS of the inner part. < 0: -1 - (inserts seen), retry wider
// RW      R of the pass that gave RES

HD int imin(int a, int b) { return a < b ? a : b; }
HD int imax(int a, int b) { return a > b ? a : b; }

HD int popc(uint32_t x) {
#ifdef __CUDA_ARCH__
  return __popc(x);
#else
  return __builtin_popcount(x);
#endif
}

// Number of 0 bits among the `valid` low bits of v.
HD int zeros(uint32_t v, int valid) {
  int k = imax(0, imin(32, valid));
  uint32_t mask = k == 32 ? ~0u : ((1u << k) - 1);
  return popc(~v & mask);
}

// The band for n rows, m columns and 32*R words per column.
// A match (row i, column c) is used only when i - c >= -lim and the word of
// row i is in the window. With lim >= m - LCS the result is exact.
// Returns BIG when all rows fit, -1 when no band fits.
HD int ins_limit(int n, int m, int R) {
  if ((n + 31) / 32 <= 32 * R) return BIG;
  int d = n - m;
  int budget = 1024 * R - 32 - (d < 0 ? -d : d);
  if (budget < 0) return -1;
  return budget / 2 + imax(0, -d);
}

// First word of the window of column c.
HD int wstart(int c, int lim) { return lim >= BIG ? 0 : imax(0, c - lim) >> 5; }

// Last column whose window holds word w (the word is frozen after it).
HD int clast(int w, int lim) { return lim >= BIG ? BIG : 32 * (w + 1) + lim - 1; }

// First column whose window holds word w.
HD int cfirst(int w, int lim, int R) { return w < 32 * R ? 0 : lim + 32 * (w - 32 * R + 1); }

// Place of (column c, word w) in the Eq/V area of a case, skewed like the
// DP: slot s = w mod 32R at row t = c + s, 32R ints per row. At one DP step
// the 32 lanes of a slot hold consecutive slots of the same row, so their
// Eq loads and V stores are coalesced (one 128-byte line instead of 32).
HD long eidx(int c, int w, int R) {
  int s = w & (32 * R - 1);
  return (long)(c + s) * 32 * R + s;
}
// Rows of the area: m columns skewed by up to min(nw, 32R) - 1 slots.
HD int erows(int n, int m, int R) { return m + imin((n + 31) / 32, 32 * R); }

// One DP step for one 32-bit word: V' = (V + (V & Eq)) | (V & ~Eq), with the
// carry of the word below. Returns the new word, sets cout.
HD uint32_t dp_word(uint32_t v, uint32_t eq, uint32_t cin, uint32_t &cout) {
  uint32_t s1 = v + (v & eq);
  uint32_t s2 = s1 + cin;
  cout = (s1 < v ? 1u : 0u) | (s2 < s1 ? 1u : 0u);
  return s2 | (v & ~eq);
}

// Eq words of the 32 area rows [t0, t0+32) for the window slot x
// (0..32R-1): column t - x at row t. The lanes of a warp take consecutive
// slots, so the stores of one row are coalesced. a: row ids, b: column ids,
// e: the case's Eq area. The 32 row ids of the current word stay in
// registers while the word stays.
HD void eq_build(const int32_t *a, int n, const int32_t *b, int m, int lim, int R,
                 int32_t *e, int t0, int x) {
  int32_t mine[32];
  int cur = -1;
  for (int k = 0; k < 32; k++) {
    int col = t0 + k - x;
    if (col < 0) continue;
    if (col >= m) break;
    int lo = wstart(col, lim);
    int w = lo + ((x - lo) & (32 * R - 1));
    if (w * 32 >= n) continue;
    if (w != cur) {
      for (int t = 0; t < 32; t++) mine[t] = w * 32 + t < n ? a[w * 32 + t] : 0;
      cur = w;
    }
    int32_t key = b[col];
    uint32_t eq = 0;
    for (int t = 0; t < 32; t++) eq |= (mine[t] == key ? 1u : 0u) << t;
    e[eidx(col, w, R)] = (int32_t)eq;
  }
}

// The skewed warp DP. Lane `lane` holds R slots: slot r holds the words
// w = r*32 + lane (mod 32R). Word w runs column c at step t = c + w, so the
// carry from word w-1 (lane-1, or lane 31 of slot r-1) was made one step
// earlier: one shuffle per step, no barrier.
//
// The steps run in batches of B. prefetch() plans the next batch while the
// current one computes, so its Eq loads are in flight during the steps
// (double buffering). For each slot it finds: a slide to the word 32R higher
// if the word left the window (B <= 32R, so at most once a batch), the mask
// of active steps, the gate mask (steps where the carry from below counts:
// the word below is in the window), and the Eq words. commit() starts the
// batch: it applies the slides and swaps the buffers.
template <int R, int B>
struct Lane {
  int w[R];          // word of each slot
  uint32_t v[R];     // its V value
  uint32_t cout[R];  // carry out of the last step
  uint32_t act[R];   // active steps of this batch (bit k)
  uint32_t gate[R];  // steps where the carry in counts
  uint32_t q[R * B]; // Eq words of this batch
  int acc;           // zeros of the frozen words
  // next batch
  int wn[R];
  uint32_t slide[R], actn[R], gaten[R], qn[R * B];

  HD void init(int lane) {
    UNROLL for (int r = 0; r < R; r++) { w[r] = r * 32 + lane; v[r] = ~0u; cout[r] = 0; }
    acc = 0;
  }

  // n rows (nw words), m columns, e: the case's Eq/V area.
  HD void prefetch(const int32_t *e, int nw, int m, int lim, int t0) {
    UNROLL for (int r = 0; r < R; r++) {
      int wr = w[r], c0 = t0 - wr;
      slide[r] = 0;
      if (c0 > clast(wr, lim)) {
        slide[r] = 1;
        wr += 32 * R;
        c0 -= 32 * R;
      }
      wn[r] = wr;
      int cs = cfirst(wr, lim, R);
      int ce = imin(clast(wr, lim), m - 1);
      int klo = imax(0, cs - c0), khi = imin(B, ce + 1 - c0);
      int kg = imin(khi, lim >= BIG ? B : lim + 32 * wr - c0);
      uint32_t am = 0, gm = 0;
      if (khi > klo && wr < nw) {
        am = (~0u >> (32 - (khi - klo))) << klo;
        if (wr > 0 && kg > klo) gm = (~0u >> (32 - (kg - klo))) << klo;
      }
      actn[r] = am;
      gaten[r] = gm;
      long base = eidx(c0, wr, R);
      UNROLL for (int k = 0; k < B; k++)
        qn[r * B + k] = ((am >> k) & 1) ? (uint32_t)e[base + (long)k * 32 * R] : 0u;
    }
  }

  HD void commit(int n) {
    UNROLL for (int r = 0; r < R; r++) {
      if (slide[r]) {
        acc += zeros(v[r], n - 32 * w[r]);
        v[r] = ~0u;
      }
      w[r] = wn[r];
      act[r] = actn[r];
      gate[r] = gaten[r];
      UNROLL for (int k = 0; k < B; k++) q[r * B + k] = qn[r * B + k];
    }
  }

  // Step k of the batch. sh[r]: the carry of the lane below (lane-1) in slot
  // r, from the previous step. Writes V of active words back into e (the Eq
  // word is read only once, so the slot is free): the traceback reads it.
  HD void step(int k, int lane, const uint32_t *sh, int32_t *e, int t0) {
    UNROLL for (int r = 0; r < R; r++) {
      uint32_t cin = lane == 0 ? sh[(r + R - 1) % R] : sh[r];
      cin &= (gate[r] >> k) & 1;
      uint32_t c;
      v[r] = dp_word(v[r], q[r * B + k], cin, c);
      cout[r] = c;
      if ((act[r] >> k) & 1) {
        e[eidx(t0 + k - w[r], w[r], R)] = (int32_t)v[r];
      }
    }
  }

  HD int finish(int n) {
    int a = acc;
    UNROLL for (int r = 0; r < R; r++) a += zeros(v[r], n - 32 * w[r]);
    return a;
  }
};

// Number of steps of the skewed DP: the last column, run by the highest word
// of its window.
HD int dp_steps(int n, int m, int lim, int R) {
  int nw = (n + 31) / 32;
  int top = imin(nw - 1, wstart(m - 1, lim) + 32 * R - 1);
  return m + top;
}

// Number of trailing 0 bits (32 for 0) and leading 0 bits (32 for 0).
HD int ctz32(uint32_t x) {
#ifdef __CUDA_ARCH__
  return __ffs(x) ? __ffs(x) - 1 : 32;
#else
  return x ? __builtin_ctz(x) : 32;
#endif
}
HD int clz32(uint32_t x) {
#ifdef __CUDA_ARCH__
  return __clz(x);
#else
  return x ? __builtin_clz(x) : 32;
#endif
}

// The word of row i in V after column c, read from the stored windows.
HD uint32_t vword(const int32_t *e, int i, int c, int lim, int R) {
  int w = i >> 5, s = wstart(c, lim);
  if (w >= s + 32 * R) return ~0u;          // below the window: all ones
  if (w < s) c = clast(w, lim);             // above: frozen at its last column
  return (uint32_t)e[eidx(c, w, R)];
}

// Bit i of V after column c.
HD int vbit(const int32_t *e, int i, int c, int lim, int R) {
  return (vword(e, i, c, lim, R) >> (i & 31)) & 1;
}

// A match (row r, column c) counts only when the word of row r is in the
// window of column c, as in the DP.
HD bool match(const int32_t *a, const int32_t *b, int r, int c, int lim, int R) {
  int w = r >> 5, s = wstart(c, lim);
  return w >= s && w < s + 32 * R && a[r] == b[c];
}

// Rows removed in one go at (row r, column c) when bit r of V is 1: the run
// of 1 bits from bit r down in the same word. Every step of the run is a
// valid move up, LCS(r, c+1) == LCS(r+1, c+1), even where the row matches.
HD int up_run(uint32_t word, int r) {
  int b = r & 31;
  return imin(clz32(~(word << (31 - b))), b + 1);
}

// Traceback over the stored V columns, from (n, m) to (0, 0).
// Calls keep(i, c) for each matched pair (row i, column c), last pair first.
// At each point: a match is taken; otherwise bit r of V says whether row r
// is removed (1: the whole run of 1 bits above it goes in one step) or
// column c is inserted (0).
template <class Keep>
HD void traceback(const int32_t *a, int n, const int32_t *b, int m, int lim, int R,
                  const int32_t *e, Keep keep) {
  int i = n, j = m;
  while (i > 0 && j > 0) {
    int r = i - 1, c = j - 1;
    if (match(a, b, r, c, lim, R)) {
      keep(r, c);
      i--; j--;
      continue;
    }
    uint32_t word = vword(e, r, c, lim, R);
    if ((word >> (r & 31)) & 1) i -= up_run(word, r);  // rows removed
    else j--;                                          // column c inserted
  }
}

// Mask of the lanes l (0..31) for which f(l) holds: a warp vote on the GPU,
// a loop over the 32 lanes on the CPU (cpudiff --emu).
template <class F>
HD uint32_t vote(int lane, F f) {
#ifdef __CUDA_ARCH__
  return __ballot_sync(~0u, f(lane));
#else
  (void)lane;
  uint32_t m = 0;
  for (int l = 0; l < 32; l++) m |= (f(l) ? 1u : 0u) << l;
  return m;
#endif
}

// The same walk done by a whole warp: up to 32 steps per round.
//   diagonal: lane l tests the match (i-1-l, j-1-l); the leading matches
//             are taken together, each lane marking its own pair.
//   up:       the run of 1 bits of one V word (as in traceback).
//   left:     lane l tests column j-1-l on row i-1; the walk goes left
//             until the first column with a match or a 1 bit.
// Diagonal and left steps are the ones traceback() takes; up steps are the
// same runs. All lanes hold the same i and j.
template <class Keep>
HD void traceback32(const int32_t *a, int n, const int32_t *b, int m, int lim, int R,
                    const int32_t *e, int lane, Keep keep) {
  int i = n, j = m;
  while (i > 0 && j > 0) {
    uint32_t mm = vote(lane, [&](int l) {
      int r = i - 1 - l, c = j - 1 - l;
      return r >= 0 && c >= 0 && match(a, b, r, c, lim, R);
    });
    int d = ctz32(~mm);
#ifdef __CUDA_ARCH__
    if (lane < d) keep(i - 1 - lane, j - 1 - lane);
#else
    for (int l = 0; l < d; l++) keep(i - 1 - l, j - 1 - l);
#endif
    if (d) { i -= d; j -= d; continue; }
    int r = i - 1, c = j - 1;
    uint32_t word = vword(e, r, c, lim, R);
    if ((word >> (r & 31)) & 1) { i -= up_run(word, r); continue; }
    // (r, c) is a left step; find the first column that is not.
    uint32_t stop = vote(lane, [&](int l) {
      int cc = c - l;
      return l > 0 && (cc < 0 || match(a, b, r, cc, lim, R) || vbit(e, r, cc, lim, R));
    });
    j -= ctz32(stop);
  }
}

// ------------------------------------------------------------ Myers on a warp
// The other GPU strategy (gpudiff --myers): Myers' O((N+M)D) algorithm in
// linear space, as git's xdl_recs_cmp / xdl_split in minimal mode, with the
// diagonals of each round spread over the 32 lanes of one warp. One warp per
// case. A box is first trimmed of its common ends (marked kept); xdl_split
// then finds a point on an optimal path by a forward and a backward search,
// and the two sub-boxes go on an explicit stack.
// Inside a round, diagonal d reads d-1 and d+1 (the other parity, written by
// the previous round) and writes d, so the lanes never conflict.

HD void wsync() {
#ifdef __CUDA_ARCH__
  __syncwarp();
#endif
}

// keep(x+l, y+l) for l < t, one lane each.
template <class Keep>
HD void keep_run(int lane, int t, int x, int y, Keep keep) {
#ifdef __CUDA_ARCH__
  if (lane < t) keep(x + lane, y + lane);
#else
  (void)lane;
  for (int l = 0; l < t; l++) keep(x + l, y + l);
#endif
}

// Trims the common prefix and suffix of the box [x0,x1) x [y0,y1), 32 lines
// per vote, and marks them kept.
template <class Keep>
HD void trim_box(const int32_t *a, const int32_t *b, int &x0, int &y0, int &x1, int &y1,
                 int lane, Keep keep) {
  for (;;) {
    int px = x0, py = y0, qx = x1, qy = y1;
    uint32_t mm = vote(lane, [&](int l) { return px + l < qx && py + l < qy && a[px + l] == b[py + l]; });
    int t = ctz32(~mm);
    keep_run(lane, t, px, py, keep);
    x0 += t; y0 += t;
    if (t < 32) break;
  }
  for (;;) {
    int px = x0, py = y0, qx = x1, qy = y1;
    uint32_t mm = vote(lane, [&](int l) {
      return qx - 1 - l >= px && qy - 1 - l >= py && a[qx - 1 - l] == b[qy - 1 - l];
    });
    int t = ctz32(~mm);
    keep_run(lane, t, qx - t, qy - t, keep);
    x1 -= t; y1 -= t;
    if (t < 32) break;
  }
}

// xdl_split, minimal mode, in box coordinates: a[0..n), b[0..m), n, m > 0,
// the first lines differ and the last lines differ. Returns a point (sx, sy)
// on an optimal path, at least one change from each corner.
// kf, kb: n + m + 3 ints each (diagonals -m-1 .. n+1), any content.
HD void myers_split(const int32_t *a, int n, const int32_t *b, int m, int *kf, int *kb,
                    int lane, int &sx, int &sy) {
  const int INF = 1 << 30;
  kf += m + 1; kb += m + 1;
  int dmin = -m, dmax = n, bmid = n - m;
  bool odd = (n - m) & 1;
  int fmin = 0, fmax = 0, bmin = bmid, bmax = bmid;
  wsync();
  if (lane == 0) { kf[0] = 0; kb[bmid] = n; }
  for (;;) {
    if (fmin > dmin) { --fmin; if (lane == 0) kf[fmin - 1] = -1; } else ++fmin;
    if (fmax < dmax) { ++fmax; if (lane == 0) kf[fmax + 1] = -1; } else --fmax;
    wsync();
    int cnt = (fmax - fmin) / 2 + 1;
    for (int base = 0; base < cnt; base += 32) {
      uint32_t hit = vote(lane, [&](int l) {
        int t = base + l;
        if (t >= cnt) return false;
        int d = fmax - 2 * t;
        int x = kf[d - 1] >= kf[d + 1] ? kf[d - 1] + 1 : kf[d + 1], y = x - d;
        while (x < n && y < m && a[x] == b[y]) { x++; y++; }
        kf[d] = x;
        return odd && bmin <= d && d <= bmax && kb[d] <= x;
      });
      wsync();
      if (hit) { int d = fmax - 2 * (base + ctz32(hit)); sx = kf[d]; sy = sx - d; return; }
    }
    if (bmin > dmin) { --bmin; if (lane == 0) kb[bmin - 1] = INF; } else ++bmin;
    if (bmax < dmax) { ++bmax; if (lane == 0) kb[bmax + 1] = INF; } else --bmax;
    wsync();
    cnt = (bmax - bmin) / 2 + 1;
    for (int base = 0; base < cnt; base += 32) {
      uint32_t hit = vote(lane, [&](int l) {
        int t = base + l;
        if (t >= cnt) return false;
        int d = bmax - 2 * t;
        int x = kb[d - 1] < kb[d + 1] ? kb[d - 1] : kb[d + 1] - 1, y = x - d;
        while (x > 0 && y > 0 && a[x - 1] == b[y - 1]) { x--; y--; }
        kb[d] = x;
        return !odd && fmin <= d && d <= fmax && x <= kf[d];
      });
      wsync();
      if (hit) { int d = bmax - 2 * (base + ctz32(hit)); sx = kb[d]; sy = sx - d; return; }
    }
  }
}

// The whole minimal diff of a[0..n) and b[0..m): calls keep(i, j) for each
// matched pair. kf, kb: n + m + 3 ints each. (Keeping the diagonals of
// small boxes in shared memory was measured 1-11 % slower on the TITAN RTX,
// job 946720: they stay in global memory, where L1 caches them.)
// Returns false if the stack overflowed (cannot
// happen: each split halves the cost, so the depth is at most log2(D) + 1).
template <class Keep>
HD bool myers_warp(const int32_t *a, int n, const int32_t *b, int m, int *kf, int *kb,
                   int lane, Keep keep) {
  constexpr int DEPTH = 64;
  int stk[DEPTH][4], sp = 0;
  stk[0][0] = 0; stk[0][1] = 0; stk[0][2] = n; stk[0][3] = m; sp = 1;
  while (sp > 0) {
    --sp;
    int x0 = stk[sp][0], y0 = stk[sp][1], x1 = stk[sp][2], y1 = stk[sp][3];
    trim_box(a, b, x0, y0, x1, y1, lane, keep);
    if (x0 == x1 || y0 == y1) continue;  // the rest is removed or added
    if (sp + 2 > DEPTH) return false;
    int sx, sy;
    myers_split(a + x0, x1 - x0, b + y0, y1 - y0, kf, kb, lane, sx, sy);
    sx += x0; sy += y0;
    stk[sp][0] = sx; stk[sp][1] = sy; stk[sp][2] = x1; stk[sp][3] = y1; sp++;
    stk[sp][0] = x0; stk[sp][1] = y0; stk[sp][2] = sx; stk[sp][3] = sy; sp++;
  }
  return true;
}

// Hash slot of an id in a table of cap slots (multiply-shift, no division).
HD int slot_of(int32_t key, int cap) {
  return (int)(((uint64_t)((uint32_t)key * 2654435761u) * (uint64_t)cap) >> 32);
}

}  // namespace gd
