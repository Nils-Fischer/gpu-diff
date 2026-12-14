// CPU version of the bit-parallel line diff, for checks without a GPU.
//
//   cpudiff [--emu] [--check] [--noreduce] [--script FILE] CASES
//
// Default: the reference. Per case (OpenMP over cases): the reductions, the
// banded DP one column at a time, a wider pass if the band was too narrow,
// then the traceback. Prints one changed-line count per case, as gpudiff.
// --emu: the DP runs the GPU kernel's per-lane code (core.h, Lane) in a
// simulated warp of 32 lanes in lock step. Same output, much slower. It
// checks the skew, slide and gate logic of the kernel on the CPU.
// --myers: instead of the bit-parallel DP, the warp Myers of core.h
// (myers_warp, the code of gpudiff --myers) with the 32 lanes run in turn.
// --check: verify that the marks form a valid diff of the printed cost.
#include <omp.h>
#include "host.h"

using namespace gd;

// The DP of one band, one column at a time, words from the top of the
// window down, the carry going down. Words above the window keep their
// value, words below are all ones, as in the restricted problem. Stores V of
// the window words of each column into e (slot w mod 32R), like the kernel.
static int dp_ref(const int32_t *a, int n, const int32_t *b, int m, int lim, int R,
                  int32_t *e) {
  int nw = (n + 31) / 32;
  std::vector<uint32_t> v(nw, ~0u);
  for (int c = 0; c < m; c++) {
    int s = wstart(c, lim), top = std::min(nw, s + 32 * R);
    uint32_t carry = 0;
    for (int w = s; w < top; w++) {
      int32_t eq = e[eidx(c, w, R)];
      uint32_t cout;
      v[w] = dp_word(v[w], (uint32_t)eq, carry, cout);
      carry = cout;
      e[eidx(c, w, R)] = (int32_t)v[w];
    }
  }
  (void)a; (void)b;
  int length = 0;
  for (int w = 0; w < nw; w++) length += zeros(v[w], n - 32 * w);
  return length;
}

// The kernel's DP in a simulated warp: every lane runs Lane<R,B> code, and
// the shuffle is an array read from the previous step.
template <int R, int B>
static int dp_emu(int n, int m, int lim, int32_t *e) {
  int nw = (n + 31) / 32, total = dp_steps(n, m, lim, R);
  std::vector<Lane<R, B>> L(32);
  for (int l = 0; l < 32; l++) L[l].init(l);
  for (int l = 0; l < 32; l++) L[l].prefetch(e, nw, m, lim, 0);
  for (int t0 = 0; t0 < total; t0 += B) {
    for (int l = 0; l < 32; l++) L[l].commit(n);
    if (t0 + B < total)
      for (int l = 0; l < 32; l++) L[l].prefetch(e, nw, m, lim, t0 + B);
    for (int k = 0; k < B; k++) {
      uint32_t sh[32][R];
      for (int l = 0; l < 32; l++)
        for (int r = 0; r < R; r++) sh[l][r] = L[(l + 31) & 31].cout[r];
      for (int l = 0; l < 32; l++) L[l].step(k, l, sh[l], e, t0);
    }
  }
  int length = 0;
  for (int l = 0; l < 32; l++) length += L[l].finish(n);
  return length;
}

static int dp_emu_any(int n, int m, int lim, int R, int32_t *e) {
  switch (R) {
    case 1: return dp_emu<1, 32>(n, m, lim, e);
    case 2: return dp_emu<2, 16>(n, m, lim, e);
    case 4: return dp_emu<4, 8>(n, m, lim, e);
    case 8: return dp_emu<8, 4>(n, m, lim, e);
    case 16: return dp_emu<16, 2>(n, m, lim, e);
    case 32: return dp_emu<32, 1>(n, m, lim, e);
    default: return dp_emu<64, 1>(n, m, lim, e);
  }
}

// One pass with R words per lane: Eq words, DP, certificate.
static int pass(const int32_t *a, int n, const int32_t *b, int m, int R, bool emu,
                std::vector<int32_t> &e) {
  int lim = ins_limit(n, m, R);
  if (lim < 0) return -1 - NOBAND;
  e.assign((size_t)erows(n, m, R) * 32 * R, 0);
  for (int c0 = 0; c0 < erows(n, m, R); c0 += 32)
    for (int x = 0; x < 32 * R; x++) eq_build(a, n, b, m, lim, R, e.data(), c0, x);
  int length = emu ? dp_emu_any(n, m, lim, R, e.data()) : dp_ref(a, n, b, m, lim, R, e.data());
  return (lim >= BIG || m - length <= lim) ? length : -1 - (m - length);
}

int main(int argc, char **argv) {
  bool emu = false, chk = false, noreduce = false, myers = false;
  const char *path = nullptr, *script = nullptr;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--emu")) emu = true;
    else if (!strcmp(argv[i], "--check")) chk = true;
    else if (!strcmp(argv[i], "--myers")) myers = true;
    else if (!strcmp(argv[i], "--noreduce")) noreduce = true;
    else if (!strcmp(argv[i], "--script") && i + 1 < argc) script = argv[++i];
    else path = argv[i];
  }
  if (!path) { fputs("usage: cpudiff [--emu] [--myers] [--check] [--noreduce] [--script FILE] CASES\n", stderr); return 2; }
  Input in = read_input(path);
  Layout L = make_layout(in);
  std::vector<int32_t> ids(L.lines), cid(L.lines), cpos(L.lines);
  std::vector<uint8_t> marks(L.lines);
  std::vector<int> meta((size_t)L.count * META);
  stage(in, L, ids.data());
  std::vector<int> rounds(L.count, 0);

  double t0 = now_ms();
#pragma omp parallel for schedule(dynamic, 1)
  for (int k = 0; k < L.count; k++) {
    int c = L.order[k];
    int *q = meta.data() + (long)c * META;
    long off = L.off[c];
    int N = L.N[c];
    reduce_ref(ids.data(), off, N, L.M[c], cid.data(), cpos.data(), marks.data(), q, noreduce);
    const int32_t *a = cid.data() + off + q[P2], *b = cid.data() + off + N + q[P2];
    int n = q[N1] - q[P2] - q[S2], m = q[M1] - q[P2] - q[S2];
    if (n <= 0 || m <= 0) { q[RES] = 0; q[RW] = 0; continue; }
    if (myers) {
      std::vector<int> kv(2 * ((size_t)n + m + 3));
      const int32_t *pa = cpos.data() + off + q[P2], *pb = cpos.data() + off + N + q[P2];
      uint8_t *mr = marks.data() + off, *mc = marks.data() + off + N;
      int lcs = 0;
      if (!myers_warp(a, n, b, m, kv.data(), kv.data() + n + m + 3, 0,
                      [&](int i, int j) { mr[pa[i]] = 0; mc[pb[j]] = 0; lcs++; })) {
        fprintf(stderr, "case %d: Myers stack overflow\n", c); exit(3);
      }
      q[RES] = lcs; q[RW] = 1;
      continue;
    }
    std::vector<int32_t> e;
    int R = 1, res = pass(a, n, b, m, R, emu, e);
    while (res < 0) {
      R = next_R(n, m, R, res);
      if (!R) { fprintf(stderr, "case %d: full table without a result\n", c); exit(3); }
      res = pass(a, n, b, m, R, emu, e);
      rounds[c]++;
    }
    q[RES] = res; q[RW] = R;
    int lim = ins_limit(n, m, R);
    const int32_t *pa = cpos.data() + off + q[P2], *pb = cpos.data() + off + N + q[P2];
    uint8_t *mr = marks.data() + off, *mc = marks.data() + off + N;
    auto keep = [&](int i, int j) { mr[pa[i]] = 0; mc[pb[j]] = 0; };
    if (emu) traceback32(a, n, b, m, lim, R, e.data(), 0, keep);  // the kernel's warp walk
    else traceback(a, n, b, m, lim, R, e.data(), keep);
  }
  double ms = now_ms() - t0;

  long wide = 0;
  for (int r : rounds) wide += r > 0;
  fprintf(stderr, "cpudiff%s%s: %d cases, %.3f ms, %ld wide, %d threads\n", emu ? " --emu" : "", myers ? " --myers" : "",
          L.count, ms, wide, omp_get_max_threads());
  FILE *sf = script ? fopen(script, "w") : nullptr;
  emit(in, L, marks.data(), meta.data(), stdout, sf);
  if (sf) fclose(sf);
  if (chk) {
    long bad = check(in, L, marks.data(), meta.data());
    fprintf(stderr, "check: %s (%ld bad of %d)\n", bad ? "FAIL" : "ok", bad, L.count);
    if (bad) return 1;
  }
  return 0;
}
