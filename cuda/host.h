// Host side shared by gpudiff (GPU) and cpudiff (CPU reference and emulator):
// input, memory layout, the reference reductions, the wide-pass rule,
// output and the checker.
#pragma once
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <algorithm>
#include <vector>
#include "core.h"

namespace gd {

// Input: the case format of bench/prepare.py. One case: "minimal indent", then
// for each file its line count and one "id indent" pair per line. Equal ids
// mean equal lines (the line hashing of git's xprepare.c is done before).
struct Case { long a, b; int na, nb; };
struct Input { std::vector<Case> cases; std::vector<int32_t> ids; };

static long read_num(FILE *f) {
  int c;
  do c = getc_unlocked(f); while (c != EOF && c <= ' ');
  int sign = 1;
  if (c == '-') { sign = -1; c = getc_unlocked(f); }
  if (c < '0' || c > '9') { fputs("bad input\n", stderr); exit(2); }
  long x = 0;
  do { x = x * 10 + c - '0'; c = getc_unlocked(f); } while (c >= '0' && c <= '9');
  return x * sign;
}

static Input read_input(const char *path) {
  FILE *f = fopen(path, "r");
  if (!f) { perror(path); exit(2); }
  Input in;
  long count = read_num(f);
  in.cases.resize(count);
  for (long c = 0; c < count; c++) {
    read_num(f); read_num(f);  // minimal, indent: not used, the diff is always minimal
    for (int side = 0; side < 2; side++) {
      long n = read_num(f);
      if (n > (1 << 24)) { fputs("file too long\n", stderr); exit(2); }
      (side ? in.cases[c].b : in.cases[c].a) = (long)in.ids.size();
      (side ? in.cases[c].nb : in.cases[c].na) = (int)n;
      for (long i = 0; i < n; i++) {
        long id = read_num(f);
        read_num(f);
        if (id < 0 || id >= INT32_MAX) { fputs("id out of range\n", stderr); exit(2); }
        in.ids.push_back((int32_t)(id + 1));  // 0 marks an empty hash slot
      }
    }
  }
  fclose(f);
  return in;
}

// Memory layout. Rows are the longer side. Cases are placed in work order
// (largest first, so the longest DP starts first), and every per-case array
// of a group of cases is contiguous, so a group uploads with one copy.
//   ids, cid, cpos, marks: rows at off[c], columns at off[c] + N[c]
//   tab: 2 ints (id, seen in columns) per slot, cap[c] slots at hoff[c]
//   e:   erows(N, M) * 32 ints at eoff[c] (Eq words, then V of the first pass)
struct Layout {
  int count = 0;
  std::vector<int> order, N, M, cap;
  std::vector<char> rows_a;  // the rows are file a
  std::vector<long> off, hoff, eoff;
  long lines = 0, slots = 0, eints = 0;
};

static Layout make_layout(const Input &in) {
  Layout L;
  int n = L.count = (int)in.cases.size();
  L.order.resize(n);
  L.N.resize(n); L.M.resize(n); L.cap.resize(n); L.rows_a.resize(n);
  L.off.resize(n); L.hoff.resize(n); L.eoff.resize(n);
  for (int c = 0; c < n; c++) {
    const Case &x = in.cases[c];
    L.rows_a[c] = x.na > x.nb;
    L.N[c] = std::max(x.na, x.nb);
    L.M[c] = std::min(x.na, x.nb);
    L.cap[c] = L.N[c] + L.N[c] / 2 + 8;
    L.order[c] = c;
  }
  std::stable_sort(L.order.begin(), L.order.end(), [&](int p, int q) {
    return (long)L.N[p] + L.M[p] > (long)L.N[q] + L.M[q];
  });
  for (int c : L.order) {
    L.off[c] = L.lines; L.lines += L.N[c] + L.M[c];
    L.hoff[c] = L.slots; L.slots += L.cap[c];
    L.eoff[c] = L.eints; L.eints += (long)erows(L.N[c], L.M[c], 1) * 32;
  }
  return L;
}

// Copy the ids into the layout: rows first, then columns.
static void stage(const Input &in, const Layout &L, int32_t *ids) {
  for (int c = 0; c < L.count; c++) {
    const Case &x = in.cases[c];
    long ra = L.rows_a[c] ? x.a : x.b, ca = L.rows_a[c] ? x.b : x.a;
    memcpy(ids + L.off[c], in.ids.data() + ra, (size_t)L.N[c] * 4);
    memcpy(ids + L.off[c] + L.N[c], in.ids.data() + ca, (size_t)L.M[c] * 4);
  }
}

// The three reductions of one case, on the CPU (the GPU does the same in
// k_reduce). Each keeps the LCS exact:
// 1. trim the common prefix and suffix (P1, S1);
// 2. drop the lines whose id does not occur on the other side: they can
//    never be matched. The kept lines are packed (cid) with their place (cpos);
// 3. trim again (P2, S2): the drop can make new common ends.
// marks: 1 = changed line. Trimmed lines are 0, dropped lines stay 1; the
// traceback clears the matched lines.
static void reduce_ref(const int32_t *ids, long off, int N, int M, int32_t *cid,
                       int32_t *cpos, uint8_t *marks, int *meta, bool noreduce) {
  const int32_t *a = ids + off, *b = ids + off + N;
  int mn = std::min(N, M), p = 0, s = 0;
  if (!noreduce) {
    while (p < mn && a[p] == b[p]) p++;
    while (s < mn - p && a[N - 1 - s] == b[M - 1 - s]) s++;
  }
  for (int i = 0; i < N; i++) marks[off + i] = !(i < p || i >= N - s);
  for (int j = 0; j < M; j++) marks[off + N + j] = !(j < p || j >= M - s);
  std::vector<int32_t> ra(a + p, a + N - s), cb(b + p, b + M - s);
  std::vector<char> ka(ra.size(), 1), kb(cb.size(), 1);
  if (!noreduce) {
    std::vector<int32_t> sa(ra), sb(cb);
    std::sort(sa.begin(), sa.end());
    std::sort(sb.begin(), sb.end());
    for (size_t i = 0; i < ra.size(); i++) ka[i] = std::binary_search(sb.begin(), sb.end(), ra[i]);
    for (size_t j = 0; j < cb.size(); j++) kb[j] = std::binary_search(sa.begin(), sa.end(), cb[j]);
  }
  int n1 = 0, m1 = 0;
  for (size_t i = 0; i < ra.size(); i++)
    if (ka[i]) { cid[off + n1] = ra[i]; cpos[off + n1] = p + (int)i; n1++; }
  for (size_t j = 0; j < cb.size(); j++)
    if (kb[j]) { cid[off + N + m1] = cb[j]; cpos[off + N + m1] = p + (int)j; m1++; }
  const int32_t *pa = cid + off, *pb = cid + off + N;
  int mn2 = std::min(n1, m1), p2 = 0, s2 = 0;
  if (!noreduce) {
    while (p2 < mn2 && pa[p2] == pb[p2]) p2++;
    while (s2 < mn2 - p2 && pa[n1 - 1 - s2] == pb[m1 - 1 - s2]) s2++;
  }
  for (int k = 0; k < n1; k++)
    if (k < p2 || k >= n1 - s2) marks[off + cpos[off + k]] = 0;
  for (int k = 0; k < m1; k++)
    if (k < p2 || k >= m1 - s2) marks[off + N + cpos[off + N + k]] = 0;
  meta[P1] = p; meta[S1] = s; meta[N1] = n1; meta[M1] = m1; meta[P2] = p2; meta[S2] = s2;
  meta[RES] = 0; meta[RW] = 0;
}

constexpr int NOBAND = 1 << 30;

// R of the next pass for a case whose band was too narrow. res = -1 - ins,
// where ins is the number of inserted columns that the failed pass saw. The
// true count is at most ins, so a band with ins_limit >= ins is exact.
// Returns 0 when even the full table failed (a bug).
static int next_R(int n, int m, int tried, int res) {
  long ins = -1L - res, d = n - m, ad = d < 0 ? -d : d;
  long bits = ins >= NOBAND ? ad + 512 : 2 * ins + ad + 32;
  int nw = (n + 31) / 32, full = 1, need = 1;
  while (full * 32 < nw) full *= 2;
  while (need * 1024L < bits) need *= 2;
  if (tried >= full) return 0;
  int r = std::max(tried * 2, need);
  return std::min(r, full);
}

// Changed lines of a case: |a| + |b| - 2 LCS.
static long changes_of(const Layout &L, const int *meta, int c) {
  const int *q = meta + (long)c * META;
  long lcs = (long)q[P1] + q[S1] + q[P2] + q[S2] + q[RES];
  return (long)L.N[c] + L.M[c] - 2 * lcs;
}

// The marks in file order: ma for file a, mb for file b.
static void marks_ab(const Layout &L, const uint8_t *marks, int c, const uint8_t *&ma,
                     const uint8_t *&mb) {
  const uint8_t *r = marks + L.off[c], *k = marks + L.off[c] + L.N[c];
  ma = L.rows_a[c] ? r : k;
  mb = L.rows_a[c] ? k : r;
}

// Checks that the marks are a valid diff with the reported cost: the
// unchanged lines of a and b, in order, have equal ids, and the number of
// changed lines equals |a| + |b| - 2 LCS. Returns the number of bad cases.
static long check(const Input &in, const Layout &L, const uint8_t *marks, const int *meta) {
  long bad = 0;
  for (int c = 0; c < L.count; c++) {
    const Case &x = in.cases[c];
    const uint8_t *ma, *mb;
    marks_ab(L, marks, c, ma, mb);
    long changed = 0, i = 0, j = 0;
    bool ok = true;
    for (;;) {
      while (i < x.na && ma[i]) { i++; changed++; }
      while (j < x.nb && mb[j]) { j++; changed++; }
      if (i == x.na || j == x.nb) break;
      if (in.ids[x.a + i] != in.ids[x.b + j]) { ok = false; break; }
      i++; j++;
    }
    for (; i < x.na; i++) if (ma[i]) changed++; else ok = false;
    for (; j < x.nb; j++) if (mb[j]) changed++; else ok = false;
    if (!ok || changed != changes_of(L, meta, c)) {
      if (bad < 5) fprintf(stderr, "check: case %d bad (valid %d, changed %ld, cost %ld)\n",
                           c, ok, changed, changes_of(L, meta, c));
      bad++;
    }
  }
  return bad;
}

// One line per case: the changed line count. With script: also the hunks
// (start in a, count in a, start in b, count in b), as git's xdl_build_script
// makes them from the marks.
static void emit(const Input &in, const Layout &L, const uint8_t *marks, const int *meta,
                 FILE *out, FILE *script) {
  for (int c = 0; c < L.count; c++) fprintf(out, "%ld\n", changes_of(L, meta, c));
  if (!script) return;
  for (int c = 0; c < L.count; c++) {
    const Case &x = in.cases[c];
    const uint8_t *ma, *mb;
    marks_ab(L, marks, c, ma, mb);
    fprintf(script, "%ld", changes_of(L, meta, c));
    long i = 0, j = 0;
    while (i < x.na || j < x.nb) {
      long i0 = i, j0 = j;
      while (i < x.na && ma[i]) i++;
      while (j < x.nb && mb[j]) j++;
      if (i > i0 || j > j0) fprintf(script, " %ld,%ld,%ld,%ld", i0, i - i0, j0, j - j0);
      i++; j++;
    }
    fputc('\n', script);
  }
}

// Diff operations: the cases are cut into groups run one after another, the
// cases of one group together (one call of a tool on those files).
// GD_SIZES=FILE: one group size per line, in case order (e.g. the files of
// each real commit); else GD_GROUP=K: groups of K; else one group of all.
// Returns the group boundaries 0 = c_0 < c_1 < ... = total. The CPU tools
// give one thread per file of a group (at most OMP_NUM_THREADS).
[[maybe_unused]] static std::vector<int> op_cuts(int total, int K) {
  std::vector<int> cuts(1, 0);
  if (const char *f = getenv("GD_SIZES")) {
    FILE *in = fopen(f, "r");
    if (!in) { perror(f); exit(2); }
    long n;
    while (fscanf(in, "%ld", &n) == 1 && cuts.back() < total)
      if (n > 0) cuts.push_back((int)std::min<long>(total, cuts.back() + n));
    fclose(in);
  }
  if (K <= 0) K = std::max(1, total);
  while (cuts.back() < total) cuts.push_back(std::min(total, cuts.back() + K));
  return cuts;
}

static double now_ms() {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

}  // namespace gd
