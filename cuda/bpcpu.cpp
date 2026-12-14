// Optimized CPU version of the bit-parallel minimal diff: the full diff (the
// kept lines of every pair), not only the LCS length.
//
//   bpcpu [--check] [--script FILE] CASES   (GD_GROUP=K or GD_SIZES=FILE:
//   diff operations one after another, see op_cuts in host.h)
//
// It is ../gpu/lcs-cpu.c (64-bit words, OpenMP over pairs, hash reductions,
// one Eq mask per frequent symbol, certified band doubled until exact) plus
// what a diff needs: V of every column is kept inside the band, then a
// traceback marks the kept lines. Same input, output and checker as gpudiff
// (host.h), so the four cells (Myers / bit-parallel x CPU / GPU) compare the
// same work.
// The timer starts with the ids in memory and the thread pool awake; it
// includes all allocations.
#include <omp.h>
#include "host.h"

using namespace gd;

namespace {

int clz64(uint64_t x) { return x ? __builtin_clzll(x) : 64; }

// Rows removed at once from row r: the run of 1 bits from bit r down.
int up_run64(uint64_t word, int r) {
  int b = r & 63;
  return std::min(clz64(~(word << (63 - b))), b + 1);
}

struct Scratch {  // per thread, reused across pairs
  std::vector<int32_t> keys, index, ai, ka, kb, pa, pb, freq, head, next, di;
  std::vector<char> mark;
  std::vector<uint64_t> eq, v;
  // V of the band, every column. Grown without copy or zeroing: every word
  // the traceback reads is written by the last pass.
  uint64_t *store = nullptr;
  long store_cap = 0;
  ~Scratch() { free(store); }
  std::vector<long> base;  // per column: offset of its first stored word
  std::vector<int> wlo;    // per column: first stored word
};

// Band DP with the V words of every column kept, then the traceback.
// a, b: dense symbols in [0, nk). Returns the LCS; keep(i, j) per pair.
template <class Keep>
int band_diff(const int32_t *a, int n, const int32_t *b, int m, int nk, Scratch &S, Keep keep) {
  int w = (n + 63) / 64;
  S.freq.assign(nk, 0); S.head.assign(nk, -1); S.next.resize(n); S.di.resize(nk);
  for (int i = 0; i < n; i++) { int id = a[i]; S.freq[id]++; S.next[i] = S.head[id]; S.head[id] = i; }
  int nd = 0, threshold = std::max(4, w / 8);
  for (int i = 0; i < nk; i++)
    S.di[i] = ((size_t)nk * w * 8 <= 262144 || S.freq[i] >= threshold) ? nd++ : -1;
  S.eq.assign((size_t)(nd + 1) * w, 0);
  uint64_t *eq = S.eq.data(), *scratch = eq + (size_t)nd * w;
  for (int i = 0; i < n; i++) { int d = S.di[a[i]]; if (d >= 0) eq[(size_t)d * w + i / 64] |= 1ull << (i % 64); }
  S.v.resize(w);
  S.base.resize(m); S.wlo.resize(m);
  int up = m > n ? m - n : 0, down = n > m ? n - m : 0, e = 16, length;
  bool full;
  for (;;) {
    full = 2 * e + up + down >= n / 2;
    uint64_t *v = S.v.data();
    std::fill(v, v + w, ~0ull);
    long words = 0;  // storage: the band words of each column
    for (int j = 0; j < m; j++) {
      int lo = full ? 0 : std::max(0, j - e - up), hi = full ? n - 1 : std::min(n - 1, j + e + down);
      S.wlo[j] = lo / 64; S.base[j] = words;
      words += lo <= hi ? hi / 64 - lo / 64 + 1 : 0;
    }
    if (S.store_cap < words) {
      free(S.store);
      S.store_cap = std::max(words, 2 * S.store_cap);
      S.store = (uint64_t *)malloc(S.store_cap * sizeof(uint64_t));
      if (!S.store) abort();
    }
    uint64_t *st = S.store;
    for (int j = 0; j < m; j++) {
      int id = b[j], d = S.di[id];
      uint64_t *q = d >= 0 ? eq + (size_t)d * w : scratch;
      if (d < 0) for (int p = S.head[id]; p >= 0; p = S.next[p]) q[p / 64] |= 1ull << (p % 64);
      uint64_t carry = 0, *out = st + S.base[j];
      if (full) {
        for (int i = 0; i < w; i++) {
          uint64_t old = v[i], u = old & q[i], sum = old + u, cy = sum < old, sum2 = sum + carry;
          carry = cy | (sum2 < sum);
          out[i] = v[i] = sum2 | (old & ~q[i]);
        }
      } else {
        int lo = std::max(0, j - e - up), hi = std::min(n - 1, j + e + down);
        for (int i = lo / 64; lo <= hi && i <= hi / 64; i++) {
          uint64_t mask = ~0ull;
          if (i == lo / 64) mask &= ~0ull << (lo % 64);
          if (i == hi / 64 && hi % 64 != 63) mask &= (1ull << (hi % 64 + 1)) - 1;
          uint64_t bits = q[i] & mask, old = v[i], u = old & bits, sum = old + u, cy = sum < old,
                   sum2 = sum + carry;
          carry = cy | (sum2 < sum);
          out[i - lo / 64] = v[i] = sum2 | (old & ~bits);
        }
      }
      if (d < 0) for (int p = S.head[id]; p >= 0; p = S.next[p]) q[p / 64] = 0;
    }
    length = 0;
    for (int i = 0; i < w; i++) {
      uint64_t mask = (i == w - 1 && n % 64) ? (1ull << (n % 64)) - 1 : ~0ull;
      length += __builtin_popcountll(~v[i] & mask);
    }
    if (full || std::min(n, m) - length <= e) break;
    e *= 2;
  }

  // Traceback from (n, m). V word wi after column c: stored if in the band of
  // c; above it (lower rows) frozen at the last column that held it; below
  // it (rows not reached yet) all ones.
  const uint64_t *st = S.store;
  auto vword = [&](int r, int c) -> uint64_t {
    int wi = r >> 6;
    if (full) return st[S.base[c] + wi];
    int hi = std::min(n - 1, c + e + down);
    if (wi > hi / 64) return ~0ull;
    if (wi < S.wlo[c]) c = std::min(c, 64 * (wi + 1) + e + up - 1);  // last column with wlo <= wi
    return st[S.base[c] + wi - S.wlo[c]];
  };
  auto match = [&](int r, int c) {
    if (a[r] != b[c]) return false;
    return full || (r >= c - e - up && r <= c + e + down);
  };
  int i = n, j = m;
  while (i > 0 && j > 0) {
    int r = i - 1, c = j - 1;
    if (match(r, c)) { keep(r, c); i--; j--; continue; }
    uint64_t word = vword(r, c);
    if ((word >> (r & 63)) & 1) i -= up_run64(word, r);
    else j--;
  }
  return length;
}

// One pair: the reductions of host.h (trim, drop one-side lines, trim) with a
// hash table, then band_diff on the inner part. Fills meta and marks.
void diff_pair(const int32_t *ids, long off, int N, int M, uint8_t *marks, int *q, Scratch &S) {
  const int32_t *a = ids + off, *b = ids + off + N;
  uint8_t *mr = marks + off, *mc = marks + off + N;
  int mn = std::min(N, M), p = 0, s = 0;
  while (p < mn && a[p] == b[p]) p++;
  while (s < mn - p && a[N - 1 - s] == b[M - 1 - s]) s++;
  for (int i = 0; i < N; i++) mr[i] = !(i < p || i >= N - s);
  for (int j = 0; j < M; j++) mc[j] = !(j < p || j >= M - s);
  int n = N - p - s, m = M - p - s;
  q[P1] = p; q[S1] = s; q[N1] = 0; q[M1] = 0; q[P2] = 0; q[S2] = 0; q[RES] = 0; q[RW] = 0;
  if (n <= 0 || m <= 0) return;
  size_t cap = 8;
  while (cap < (size_t)n * 2) cap *= 2;
  S.keys.assign(cap, 0); S.index.resize(cap); S.ai.resize(n);
  int nk = 0;
  for (int i = 0; i < n; i++) {
    uint32_t k = a[p + i];
    size_t t = (k * 2654435761u) & (cap - 1);
    while (S.keys[t] && S.keys[t] != (int32_t)k) t = (t + 1) & (cap - 1);
    if (!S.keys[t]) { S.keys[t] = k; S.index[t] = nk++; }
    S.ai[i] = S.index[t];
  }
  S.mark.assign(nk, 0); S.ka.resize(n); S.kb.resize(m); S.pa.resize(n); S.pb.resize(m);
  int n1 = 0, m1 = 0;
  for (int j = 0; j < m; j++) {
    uint32_t k = b[p + j];
    size_t t = (k * 2654435761u) & (cap - 1);
    while (S.keys[t] && S.keys[t] != (int32_t)k) t = (t + 1) & (cap - 1);
    if (S.keys[t]) { S.mark[S.index[t]] = 1; S.kb[m1] = S.index[t]; S.pb[m1++] = p + j; }
  }
  for (int i = 0; i < n; i++)
    if (S.mark[S.ai[i]]) { S.ka[n1] = S.ai[i]; S.pa[n1++] = p + i; }
  int mn2 = std::min(n1, m1), p2 = 0, s2 = 0;
  while (p2 < mn2 && S.ka[p2] == S.kb[p2]) { mr[S.pa[p2]] = 0; mc[S.pb[p2]] = 0; p2++; }
  while (s2 < mn2 - p2 && S.ka[n1 - 1 - s2] == S.kb[m1 - 1 - s2]) {
    mr[S.pa[n1 - 1 - s2]] = 0; mc[S.pb[m1 - 1 - s2]] = 0; s2++;
  }
  q[N1] = n1; q[M1] = m1; q[P2] = p2; q[S2] = s2;
  int ni = n1 - p2 - s2, mi = m1 - p2 - s2;
  if (ni <= 0 || mi <= 0) return;
  const int32_t *pa = S.pa.data() + p2, *pb = S.pb.data() + p2;
  q[RES] = band_diff(S.ka.data() + p2, ni, S.kb.data() + p2, mi, nk, S,
                     [&](int r, int c) { mr[pa[r]] = 0; mc[pb[c]] = 0; });
}

}  // namespace

int main(int argc, char **argv) {
  bool chk = false;
  const char *path = nullptr, *script = nullptr;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--check")) chk = true;
    else if (!strcmp(argv[i], "--script") && i + 1 < argc) script = argv[++i];
    else path = argv[i];
  }
  if (!path) { fputs("usage: bpcpu [--check] [--script FILE] CASES   (GD_GROUP=K or GD_SIZES=FILE)\n", stderr); return 2; }
  Input in = read_input(path);
  Layout L = make_layout(in);
  std::vector<int32_t> ids(L.lines);
  std::vector<uint8_t> marks(L.lines);
  std::vector<int> meta((size_t)L.count * META);
  stage(in, L, ids.data());
  int nt = omp_get_max_threads();
  std::vector<Scratch> scr(nt);
  volatile int spin = 0;
#pragma omp parallel
  { spin++; }

  // Diff operations (op_cuts in host.h) run one after another, the files of
  // one operation in parallel, largest first.
  int K = getenv("GD_GROUP") ? atoi(getenv("GD_GROUP")) : 0;
  if (K <= 0 || K > L.count) K = std::max(1, L.count);
  std::vector<int> rank(L.count);   // place of each case in the largest-first order
  for (int k = 0; k < L.count; k++) rank[L.order[k]] = k;
  std::vector<int> cuts = op_cuts(L.count, K);
  std::vector<std::vector<int>> ops;
  for (size_t gi = 0; gi + 1 < cuts.size(); gi++) {
    std::vector<int> g;
    for (int c = cuts[gi]; c < cuts[gi + 1]; c++) g.push_back(c);
    std::sort(g.begin(), g.end(), [&](int p, int q) { return rank[p] < rank[q]; });
    ops.push_back(g);
  }

  double t0 = now_ms();
  for (const std::vector<int> &g : ops) {
    int ng = (int)g.size(), th = std::min(ng, nt);   // one thread per file
#pragma omp parallel for schedule(dynamic, 1) num_threads(th)
    for (int k = 0; k < ng; k++) {
      int c = g[k];
      diff_pair(ids.data(), L.off[c], L.N[c], L.M[c], marks.data(), meta.data() + (long)c * META,
                scr[omp_get_thread_num()]);
    }
  }
  double ms = now_ms() - t0;
  fprintf(stderr, "bpcpu: %d cases, %.3f ms, %d threads, %d operations\n", L.count, ms, nt,
          (int)ops.size());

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
