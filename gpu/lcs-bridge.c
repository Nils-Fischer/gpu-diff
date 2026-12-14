// Host side of gpu/lcs.mojo: input layout and the small plans between kernels.
// Rows are the longer side of a case, columns the shorter side.
// Each side starts at a multiple of 32 lines. All row sides come first.
#include "lcs-input.h"
#define NOBAND (1 << 30)
// LCS_NOREDUCE=1 keeps every line: only to time the DP on the whole band.
static int noreduce;
typedef struct {
 LcsInput *in; int count, rwords, words; long slots;
 int *rw, *cw, *n1, *m1, *tried;
 int wn[7]; long wtasks[7], wcols[7]; int *wlist[7];
} Plan;
static int rows(Plan *p, int c) { return p->in->cases[c].m; }
static int cols(Plan *p, int c) { return p->in->cases[c].n; }
void *lcs_load(const char *path) {
#ifdef __APPLE__
 fputs("GPU runs are disabled on macOS; use cds2 Slurm\n", stderr); exit(2);
#endif
 noreduce = getenv("LCS_NOREDUCE") && atoi(getenv("LCS_NOREDUCE"));
 Plan *p = calloc(1, sizeof(*p)); p->in = lcs_open(path); int n = p->count = p->in->count;
 p->rw = malloc((n + 1) * sizeof(int)); p->cw = malloc((n + 1) * sizeof(int));
 p->n1 = malloc((n + 1) * sizeof(int)); p->m1 = malloc((n + 1) * sizeof(int)); p->tried = malloc((n + 1) * sizeof(int));
 long w = 0;
 for (int c = 0; c < n; c++) {
  if (rows(p, c) > 65536) { fputs("GPU side exceeds 65536 lines\n", stderr); exit(2); }
  p->rw[c] = w; w += (rows(p, c) + 31) / 32; p->slots += rows(p, c) + rows(p, c) / 2 + 8; p->tried[c] = 1;
 }
 p->rwords = w;
 for (int c = 0; c < n; c++) { p->cw[c] = w; w += (cols(p, c) + 31) / 32; }
 if (w * 32 > INT32_MAX || p->slots * 2 > INT32_MAX) { fputs("offset overflow\n", stderr); exit(2); }
 p->words = w; return p;
}
long lcs_size(void *v, int k) { Plan *p = v; return k == 0 ? p->count : k == 1 ? p->words : k == 2 ? p->rwords : p->slots; }
// Before the timer: the parsed ids, in the layout above, in the upload buffer.
void lcs_stage(void *v, int32_t *ids) {
 Plan *p = v; memset(ids, 0, (size_t)p->words * 32 * sizeof(*ids));
 for (int c = 0; c < p->count; c++) {
  LcsCase *x = p->in->cases + c;
  memcpy(ids + (long)p->rw[c] * 32, p->in->ids + x->b, (size_t)x->m * sizeof(*ids));
  memcpy(ids + (long)p->cw[c] * 32, p->in->ids + x->a, (size_t)x->n * sizeof(*ids));
 }
}
// meta: row start, rows, column start, columns, prefix, suffix, table start, table slots.
void lcs_plan1(void *v, int32_t *owner, int32_t *meta) {
 Plan *p = v; long slot = 0;
 for (int c = 0; c < p->count; c++) {
  int n = rows(p, c), m = cols(p, c), cap = n + n / 2 + 8, *q = meta + c * 8;
  q[0] = p->rw[c] * 32; q[1] = n; q[2] = p->cw[c] * 32; q[3] = m; q[4] = q[5] = noreduce ? 0 : m; q[6] = slot; q[7] = cap; slot += cap;
  for (int w = 0; w < (n + 31) / 32; w++) owner[p->rw[c] + w] = c;
  for (int w = 0; w < (m + 31) / 32; w++) owner[p->cw[c] + w] = c;
 }
}
// From the keep masks: the place of each 1024-line block and of each side in the
// packed array. meta3: row start, rows, column start, columns, prefix, suffix.
// Returns the number of Eq columns of the first pass.
long lcs_plan2(void *v, int32_t *keep, int32_t *blockbase, int32_t *meta3, int32_t *pm) {
 Plan *p = v; long rank = 0, ecols = 0;
 for (int c = 0; c < p->count; c++) {
  int nw = (rows(p, c) + 31) / 32, *q = meta3 + c * 8; q[0] = rank;
  for (int w = p->rw[c]; w < p->rw[c] + nw; w++) { if (w % 32 == 0) blockbase[w / 32] = rank; rank += __builtin_popcount(keep[w]); }
  q[1] = p->n1[c] = rank - q[0];
 }
 for (int c = 0; c < p->count; c++) {
  int mw = (cols(p, c) + 31) / 32, *q = meta3 + c * 8; q[2] = rank;
  for (int w = p->cw[c]; w < p->cw[c] + mw; w++) { if (w % 32 == 0) blockbase[w / 32] = rank; rank += __builtin_popcount(keep[w]); }
  q[3] = p->m1[c] = rank - q[2];
  q[4] = q[5] = noreduce ? 0 : q[1] < q[3] ? q[1] : q[3]; q[6] = q[7] = 0; pm[c] = ecols; ecols += q[3];
 }
 return ecols;
}
// Cases without a certified result get a wider window: R words in each lane.
// The failed pass gives an upper bound on the inserts, so the next width is enough.
int lcs_wide_plan(void *v, int32_t *result) {
 Plan *p = v; int fail = 0;
 for (int k = 0; k < 7; k++) { free(p->wlist[k]); p->wlist[k] = malloc((p->count + 1) * sizeof(int)); p->wn[k] = 0; p->wtasks[k] = p->wcols[k] = 0; }
 for (int c = 0; c < p->count; c++) {
  if (result[c] >= 0) continue;
  long ins = -1 - (long)result[c], d = p->n1[c] - p->m1[c], bits = ins >= NOBAND ? labs(d) + 512 : 2 * ins + d + 32;
  int full = 1, need = 1, r = p->tried[c] * 2, k = 0;
  while (full * 32 < (p->n1[c] + 31) / 32) full *= 2;
  while (need * 1024L < bits) need *= 2;
  if (p->tried[c] >= full) { fputs("full table without a result\n", stderr); exit(3); }
  if (r < need) r = need;
  if (r > full) r = full;
  p->tried[c] = r; while ((1 << k) < r) k++;
  p->wlist[k][p->wn[k]++] = c; p->wtasks[k] += (p->m1[c] + 31) / 32; p->wcols[k] += p->m1[c]; fail++;
 }
 return fail;
}
// As lcs_wide_plan, when the GPU made meta3 (the packed sizes).
int lcs_wide_plan_gpu(void *v, int32_t *result, int32_t *meta3) {
 Plan *p = v;
 for (int c = 0; c < p->count; c++) { p->n1[c] = meta3[c * 8 + 1]; p->m1[c] = meta3[c * 8 + 3]; }
 return lcs_wide_plan(v, result);
}
// All cases of this round in one list: (case, log2 R). Tasks: (case, first
// column, log2 R), 32 columns each. pm: the first Eq int of the case.
// Returns the Eq size in ints; out: list length, task count.
long lcs_wide_fill_all(void *v, int32_t *list, int32_t *tasks, int32_t *pm, int32_t *out) {
 Plan *p = v; long nl = 0, nt = 0, size = 0;
 for (int k = 1; k < 7; k++)
  for (int i = 0; i < p->wn[k]; i++) {
   int c = p->wlist[k][i]; list[nl * 2] = c; list[nl * 2 + 1] = k; nl++; pm[c] = size; size += (long)p->m1[c] * 32 << k;
   for (int c0 = 0; c0 < p->m1[c]; c0 += 32) { tasks[nt * 3] = c; tasks[nt * 3 + 1] = c0; tasks[nt * 3 + 2] = k; nt++; }
  }
 if (size > INT32_MAX) { fputs("wide Eq offset overflow\n", stderr); exit(2); }
 out[0] = nl; out[1] = nt; return size;
}
long lcs_wide_size(void *v, int k, int what) { Plan *p = v; return what == 0 ? p->wn[k] : what == 1 ? p->wtasks[k] : p->wcols[k]; }
void lcs_wide_fill(void *v, int k, int32_t *list, int32_t *tasks, int32_t *pm) {
 Plan *p = v; long t = 0, col = 0;
 for (int i = 0; i < p->wn[k]; i++) {
  int c = list[i] = p->wlist[k][i]; pm[c] = col; col += p->m1[c];
  for (int c0 = 0; c0 < p->m1[c]; c0 += 32) { tasks[t * 2] = c; tasks[t * 2 + 1] = c0; t++; }
 }
}
void lcs_emit(void *v, int32_t *lengths) { Plan *p = v; for (int c = 0; c < p->count; c++) printf("%d\n", rows(p, c) + cols(p, c) - 2 * lengths[c]); }
int lcs_noreduce(void) { return noreduce; }
double lcs_ms(void) { return lcs_now() / 1e6; }
