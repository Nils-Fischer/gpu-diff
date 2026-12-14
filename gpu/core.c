// The baseline for gpu/climb.sh: git's unmodified xdiffi.c, as in
// bench/core.c, but every case's records are built before the timer. So the
// time is xdl_do_diff's Myers part, both xdl_change_compact calls and
// xdl_build_script, the work gpu/xdiff.mojo times. bench/core.c also times
// one malloc per line for the records, which is test-harness overhead.
// Cases run in parallel with OpenMP (OMP_NUM_THREADS), one case per task;
// GD_GROUP=K or GD_SIZES=FILE: diff operations one after another.
// stdout: the oracle's output. stderr: "ms <diff> threads <n>", ms with
// three decimals.
#include "../fuzz/xinclude.h"
#include "../fuzz/vendor/xdiffi.c"
#include "xprepare-min.h"
#include <omp.h>
#include <time.h>

typedef struct { long *ids; int *indents; long n; } Input;

static void prepare_file(xdfile_t *f, Input *in) {
  memset(f, 0, sizeof(*f));
  f->nrec = f->nreff = in->n;
  f->dend = in->n - 1;
  f->recs = calloc(in->n + 1, sizeof(*f->recs));
  f->reference_index = calloc(in->n + 1, sizeof(*f->reference_index));
  f->changed = calloc(in->n + 2, sizeof(bool));
  f->changed++;
  for (long i = 0; i < in->n; i++) {
    int ind = in->indents[i];
    size_t size = ind < 0 ? 0 : (size_t)ind + 1;
    uint8_t *bytes = malloc(size + 1);
    memset(bytes, ' ', size);
    if (size) bytes[size - 1] = 'X';
    f->recs[i] = (xrecord_t){bytes, size, (size_t)in->ids[i]};
    f->reference_index[i] = i;
  }
}
// xdl_do_diff calls this: hand out the records built before the timer.
static __thread xdfenv_t *pre;
int xdl_prepare_env(mmfile_t *a UNUSED, mmfile_t *b UNUSED, xpparam_t const *p UNUSED, xdfenv_t *e) {
  *e = *pre;
  return 0;
}
static void free_file(xdfile_t *f) {
  for (size_t i = 0; i < f->nrec; i++) free((void *)f->recs[i].ptr);
  free(f->recs); free(f->reference_index); free(f->changed - 1);
}
void xdl_free_env(xdfenv_t *e) { free_file(&e->xdf1); free_file(&e->xdf2); }
uint64_t xdl_bogosqrt(uint64_t n) { uint64_t i; for (i = 1; n > 0; n >>= 2) i <<= 1; return i; }
int xdl_do_patience_diff(xpparam_t const *p UNUSED, xdfenv_t *e UNUSED) { abort(); }
int xdl_do_histogram_diff(xpparam_t const *p UNUSED, xdfenv_t *e UNUSED) { abort(); }
int xdl_fall_back_diff(xdfenv_t *e UNUSED, xpparam_t const *p UNUSED, long a UNUSED, long b UNUSED, long c UNUSED, long d UNUSED) { abort(); }
xdchange_t *xdl_get_hunk(xdchange_t **s, xdemitconf_t const *c UNUSED) { return *s; }
int xdl_emit_diff(xdfenv_t *e UNUSED, xdchange_t *s UNUSED, xdemitcb_t *c UNUSED, xdemitconf_t const *f UNUSED) { abort(); }
int xdl_blankline(const char *s UNUSED, long n UNUSED, long f UNUSED) { abort(); }
int regexec_buf(regex_t *r UNUSED, const char *s UNUSED, size_t n UNUSED, size_t k UNUSED, regmatch_t *m UNUSED, int f UNUSED) { abort(); }

static long rd(FILE *in) { long v; if (fscanf(in, "%ld", &v) != 1) { fprintf(stderr, "bad input\n"); exit(2); } return v; }
static Input rd_file(FILE *in) {
  Input r; r.n = rd(in);
  r.ids = malloc(sizeof(long) * (r.n + 1));
  r.indents = malloc(sizeof(int) * (r.n + 1));
  for (long i = 0; i < r.n; i++) { r.ids[i] = rd(in); r.indents[i] = (int)rd(in) - 1; }
  return r;
}
typedef struct { int minimal, indent; Input a, b; xdchange_t *s; long ns; xdfenv_t env; } Case;

static long now_ns(void) {
  struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1000000000L + t.tv_nsec;
}
static void run(Case *c) {
  pre = &c->env;
  long t = now_ns();
  mmfile_t ma = {(char *)&c->a, 0}, mb = {(char *)&c->b, 0};
  xpparam_t p; memset(&p, 0, sizeof(p));
  p.flags = (c->minimal ? XDF_NEED_MINIMAL : 0) | (c->indent ? XDF_INDENT_HEURISTIC : 0);
  /* As xdl_prepare_env: count each line id in both files, then trim the
     common ends and discard the lines with no match (xdl_optimize_ctxs). */
  long nid = 0;
  for (long i = 0; i < c->a.n; i++) if (c->a.ids[i] >= nid) nid = c->a.ids[i] + 1;
  for (long i = 0; i < c->b.n; i++) if (c->b.ids[i] >= nid) nid = c->b.ids[i] + 1;
  xdlclass_t *cls = calloc(nid + 1, sizeof(*cls));
  xdlclass_t **rc = malloc((nid + 1) * sizeof(*rc));
  for (long i = 0; i <= nid; i++) rc[i] = &cls[i];
  for (long i = 0; i < c->a.n; i++) cls[c->a.ids[i]].len1++;
  for (long i = 0; i < c->b.n; i++) cls[c->b.ids[i]].len2++;
  xdlclassifier_t cf = {rc, p.flags};
  if (xdl_trim_ends(&c->env.xdf1, &c->env.xdf2) < 0 ||
      xdl_cleanup_records(&cf, &c->env.xdf1, &c->env.xdf2) < 0) abort();
  xdfenv_t e;
  if (xdl_do_diff(&ma, &mb, &p, &e)) abort();
  xdl_change_compact(&e.xdf1, &e.xdf2, p.flags);
  xdl_change_compact(&e.xdf2, &e.xdf1, p.flags);
  if (xdl_build_script(&e, &c->s)) abort();
  c->ns = now_ns() - t;
  free(rc); free(cls);
}
int main(int argc, char **argv) {
  if (argc < 2) return 2;
  FILE *in = fopen(argv[1], "r");
  if (!in) return 1;
  long count = rd(in);
  Case *cs = calloc(count, sizeof(Case));
  for (long c = 0; c < count; c++) {
    cs[c].minimal = (int)rd(in); cs[c].indent = (int)rd(in);
    cs[c].a = rd_file(in); cs[c].b = rd_file(in);
  }
  fclose(in);
  for (long c = 0; c < count; c++) {
    prepare_file(&cs[c].env.xdf1, &cs[c].a);
    prepare_file(&cs[c].env.xdf2, &cs[c].b);
  }
  /* Diff operations run one after another, the files of one operation in
     parallel. GD_SIZES=FILE: one operation size per line (e.g. the files of
     each real commit); else GD_GROUP=K: K files each; else one of all. */
  long K = getenv("GD_GROUP") ? atol(getenv("GD_GROUP")) : 0;
  if (K <= 0 || K > count) K = count > 0 ? count : 1;
  long *cuts = malloc(sizeof(long) * (count + 2)), nc = 1;
  cuts[0] = 0;
  const char *sz = getenv("GD_SIZES");
  if (sz) {
    FILE *f = fopen(sz, "r");
    long n;
    if (!f) { perror(sz); return 2; }
    while (cuts[nc - 1] < count && fscanf(f, "%ld", &n) == 1)
      if (n > 0) { cuts[nc] = cuts[nc - 1] + n < count ? cuts[nc - 1] + n : count; nc++; }
    fclose(f);
  }
  while (cuts[nc - 1] < count) { cuts[nc] = cuts[nc - 1] + K < count ? cuts[nc - 1] + K : count; nc++; }
  long t = now_ns();
  for (long g = 0; g + 1 < nc; g++) {
    long c0 = cuts[g], c1 = cuts[g + 1];
    int th = c1 - c0 < omp_get_max_threads() ? (int)(c1 - c0) : omp_get_max_threads();  /* one thread per file */
    #pragma omp parallel for schedule(dynamic, 1) num_threads(th)
    for (long c = c0; c < c1; c++) run(&cs[c]);
  }
  double ms = (now_ns() - t) / 1e6;
  for (long c = 0; c < count; c++) {
    long k = 0;
    for (xdchange_t *q = cs[c].s; q; q = q->next) k++;
    printf("%ld 0 0\n", k);
    for (xdchange_t *q = cs[c].s; q; q = q->next) printf("%ld %ld %ld %ld\n", q->i1, q->i2, q->chg1, q->chg2);
  }
  fprintf(stderr, "ms %.3f threads %d\n", ms, omp_get_max_threads());
  if (argc > 2) {
    FILE *o = fopen(argv[2], "w");
    for (long c = 0; c < count; c++) fprintf(o, "%ld\n", cs[c].ns);
    fclose(o);
  }
  return 0;
}
