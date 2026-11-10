// The C baseline: git's unmodified xdiffi.c over the same case file as
// bench.bend. It reads every case first, then times only xdl_do_diff, both
// xdl_change_compact calls and xdl_build_script, the work bench.bend times.
// Cases run in parallel with OpenMP (OMP_NUM_THREADS), one case per task.
// stdout: the oracle's output. stderr: "ms <diff> threads <n>".
// With a second argument, it also writes each case's diff time in ns there.
//
//   gcc -std=c11 -O2 -fopenmp -w -I fuzz bench/core.c -o bench/core
#include "../fuzz/xinclude.h"
#include "../fuzz/vendor/xdiffi.c"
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
int xdl_prepare_env(mmfile_t *a, mmfile_t *b, xpparam_t const *p UNUSED, xdfenv_t *e) {
  prepare_file(&e->xdf1, (Input *)a->ptr);
  prepare_file(&e->xdf2, (Input *)b->ptr);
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
typedef struct { int minimal, indent; Input a, b; xdchange_t *s; long ns; } Case;

static long now_ns(void) {
  struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1000000000L + t.tv_nsec;
}
static void run(Case *c) {
  long t = now_ns();
  mmfile_t ma = {(char *)&c->a, 0}, mb = {(char *)&c->b, 0};
  xpparam_t p; memset(&p, 0, sizeof(p));
  p.flags = (c->minimal ? XDF_NEED_MINIMAL : 0) | (c->indent ? XDF_INDENT_HEURISTIC : 0);
  xdfenv_t e;
  if (xdl_do_diff(&ma, &mb, &p, &e)) abort();
  xdl_change_compact(&e.xdf1, &e.xdf2, p.flags);
  xdl_change_compact(&e.xdf2, &e.xdf1, p.flags);
  if (xdl_build_script(&e, &c->s)) abort();
  xdl_free_env(&e);
  c->ns = now_ns() - t;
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
  long t = now_ns();
  #pragma omp parallel for schedule(dynamic, 1)
  for (long c = 0; c < count; c++) run(&cs[c]);
  long ms = (now_ns() - t) / 1000000;
  for (long c = 0; c < count; c++) {
    long k = 0;
    for (xdchange_t *q = cs[c].s; q; q = q->next) k++;
    printf("%ld 0 0\n", k);
    for (xdchange_t *q = cs[c].s; q; q = q->next) printf("%ld %ld %ld %ld\n", q->i1, q->i2, q->chg1, q->chg2);
  }
  fprintf(stderr, "ms %ld threads %d\n", ms, omp_get_max_threads());
  if (argc > 2) {
    FILE *o = fopen(argv[2], "w");
    for (long c = 0; c < count; c++) fprintf(o, "%ld\n", cs[c].ns);
    fclose(o);
  }
  return 0;
}
