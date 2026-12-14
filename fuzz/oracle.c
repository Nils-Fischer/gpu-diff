// The oracle: git's unmodified xdiffi.c over prepared records. It reads
// the case format and prints the changed-line count of every case.
#include "xinclude.h"
#include "vendor/xdiffi.c"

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
int main(int argc, char **argv) {
  if (argc != 2) return 2;
  FILE *in = fopen(argv[1], "r");
  if (!in) return 1;
  long count = rd(in);
  for (long c = 0; c < count; c++) {
    int minimal = (int)rd(in), indent = (int)rd(in);
    Input a = rd_file(in), b = rd_file(in);
    mmfile_t ma = {(char *)&a, 0}, mb = {(char *)&b, 0};
    xpparam_t p; memset(&p, 0, sizeof(p));
    p.flags = (minimal ? XDF_NEED_MINIMAL : 0) | (indent ? XDF_INDENT_HEURISTIC : 0);
    xdfenv_t e; xdchange_t *s;
    if (xdl_do_diff(&ma, &mb, &p, &e)) abort();
    xdl_change_compact(&e.xdf1, &e.xdf2, p.flags);
    xdl_change_compact(&e.xdf2, &e.xdf1, p.flags);
    if (xdl_build_script(&e, &s)) abort();
    long k = 0;
    for (xdchange_t *q = s; q; q = q->next) k++;
    printf("%ld 0 0\n", k);
    for (xdchange_t *q = s; q; q = q->next) printf("%ld %ld %ld %ld\n", q->i1, q->i2, q->chg1, q->chg2);
    xdl_free_script(s); xdl_free_env(&e);
    free(a.ids); free(a.indents); free(b.ids); free(b.indents);
  }
  return 0;
}
