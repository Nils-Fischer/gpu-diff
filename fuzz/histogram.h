// Prepared-record histogram harness. Sources: unmodified Git v2.54.0.
#include "hist-include.h"
#include "vendor/xdiffi-histogram.c"
#include "hist-support.h"
#ifdef HIST_PROFILE
#include "../build/histogram-profile.inc"
#else
#include "vendor/xhistogram.c"
#endif

static long hist_ns(void) {
  struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1000000000L + t.tv_nsec;
}

typedef struct { long *ids; int *indents; long n; } HistInput;
static long hist_read(FILE *in) {
  long v; if (fscanf(in, "%ld", &v) != 1) { fprintf(stderr,"bad input\n"); exit(2); }
  return v;
}
static HistInput hist_read_file(FILE *in) {
  HistInput a; a.n=hist_read(in);
  a.ids=malloc((a.n+1)*sizeof(long)); a.indents=malloc((a.n+1)*sizeof(int));
  for(long i=0;i<a.n;i++) { a.ids[i]=hist_read(in); a.indents[i]=(int)hist_read(in)-1; }
  return a;
}
static void hist_prepare_file(xdfile_t *f, HistInput *a) {
  memset(f,0,sizeof(*f)); f->nrec=f->nreff=a->n; f->dend=a->n-1;
  f->recs=calloc(a->n+1,sizeof(*f->recs));
  f->reference_index=calloc(a->n+1,sizeof(size_t));
  f->changed=calloc(a->n+2,sizeof(bool)); f->changed++;
  for(long i=0;i<a->n;i++) {
    size_t n=a->indents[i]<0?0:(size_t)a->indents[i]+1;
    uint8_t *p=malloc(n+1); memset(p,' ',n); if(n) p[n-1]='X';
    f->recs[i]=(xrecord_t){p,n,(size_t)a->ids[i]}; f->reference_index[i]=i;
  }
}
static __thread xdfenv_t *hist_pre;
int xdl_prepare_env(mmfile_t *a UNUSED,mmfile_t *b UNUSED,xpparam_t const *p UNUSED,xdfenv_t *e) {
  *e=*hist_pre; return 0;
}
static void hist_free_file(xdfile_t *f) {
  for(size_t i=0;i<f->nrec;i++) free((void *)f->recs[i].ptr);
  free(f->recs); free(f->reference_index); free(f->changed-1);
}
void xdl_free_env(xdfenv_t *e) { hist_free_file(&e->xdf1); hist_free_file(&e->xdf2); }
uint64_t xdl_bogosqrt(uint64_t n) { uint64_t i; for(i=1;n;n>>=2) i<<=1; return i; }
int xdl_do_patience_diff(xpparam_t const *p UNUSED,xdfenv_t *e UNUSED) { abort(); }
xdchange_t *xdl_get_hunk(xdchange_t **s,xdemitconf_t const *c UNUSED) { return *s; }
int xdl_emit_diff(xdfenv_t *e UNUSED,xdchange_t *s UNUSED,xdemitcb_t *c UNUSED,xdemitconf_t const *f UNUSED) { abort(); }
int xdl_blankline(const char *s UNUSED,long n UNUSED,long f UNUSED) { abort(); }
int regexec_buf(regex_t *r UNUSED,const char *s UNUSED,size_t n UNUSED,size_t k UNUSED,regmatch_t *m UNUSED,int f UNUSED) { abort(); }

// Git's fallback reparses a subfile, then trims and cleans its records.
// Bytes in this harness encode indentation only. Reclassify the supplied
// identities instead, then use Git's exact trim/cleanup and Myers code.
// All allocations, counts, trim, cleanup and search remain inside t0/t1.
#ifndef HIST_EXTERNAL_FALLBACK
int xdl_fall_back_diff(xdfenv_t *e,xpparam_t const *p,long a,long na,long b,long nb) {
#ifdef HIST_PROFILE
  long ft=hist_ns(); hp_fallback_begin(na,nb,p->flags);
#endif
  xdfenv_t sub={0}; xdfile_t *fs[2]={&sub.xdf1,&sub.xdf2};
  xdfile_t *src[2]={&e->xdf1,&e->xdf2}; long starts[2]={a-1,b-1}, ns[2]={na,nb};
  size_t cap=1; while(cap<(size_t)(na+nb)*2+1) cap*=2;
  size_t *keys=malloc(cap*sizeof(size_t)), *vals=calloc(cap,sizeof(size_t));
  xdlclassifier_t cf={0}; cf.flags=p->flags;
  cf.rcrecs=calloc(na+nb+1,sizeof(*cf.rcrecs));
  xdlclass_t *classes=calloc(na+nb+1,sizeof(*classes)); size_t nc=0;
  for(int side=0;side<2;side++) {
    xdfile_t *f=fs[side]; f->nrec=ns[side]; f->dend=ns[side]-1;
    f->recs=calloc(ns[side]+1,sizeof(xrecord_t)); f->changed=calloc(ns[side]+2,sizeof(bool)); f->changed++;
    f->reference_index=malloc((ns[side]+1)*sizeof(size_t));
    for(long i=0;i<ns[side];i++) {
      xrecord_t r=src[side]->recs[starts[side]+i]; size_t key=r.minimal_perfect_hash;
      size_t slot=(key*11400714819323198485ull)&(cap-1);
      while(vals[slot] && keys[slot]!=key) slot=(slot+1)&(cap-1);
      if(!vals[slot]) { keys[slot]=key; vals[slot]=++nc; cf.rcrecs[nc-1]=&classes[nc-1]; }
      size_t id=vals[slot]-1; r.minimal_perfect_hash=id; f->recs[i]=r;
      if(side) classes[id].len2++; else classes[id].len1++;
    }
  }
  if(xdl_optimize_ctxs(&cf,fs[0],fs[1])) abort();
  long ndiags=fs[0]->nreff+fs[1]->nreff+3;
  long *k=malloc((2*ndiags+2)*sizeof(long));
  xdalgoenv_t xe={(long)xdl_bogosqrt(ndiags),XDL_SNAKE_CNT,XDL_HEUR_MIN_COST};
  if(xe.mxcost<XDL_MAX_COST_MIN) xe.mxcost=XDL_MAX_COST_MIN;
  int rc=xdl_recs_cmp(fs[0],0,fs[0]->nreff,fs[1],0,fs[1]->nreff,
    k+fs[1]->nreff+1,k+ndiags+fs[1]->nreff+1,!!(p->flags&XDF_NEED_MINIMAL),&xe);
  memcpy(e->xdf1.changed+a-1,fs[0]->changed,na); memcpy(e->xdf2.changed+b-1,fs[1]->changed,nb);
  for(int side=0;side<2;side++) { free(fs[side]->recs); free(fs[side]->reference_index); free(fs[side]->changed-1); }
  free(k); free(keys); free(vals); free(cf.rcrecs); free(classes);
#ifdef HIST_PROFILE
  hp_fallback_end(hist_ns()-ft);
#endif
  return rc;
}

#endif

typedef struct { int minimal,indent; HistInput a,b; xdfenv_t env; xdchange_t *script; long ns; } HistCase;
static inline void hist_run(HistCase *c) {
  hist_pre=&c->env;
  // The CLI selects histogram last; the case minimal field is metadata.
  xpparam_t p={0}; p.flags=XDF_HISTOGRAM_DIFF|(c->indent?XDF_INDENT_HEURISTIC:0);
  mmfile_t a={0},b={0}; xdfenv_t e;
  long t=hist_ns();
  if(xdl_do_diff(&a,&b,&p,&e) || xdl_change_compact(&e.xdf1,&e.xdf2,p.flags) ||
    xdl_change_compact(&e.xdf2,&e.xdf1,p.flags) || xdl_build_script(&e,&c->script)) abort();
  c->ns=hist_ns()-t;
}
static void hist_print(HistCase *c) {
  long k=0; for(xdchange_t *p=c->script;p;p=p->next) k++;
  printf("%ld 0 0\n",k);
  for(xdchange_t *p=c->script;p;p=p->next) printf("%ld %ld %ld %ld\n",p->i1,p->i2,p->chg1,p->chg2);
}
static void hist_free(HistCase *c) {
  xdl_free_script(c->script); xdl_free_env(&c->env);
  free(c->a.ids);free(c->a.indents);free(c->b.ids);free(c->b.indents);
}
