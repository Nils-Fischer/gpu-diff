// CPU setup, Git compaction/script, and GPU-only fallback callbacks.
// The CPU has no active histogram or Myers search path in this driver.
#define HIST_EXTERNAL_FALLBACK
#include "../fuzz/histogram.h"
#include <omp.h>
typedef int (*Fallback)(void *,int,int,int,int,int,int,bool *,bool *);
typedef struct {
  HistCase *cs; long n,lines,scratch; int32_t *input,*meta,*offsets;
  Fallback fallback; void *state; long callbacks;
} Bridge;
static __thread Bridge *active;
static __thread int active_case;
int xdl_fall_back_diff(xdfenv_t *e,xpparam_t const *p UNUSED,long a,long na,long b,long nb) {
  Bridge *h=active; int c=active_case;
  int swap=e->xdf1.recs!=h->cs[c].env.xdf1.recs;
  int rc;
  // DeviceContext and scratch belong to one callback at a time. Other
  // compaction workers can continue while this worker waits for the GPU.
  #pragma omp critical(hist_gpu_callback)
  {
    h->callbacks++;
    rc=h->fallback(h->state,c,a-1,na,b-1,nb,swap,e->xdf1.changed+a-1,e->xdf2.changed+b-1);
  }
  return rc;
}
void *hist_open(const char *path) {
  FILE *f=fopen(path,"r");if(!f) return NULL;
  Bridge *h=calloc(1,sizeof(*h));h->n=hist_read(f);h->cs=calloc(h->n,sizeof(*h->cs));
  h->meta=calloc(h->n*8+1,sizeof(int32_t));h->offsets=calloc(h->n*2+1,sizeof(int32_t));
  for(int c=0;c<h->n;c++) {
    HistCase *x=h->cs+c;x->minimal=hist_read(f);x->indent=hist_read(f);x->a=hist_read_file(f);x->b=hist_read_file(f);
    hist_prepare_file(&x->env.xdf1,&x->a);hist_prepare_file(&x->env.xdf2,&x->b);
    h->lines+=x->a.n+x->b.n;
  }
  fclose(f);h->input=calloc(h->lines+1,sizeof(int32_t));long at=0;
  for(int c=0;c<h->n;c++) {
    HistCase *x=h->cs+c;long ns[2]={x->a.n,x->b.n};HistInput *xs[2]={&x->a,&x->b};
    size_t cap=1;while(cap<(size_t)(ns[0]+ns[1])*2+1) cap*=2;
    long *keys=malloc(cap*sizeof(long));int32_t *vals=calloc(cap,sizeof(int32_t));int nk=0;
    int32_t *m=h->meta+c*8;m[0]=at;m[2]=ns[0];m[3]=ns[1];m[5]=h->scratch;
    for(int side=0;side<2;side++) {
      h->offsets[c*2+side]=at;if(side) m[1]=at;
      for(long i=0;i<ns[side];i++) {
        long key=xs[side]->ids[i];size_t slot=((size_t)key*11400714819323198485ull)&(cap-1);
        while(vals[slot]&&keys[slot]!=key) slot=(slot+1)&(cap-1);
        if(!vals[slot]) {keys[slot]=key;vals[slot]=++nk;}
        h->input[at++]=vals[slot]-1;
      }
    }
    m[4]=nk;h->scratch+=3L*nk+5L*(ns[0]+ns[1])+6+1024;
    free(keys);free(vals);
  }
  return h;
}
long hist_size(void *v,int kind) {
  Bridge *h=v;return kind==0?h->n:kind==1?h->lines:h->scratch;
}
int32_t *hist_data(void *v,int kind) { Bridge *h=v;return kind?h->meta:h->input; }
long hist_post(void *v,int32_t *chg,Fallback callback,void *state,int nt) {
  Bridge *h=v;h->fallback=callback;h->state=state;
  #pragma omp parallel for num_threads(nt) schedule(dynamic,1)
  for(int c=0;c<h->n;c++) {
    active=h;active_case=c;HistCase *x=h->cs+c;long na=x->a.n,nb=x->b.n;
    for(long i=0;i<na;i++) x->env.xdf1.changed[i]=chg[h->offsets[c*2]+i]!=0;
    for(long i=0;i<nb;i++) x->env.xdf2.changed[i]=chg[h->offsets[c*2+1]+i]!=0;
    long flags=XDF_HISTOGRAM_DIFF|(x->indent?XDF_INDENT_HEURISTIC:0);
    if(xdl_change_compact(&x->env.xdf1,&x->env.xdf2,flags)||xdl_change_compact(&x->env.xdf2,&x->env.xdf1,flags)||xdl_build_script(&x->env,&x->script)) abort();
  }
  return h->callbacks;
}
void hist_emit(void *v) {Bridge *h=v;for(int c=0;c<h->n;c++) hist_print(h->cs+c);}
void hist_close(void *v) {
  Bridge *h=v;for(int c=0;c<h->n;c++) hist_free(h->cs+c);
  free(h->cs);free(h->input);free(h->meta);free(h->offsets);free(h);
}
// The call site takes fresh addresses after callbacks. This keeps Mojo's
// owning buffer values alive while C holds their untracked pointers.
void hist_keepalive(void *first UNUSED, ...) {}
