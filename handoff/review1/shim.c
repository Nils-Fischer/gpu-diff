#include "xinclude.h"
#include "../src/xdiffi.c"

typedef struct { const uint64_t *ids; const int *indents; long n; } Input;
static void prepare_file(xdfile_t *f, Input *in) {
 memset(f,0,sizeof(*f)); f->nrec=f->nreff=in->n; f->dend=in->n-1;
 f->recs=calloc(in->n+1,sizeof(*f->recs));
 f->reference_index=calloc(in->n+1,sizeof(*f->reference_index));
 f->changed=calloc(in->n+2,sizeof(bool)); f->changed++;
 for(long i=0;i<in->n;i++) {
  int ind=in->indents?in->indents[i]:0;
  if(ind < -1 || ind>200) abort();
  size_t size=ind<0?0:ind+1;
  uint8_t *bytes=malloc(size+1); memset(bytes,' ',size); if(size)bytes[size-1]='X';
  f->recs[i]=(xrecord_t){bytes,size,in->ids[i]}; f->reference_index[i]=i;
 }
}
int xdl_prepare_env(mmfile_t *a,mmfile_t *b,xpparam_t const *p UNUSED,xdfenv_t *e) {
 prepare_file(&e->xdf1,(Input *)a->ptr); prepare_file(&e->xdf2,(Input *)b->ptr); return 0;
}
static void free_file(xdfile_t *f) {
 for(size_t i=0;i<f->nrec;i++)free((void *)f->recs[i].ptr);
 free(f->recs);free(f->reference_index);free(f->changed-1);
}
void xdl_free_env(xdfenv_t *e){free_file(&e->xdf1);free_file(&e->xdf2);}
uint64_t xdl_bogosqrt(uint64_t n){uint64_t i;for(i=1;n>0;n>>=2)i<<=1;return i;}
int xdl_do_patience_diff(xpparam_t const *p UNUSED,xdfenv_t *e UNUSED){abort();}
int xdl_do_histogram_diff(xpparam_t const *p UNUSED,xdfenv_t *e UNUSED){abort();}
int xdl_fall_back_diff(xdfenv_t *e UNUSED,xpparam_t const *p UNUSED,long a UNUSED,long b UNUSED,long c UNUSED,long d UNUSED){abort();}
xdchange_t *xdl_get_hunk(xdchange_t **s,xdemitconf_t const *c UNUSED){return *s;}
int xdl_emit_diff(xdfenv_t *e UNUSED,xdchange_t *s UNUSED,xdemitcb_t *c UNUSED,xdemitconf_t const *f UNUSED){abort();}
int xdl_blankline(const char *s UNUSED,long n UNUSED,long f UNUSED){abort();}
int regexec_buf(regex_t *r UNUSED,const char *s UNUSED,size_t n UNUSED,size_t k UNUSED,regmatch_t *m UNUSED,int f UNUSED){abort();}

// Returns number of hunks; out has capacity 4*(n+m+1). marks stores
// initial, after compact(a,b), after compact(b,a), in consecutive blocks.
long review_diff(const uint64_t *a,const int *ia,long n,const uint64_t *b,const int *ib,long m,int minimal,int indent,long *out,uint8_t *marks) {
 Input ain={a,ia,n},bin={b,ib,m}; mmfile_t ma={(char *)&ain,0},mb={(char *)&bin,0};
 xpparam_t p={0};p.flags=(minimal?XDF_NEED_MINIMAL:0)|(indent?XDF_INDENT_HEURISTIC:0);
 xdfenv_t e; xdchange_t *s; long k=0;
 if(xdl_do_diff(&ma,&mb,&p,&e))abort();
 for(int stage=0;stage<3;stage++) {
  if(stage==1)xdl_change_compact(&e.xdf1,&e.xdf2,p.flags);
  if(stage==2)xdl_change_compact(&e.xdf2,&e.xdf1,p.flags);
  if(marks){for(long i=0;i<n;i++)marks[stage*(n+m)+i]=e.xdf1.changed[i];for(long j=0;j<m;j++)marks[stage*(n+m)+n+j]=e.xdf2.changed[j];}
 }
 if(xdl_build_script(&e,&s))abort();
 for(xdchange_t *q=s;q;q=q->next){out[4*k]=q->i1;out[4*k+1]=q->i2;out[4*k+2]=q->chg1;out[4*k+3]=q->chg2;k++;}
 xdl_free_script(s);xdl_free_env(&e);return k;
}
int review_indent(const uint32_t *s,long n){uint8_t *bytes=malloc(n+1);for(long i=0;i<n;i++)bytes[i]=(uint8_t)s[i];xrecord_t rec={bytes,n,0};int out=get_indent(&rec);free(bytes);return out;}
// Exercise compact/build on any pair of length-correct aligned masks.
long review_marks(const uint64_t *a,const int *ia,long n,const uint64_t *b,const int *ib,long m,int indent,const uint8_t *initial,uint8_t *after,long *out) {
 Input ai={a,ia,n},bi={b,ib,m};xdfenv_t e;prepare_file(&e.xdf1,&ai);prepare_file(&e.xdf2,&bi);
 for(long i=0;i<n;i++)e.xdf1.changed[i]=initial[i];for(long j=0;j<m;j++)e.xdf2.changed[j]=initial[n+j];
 long flags=indent?XDF_INDENT_HEURISTIC:0;
 xdl_change_compact(&e.xdf1,&e.xdf2,flags);
 for(long i=0;i<n;i++)after[i]=e.xdf1.changed[i];for(long j=0;j<m;j++)after[n+j]=e.xdf2.changed[j];
 xdchange_t *s;if(xdl_build_script(&e,&s))abort();long k=0;
 for(xdchange_t *q=s;q;q=q->next){out[4*k]=q->i1;out[4*k+1]=q->i2;out[4*k+2]=q->chg1;out[4*k+3]=q->chg2;k++;}
 xdl_free_script(s);xdl_free_env(&e);return k;
}
