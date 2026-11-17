// C bit-parallel LCS, 64-bit words, OpenMP over cases. Mask construction,
// scratch allocation and release are timed. Parsing and output are not.
#include "lcs-input.h"
#include <omp.h>
static int solve(LcsInput *h,LcsCase *c) {
 int n=c->n,m=c->m,w=(n+63)/64;if(!n)return 0;
 // A dictionary of full masks. Symbol lookup is done once per B line.
 size_t cap=1;while(cap<(size_t)n*2)cap*=2;
 int32_t *keys=calloc(cap,sizeof(*keys)),*index=malloc(cap*sizeof(*index));int nk=0;
 for(int i=0;i<n;i++){uint32_t k=h->ids[c->a+i];size_t s=(k*2654435761u)&(cap-1);while(keys[s]&&keys[s]!=(int32_t)k)s=(s+1)&(cap-1);if(!keys[s]){keys[s]=k;index[s]=nk++;}}
 uint64_t *eq=calloc((size_t)nk*w,sizeof(*eq)),*v=malloc(w*sizeof(*v));
 if(!eq||!v)abort();
 for(int i=0;i<n;i++){uint32_t k=h->ids[c->a+i];size_t s=(k*2654435761u)&(cap-1);while(keys[s]!=(int32_t)k)s=(s+1)&(cap-1);eq[(size_t)index[s]*w+i/64]|=1ull<<(i%64);}
 memset(v,255,w*sizeof(*v));
 for(int j=0;j<m;j++){
  uint32_t k=h->ids[c->b+j];size_t s=(k*2654435761u)&(cap-1);while(keys[s]&&keys[s]!=(int32_t)k)s=(s+1)&(cap-1);if(!keys[s])continue;
  uint64_t *e=eq+(size_t)index[s]*w,carry=0;
  for(int i=0;i<w;i++){uint64_t old=v[i],u=old&e[i],sum=old+u,cy=sum<old;uint64_t sum2=sum+carry;carry=cy|(sum2<sum);v[i]=sum2|(old&~e[i]);}
 }
 int length=0;for(int i=0;i<w;i++){uint64_t mask=(i==w-1&&n%64)?(1ull<<(n%64))-1:~0ull;length+=__builtin_popcountll(~v[i]&mask);}
 free(keys);free(index);free(eq);free(v);return length;
}
static int plain(LcsInput *h,LcsCase *c){int *v=calloc(c->n+1,sizeof(int));for(int j=0;j<c->m;j++){int prev=0;for(int i=0;i<c->n;i++){int old=v[i+1];v[i+1]=h->ids[c->a+i]==h->ids[c->b+j]?prev+1:(v[i]>old?v[i]:old);prev=old;}}int n=v[c->n];free(v);return n;}
int main(int argc,char **argv){if(argc<2)return 2;LcsInput *h=lcs_open(argv[1]);int *out=malloc(h->count*sizeof(int));int64_t t=lcs_now();
 #pragma omp parallel for schedule(dynamic,1)
 for(int c=0;c<h->count;c++)out[c]=argc>2?plain(h,h->cases+c):solve(h,h->cases+c);
 double ms=(lcs_now()-t)/1e6;for(int c=0;c<h->count;c++)printf("%d\n",h->cases[c].n+h->cases[c].m-2*out[c]);fprintf(stderr,"ms %.6f threads %d\n",ms,omp_get_max_threads());free(out);lcs_close(h);}
