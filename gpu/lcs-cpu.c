// C bit-parallel LCS, 64-bit words, OpenMP over cases. Mask construction,
// scratch allocation and release are timed. Parsing and output are not.
#include "lcs-input.h"
#include <omp.h>
static int solve(LcsInput *h,LcsCase *c,int all_dense,int band) {
 int n=c->n,m=c->m,w=(n+63)/64;if(!n)return 0;
 size_t cap=1;while(cap<(size_t)n*2)cap*=2;
 int32_t *keys=calloc(cap,sizeof(*keys)),*index=malloc(cap*sizeof(*index));
 int *freq=calloc(n,sizeof(int)),*head=malloc(n*sizeof(int)),*next=malloc(n*sizeof(int)),*di=malloc(n*sizeof(int));int nk=0;
 for(int i=0;i<n;i++){
  uint32_t k=h->ids[c->a+i];size_t s=(k*2654435761u)&(cap-1);while(keys[s]&&keys[s]!=(int32_t)k)s=(s+1)&(cap-1);
  if(!keys[s]){keys[s]=k;index[s]=nk;head[nk++]=-1;}
  int id=index[s];freq[id]++;next[i]=head[id];head[id]=i;
 }
 // Dense masks for common symbols. Rare symbols reuse one mask in L1.
 // Small dictionaries use full masks, where the whole table is cheap.
 int nd=0,threshold=w/8;if(threshold<4)threshold=4;
 for(int i=0;i<nk;i++)di[i]=(all_dense||(size_t)nk*w*8<=262144||freq[i]>=threshold)?nd++:-1;
 uint64_t *eq=calloc((size_t)(nd+1)*w,sizeof(*eq)),*v=malloc(w*sizeof(*v)),*scratch=eq+(size_t)nd*w;
 if(!eq||!v)abort();
 for(int i=0;i<n;i++){
  uint32_t k=h->ids[c->a+i];size_t s=(k*2654435761u)&(cap-1);while(keys[s]!=(int32_t)k)s=(s+1)&(cap-1);
  int d=di[index[s]];if(d>=0)eq[(size_t)d*w+i/64]|=1ull<<(i%64);
 }
 int radius=band?(m-n>32?m-n:32):n+m;if(radius>=n/2)radius=n+m;
 for(;;){
 memset(v,255,w*sizeof(*v));
 for(int j=0;j<m;j++){
  uint32_t k=h->ids[c->b+j];size_t s=(k*2654435761u)&(cap-1);while(keys[s]&&keys[s]!=(int32_t)k)s=(s+1)&(cap-1);if(!keys[s])continue;
  int id=index[s],d=di[id];uint64_t *e=d>=0?eq+(size_t)d*w:scratch;
  if(d<0)for(int p=head[id];p>=0;p=next[p])e[p/64]|=1ull<<(p%64);
  uint64_t carry=0;
  int lo=j-radius;if(lo<0)lo=0;int hi=j+radius;if(hi>=n)hi=n-1;
  if(radius>=n+m){
   for(int i=0;i<w;i++){uint64_t old=v[i],u=old&e[i],sum=old+u,cy=sum<old;uint64_t sum2=sum+carry;carry=cy|(sum2<sum);v[i]=sum2|(old&~e[i]);}
  }else{
  for(int i=lo/64;lo<=hi&&i<=hi/64;i++){
   uint64_t mask=~0ull;if(i==lo/64)mask&=~0ull<<(lo%64);if(i==hi/64&&hi%64!=63)mask&=(1ull<<(hi%64+1))-1;
   uint64_t bits=e[i]&mask,old=v[i],u=old&bits,sum=old+u,cy=sum<old;uint64_t sum2=sum+carry;carry=cy|(sum2<sum);v[i]=sum2|(old&~bits);
  }
  }
  if(d<0)for(int p=head[id];p>=0;p=next[p])e[p/64]=0;
 }
 int length=0;for(int i=0;i<w;i++){uint64_t mask=(i==w-1&&n%64)?(1ull<<(n%64))-1:~0ull;length+=__builtin_popcountll(~v[i]&mask);}
 if(n+m-2*length>radius&&radius<n+m){radius*=2;if(radius>=n/2)radius=n+m;continue;}
 free(keys);free(index);free(freq);free(head);free(next);free(di);free(eq);free(v);return length;
 }
}
static int plain(LcsInput *h,LcsCase *c){int *v=calloc(c->n+1,sizeof(int));for(int j=0;j<c->m;j++){int prev=0;for(int i=0;i<c->n;i++){int old=v[i+1];v[i+1]=h->ids[c->a+i]==h->ids[c->b+j]?prev+1:(v[i]>old?v[i]:old);prev=old;}}int n=v[c->n];free(v);return n;}
int main(int argc,char **argv){if(argc<2)return 2;LcsInput *h=lcs_open(argv[1]);int *out=malloc(h->count*sizeof(int));int dense=getenv("LCS_MASK_MODE")&&strcmp(getenv("LCS_MASK_MODE"),"dense")==0;int band=getenv("LCS_BAND")&&atoi(getenv("LCS_BAND"));int64_t t=lcs_now();
 #pragma omp parallel for schedule(dynamic,1)
 for(int c=0;c<h->count;c++)out[c]=argc>2?plain(h,h->cases+c):solve(h,h->cases+c,dense,band);
 double ms=(lcs_now()-t)/1e6;for(int c=0;c<h->count;c++)printf("%d\n",h->cases[c].n+h->cases[c].m-2*out[c]);fprintf(stderr,"ms %.6f threads %d\n",ms,omp_get_max_threads());free(out);lcs_close(h);}
