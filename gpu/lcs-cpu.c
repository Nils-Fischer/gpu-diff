// C bit-parallel LCS, 64-bit words, OpenMP over cases. Mask construction,
// scratch allocation and release are timed. Parsing and output are not.
// LCS_REDUCE=1: trim the common ends, drop the lines of one side only, trim
// again, then run a certified band. The same reductions as gpu/lcs.mojo.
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
// Symbols are dense in [0,nk). Bits are the lines of a. A match (i,j) is in the
// band when i-j is in [-(e+max(0,m-n)), e+max(0,n-m)]. The result is exact
// when min(n,m)-LCS <= e.
static int band_core(const int32_t *a,int n,const int32_t *b,int m,int nk,void *arena) {
 int w=(n+63)/64,*freq=arena,*head=freq+nk,*next=head+nk,*di=next+n;
 memset(freq,0,nk*sizeof(int));for(int i=0;i<nk;i++)head[i]=-1;
 for(int i=0;i<n;i++){int id=a[i];freq[id]++;next[i]=head[id];head[id]=i;}
 int nd=0,threshold=w/8;if(threshold<4)threshold=4;
 for(int i=0;i<nk;i++)di[i]=((size_t)nk*w*8<=262144||freq[i]>=threshold)?nd++:-1;
 uint64_t *eq=calloc((size_t)(nd+2)*w,sizeof(*eq)),*v=eq+(size_t)(nd+1)*w,*scratch=eq+(size_t)nd*w;if(!eq)abort();
 for(int i=0;i<n;i++){int d=di[a[i]];if(d>=0)eq[(size_t)d*w+i/64]|=1ull<<(i%64);}
 int up=m>n?m-n:0,down=n>m?n-m:0,e=16,length;
 for(;;){
  int full=2*e+up+down>=n/2;
  memset(v,255,w*sizeof(*v));
  for(int j=0;j<m;j++){
   int id=b[j],d=di[id];uint64_t *q=d>=0?eq+(size_t)d*w:scratch;
   if(d<0)for(int p=head[id];p>=0;p=next[p])q[p/64]|=1ull<<(p%64);
   uint64_t carry=0;
   if(full){
    for(int i=0;i<w;i++){uint64_t old=v[i],u=old&q[i],sum=old+u,cy=sum<old;uint64_t sum2=sum+carry;carry=cy|(sum2<sum);v[i]=sum2|(old&~q[i]);}
   }else{
    int lo=j-e-up;if(lo<0)lo=0;int hi=j+e+down;if(hi>=n)hi=n-1;
    for(int i=lo/64;lo<=hi&&i<=hi/64;i++){
     uint64_t mask=~0ull;if(i==lo/64)mask&=~0ull<<(lo%64);if(i==hi/64&&hi%64!=63)mask&=(1ull<<(hi%64+1))-1;
     uint64_t bits=q[i]&mask,old=v[i],u=old&bits,sum=old+u,cy=sum<old;uint64_t sum2=sum+carry;carry=cy|(sum2<sum);v[i]=sum2|(old&~bits);
    }
   }
   if(d<0)for(int p=head[id];p>=0;p=next[p])q[p/64]=0;
  }
  length=0;for(int i=0;i<w;i++){uint64_t mask=(i==w-1&&n%64)?(1ull<<(n%64))-1:~0ull;length+=__builtin_popcountll(~v[i]&mask);}
  if(full||(n<m?n:m)-length<=e)break;
  e*=2;
 }
 free(eq);return length;
}
static int reduced(LcsInput *h,LcsCase *c) {
 int n=c->n,m=c->m;const int32_t *a=h->ids+c->a,*b=h->ids+c->b;
 int p=0;while(p<n&&a[p]==b[p])p++;
 int s=0;while(s<n-p&&a[n-1-s]==b[m-1-s])s++;
 a+=p;b+=p;n-=p+s;m-=p+s;if(!n)return p+s;
 size_t cap=8;while(cap<(size_t)n*2)cap*=2;
 // One block: keys, index, mark, the packed sides, and the scratch of band_core.
 int32_t *keys=calloc(cap*2+(size_t)n*7+m+16,sizeof(*keys)),*index=keys+cap,*mark=index+cap,*ai=mark+n,*ka=ai+n,*kb=ka+n,*arena=kb+m;int nk=0;
 if(!keys)abort();
 for(int i=0;i<n;i++){
  uint32_t k=a[i];size_t t=(k*2654435761u)&(cap-1);while(keys[t]&&keys[t]!=(int32_t)k)t=(t+1)&(cap-1);
  if(!keys[t]){keys[t]=k;index[t]=nk++;}
  ai[i]=index[t];
 }
 int m1=0,n1=0;
 for(int j=0;j<m;j++){
  uint32_t k=b[j];size_t t=(k*2654435761u)&(cap-1);while(keys[t]&&keys[t]!=(int32_t)k)t=(t+1)&(cap-1);
  if(keys[t]){mark[index[t]]=1;kb[m1++]=index[t];}
 }
 for(int i=0;i<n;i++)if(mark[ai[i]])ka[n1++]=ai[i];
 int mn=n1<m1?n1:m1,p2=0;while(p2<mn&&ka[p2]==kb[p2])p2++;
 int s2=0;while(s2<mn-p2&&ka[n1-1-s2]==kb[m1-1-s2])s2++;
 n1-=p2+s2;m1-=p2+s2;
 int length=p+s+p2+s2+((n1&&m1)?band_core(ka+p2,n1,kb+p2,m1,nk,arena):0);
 free(keys);return length;
}
static int plain(LcsInput *h,LcsCase *c){int *v=calloc(c->n+1,sizeof(int));for(int j=0;j<c->m;j++){int prev=0;for(int i=0;i<c->n;i++){int old=v[i+1];v[i+1]=h->ids[c->a+i]==h->ids[c->b+j]?prev+1:(v[i]>old?v[i]:old);prev=old;}}int n=v[c->n];free(v);return n;}
int main(int argc,char **argv){if(argc<2)return 2;LcsInput *h=lcs_open(argv[1]);int *out=malloc(h->count*sizeof(int));int dense=getenv("LCS_MASK_MODE")&&strcmp(getenv("LCS_MASK_MODE"),"dense")==0;int reduce=getenv("LCS_REDUCE")&&atoi(getenv("LCS_REDUCE"));int band=getenv("LCS_BAND")&&atoi(getenv("LCS_BAND"));
 // Start the thread pool before the timer, as the GPU side loads its modules and wakes the link.
 volatile int spin=0;
 #pragma omp parallel
 {spin++;}
 int64_t t=lcs_now();
 #pragma omp parallel for schedule(dynamic,1)
 for(int c=0;c<h->count;c++)out[c]=argc>2?plain(h,h->cases+c):reduce?reduced(h,h->cases+c):solve(h,h->cases+c,dense,band);
 double ms=(lcs_now()-t)/1e6;for(int c=0;c<h->count;c++)printf("%d\n",h->cases[c].n+h->cases[c].m-2*out[c]);fprintf(stderr,"ms %.6f threads %d\n",ms,omp_get_max_threads());free(out);lcs_close(h);}
