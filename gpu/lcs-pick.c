// Copy chosen cases of a .cases file into a new .cases file (for latency probes).
// Usage: lcs-pick in.cases index... > out.cases
#include <stdio.h>
#include <stdlib.h>
static long rd(FILE *f){long v;if(fscanf(f,"%ld",&v)!=1){fputs("bad input\n",stderr);exit(2);}return v;}
int main(int argc,char **argv){
 if(argc<3)return 2;FILE *f=fopen(argv[1],"r");if(!f)return 1;long count=rd(f),want=argc-2;
 printf("%ld\n",want);
 for(long c=0;c<count;c++){
  int keep=0;for(int i=2;i<argc;i++)if(atol(argv[i])==c)keep=1;
  long minimal=rd(f),indent=rd(f);if(keep)printf("%ld %ld\n",minimal,indent);
  for(int side=0;side<2;side++){long n=rd(f);if(keep)printf("%ld",n);for(long i=0;i<2*n;i++){long x=rd(f);if(keep)printf(" %ld",x);}if(keep)printf("\n");}
 }
 return 0;}
