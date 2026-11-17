// Parsed line ids. No equality masks or LCS work before the timer.
#define _POSIX_C_SOURCE 200809L
#ifndef LCS_INPUT_H
#define LCS_INPUT_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef struct { int32_t a,b,n,m,words,table,unused0,unused1; } LcsCase;
typedef struct { int count; long lines,slots; LcsCase *cases; int32_t *ids; } LcsInput;
static long lcs_read(FILE *f) {
 int c;do {c=getc_unlocked(f);}while(c!=EOF&&c<=' ');
 int sign=1;if(c=='-'){sign=-1;c=getc_unlocked(f);}
 if(c<'0'||c>'9'){fputs("bad input\n",stderr);exit(2);}
 long x=0;do{x=x*10+c-'0';c=getc_unlocked(f);}while(c>='0'&&c<='9');return x*sign;
}
static LcsInput *lcs_open(const char *path) {
 FILE *f=fopen(path,"r");if(!f){perror(path);exit(2);}LcsInput *h=calloc(1,sizeof(*h));
 h->count=lcs_read(f);h->cases=calloc(h->count+1,sizeof(LcsCase));long cap=1024;
 h->ids=malloc(cap*sizeof(int32_t));
 for(int c=0;c<h->count;c++) {
  lcs_read(f);lcs_read(f);LcsCase *x=h->cases+c;
  for(int side=0;side<2;side++) {
   long n=lcs_read(f);if(side){x->b=h->lines;x->m=n;}else{x->a=h->lines;x->n=n;}
   while(h->lines+n>cap){cap*=2;h->ids=realloc(h->ids,cap*sizeof(int32_t));}
   for(int i=0;i<n;i++){long id=lcs_read(f);lcs_read(f);if(id<0||id>=INT32_MAX){fputs("id out of range\n",stderr);exit(2);}h->ids[h->lines++]=id+1;}
  }
  if(x->n>x->m){int t=x->a;x->a=x->b;x->b=t;t=x->n;x->n=x->m;x->m=t;}
  x->words=(x->n+31)/32;x->table=h->slots;h->slots+=(long)x->words*64;
  long filter=32;while(filter<(long)x->n*32)filter*=2;
  x->unused0=h->slots;x->unused1=filter-1;h->slots+=filter/32;
  if(h->slots>INT32_MAX||h->lines>INT32_MAX){fputs("offset overflow\n",stderr);exit(2);}
 }
 fclose(f);return h;
}
static void lcs_close(LcsInput *h){free(h->cases);free(h->ids);free(h);}
static int64_t lcs_now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return (int64_t)t.tv_sec*1000000000+t.tv_nsec;}
#endif
