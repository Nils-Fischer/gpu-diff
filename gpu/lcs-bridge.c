#include "lcs-input.h"
void *lcs_load(const char *p){return lcs_open(p);}
long lcs_size(void *v,int k){LcsInput *h=v;return k==0?h->count:k==1?h->lines:h->slots;}
int32_t *lcs_data(void *v,int k){LcsInput *h=v;return k?(int32_t *)h->cases:h->ids;}
void lcs_emit(void *v,int32_t *lengths){LcsInput *h=v;for(int c=0;c<h->count;c++)printf("%d\n",h->cases[c].n+h->cases[c].m-2*lengths[c]);}
void lcs_release(void *v){lcs_close(v);}
