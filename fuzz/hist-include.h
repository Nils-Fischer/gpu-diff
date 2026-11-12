#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#pragma once
// Use Git v2.54.0 flags. The Myers shim stays intact.
#include <stddef.h>
#include <regex.h>
#include "vendor/xdiff-histogram.h"
#include "xinclude.h"
#include <time.h>
typedef struct s_chanode { struct s_chanode *next; long icurr; } chanode_t;
typedef struct { chanode_t *head, *tail; long isize, nsize; chanode_t *ancur, *sncur; long scurr; } chastore_t;
#define XDL_CALLOC_ARRAY(p,n) ((p)=calloc((n),sizeof(*(p))))
#define XDL_HASHLONG(v,b) (((unsigned long)(v)+((unsigned long)(v)>>(b)))&((1UL<<(b))-1))
int xdl_cha_init(chastore_t *,long,long);
void xdl_cha_free(chastore_t *);
void *xdl_cha_alloc(chastore_t *);
unsigned int xdl_hashbits(unsigned int);
