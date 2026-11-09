#ifndef REVIEW_XINCLUDE_H
#define REVIEW_XINCLUDE_H
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <limits.h>
#include <regex.h>
#include "../src/xdiff.h"
#define UNUSED __attribute__((unused))
#define BUG(msg) do { fprintf(stderr, "BUG: %s\n", msg); abort(); } while (0)
#define XDL_MIN(a,b) ((a)<(b)?(a):(b))
#define XDL_MAX(a,b) ((a)>(b)?(a):(b))
#define XDL_ISSPACE(c) ((unsigned char)(c)==9 || (unsigned char)(c)==10 || (unsigned char)(c)==13 || (unsigned char)(c)==32)
#define XDL_ALLOC_ARRAY(p,n) ((p)=malloc((n)*sizeof(*(p))))
#define xmalloc malloc
#define xcalloc calloc
#define xrealloc realloc
typedef struct { uint8_t const *ptr; size_t size, minimal_perfect_hash; } xrecord_t;
typedef struct { xrecord_t *recs; size_t nrec; ptrdiff_t dstart,dend; bool *changed; size_t *reference_index; size_t nreff; } xdfile_t;
typedef struct { xdfile_t xdf1,xdf2; } xdfenv_t;
typedef struct { long mxcost,snake_cnt,heur_min; } xdalgoenv_t;
typedef struct s_xdchange { struct s_xdchange *next; long i1,i2,chg1,chg2; int ignore; } xdchange_t;
typedef int (*emit_func_t)(xdfenv_t *,xdchange_t *,xdemitcb_t *,xdemitconf_t const *);
int xdl_prepare_env(mmfile_t *,mmfile_t *,xpparam_t const *,xdfenv_t *);
void xdl_free_env(xdfenv_t *);
uint64_t xdl_bogosqrt(uint64_t);
int xdl_do_patience_diff(xpparam_t const *,xdfenv_t *);
int xdl_do_histogram_diff(xpparam_t const *,xdfenv_t *);
int xdl_fall_back_diff(xdfenv_t *,xpparam_t const *,long,long,long,long);
void xdl_free_script(xdchange_t *);
xdchange_t *xdl_get_hunk(xdchange_t **,xdemitconf_t const *);
int xdl_emit_diff(xdfenv_t *,xdchange_t *,xdemitcb_t *,xdemitconf_t const *);
int xdl_blankline(const char *,long,long);
int regexec_buf(regex_t *,const char *,size_t,size_t,regmatch_t *,int);
#endif
