#include "../review/shim.c"

// Run the real, unchanged splitter with a guarded, depth-fuel caller.
static long split_calls, bad_splits, max_depth, box_visits;
static int out_of_fuel;
static void fuel_box(xdfile_t *a, long o1, long l1, xdfile_t *b, long o2, long l2,
                     long *kf, long *kb, int minimal, xdalgoenv_t *env,
                     long fuel, long depth, int force_bad, int shared, long *budget) {
    box_visits++;
    if (depth > max_depth) max_depth = depth;
    for (; o1 < l1 && o2 < l2 && get_hash(a,o1)==get_hash(b,o2); o1++,o2++);
    for (; o1 < l1 && o2 < l2 && get_hash(a,l1-1)==get_hash(b,l2-1); l1--,l2--);
    if (shared && *budget > 0) --*budget;
    if (o1==l1 || o2==l2) goto mark;
    if ((shared ? *budget : fuel)==0) { out_of_fuel=1; goto mark; }
    xdpsplit_t s={0}; split_calls++;
    xdl_split(a,o1,l1,b,o2,l2,kf,kb,minimal,&s,env);
    if (force_bad) { s.i1=o1; s.i2=o2; }
    if (s.i1<o1 || l1<s.i1 || s.i2<o2 || l2<s.i2 ||
        s.i1+s.i2<=o1+o2 || l1+l2<=s.i1+s.i2) {
        bad_splits++; goto mark;
    }
    fuel_box(a,o1,s.i1,b,o2,s.i2,kf,kb,s.min_lo,env,fuel-1,depth+1,force_bad,shared,budget);
    fuel_box(a,s.i1,l1,b,s.i2,l2,kf,kb,s.min_hi,env,fuel-1,depth+1,force_bad,shared,budget);
    return;
mark:
    for (long i=o1;i<l1;i++) a->changed[i]=true;
    for (long j=o2;j<l2;j++) b->changed[j]=true;
}
void review_fuel(const uint64_t *a,long n,const uint64_t *b,long m,int minimal,
                 int force_bad,int shared,uint8_t *marks,long *stats) {
    Input ai={a,NULL,n},bi={b,NULL,m}; xdfenv_t e;
    prepare_file(&e.xdf1,&ai); prepare_file(&e.xdf2,&bi);
    long ndiags=n+m+3; long *kvd=calloc(2*ndiags+2,sizeof(long));
    long *kf=kvd+m+1,*kb=kvd+ndiags+m+1;
    xdalgoenv_t env={(long)xdl_bogosqrt(ndiags),XDL_SNAKE_CNT,XDL_HEUR_MIN_COST};
    if (env.mxcost<XDL_MAX_COST_MIN) env.mxcost=XDL_MAX_COST_MIN;
    split_calls=bad_splits=max_depth=box_visits=out_of_fuel=0; long budget=n+m;
    fuel_box(&e.xdf1,0,n,&e.xdf2,0,m,kf,kb,minimal,&env,n+m,0,force_bad,shared,&budget);
    for(long i=0;i<n;i++)marks[i]=e.xdf1.changed[i];
    for(long j=0;j<m;j++)marks[n+j]=e.xdf2.changed[j];
    stats[0]=out_of_fuel;stats[1]=bad_splits;stats[2]=split_calls;stats[3]=max_depth;stats[4]=box_visits;
    free(kvd);xdl_free_env(&e);
}
long review_build(long n,long m,const uint8_t *initial,long *out) {
    uint64_t *ids=calloc(n+m+1,sizeof(uint64_t));
    Input ai={ids,NULL,n},bi={ids,NULL,m}; xdfenv_t e;
    prepare_file(&e.xdf1,&ai);prepare_file(&e.xdf2,&bi);
    for(long i=0;i<n;i++)e.xdf1.changed[i]=initial[i];
    for(long j=0;j<m;j++)e.xdf2.changed[j]=initial[n+j];
    xdchange_t *s; if(xdl_build_script(&e,&s))abort();long k=0;
    for(xdchange_t *q=s;q;q=q->next){out[4*k]=q->i1;out[4*k+1]=q->i2;out[4*k+2]=q->chg1;out[4*k+3]=q->chg2;k++;}
    xdl_free_script(s);xdl_free_env(&e);free(ids);return k;
}
void review_first_split(const uint64_t *a,long n,const uint64_t *b,long m,int minimal,long *out) {
    Input ai={a,NULL,n},bi={b,NULL,m};xdfenv_t e;
    prepare_file(&e.xdf1,&ai);prepare_file(&e.xdf2,&bi);
    long ndiags=n+m+3,*k=calloc(2*ndiags+2,sizeof(long));
    xdalgoenv_t env={(long)xdl_bogosqrt(ndiags),XDL_SNAKE_CNT,XDL_HEUR_MIN_COST};
    if(env.mxcost<XDL_MAX_COST_MIN)env.mxcost=XDL_MAX_COST_MIN;
    xdpsplit_t s={0};xdl_split(&e.xdf1,0,n,&e.xdf2,0,m,k+m+1,k+ndiags+m+1,minimal,&s,&env);
    out[0]=s.i1;out[1]=s.i2;out[2]=s.min_lo;out[3]=s.min_hi;
    free(k);xdl_free_env(&e);
}
