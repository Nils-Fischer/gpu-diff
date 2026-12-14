// Instrumented CPU run. Its times are not the benchmark times.
#include "../fuzz/hist-include.h"
typedef struct { long case_id; int depth; long na,nb,sa,sb,cmp,fb,fb_lines,fb_ns,nocommon; } HistNode;
static HistNode *nodes; static long nn,cap,current,case_id;
static long compact_fb,compact_lines,compact_ns,min_fb;
static int in_search;
static void hp_node(int d,long a,long b) {
  if(nn==cap) { cap=cap?cap*2:4096; nodes=realloc(nodes,cap*sizeof(*nodes)); }
  current=nn++; nodes[current]=(HistNode){.case_id=case_id,.depth=d,.na=a,.nb=b};
}
static void hp_cmp(void) { nodes[current].cmp++; }
static void hp_scan_a(void) { nodes[current].sa++; }
static void hp_scan_b(void) { nodes[current].sb++; }
static void hp_result(int fallback,int none) { nodes[current].nocommon=!fallback&&none; }
static void hp_fallback_begin(long a,long b,unsigned long flags) {
  if(flags&XDF_NEED_MINIMAL) min_fb++;
  if(in_search) { nodes[current].fb++; nodes[current].fb_lines+=a+b; }
  else { compact_fb++;compact_lines+=a+b; }
}
static void hp_fallback_end(long ns) { if(in_search) nodes[current].fb_ns+=ns;else compact_ns+=ns; }
#define HIST_PROFILE
#include "../fuzz/histogram.h"
int main(int argc,char **argv) {
  if(argc!=3) return 2;
  FILE *f=fopen(argv[1],"r"),*o=fopen(argv[2],"w"); if(!f||!o) return 1;
  long n=hist_read(f);
  fprintf(o,"case\tdepth\ta\tb\tscan_a\tscan_b\tcomparisons\tfallbacks\tfallback_lines\tfallback_ns\tno_common\n");
  for(case_id=0;case_id<n;case_id++) {
    HistCase c={0};c.minimal=hist_read(f);c.indent=hist_read(f);c.a=hist_read_file(f);c.b=hist_read_file(f);
    hist_prepare_file(&c.env.xdf1,&c.a);hist_prepare_file(&c.env.xdf2,&c.b);hist_pre=&c.env;
    xpparam_t p={0};p.flags=XDF_HISTOGRAM_DIFF|(c.indent?XDF_INDENT_HEURISTIC:0);
    xdfenv_t e;mmfile_t a={0},b={0}; nn=0;in_search=1;
    if(xdl_do_diff(&a,&b,&p,&e)) abort();
    in_search=0;
    long before=compact_fb,bl=compact_lines,bns=compact_ns;
    if(xdl_change_compact(&e.xdf1,&e.xdf2,p.flags)||xdl_change_compact(&e.xdf2,&e.xdf1,p.flags)||xdl_build_script(&e,&c.script)) abort();
    for(long i=0;i<nn;i++) {
      HistNode *r=nodes+i;
      fprintf(o,"%ld\t%d\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\t%ld\n",case_id,r->depth,r->na,r->nb,r->sa,r->sb,r->cmp,r->fb,r->fb_lines,r->fb_ns,r->nocommon);
    }
    if(compact_fb!=before) fprintf(o,"%ld\t-1\t0\t0\t0\t0\t0\t%ld\t%ld\t%ld\t0\n",case_id,compact_fb-before,compact_lines-bl,compact_ns-bns);
    hist_print(&c);hist_free(&c);
  }
  fprintf(stderr,"cases %ld compact_fallbacks %ld compact_lines %ld compact_ns %ld minimal_fallbacks %ld\n",n,compact_fb,compact_lines,compact_ns,min_fb);
  fclose(f);fclose(o);free(nodes);return 0;
}
