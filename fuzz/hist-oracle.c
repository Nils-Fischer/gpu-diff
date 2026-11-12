#include "histogram.h"
int main(int argc,char **argv) {
  if(argc!=2) return 2;
  FILE *f=fopen(argv[1],"r"); if(!f) return 1; long n=hist_read(f);
  for(long i=0;i<n;i++) {
    HistCase c={0}; c.minimal=hist_read(f); c.indent=hist_read(f);
    c.a=hist_read_file(f);c.b=hist_read_file(f);
    hist_prepare_file(&c.env.xdf1,&c.a);hist_prepare_file(&c.env.xdf2,&c.b);
    hist_run(&c);hist_print(&c);hist_free(&c);
  }
  fclose(f);return 0;
}
