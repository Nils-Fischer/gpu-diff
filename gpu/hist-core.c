// Timed Git v2.54.0 histogram, with prepared records outside the timer.
#include "../fuzz/histogram.h"
#include <omp.h>
int main(int argc,char **argv) {
  if(argc<2) return 2;
  FILE *f=fopen(argv[1],"r");if(!f) return 1;long n=hist_read(f);
  HistCase *cs=calloc(n,sizeof(*cs));
  for(long i=0;i<n;i++) {
    cs[i].minimal=hist_read(f);cs[i].indent=hist_read(f);cs[i].a=hist_read_file(f);cs[i].b=hist_read_file(f);
    hist_prepare_file(&cs[i].env.xdf1,&cs[i].a);hist_prepare_file(&cs[i].env.xdf2,&cs[i].b);
  }
  fclose(f);long t=hist_ns();
  #pragma omp parallel for schedule(dynamic,1)
  for(long i=0;i<n;i++) hist_run(&cs[i]);
  double ms=(hist_ns()-t)/1e6;
  FILE *ns=argc>2?fopen(argv[2],"w"):NULL;
  for(long i=0;i<n;i++) { hist_print(&cs[i]);if(ns) fprintf(ns,"%ld\n",cs[i].ns);hist_free(&cs[i]); }
  if(ns) fclose(ns);
  free(cs);
  fprintf(stderr,"ms %.3f threads %d\n",ms,omp_get_max_threads());return 0;
}
