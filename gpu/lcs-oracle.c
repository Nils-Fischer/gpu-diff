#define main script_oracle_main
#include "../fuzz/oracle.c"
#undef main
int main(int argc,char **argv){if(argc<2)return 2;FILE *in=fopen(argv[1],"r");if(!in)return 1;long count=rd(in);
 for(long c=0;c<count;c++){
  int minimal=rd(in),indent=rd(in);Input a=rd_file(in),b=rd_file(in);mmfile_t ma={(char *)&a,0},mb={(char *)&b,0};
  xpparam_t p={0};p.flags=((argc>2?minimal:1)?XDF_NEED_MINIMAL:0)|(indent?XDF_INDENT_HEURISTIC:0);
  xdfenv_t e;xdchange_t *s;if(xdl_do_diff(&ma,&mb,&p,&e))abort();
  xdl_change_compact(&e.xdf1,&e.xdf2,p.flags);xdl_change_compact(&e.xdf2,&e.xdf1,p.flags);if(xdl_build_script(&e,&s))abort();
  long changes=0;for(xdchange_t *q=s;q;q=q->next)changes+=q->chg1+q->chg2;printf("%ld\n",changes);
  xdl_free_script(s);xdl_free_env(&e);free(a.ids);free(a.indents);free(b.ids);free(b.indents);
 }fclose(in);return 0;}
