#include "congruence.h"
#include <stdlib.h>
#include <string.h>
#include <time.h>
int main(int argc,char **argv) {
  if(argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))) {
    puts("usage: smt/check-conflicts INPUT.primo [--explain] [--stats]"); return 0;
  }
  bool explain=false,stats=false;
  for(int i=2;i<argc;++i) {
    if(!strcmp(argv[i],"--explain")) explain=true;
    else if(!strcmp(argv[i],"--stats")) stats=true;
    else { fputs("Unknown option\n",stderr); return 1; }
  }
  if(argc<2) { fputs("Usage: smt/check-conflicts INPUT.primo [--explain] [--stats]\n",stderr);return 1; }
  clock_t start=clock(); Primo p=primo_load(argv[1],true); clock_t parsed=clock();
  Congruence *c=cc_new(&p); size_t merges=0,nodes=0;
  for(size_t i=0;i<p.conflict_count;++i) {
    CCResult r=cc_check(c,p.conflicts+i,explain);
    if(!r.contradiction) {
      fprintf(stderr,"%s:%zu: conflict %zu is consistent under congruence closure\n",p.path,p.conflicts[i].line,i+1);
      cc_free(c); primo_free(&p); return 1;
    }
    merges+=r.merges; nodes+=r.step_count;
  }
  printf("checked %zu conflicts\n",p.conflict_count);
  if(stats) fprintf(stderr,"parse %.6f s; closure %.6f s; %zu merges; %zu explanation nodes\n",
    (double)(parsed-start)/CLOCKS_PER_SEC,(double)(clock()-parsed)/CLOCKS_PER_SEC,merges,nodes);
  cc_free(c); primo_free(&p); return 0;
}
