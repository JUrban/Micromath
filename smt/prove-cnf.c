#define _XOPEN_SOURCE 700
#include "congruence.h"
#include "abstraction.h"
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <unistd.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <limits.h>
static char *temporary(const char *path,int *fd) {
  const char *slash=strrchr(path,'/'); size_t n=slash ? (size_t)(slash-path)+1 : 0;
  char *name=primo_alloc(n+24,1); memcpy(name,path,n); strcpy(name+n,".primo-XXXXXX");
  *fd=mkstemp(name); return name;
}
int main(int argc,char **argv) {
  if(argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))) {
    puts("usage: smt/prove-cnf INPUT.primo OUTPUT.cnf OUTPUT.lrat [--cadical PATH]"); return 0;
  }
  if(argc!=4 && (argc!=6 || strcmp(argv[4],"--cadical"))) {
    fputs("Usage: smt/prove-cnf INPUT.primo OUTPUT.cnf OUTPUT.lrat [--cadical PATH]\n",stderr);return 1;
  }
  if(!strcmp(argv[2],"-") || !strcmp(argv[3],"-")) { fputs("Outputs must be file paths\n",stderr);return 1; }
  if(primo_same_file(argv[2],argv[3]) || (strcmp(argv[1],"-") && (primo_same_file(argv[1],argv[2]) || primo_same_file(argv[1],argv[3])))) {
    fputs("Input and output paths must be distinct\n",stderr);return 1;
  }
  Primo p=primo_load(argv[1],true); Congruence *cc=cc_new(&p);
  for(size_t i=0;i<p.conflict_count;++i) if(!cc_check(cc,p.conflicts+i,false).contradiction) {
    fprintf(stderr,"%s:%zu: conflict %zu is consistent under congruence closure\n",p.path,p.conflicts[i].line,i+1);return 1;
  }
  cc_free(cc);
  int code=1,fd; char *cnf_tmp=temporary(argv[2],&fd),*proof_tmp=NULL; FILE *log=NULL;
  if(fd<0) { fprintf(stderr,"Cannot write %s: %s\n",argv[2],strerror(errno));goto done; }
  FILE *out=fdopen(fd,"w"); if(!out) { close(fd);goto done; }
  PrimoAbstraction abstraction=primo_abstract(&p);
  bool empty=primo_write_dimacs(out,&p,&abstraction),ok=!ferror(out);
  primo_abstraction_free(&abstraction); if(fclose(out)) ok=false;
  if(!ok || rename(cnf_tmp,argv[2])) { fprintf(stderr,"Cannot write %s: %s\n",argv[2],strerror(errno));goto done; }
  proof_tmp=temporary(argv[3],&fd);
  if(fd<0) { fprintf(stderr,"Cannot write %s: %s\n",argv[3],strerror(errno));goto done; }
  close(fd);unlink(proof_tmp);
  char local[PATH_MAX]; const char *solver=argc==6 ? argv[5] : "cadical";
  if(argc!=6) {
    ssize_t n=readlink("/proc/self/exe",local,sizeof(local)-1);
    if(n>0) {
      local[n]=0; char *slash=strrchr(local,'/'); if(slash) *slash=0; slash=strrchr(local,'/');
      if(slash && (size_t)(slash-local)+40<sizeof(local)) { strcpy(slash,"/sat/cadical/build/cadical");if(!access(local,X_OK)) solver=local; }
    }
  }
  log=tmpfile(); if(!log) goto done;
  pid_t child=fork();
  if(!child) {
    dup2(fileno(log),STDOUT_FILENO);dup2(fileno(log),STDERR_FILENO);
    /* Bounded variable addition emits extension/RAT steps, outside our
     * RUP-only replay. Do not depend on the chosen CaDiCaL build's default. */
    execlp(solver,solver,"-q","-n","--lrat","--no-binary","--no-factor",argv[2],proof_tmp,(char *)NULL);
    fprintf(stderr,"Cannot execute %s: %s\n",solver,strerror(errno));_exit(127);
  }
  if(child<0) goto done;
  int status; while(waitpid(child,&status,0)<0) { if(errno!=EINTR) goto done; }
  rewind(log); bool sat=false,unsat=false;char line[4096];
  while(fgets(line,sizeof(line),log)) { sat|=!strcmp(line,"s SATISFIABLE\n");unsat|=!strcmp(line,"s UNSATISFIABLE\n"); }
  if(WIFEXITED(status) && WEXITSTATUS(status)==10 && sat) {
    puts("propositional abstraction is SAT: supplied conflicts do not establish UNSAT");
    puts("This does not establish satisfiability of the original QF_UF problem. No new LRAT proof was saved.");code=2;goto done;
  }
  if(!WIFEXITED(status) || WEXITSTATUS(status)!=20 || !unsat) {
    fputs("CaDiCaL did not produce UNSAT:\n",stderr); rewind(log);while(fgets(line,sizeof(line),log)) fputs(line,stderr);goto done;
  }
  struct stat proof;
  if(stat(proof_tmp,&proof) || (!proof.st_size && !empty)) { fputs("CaDiCaL reported UNSAT without producing an LRAT proof\n",stderr);goto done; }
  if(rename(proof_tmp,argv[3])) { fprintf(stderr,"Cannot save %s: %s\n",argv[3],strerror(errno));goto done; }
  printf("UNSAT: checked %zu conflicts; wrote %s and %s\n",p.conflict_count,argv[2],argv[3]);code=0;
done:
  if(log) fclose(log);
  unlink(cnf_tmp);free(cnf_tmp);if(proof_tmp) { unlink(proof_tmp);free(proof_tmp); }
  primo_free(&p);return code;
}
