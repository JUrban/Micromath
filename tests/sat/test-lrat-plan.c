#define _POSIX_C_SOURCE 200809L
#include "sat/lrat.h"
#include "prover/core/setup.h"
#include "prover/logic/meet.h"
#include <assert.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static Symbol atoms[3];
static void inputs(void) {
  static const int64_t rows[][3]={{1,2},{-1,2},{1,-2},{-1,-2},{1,2,3},{3}};
  static const size_t sizes[]={2,2,2,2,3,1};
  sat_lrat_begin(boolean.False,3,atoms);
  for (size_t i=0;i<6;++i) sat_lrat_declare(i+1,rows[i],sizes[i]);
}
static FILE *trace(const char *text,bool seekable) {
  FILE *f;
  if (seekable) { f=tmpfile();assert(f);assert(fputs(text,f)>=0);rewind(f); }
  else {
    int fd[2];assert(!pipe(fd));size_t n=strlen(text);
    assert(write(fd[1],text,n)==(ssize_t)n);assert(!close(fd[1]));f=fdopen(fd[0],"r");assert(f);
  }
  return f;
}
static void check(const char *text,bool seekable) {
  inputs();FILE *f=trace(text,seekable);
  assert(sat_lrat_plan(f,"planning test")==seekable);
  for (uint64_t i=1;i<=6;++i) assert(sat_lrat_needed(i)==(!seekable || i!=5));
  sat_lrat_end();assert(!fclose(f));
}
static void reject(const char *text,bool missing_proofs) {
  pid_t child=fork();assert(child>=0);
  if (!child) {
    assert(freopen("/dev/null","w",stderr));inputs();FILE *f=trace(text,true);
    sat_lrat_plan(f,"invalid planning test");
    if (missing_proofs) sat_lrat_replay(f,"invalid planning test");
    _exit(0);
  }
  int status;assert(waitpid(child,&status,0)==child);assert(WIFEXITED(status) && WEXITSTATUS(status)!=0);
}
static void import_clause(const int64_t *literals,size_t count) {
  Symbol clause=term(boolean.Or,atoms[0],term(boolean.Or,atoms[1],atoms[2]));
  Theorem premise=meet_projection(atoms[0],clause,true);
  sat_lrat_begin(get_thm(premise)->out,3,atoms);
  sat_lrat_add(1,literals,count,clause,premise,false);
  sat_lrat_end();
}
static void reject_clause(const int64_t *literals,size_t count) {
  pid_t child=fork();assert(child>=0);
  if (!child) {
    assert(freopen("/dev/null","w",stderr));import_clause(literals,count);_exit(0);
  }
  int status;assert(waitpid(child,&status,0)==child);assert(WIFEXITED(status) && WEXITSTATUS(status)!=0);
}
int main(void) {
  assert(init());axioms_init_bool();
  for (size_t i=0;i<3;++i) atoms[i]=theory_opaque("atom");
  const char *proof="7 2 0 1 2 0\n8 -2 0 3 4 0\n9 0 7 8 0\n10 1 2 0 1 0\n11 d 5 10 0\n";
  check(proof,true);check(proof,false);
  /* Traces ending with opposing units retain their dependencies too. */
  check("7 2 0 1 2 0\n8 -2 0 3 4 0\n",true);
  /* Even rows outside the final proof must have valid references/syntax. */
  reject("7 2 0 1 2 0\n8 -2 0 3 4 0\n9 0 7 8 0\n10 1 2 0 10 0\n",false);
  reject("7 d 5 0\n8 1 2 0 5 0\n",false);
  reject("7 1 2 0 -1 0\n",false);
  reject("7 4 0 1 0\n",false);
  reject(proof,true);
  inputs();sat_lrat_declare(7,NULL,0);FILE *f=trace("",true);
  assert(sat_lrat_plan(f,"empty input clause") && sat_lrat_needed(7));sat_lrat_end();fclose(f);
  const int64_t correct[]={1,2,3},swapped[]={2,1,3},negative[]={-1,2,3},extra[]={1,2,3,1};
  import_clause(correct,3);
  reject_clause(swapped,3);reject_clause(negative,3);
  reject_clause(correct,2);reject_clause(extra,4);reject_clause(correct,0);
  puts("LRAT input planning: dependencies, units, deletion, nonseekable fallback and rejection checks passed");
}
