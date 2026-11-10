#define _XOPEN_SOURCE 700
#ifdef MICROMATH_LIA
#include "lia-conflicts.h"
#define LABEL "LIA"
#define PROGRAM "smt/prove-lia"
#define LraCertificate LiaCertificate
#define LraConflict LiaConflict
#define LraNormalizer LiaNormalizer
#define lra_encoding_begin lia_encoding_begin
#define lra_certificate_read(in,path) lia_certificate_read(state,in,path)
#define lra_certificate_free lia_certificate_free
#define lra_conflict_visit_symbols lia_conflict_visit_symbols
#define lra_normalizer_begin lia_normalizer_begin
#define lra_normalizer_end lia_normalizer_end
#define lra_prepare_bridges lia_prepare_bridges
#define lra_prove_conflict lia_prove_conflict
#define prepare_rationals lia_prepare
#else
#include "lra-bridges.h"
#include "lra-conflicts.h"
#define LABEL "LRA"
#define PROGRAM "smt/prove-lra"
#endif
#include "lra-boolean.h"
#include "cli-file.h"
#include "proof-file.h"
#include "prover/core/state.h"
#include "prover/core/setup.h"
#include "prover/core/definition-state.h"
#include "prover/core/lemma-store.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#ifndef MICROMATH_LIA
#include "prover/rationals/theorems.h"
#endif
#include "prover/logic/eq.h"
#include "sat/lrat.h"
#include "prover/logic/signed.h"
#include "sat/equality.h"
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/stat.h>
#include <sys/wait.h>

static char workspace[128],cnf_path[160],lrat_path[160];
static void cleanup(void) { if (*workspace) { unlink(cnf_path);unlink(lrat_path);rmdir(workspace); } }
static void usage(FILE *out) {
  fputs("Usage: " PROGRAM " CHALLENGE.umd CERTIFICATE.sexp SOLUTION.ump[.zst] [OPTIONS]\n"
        "Prove a QF_" LABEL " source challenge using version-2 Primo conflict witnesses.\n"
        "The producer CNF is ignored; the original source is clausified with proofs.\n"
        "  --cadical PATH   SAT solver (default: local sat/cadical/build/cadical)\n"
        "  --save FILE.umd  Save the developed theory and reusable calculation cache\n"
        "  --raw            Stream all executed kernel steps\n"
        "  --zstd-level N   Compression level 1..19 (default 19; .zst outputs)\n",out);
}
static bool same_file(const char *a,const char *b) {
  if (!strcmp(a,b)) return true;
  struct stat x,y;
  return !stat(a,&x) && !stat(b,&y) && x.st_dev==y.st_dev && x.st_ino==y.st_ino;
}
static void solve(const char *chosen) {
  char local[PATH_MAX];const char *solver=chosen?chosen:"cadical";
  if (!chosen) {
    ssize_t n=readlink("/proc/self/exe",local,sizeof(local)-1);
    if (n>0) {
      local[n]=0;char *slash=strrchr(local,'/');if (slash) *slash=0;slash=strrchr(local,'/');
      if (slash && (size_t)(slash-local)+40<sizeof(local)) { strcpy(slash,"/sat/cadical/build/cadical");if (!access(local,X_OK)) solver=local; }
    }
  }
  FILE *log=tmpfile();theory_require(log!=NULL,"SAT solver log");pid_t child=fork();
  theory_require(child>=0,"start SAT solver");
  if (!child) {
    dup2(fileno(log),STDOUT_FILENO);dup2(fileno(log),STDERR_FILENO);
    execlp(solver,solver,"-q","-n","--lrat","--no-binary","--no-factor",cnf_path,lrat_path,(char *)NULL);
    fprintf(stderr,"Cannot execute %s: %s\n",solver,strerror(errno));_exit(127);
  }
  int status;while (waitpid(child,&status,0)<0) theory_require(errno==EINTR,"wait for SAT solver");
  if (!WIFEXITED(status) || WEXITSTATUS(status)!=20) {
    rewind(log);char line[4096];while (fgets(line,sizeof(line),log)) fputs(line,stderr);fclose(log);
    fputs(LABEL " proof failed: the supplied conflicts do not yield a propositional refutation, or CaDiCaL failed.\n",stderr);exit(EXIT_FAILURE);
  }
  theory_require(!fclose(log),"close SAT log");
}
static void write_cnf(const LraCertificate *certificate) {
  FILE *out=cli_fopen(cnf_path,"w");theory_require(out!=NULL,"open SAT abstraction");
  fprintf(out,"p cnf %zu %zu\n",lra_boolean_count(),lra_clause_count()+certificate->count);
  for (size_t i=0;i<lra_clause_count();++i) {
    LraClause c=lra_clause(i);for (size_t j=0;j<c.n;++j) fprintf(out,"%d ",c.literals[j]);fputs("0\n",out);
  }
  for (size_t i=0;i<certificate->count;++i) {
    LraConflict c=certificate->conflicts[i];for (size_t j=0;j<c.count;++j) fprintf(out,"%d ",-c.premises[j].literal);fputs("0\n",out);
  }
  theory_require(!ferror(out) && !fclose(out),"write SAT abstraction");
}
/* C-side witness and encoding handles must survive collection even when no
 * theorem mentions them yet. Take this snapshot after bridges/clausification;
 * the encoding and certificate are immutable throughout reconstruction. */
typedef struct { Symbol *symbols;size_t count,capacity;TheoryRoots *roots; } ProofRoots;
static void proof_root(void *context,Symbol s) {
  ProofRoots *r=context;
  if (r->count==r->capacity) {
    size_t next=r->capacity?r->capacity*2:256;
    theory_require(next>r->capacity && next<=SIZE_MAX/sizeof(*r->symbols),"SMT root capacity");
    r->symbols=realloc(r->symbols,next*sizeof(*r->symbols));
    theory_require(r->symbols!=NULL,"SMT roots allocation");r->capacity=next;
  }
  r->symbols[r->count++]=s;
}
static ProofRoots proof_roots(const LraCertificate *certificate) {
  ProofRoots r={0};
  lra_encoding_visit_symbols(proof_root,&r);
  for (size_t i=0;i<certificate->count;++i)
    if (sat_lrat_needed(lra_clause_count()+i+1))
      lra_conflict_visit_symbols(certificate->conflicts+i,proof_root,&r);
  r.roots=theory_roots(r.symbols,r.count);return r;
}
#ifndef MICROMATH_LIA
static void prepare_rationals(DefinitionState *s) {
  static const char *names[]={
    "to-rat-idempotent","rat-add-closed","rat-sub-closed","rat-mul-closed","rat-div-closed","rat-neg-closed","rat-inv-closed",
    "rat-add-zero","rat-add-comm","rat-add-assoc","rat-add-neg","rat-mul-one","rat-mul-zero","rat-mul-comm","rat-mul-assoc","rat-distributive",
    "rat-inv-mul","rat-mul-inv","rat-unit-nonzero","rat-inverse-unique","rat-pos-integer","rat-min-integer","rat-neg-integer","rat-add-integer","rat-mul-integer",
    "rat-le-add","rat-le-scale","rat-less-le","rat-less-add","rat-less-scale","rat-eq-order","rat-le-difference","rat-less-difference","rat-less-irreflexive"
  };
  for (size_t i=0;i<sizeof(names)/sizeof(*names);++i) {
    ScratchMark mark=theory_scratch_mark();require_rational_theorem(s,rational_challenge(names[i]));theory_scratch_reset(mark);
  }
}
#endif
int main(int argc,char **argv) {
  if (argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))) { usage(stdout);return 0; }
  if (argc<4) { usage(stderr);return 1; }
  bool raw=false;int level=19;const char *solver=NULL,*save=NULL;
  for (int i=4;i<argc;++i) {
    if (!strcmp(argv[i],"--raw")) raw=true;
    else if (!strcmp(argv[i],"--cadical") && i+1<argc) solver=argv[++i];
    else if (!strcmp(argv[i],"--save") && i+1<argc) save=argv[++i];
    else if (!strcmp(argv[i],"--zstd-level") && i+1<argc) {
      char *end;long n=strtol(argv[++i],&end,10);if (*end || n<1 || n>19) { usage(stderr);return 1; }level=(int)n;
    } else { usage(stderr);return 1; }
  }
  for (int i=1;i<3;++i) if ((!strcmp(argv[3],"-")?false:same_file(argv[i],argv[3])) || (save && same_file(argv[i],save))) {
    fputs("Proof and theory outputs must differ from the inputs\n",stderr);return 1;
  }
  if (save && (!strcmp(save,"-") || same_file(save,argv[3]))) { fputs("Saved theory needs a separate file path\n",stderr);return 1; }
  TheoremMetadata metadata={0};FILE *input=cli_fopen(argv[1],"rb");if (!input) return 1;
  theory_require(prover_state_load(input,&metadata,AXIOMS_FINITARY),"load finitary challenge");theory_require(!fclose(input),"close challenge");
  if (save) lemma_store_begin(&metadata,true);
  DefinitionState *state=prover_definitions_begin(&metadata);lra_encoding_begin(state,&metadata);
  /* Reconstructed SAT clauses and witness terms are new proof definitions. */
  ProofFile output;FILE *out=proof_file_open_write(&output,argv[3],level);if (!out) return 1;
  theory_require(raw?record_proof_begin_raw(out):record_proof_begin(out),"record " LABEL " proof");
  ScratchMark proof_scope=theory_scratch_mark();
  lra_encoding_import();
  uint64_t encoding_definitions=record_proof_input_steps();
  input=cli_fopen(argv[2],"r");if (!input) return 1;LraCertificate certificate=lra_certificate_read(input,argv[2]);theory_require(!fclose(input),"close certificate");
  uint64_t witness_definitions=record_proof_input_steps()-encoding_definitions;
  axioms_prove_equality_metadata();proof_cache_begin(4096);proof_recipes_begin_standard(512,true);lra_boolean_proofs_begin(state);
  bool arithmetic=certificate.count!=0;
  for (size_t i=0;i<lra_boolean_count();++i) {
    LraBoolean b=lra_boolean(i);Theorem d=theory_node(b.s).definition;
    if (b.kind==LRA_LEAF && d && get_thm(d)->f==equality_axioms.Eq) arithmetic=true;
  }
  if (arithmetic) prepare_rationals(state);
  signed_begin();signed_prepare();uint64_t library=record_proof_input_steps()-encoding_definitions-witness_definitions,after_library=record_proof_input_steps();
  LraNormalizer *normal=arithmetic?lra_normalizer_begin(state):NULL;
  if (arithmetic) lra_prepare_bridges(state,normal);else lra_clausify();
  uint64_t bridges=record_proof_input_steps()-after_library;
  Theorem *conflicts=calloc(certificate.count?certificate.count:1,sizeof(*conflicts));Symbol *conflict_terms=calloc(certificate.count?certificate.count:1,sizeof(*conflict_terms));
  theory_require(conflicts && conflict_terms,LABEL " conflict results");
  strcpy(workspace,"/tmp/micromath-linear-XXXXXX");theory_require(mkdtemp(workspace)!=NULL,"temporary SAT workspace");atexit(cleanup);
  snprintf(cnf_path,sizeof(cnf_path),"%s/problem.cnf",workspace);snprintf(lrat_path,sizeof(lrat_path),"%s/problem.lrat",workspace);
  write_cnf(&certificate);solve(solver);
  Symbol *variables=calloc(lra_boolean_count()?lra_boolean_count():1,sizeof(*variables));theory_require(variables!=NULL,"SAT variables");
  for (size_t i=0;i<lra_boolean_count();++i) variables[i]=lra_boolean(i).s;
  sat_lrat_begin(lra_assertions(),lra_boolean_count(),variables);
  for (size_t i=0;i<lra_clause_count();++i) {
    LraClause c=lra_clause(i);int64_t *ls=calloc(c.n,sizeof(*ls));theory_require(ls!=NULL,"declared clause literals");
    for (size_t j=0;j<c.n;++j) ls[j]=c.literals[j];
    sat_lrat_declare(i+1,ls,c.n);free(ls);
  }
  for (size_t i=0;i<certificate.count;++i) {
    LraConflict c=certificate.conflicts[i];int64_t *ls=calloc(c.count,sizeof(*ls));theory_require(ls!=NULL,"declared conflict literals");
    for (size_t j=0;j<c.count;++j) ls[j]=-c.premises[j].literal;
    sat_lrat_declare(lra_clause_count()+i+1,ls,c.count);free(ls);
  }
  input=cli_fopen(lrat_path,"rb");theory_require(input!=NULL,"read generated LRAT");
  sat_lrat_plan(input,lrat_path);
  bool *needed=calloc(lra_clause_count()?lra_clause_count():1,sizeof(*needed));theory_require(needed!=NULL,"needed clause mask");
  size_t used_sources=0,used_gates=0,used_conflicts=0,total_gates=0;
  for (size_t i=0;i<lra_clause_count();++i) {
    needed[i]=sat_lrat_needed(i+1);bool global=lra_clause(i).global;total_gates+=global;
    if (needed[i]) { used_sources+=!global;used_gates+=global; }
  }
  lra_boolean_proofs_select(needed,lra_clause_count());
  ProofRoots roots=proof_roots(&certificate);
  uint64_t start=record_proof_input_steps();
  size_t collected_symbols=theory_symbol_count();
  for (size_t i=0;i<certificate.count;++i) if (sat_lrat_needed(lra_clause_count()+i+1)) {
    ++used_conflicts;
    ScratchMark mark=theory_scratch_mark();conflicts[i]=theory_retain(lra_prove_conflict(state,normal,certificate.conflicts+i,conflict_terms+i));theory_scratch_reset(mark);
    /* Arithmetic creates many short-lived terms. A larger nursery than SAT
     * amortizes collection and preserves useful sharing across nearby cuts. */
    if (used_conflicts==1 || theory_symbol_count()-collected_symbols>=262144) {
      theory_collect_definitions(false);collected_symbols=theory_symbol_count();
    }
    theory_report_slots("smt-conflict",i+1);
  }
  uint64_t lra=record_proof_input_steps()-start;
  start=record_proof_input_steps();
  for (size_t i=0;i<lra_clause_count();++i) if (needed[i]) {
    ScratchMark mark=theory_scratch_mark();LraClause c=lra_clause(i);int64_t *literals=calloc(c.n,sizeof(*literals));theory_require(literals!=NULL,"SAT clause literals");for (size_t j=0;j<c.n;++j) literals[j]=c.literals[j];
    Theorem proof=theory_retain(lra_prove_boolean_clause(i));sat_lrat_add(i+1,literals,c.n,c.s,proof,c.global);theory_release(proof);free(literals);theory_scratch_reset(mark);
  }
  for (size_t i=0;i<certificate.count;++i) if (conflicts[i]) {
    LraConflict c=certificate.conflicts[i];int64_t *literals=calloc(c.count,sizeof(*literals));theory_require(literals!=NULL,"SAT conflict literals");
    for (size_t j=0;j<c.count;++j) literals[j]=-c.premises[j].literal;
    sat_lrat_add(lra_clause_count()+i+1,literals,c.count,conflict_terms[i],conflicts[i],true);free(literals);
  }
  uint64_t boolean_preparation=record_proof_input_steps()-start;
  start=record_proof_input_steps();
  Theorem falsity=sat_lrat_replay(input,lrat_path);theory_require(!fclose(input),"close generated LRAT");
  Theorem conclusion=proof_rewrite_arguments(sat_not(boolean.False),falsity,falsity);
  Symbol challenge=lra_challenge();Theorem final=theory_scratch_reserve(1),identity=proof_refl(lra_assertions());
  theory_require(rule_substitute2(theory_node(challenge).definition,identity,identity,conclusion,final),LABEL " final challenge equality");
  ThmBody h=*get_thm(final);theory_require(h.out==boolean.True && h.f==challenge && h.x==X && h.y==Y,LABEL " challenge proven");
  uint64_t sat=record_proof_input_steps()-start;
  theory_require(record_proof_end() && proof_file_close(&output),"finish " LABEL " certificate");
  SatLratStats stats=sat_lrat_stats();
  fprintf(stderr,"LRAT inputs proved: %zu/%zu source clauses, %zu/%zu gate clauses, %zu/%zu theory conflicts\n",used_sources,lra_clause_count()-total_gates,used_gates,total_gates,used_conflicts,certificate.count);
  fprintf(stderr,"Library preparation: %" PRIu64 " kernel steps\n",library);
  fprintf(stderr,"Source conversion: %" PRIu64 " kernel steps (encoding terms %" PRIu64 ", witness terms %" PRIu64 ", arithmetic bridges %" PRIu64 ", SAT input clauses %" PRIu64 ")\n",encoding_definitions+witness_definitions+bridges+boolean_preparation,encoding_definitions,witness_definitions,bridges,boolean_preparation);
#ifdef MICROMATH_LIA
  size_t cuts=0;for (size_t i=0;i<certificate.count;++i) if (conflicts[i]) cuts+=certificate.conflicts[i].cut_count;
  fprintf(stderr,"LIA checking: %" PRIu64 " kernel steps (%zu conflicts, %zu cuts)\n",lra,used_conflicts,cuts);
  if (normal && normal->equalities) fprintf(stderr,"LIA normalization cache: %" PRIu64 " hits, %" PRIu64 " proofs, %" PRIu64 " evictions, %zu/%u entries\n",normal->equality_hits,normal->equality_builds,normal->equality_evictions,normal->equality_count,LIA_EQUALITY_CACHE_CAPACITY);
  if (normal && normal->chain_paths) fprintf(stderr,"LIA chains: %zu -> %zu bounds, %zu paths, %zu links, %zu bulk joins; %" PRIu64 " conversion / %" PRIu64 " joining steps\n",normal->chain_inputs,normal->chain_outputs,normal->chain_paths,normal->chain_links,normal->chain_bulk,normal->chain_conversion_steps,normal->chain_join_steps);
#else
  fprintf(stderr,LABEL " checking: %" PRIu64 " kernel steps (%zu conflicts)\n",lra,used_conflicts);
#endif
  fprintf(stderr,"SAT checking: %" PRIu64 " kernel steps (%" PRIu64 " RUP clause additions, %" PRIu64 " unit hints, %" PRIu64 " contradiction hints)\n",sat,stats.additions,stats.unit_hints,stats.conflicts);
  fprintf(stderr,"Proof: %" PRIu64 " exported / %" PRIu64 " generated steps\n",record_proof_steps(),record_proof_input_steps());
  sat_lrat_end();lra_boolean_proofs_end();if (normal) lra_normalizer_end(normal);proof_recipes_end();proof_cache_end();
  for (size_t i=0;i<certificate.count;++i) theory_release(conflicts[i]);
  theory_roots_end(roots.roots);free(roots.symbols);
  free(needed);free(variables);free(conflicts);free(conflict_terms);lra_certificate_free(&certificate);lra_encoding_end();
  theory_scratch_reset(proof_scope);
  /* Saved theories retain reusable lemmas, not unreferenced SAT work terms. */
  if (save) { theory_collect_definitions(true);out=cli_fopen(save,"wb");theory_require(out!=NULL,"open saved theory");ProverStateStats st;theory_require(prover_state_save(out,&metadata,&st) && !fclose(out),"save " LABEL " theory"); }
  definitions_end(state);free_theorem_metadata(&metadata);return 0;
}
