#include "primo.h"
#include "abstraction.h"
#include "proving-conflicts.h"
#include "proving-ite-rewrite.h"
#include "cli-file.h"
#include "proof-file.h"
#include "setup.h"
#include "axiom-declarations.h"
#include "proof-cache.h"
#include "proof-recipes.h"
#include "record-proof.h"
#include "clauses.h"
#include "proving-clauses.h"
#include "equality.h"
#include "proving-signed.h"
#include "lrat.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

/* Generic templates belong to the library even when first built inside a
 * problem-specific function lemma. Count their union, not overlapping totals.
 * Templates fixed to a source function remain problem-specific CC work. */
static Symbol library_last;
static uint64_t library_steps,library_started;
static size_t library_depth;
static void library_build(const ProofRecipe *recipe,bool entering) {
  if (recipe->derive_for && recipe->parameter>library_last) return;
  if (entering) {
    if (!library_depth++) library_started=record_proof_input_steps();
  } else {
    theory_require(library_depth!=0,"library accounting scope");
    if (!--library_depth) library_steps+=record_proof_input_steps()-library_started;
  }
}
typedef struct { uint64_t total,library; } CostMark;
static CostMark cost_mark(void) {
  theory_require(!library_depth,"completed library accounting scope");
  return (CostMark){record_proof_input_steps(),library_steps};
}
static uint64_t problem_cost(CostMark mark) {
  CostMark now=cost_mark();
  uint64_t total=now.total-mark.total,library=now.library-mark.library;
  theory_require(total>=library,"library work is a subset of recorded work");
  return total-library;
}
static void report_slot_caches(const char *phase) {
  const char *setting=getenv("MICROMATH_SLOT_STATS");
  if (!setting || strcmp(setting,"1")) return;
  ProofCacheStats c=proof_cache_stats();
  ProofRecipeStats r=proof_recipes_stats();
  fprintf(stderr,"SLOT_CACHES {\"phase\":\"%s\",\"capacity\":%zu,\"occupied\":%zu,"
          "\"requests\":%" PRIu64 ",\"hits\":%" PRIu64 ",\"recipe_builds\":%" PRIu64 "}\n",
          phase,c.capacity,c.occupied,c.requests,c.hits,r.builds);
}

static Symbol tuple(const Symbol *items,size_t count) {
  theory_require(count!=0,"nonempty SMT tuple");
  if(count==1) return *items;
  size_t left=(count+1)/2;
  Symbol a=tuple(items,left),b=tuple(items+left,count-left);
  return term(boolean.Pair,a,b);
}
static Symbol *load(const char *path,const Primo *p,SatClauses *s) {
  theory_require(init(),"initialize expected equality foundation");
  axioms_declare_fragment(AXIOMS_EQUALITY);
  library_last=get_last_const();
  Theorem prefix=axioms_theorem_limit();
  ThmBody *expected=primo_alloc(prefix,sizeof(*expected));
  for(Theorem t=0;t<prefix;++t) expected[t]=*get_thm(t);
  if(!sat_clauses_load(path,s)) exit(EXIT_FAILURE);
  theory_require(get_thm_used_space()>=prefix,"SMT equality foundation required");
  for(Theorem t=0;t<prefix;++t)
    theory_require(!memcmp(expected+t,get_thm(t),sizeof(*expected)),"matching SMT equality foundation");
  free(expected);
  theory_require(s->count==p->clause_count,"SMT input clause count matches challenge");
  uint64_t count;
  theory_require(theorem_metadata_property(&s->metadata,"smt.declarations",&count) && count==p->decl_count,
    "SMT declaration metadata missing or mismatched; rebuild with smt/build-challenge");
  Symbol *decls=primo_alloc(p->decl_count,sizeof(*decls));
  for(size_t i=0;i<p->decl_count;++i) {
    char key[64]; snprintf(key,sizeof(key),"smt.declaration.%zu",i+1);
    theory_require(theorem_metadata_property(&s->metadata,key,decls+i) &&
      decls[i]>Y && decls[i]<=s->last_symbol && s->definitions[decls[i]],"SMT declaration symbol");
  }
  theory_import_begin(get_thm_used_space());
  for(Symbol n=2;n<=s->last_symbol;++n) theory_import_node(n,NULL,s->definitions[n]);
  return decls;
}
static void usage(FILE *out) {
  fputs("Usage: smt/prove-lrat CHALLENGE.umd INPUT.primo INPUT.lrat SOLUTION.ump[.zst] [--raw] [--zstd-level N]\n"
        "Prove the original CNF unsatisfiable using global congruence clauses and RUP hints.\n"
        "  --raw           Stream steps without certificate slicing.\n"
        "  --zstd-level N  Compression level 1 (fast) to 19 (default); .zst output only.\n",out);
}
int main(int argc,char **argv) {
  if(argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))) { usage(stdout); return 0; }
  bool raw; int level;
  if(argc<5 || !proof_file_export_options(argc,argv,5,&raw,&level)) { usage(stderr); return 1; }
  for(int i=1;i<4;++i) if(strcmp(argv[4],"-") && strcmp(argv[i],"-") && primo_same_file(argv[4],argv[i])) {
    fputs("Proof output must differ from every input path\n",stderr); return 1;
  }
  Primo p=primo_load(argv[2],true); Congruence *cc=cc_new(&p);
  for(size_t i=0;i<p.conflict_count;++i) if(!cc_check(cc,p.conflicts+i,false).contradiction) {
    fprintf(stderr,"%s:%zu: conflict %zu is consistent under congruence closure\n",p.path,p.conflicts[i].line,i+1);
    return 1;
  }
  SatClauses s; Symbol *decls=load(argv[1],&p,&s);
  theory_report_slots("input",0);
  PrimoAbstraction a=primo_abstract(&p);
  FILE *lrat=cli_fopen(argv[3],"rb"); if(!lrat) return 1;
  ProofFile output; FILE *out=proof_file_open_write(&output,argv[4],level); if(!out) return 1;
  theory_require(raw ? record_proof_begin_raw(out) : record_proof_begin(out),"record full SMT proof");
  axioms_prove_equality_metadata();
  size_t functions=0; for(size_t i=0;i<p.decl_count;++i) functions+=p.decls[i].arity!=0;
  primo_require(functions<=SIZE_MAX-256,"SMT recipe capacity");
  proof_cache_begin(4096); proof_recipes_begin_standard(256+functions,true);
  sat_signed_begin(); sat_signed_prepare();
  theory_report_slots("library",0);
  library_steps=record_proof_input_steps();
  proof_recipes_observe_builds(library_build);
  CostMark term_start=cost_mark();
  Symbol *values=primo_alloc(p.term_count,sizeof(*values));
  for(size_t i=0;i<p.term_count;++i) {
    PrimoTerm t=p.terms[i]; size_t count=p.decls[t.function].arity;
    if(!count) values[i]=decls[t.function];
    else {
      Symbol *args=primo_alloc(count,sizeof(*args));
      for(size_t j=0;j<count;++j) args[j]=values[t.args[j]];
      Symbol packed=tuple(args,count); free(args);
      values[i]=term(decls[t.function],packed,Y);
    }
  }
  uint64_t cc_steps=problem_cost(term_start);
  TheoryRoots *value_roots=theory_roots(values,p.term_count);
  Symbol *variables=primo_alloc(a.variable_count,sizeof(*variables));
  for(size_t i=0;i<a.atom_count;++i) {
    PrimoLiteral l=a.atoms[i];
    variables[i]=l.kind==PRIMO_BOOL ? values[l.a] : eq_value(values[l.a],values[l.b]);
  }
  if(!a.atom_count && a.variable_count) variables[0]=X; /* tautology-only DIMACS dummy */
  sat_lrat_begin(s.cnf,a.variable_count,variables);
  Theorem *initial=primo_alloc(s.count,sizeof(*initial)); sat_prove_clauses(&s,initial);
  for(size_t i=0;i<s.count;++i)
    sat_lrat_add(i+1,a.clauses[i].literals,a.clauses[i].count,s.clauses[i],initial[i],false);
  smt_conflicts_begin(&p,decls,values,true);
  theory_report_slots("sat-input",0);
  conditional_equations_use_ite(false);
  for(size_t i=0;i<p.conflict_count;++i) {
    CostMark checking=cost_mark();
    ScratchMark mark=theory_scratch_mark();
    Symbol clause=smt_conflict_clause(i);
    CCResult explanation=cc_check(cc,p.conflicts+i,true);
    theory_require(explanation.contradiction,"congruence explanation");
    Theorem truth=theory_keep(smt_prove_conflict(i,&explanation));
    cc_steps+=problem_cost(checking);
    PrimoSatClause row=a.clauses[p.clause_count+i];
    sat_lrat_add(p.clause_count+i+1,row.literals,row.count,clause,truth,true);
    theory_scratch_reset(mark);
    theory_collect_definitions(false);
    theory_report_slots("cc-clause",i+1);
  }
  theory_report_slots("cc-end",0);
  report_slot_caches("cc-end");
  /* CC recipes and memoized guarded facts cannot help propositional replay.
   * Keep the established clauses, release their construction workspace. */
  smt_conflicts_end();
  proof_recipes_retain_boolean(); proof_cache_clear();
  theory_roots_end(value_roots);
  theory_collect_definitions(true);
  theory_report_slots("sat-start",0);
  Theorem falsity=sat_lrat_replay(lrat,argv[3]);
  theory_report_slots("sat-end",0);
  report_slot_caches("sat-end");
  Symbol challenge;
  theory_require(theorem_metadata_symbol(&s.metadata,"challenge",&challenge),"SMT challenge name");
  Theorem conclusion=proof_rewrite_arguments(sat_not(boolean.False),falsity,falsity);
  Theorem result=theory_scratch_reserve(1),c=proof_refl(s.cnf);
  theory_require(rule_substitute2(s.definitions[challenge],c,c,conclusion,result),"final SMT challenge equality");
  ThmBody final=*get_thm(result);
  theory_require(final.out==boolean.True && final.f==challenge && final.x==X && final.y==Y,"SMT final theorem");
  bool finished=record_proof_end(),closed=proof_file_close(&output);
  theory_require(finished && closed,"finish SMT certificate");
  proof_recipes_observe_builds(NULL);
  uint64_t total=record_proof_input_steps();
  theory_require(!library_depth && library_steps<=total && cc_steps<=total-library_steps,"complete SMT cost accounting");
  uint64_t sat_steps=total-library_steps-cc_steps;
  SatLratStats stats=sat_lrat_stats();
  fprintf(stderr,"Library preparation: %" PRIu64 " kernel steps\n",library_steps);
  fprintf(stderr,"CC checking: %" PRIu64 " kernel steps (%zu conflicts)\n",cc_steps,p.conflict_count);
  fprintf(stderr,"SAT checking: %" PRIu64 " kernel steps (%" PRIu64 " RUP clause additions, %" PRIu64 " unit hints, %" PRIu64 " contradiction hints, %" PRIu64 " unused additions skipped)\n",
    sat_steps,stats.additions,stats.unit_hints,stats.conflicts,stats.unused_additions);
  fprintf(stderr,"Proof: %" PRIu64 " exported steps / %" PRIu64 " executed kernel steps\n",record_proof_steps(),total);
  fclose(lrat); sat_lrat_end(); proof_recipes_end(); proof_cache_end();
  theory_collect_definitions(true);
  theory_report_slots("released",0);
  free(initial); free(variables); free(values); free(decls); cc_free(cc);
  primo_abstraction_free(&a); primo_free(&p); sat_clauses_free(&s);
  return 0;
}
