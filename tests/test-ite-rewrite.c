#include "prover/core/library.h"
#include "prover/core/setup.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "prover/logic/ite-rewrite.h"
#include "prover/core/cache.h"
#include "prover/core/constants.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"

static unsigned checks;
static void same(Theorem t, ThmBody expected) {
  theory_require(!memcmp(get_thm(t),&expected,sizeof(expected)),"conditional rewrite statement"); ++checks;
}
static void selected(ConditionalEquation a, bool ite_mode) {
  theory_require(a.selection==ite_mode,"rewrite representation is preserved");
  if (ite_mode) same(a.proof,(ThmBody){ite(a.gate,a.left,a.right),a.right,X,Y});
  else same(a.proof,(ThmBody){boolean.True,boolean.Impl,a.condition,eq_value(a.left,a.right)});
}
static Symbol context_step(Symbol value, Symbol fixed, unsigned step) {
  if (step%3==1) return unary(boolean.Not,value);
  return step%3==0 ? term(boolean.Pair,value,fixed) : term(boolean.Pair,fixed,value);
}
static Theorem chain(Symbol a, Symbol b, Symbol fixed, unsigned depth, bool ite_mode, Symbol guard) {
  ConditionalEquation eq=conditional_equation(logic_extract(guard,eq_value(a,b)));
  for (unsigned i=0;i<depth;++i) {
    eq=i%3==1 ? conditional_congruence(boolean.Not,eq,eq)
             : conditional_argument(boolean.Pair,eq,fixed,i%3==2);
    selected(eq,ite_mode);
  }
  Symbol source=set_in(eq.left,fixed), target=set_in(eq.right,fixed);
  eq=conditional_argument(sets.In,eq,fixed,false); selected(eq,ite_mode);
  Theorem result=conditional_truth(logic_extract(guard,source),eq);
  same(result,(ThmBody){boolean.True,boolean.Impl,guard,target});
  return result;
}
static void laws(Symbol a, Symbol b, Symbol z, bool ite_mode) {
  ScratchMark mark=theory_scratch_mark();
  Symbol c=eq_value(a,b);
  ConditionalEquation ab=ite_mode ? conditional_selection(c,a,b,eq_select(a,b))
    : conditional_equation(logic_assume(c));
  selected(ab,ite_mode);
  same(conditional_selection_proof(ab),(ThmBody){ite(c,a,b),b,X,Y});
  ConditionalEquation ba=conditional_symmetry(ab); selected(ba,ite_mode);
  ConditionalEquation aa=conditional_transitive(ab,ba); selected(aa,ite_mode);
  same(conditional_predicate(aa),(ThmBody){boolean.True,boolean.Impl,c,eq_value(a,a)});
  same(conditional_predicate_meet(aa),(ThmBody){c,boolean.And,c,eq_value(a,a)});
  ConditionalEquation both=conditional_congruence(boolean.And,ab,ab); selected(both,ite_mode);
  both=conditional_endpoints(both,bool_and_idempotent(a),bool_and_idempotent(b)); selected(both,ite_mode);
  same(conditional_predicate(both),(ThmBody){boolean.True,boolean.Impl,c,eq_value(a,b)});
  ConditionalEquation pair=conditional_congruence(boolean.Pair,ab,ba); selected(pair,ite_mode);
  ConditionalEquation projected=conditional_congruence(boolean.P0,pair,pair); selected(projected,ite_mode);
  same(conditional_predicate(projected),(ThmBody){boolean.True,boolean.Impl,c,eq_value(a,b)});
  for (unsigned depth=0;depth<7;depth+=3) {
    Symbol left=a;
    for (unsigned i=0;i<depth;++i) left=context_step(left,z,i);
    Symbol guard=term(boolean.And,c,set_in(left,z));
    chain(a,b,z,depth,ite_mode,guard);
  }
  /* z has no proposition law. Test exact truth with eq(True,z), never by
   * silently treating z as its rounded value. No fresh assumption is added. */
  Symbol flag=eq_value(boolean.True,z);
  ConditionalEquation truth=ite_mode ? conditional_selection(flag,boolean.True,z,eq_select(boolean.True,z))
    : conditional_equation(logic_assume(flag));
  Theorem premise=logic_from_truth(flag,proof_refl(boolean.True));
  same(conditional_truth(premise,truth),(ThmBody){boolean.True,boolean.Impl,flag,z});
  same(conditional_truth_with_round(premise,truth,eq_proposition(boolean.True,z)),
    (ThmBody){boolean.True,boolean.Impl,flag,z});
  same(conditional_predicate_with_round(truth,eq_proposition(boolean.True,z)),
    (ThmBody){boolean.True,boolean.Impl,flag,flag});
  if (ite_mode) {
    ConditionalEquation f=conditional_selection(boolean.False,boolean.True,z,ite_false(boolean.True,z));
    same(conditional_truth(logic_from_truth(boolean.False,proof_refl(boolean.True)),f),
      (ThmBody){boolean.True,boolean.Impl,boolean.False,z});
  }
  same(ite_same_then(c,a,b,z),(ThmBody){ite(c,ite(c,a,b),z),ite(c,a,z),X,Y});
  theory_scratch_reset(mark);
}
/* Different equality gates and an unrounded ambient assumption. Both
 * selection and supporting implication must survive the helper's frame. */
static ConditionalEquation combined(Symbol a, Symbol b, Symbol z) {
  ScratchMark mark=theory_scratch_mark();
  Symbol ab=eq_value(a,b), bz=eq_value(b,z);
  Symbol guard=term(boolean.And,a,term(boolean.And,ab,term(boolean.And,bz,set_in(a,z))));
  ConditionalEquation first=conditional_equation(logic_extract(guard,ab));
  ConditionalEquation second=conditional_equation(logic_extract(guard,bz));
  return conditional_return(mark,conditional_transitive(first,second));
}
static void combined_gates(Symbol a, Symbol b, Symbol z, bool ite_mode) {
  ScratchMark mark=theory_scratch_mark();
  ConditionalEquation az=combined(a,b,z); selected(az,ite_mode);
  if (ite_mode) {
    theory_require(az.gate==term(boolean.And,eq_value(a,b),eq_value(b,z)),"combined equality gate");
    same(az.support,(ThmBody){boolean.True,boolean.Impl,az.condition,az.gate});
  }
  same(conditional_selection_proof(az),(ThmBody){ite(az.condition,a,z),z,X,Y});
  /* Reuse released helper slots before consuming either result. */
  for (unsigned i=0;i<64;++i) proof_refl(i%2 ? a : b);
  ConditionalEquation member=conditional_argument(sets.In,az,z,false);
  same(conditional_truth(logic_extract(az.condition,set_in(a,z)),member),
    (ThmBody){boolean.True,boolean.Impl,az.condition,set_in(z,z)});
  ConditionalEquation ab=conditional_equation(logic_extract(az.condition,eq_value(a,b)));
  ConditionalEquation bz=conditional_equation(logic_extract(az.condition,eq_value(b,z)));
  ConditionalEquation pair=conditional_congruence(boolean.Pair,ab,bz); selected(pair,ite_mode);
  same(conditional_predicate(pair),(ThmBody){boolean.True,boolean.Impl,az.condition,
    eq_value(term(boolean.Pair,a,b),term(boolean.Pair,b,z))});
  same(conditional_predicate_meet(pair),(ThmBody){az.condition,boolean.And,az.condition,
    eq_value(term(boolean.Pair,a,b),term(boolean.Pair,b,z))});
  theory_scratch_reset(mark);
}
/* Quantifier bodies and predicate arguments deliberately contain opaque
 * terms. Roundedness traversal must stop at their outer constructor. */
static void guard_shapes(Symbol a, Symbol b, Symbol z, bool ite_mode) {
  ScratchMark mark=theory_scratch_mark();
  Symbol e=eq_value(a,z), m=set_in(b,z);
  Symbol guards[]={boolean.True,boolean.False,e,m,
    quant_exists(z),quant_all(z),quant_exists_and(a,b),quant_all_implies(a,b),set_subset(a,b),
    equality_axioms.Eq,sets.In,quantifiers.Exists,quantifiers.All,
    quantifiers.ExistsAnd,quantifiers.AllImpl,sets.Subset,
    unary(boolean.Not,e),term(boolean.And,e,m),term(boolean.Or,e,m),term(boolean.Impl,e,m),
    term(prover_iff(),e,m),term(prover_xor(),e,m),
    term(boolean.And,quant_all(z),term(boolean.Or,m,unary(boolean.Not,e)))};
  for (size_t i=0;i<sizeof(guards)/sizeof(*guards);++i) {
    ConditionalEquation r=conditional_refl(guards[i],a);
    selected(r,ite_mode);
    same(conditional_predicate(r),(ThmBody){boolean.True,boolean.Impl,guards[i],eq_value(a,a)});
  }
  theory_scratch_reset(mark);
}
int main(int argc, char **argv) {
  theory_require(init(),"conditional rewrite initialization"); axioms_init();
  Symbol a=theory_opaque("a"), b=theory_opaque("b"), z=theory_opaque("z");
  if (argc>1 && strcmp(argv[1],"bench")) {
    theory_require(argc==2,"negative conditional test option");
    conditional_equations_use_ite(true);
    ConditionalEquation ab=conditional_selection(eq_value(a,b),a,b,eq_select(a,b));
    if (!strcmp(argv[1],"bad-selection")) conditional_selection(z,a,b,ab.proof);
    else if (!strcmp(argv[1],"bad-condition")) conditional_congruence(boolean.Pair,ab,conditional_refl(z,z));
    else if (!strcmp(argv[1],"bad-chain")) conditional_transitive(ab,ab);
    else if (!strcmp(argv[1],"bad-operation")) conditional_argument(context.Comp,ab,z,false);
    else if (!strcmp(argv[1],"bad-round")) conditional_predicate_with_round(ab,proof_refl(a));
    else if (!strcmp(argv[1],"bad-meet-round")) conditional_predicate_meet_with_round(ab,proof_refl(a));
    else if (!strcmp(argv[1],"bad-meet-opaque")) conditional_predicate_meet(conditional_refl(z,a));
    else if (!strcmp(argv[1],"bad-opaque")) conditional_predicate(conditional_refl(z,a));
    else if (!strcmp(argv[1],"bad-nested-opaque")) conditional_predicate(conditional_refl(term(boolean.And,eq_value(a,b),z),a));
    else if (!strcmp(argv[1],"bad-support")) { ab.support=logic_assume(z); conditional_symmetry(ab); }
    else if (!strcmp(argv[1],"bad-truth")) conditional_truth(logic_assume(z),ab);
    else theory_require(false,"unknown conditional test option");
    return 0;
  }
  bool bench=argc>1;
  bool ite_mode=bench && argc>=3 && !strcmp(argv[2],"ite");
  unsigned depth=bench && argc>=4 ? (unsigned)strtoul(argv[3],NULL,10) : 0;
  theory_require(!bench || (argc==5 && (ite_mode || !strcmp(argv[2],"eq")) && depth<=128),"benchmark mode and depth");
  Symbol left=a,right=b;
  for (unsigned i=0;i<depth;++i) { left=context_step(left,z,i); right=context_step(right,z,i); }
  Symbol guard=term(boolean.And,eq_value(a,b),set_in(left,z)), goal=set_in(right,z);
  FILE *snapshot=tmpfile(), *trace=bench ? fopen(argv[4],"wb+") : tmpfile();
  theory_require(snapshot && trace && dump_theorems(snapshot),"conditional snapshot");
  theory_require(bench ? record_proof_begin(trace) : record_proof_begin_raw(trace),"conditional recording");
  ThmBody final;
  if (bench) {
    conditional_equations_use_ite(ite_mode);
    proof_cache_begin(4096); proof_constants_begin(64); proof_recipes_begin_standard(96,true);
    final=(ThmBody){boolean.True,boolean.Impl,guard,goal};
    /* Ensure the requested fact is the recorded root even on a cache hit. */
    Theorem result=chain(a,b,z,depth,ite_mode,guard);
    ThmBody h=*get_thm(result);
    Theorem x=proof_refl(h.x), y=proof_refl(h.y), out=proof_refl(h.out), dest=theory_scratch_reserve(1);
    theory_require(rule_substitute1(result,x,y,out,dest),"benchmark final root");
    proof_recipes_end(); proof_constants_end(); proof_cache_end();
  } else {

    for (unsigned mode=0;mode<2;++mode) for (unsigned sharing=0;sharing<3;++sharing) {
      conditional_equations_use_ite(mode!=0);
      proof_cache_begin(128); proof_constants_begin(16);
      if (sharing) proof_recipes_begin_standard(sharing==1 ? 96 : 1,true);
      ScratchMark frame=theory_scratch_mark();
      combined_gates(a,b,z,mode!=0);
      guard_shapes(a,b,z,mode!=0);
      if (mode && sharing==1) {
        uint64_t builds=proof_recipes_stats().builds;
        guard_shapes(z,a,b,true);
        theory_require(builds<96 && proof_recipes_stats().builds==builds,
          "roundedness schemas are shared across different terms");
      }
      laws(a,b,z,mode!=0); laws(X,Y,z,mode!=0); laws(a,a,z,mode!=0);
      size_t reserved=theory_reserved_count();
      laws(a,b,z,mode!=0);
      theory_require(theory_scratch_mark()==frame && theory_reserved_count()==reserved,"conditional scratch discipline");
      if (sharing) proof_recipes_end();
      proof_constants_end(); proof_cache_end();
    }
    theory_require(theory_scratch_mark()==0,"conditional scratch released");
    final=*get_thm(proof_refl(a));
  }
  theory_require(record_proof_end(),"conditional trace completion");
  long bytes=ftell(trace); uint64_t input=record_proof_input_steps(), output=record_proof_steps();
  rewind(snapshot); rewind(trace); ThmBody replayed;
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace,&replayed) &&
    !memcmp(&final,&replayed,sizeof(final)),"conditional independent replay");
  fclose(snapshot); fclose(trace);
  if (bench) printf("%s depth=%u calls=%llu steps=%llu bytes=%ld (one chain, including lemma setup)\n",argv[2],depth,
    (unsigned long long)input,(unsigned long long)output,bytes);
  else printf("Passed %u conditional representation, rounded-guard, scope and raw replay checks.\n",checks);
  return 0;
}
