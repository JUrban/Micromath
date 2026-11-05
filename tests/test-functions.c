#include "prover/core/setup.h"
#include <stdio.h>
#include <string.h>
#include "prover/cantor-bernstein/functions.h"
#include "prover/logic/fol.h"
#include "prover/core/cache.h"
#include "prover/core/constants.h"
#include "prover/core/recipes.h"
#include "prover/logic/ite-rewrite.h"

static unsigned checks;
static Symbol and(Symbol a, Symbol b) { return term(boolean.And,a,b); }
static void arrow(Theorem t, Symbol guard, Symbol conclusion) {
  ThmBody h=*get_thm(t);
  theory_require(h.out==boolean.True && h.f==boolean.Impl && h.x==guard && h.y==conclusion,
                 "function proof conclusion");
  ++checks;
}
static void equation(Theorem t, Symbol first, Symbol second) {
  ThmBody h=*get_thm(t);
  theory_require(h.out==first && h.f==second && h.x==X && h.y==Y,"function evaluation conclusion");
  ++checks;
}
static void projection_intro(Symbol graph, Symbol x, Symbol e, bool second) {
  ScratchMark mark=theory_scratch_mark();
  Symbol value=unary(second ? boolean.P1 : boolean.P0,e);
  Symbol image=second ? fun_image(graph) : fun_domain(graph);
  Symbol guard=and(set_in(e,graph),eq_value(x,value));
  Theorem member=logic_extract(guard,set_in(e,graph)), equality=logic_extract(guard,eq_value(x,value));
  Theorem result=fun_projection_intro(graph,x,e,second,member,equality);
  arrow(result,guard,set_in(x,image));
  /* Compare with the old reflexive introduction followed by membership rewriting. */
  Theorem previous=fun_projection_member(graph,e,second,member);
  Theorem same_set=logic_from_truth(guard,proof_equation(eq_reflexive(image)));
  previous=logic_eq_rewrite(previous,logic_eq_congruence(sets.In,logic_eq_symmetry(equality),same_set));
  theory_require(!memcmp(get_thm(previous),get_thm(result),sizeof(ThmBody)),
    "direct projection introduction agrees with introduction plus rewriting"); ++checks;
  theory_scratch_reset(mark);
}
static void lemmas(Symbol graph, Symbol a, Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  equation(fun_inverse_relation(graph),boolean.True,fun_relation(fun_inverse(graph)));
  equation(fun_injective_criteria(graph),fun_injective(graph),fun_injective_conditions(graph));
  Symbol hypothesis=and(fun_injective(graph),set_subset(a,fun_image(graph)));
  Symbol e=b, first=unary(boolean.P0,e), second=unary(boolean.P1,e);
  Symbol parts=and(eq_value(e,term(boolean.Pair,first,second)),
    and(set_in(term(boolean.Pair,second,first),graph),set_in(first,a)));
  arrow(fun_inverse_edge(graph,a,e),and(fun_relation(graph),set_in(e,fun_inverse_on(graph,a))),parts);
  arrow(fun_inverse_injection(graph,a),hypothesis,cb_injection(a,fun_domain(graph),fun_inverse_on(graph,a)));
  Symbol properties=and(fun_injective(graph),and(eq_value(fun_domain(graph),a),eq_value(fun_image(graph),b)));
  arrow(fun_bijection_properties(a,b,graph),cb_bijection(a,b,graph),properties);
  theory_scratch_reset(mark);
}
static void under_binder(Symbol graph, Symbol a) {
  ScratchMark mark=theory_scratch_mark();
  Symbol domain=fun_domain(context.Bvar0), image=fun_image(context.Bvar0);
  Symbol body=and(eq_value(domain,ctx_lift(a)),set_in(ctx_lift(a),image));
  Symbol result=and(eq_value(fun_domain(graph),a),set_in(a,fun_image(graph)));
  equation(fol_evaluate(graph,body),ite_round(ctx_let(graph,body)),result);
  body=eq_value(fun_inverse(context.Bvar0),ctx_lift(a));
  equation(fol_evaluate(graph,body),ite_round(ctx_let(graph,body)),eq_value(fun_inverse(graph),a));
  body=fun_injective(context.Bvar0);
  Symbol evaluated=get_thm(fol_evaluate(graph,body))->f;
  equation(fol_equal(fun_injective(graph),evaluated),fun_injective(graph),evaluated);

  /* Both projection images also normalize under nested binders, with the
   * outer graph retained through the rebased quantifier body. */
  body=eq_value(fun_domain(ctx_bvar(1)),fun_image(context.Bvar0));
  Symbol nested=quant_exists(quant_exists(body));
  Theorem first=fol_exists_eliminate(logic_assume(nested));
  Symbol first_witness=fol_witness(nested,true), inner=get_thm(first)->y;
  Symbol second_witness=fol_witness(inner,true);
  arrow(fol_exists_eliminate(first),nested,eq_value(fun_domain(first_witness),fun_image(second_witness)));
  theory_scratch_reset(mark);
}

int main(int argc, char **argv) {
  theory_require(init(),"initialize function tests");
  axioms_init();

  proof_cache_begin(4096); proof_constants_begin(64); proof_recipes_begin_standard(96,true);
  conditional_equations_use_ite(true);
  ScratchMark outer=theory_scratch_mark();
  Symbol graph=theory_opaque("graph"), a=theory_opaque("a"), b=theory_opaque("b");
  if (argc>1) {
    theory_require(argc==2,"projection negative test option");
    Symbol value=unary(boolean.P0,b), guard=and(set_in(b,graph),eq_value(a,value));
    Theorem member=logic_extract(guard,set_in(b,graph)), equality=logic_extract(guard,eq_value(a,value));
    if (!strcmp(argv[1],"bad-projection-value"))
      fun_projection_intro(graph,graph,b,false,member,equality);
    else if (!strcmp(argv[1],"bad-projection-member"))
      fun_projection_intro(a,a,b,false,member,equality);
    else if (!strcmp(argv[1],"bad-projection-guard"))
      fun_projection_intro(graph,a,b,false,member,logic_assume(eq_value(a,value)));
    else theory_require(false,"unknown projection negative test option");
    return 0;
  }
  projection_intro(graph,a,b,false); projection_intro(graph,a,b,true);
  projection_intro(X,Y,a,false); projection_intro(X,Y,a,true);
  projection_intro(graph,unary(boolean.P0,b),b,false);
  projection_intro(graph,unary(boolean.P1,b),b,true);
  lemmas(graph,a,b);
  lemmas(X,Y,boolean.False);
  under_binder(graph,a);
  size_t reserved=theory_reserved_count(), symbols=theory_symbol_count();
  lemmas(graph,a,b);
  under_binder(graph,a);
  theory_require(theory_reserved_count()==reserved && theory_symbol_count()==symbols,
                 "function proofs retain no intermediate theorems");
  theory_require(theory_scratch_mark()==outer,"function scratch released");
  proof_recipes_end(); proof_constants_end(); proof_cache_end();
  theory_require(theory_scratch_mark()==0,"function optimization scopes released");
  printf("Passed %u graph-function and binder checks; no new axioms or retained intermediates.\n",checks);
  return 0;
}
