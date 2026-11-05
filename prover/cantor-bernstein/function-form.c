#include "prover/core/profile.h"
#include "prover/cantor-bernstein/functions.h"
#include "prover/logic/fol.h"

static Symbol and(Symbol a, Symbol b) { return term(boolean.And,a,b); }
static Symbol hypothesis(Symbol f, Symbol g) {
  return and(and(fun_injective(f),fun_injective(g)),
    and(set_subset(fun_domain(f),fun_image(g)),set_subset(fun_domain(g),fun_image(f))));
}
static Symbol conclusion(Symbol f, Symbol g) {
  Symbol e=context.Bvar0;
  return quant_exists(and(fun_injective(e),and(eq_value(fun_domain(e),ctx_lift(fun_domain(f))),
                                             eq_value(fun_image(e),ctx_lift(fun_domain(g))))));
}
Symbol cb_function_statement(Symbol f, Symbol g) { return term(boolean.Impl,hypothesis(f,g),conclusion(f,g)); }

PROFILE_PROOF(cb_function_theorem, (Symbol f, Symbol g), (f, g)) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=fun_domain(f), b=fun_domain(g), guard=hypothesis(f,g);
  Symbol forward=fun_inverse_on(g,a), backward=fun_inverse_on(f,b);
  Theorem fp=bool_implications_conjoin(logic_extract(guard,fun_injective(g)),logic_extract(guard,set_subset(a,fun_image(g))));
  Theorem bp=bool_implications_conjoin(logic_extract(guard,fun_injective(f)),logic_extract(guard,set_subset(b,fun_image(f))));
  Theorem first=bool_implication_transitive(fp,fun_inverse_injection(g,a));
  Theorem second=bool_implication_transitive(bp,fun_inverse_injection(f,b));
  Theorem injections=bool_implications_conjoin(first,second);
  CantorBernstein cb=cb_construct(a,b,forward,backward);
  Theorem fixed=logic_from_truth(guard,cb_fixed_point(a,b,forward,backward));
  Theorem bijective=bool_implication_transitive(bool_implications_conjoin(injections,fixed),
    cb_glued_bijection(a,b,forward,backward,cb.cut));
  Theorem properties=bool_implication_transitive(bijective,fun_bijection_properties(a,b,cb.graph));
  Symbol goal=conclusion(f,g), evaluated=get_thm(fol_evaluate(cb.graph,fol_body(goal,true)))->f;
  properties=logic_rewrite(properties,fol_equal(get_thm(properties)->y,evaluated));
  return theory_scratch_return(mark,proof_equation(fol_exists_intro(goal,cb.graph,properties)));
}
