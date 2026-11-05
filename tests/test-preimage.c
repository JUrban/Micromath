#include "prover/core/setup.h"
#include <stdio.h>
#include <string.h>
#include "prover/cantor-bernstein/preimage.h"
#include "prover/logic/fol.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/core/constants.h"

static unsigned checks;
static void equation(Theorem t, Symbol a, Symbol b) {
  ThmBody h=*get_thm(t);
  theory_require(h.out==a && h.f==b && h.x==X && h.y==Y,"preimage equation"); ++checks;
}
static void arrow(Theorem t, Symbol a, Symbol b) {
  ThmBody h=*get_thm(t);
  theory_require(h.out==boolean.True && h.f==boolean.Impl && h.x==a && h.y==b,"preimage implication"); ++checks;
}
/* Independent old route: selected-edge inclusion, then term-image inclusion.
 * Compare both orientations with the fused one-witness derivation. */
static void monotonicity_reference(Symbol graph, Symbol a, Symbol b, bool reverse) {
  ScratchMark mark=theory_scratch_mark();
  Symbol input=reverse ? boolean.P1 : boolean.P0;
  Symbol output=reverse ? boolean.P0 : boolean.P1;
  Symbol p=set_in(unary(input,context.Bvar0),ctx_lift(a));
  Symbol q=set_in(unary(input,context.Bvar0),ctx_lift(b));
  Symbol source=set_select(graph,p), target=set_select(graph,q);
  Symbol w=set_subset_witness(source,target);
  Theorem pe=logic_round_result(ctx_assign(w,p));
  Theorem qe=logic_round_result(ctx_assign(w,q));
  Theorem point=set_subset_eliminate(unary(input,w),a,b);
  point=logic_rewrite(point,proof_congruence(boolean.Impl,proof_symm(pe),proof_symm(qe)));
  Theorem restricted=set_select_predicate_monotone(graph,p,q,point);
  Theorem reference=bool_implication_transitive(restricted,
    set_image_monotone(source,target,unary(output,context.Bvar0)));
  Theorem fused=reverse ? pre_relation_image_monotone(graph,a,b) : cb_relation_image_monotone(graph,a,b);
  theory_require(!memcmp(get_thm(reference),get_thm(fused),sizeof(ThmBody)),
    "fused relational monotonicity agrees with selection plus term-image proof"); ++checks;
  theory_scratch_reset(mark);
}
static void lemmas(Symbol a, Symbol b, Symbol f, Symbol g) {
  ScratchMark mark=theory_scratch_mark();
  Symbol body=set_in(unary(boolean.P1,context.Bvar0),ctx_lift(a));
  theory_require(pre_relation_image(f,a)==set_image(set_select(f,body),unary(boolean.P0,context.Bvar0)),
    "preimage selects second coordinate and projects first"); ++checks;
  arrow(pre_relation_image_monotone(f,a,b),set_subset(a,b),set_subset(pre_relation_image(f,a),pre_relation_image(f,b)));
  Symbol c=pre_cut(a,b,f,g), tc=pre_transform(a,b,f,g,c);
  arrow(pre_cut_lower(a,b,f,g,g),set_subset(pre_transform(a,b,f,g,g),g),set_subset(c,g));
  equation(pre_fixed_point(a,b,f,g),boolean.True,eq_value(tc,c));
  Symbol value=term(boolean.Pair,a,b), env=ctx_extend(value);
  Theorem inverse=ctx_normalize(context.Tail,env);
  equation(pre_transform_compose(a,b,f,g,value,env,context.Tail,inverse),
    ctx_comp(pre_transform(a,b,f,g,value),env),
    pre_transform(ctx_comp(a,env),ctx_comp(b,env),ctx_comp(f,env),ctx_comp(g,env),ctx_comp(value,env)));
  theory_scratch_reset(mark);
}
static void theorem(Symbol f, Symbol g) {
  ScratchMark mark=theory_scratch_mark();
  equation(cb_function_preimage(f,g),boolean.True,cb_function_statement(f,g));
  theory_scratch_reset(mark);
}
int main(void) {
  theory_require(init(),"initialize preimage tests"); axioms_init();

  Symbol f=theory_opaque("f"), g=theory_opaque("g");
  proof_cache_begin(4096); proof_constants_begin(64); proof_recipes_begin_standard(96,true);
  ScratchMark outer=theory_scratch_mark();
  monotonicity_reference(f,g,X,false); monotonicity_reference(f,g,X,true);
  monotonicity_reference(X,Y,f,false); monotonicity_reference(X,Y,f,true);
  monotonicity_reference(f,g,g,false); monotonicity_reference(f,g,g,true);
  lemmas(f,g,X,Y); lemmas(X,Y,f,g);
  theorem(X,Y); theorem(f,g); theorem(f,f);
  size_t reserved=theory_reserved_count(), symbols=theory_symbol_count();
  theorem(X,Y); theorem(f,g); theorem(f,f);
  theory_require(theory_reserved_count()==reserved && theory_symbol_count()==symbols,
    "repeated preimage proofs retain no intermediates");
  theory_require(theory_scratch_mark()==outer,"preimage scratch released");
  proof_recipes_end(); proof_constants_end(); proof_cache_end();
  theory_require(theory_scratch_mark()==0,"preimage scopes released");
  printf("Passed %u preimage, fixed-point, binder and full theorem checks.\n",checks);
  return 0;
}
