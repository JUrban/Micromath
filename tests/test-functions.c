#include "prover/sets/algebra.h"
#include "prover/sets/context.h"
#include "prover/core/setup.h"
#include "prover/core/definition-state.h"
#include <stdio.h>
#include <string.h>
#include "prover/cantor-bernstein/functions.h"
#include "prover/logic/fol.h"
#include "prover/core/cache.h"
#include "prover/core/constants.h"
#include "prover/core/recipes.h"
#include "prover/core/profile.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/proof-view.h"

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
  arrow(fun_product_bound(graph,a,b),and(fun_relation(graph),and(set_subset(fun_domain(graph),a),set_subset(fun_image(graph),b))),set_subset(graph,term(sets.CartProd,a,b)));
  arrow(fun_product_projection_bounds(graph,a,b),set_subset(graph,term(sets.CartProd,a,b)),and(set_subset(fun_domain(graph),a),set_subset(fun_image(graph),b)));
  Symbol values=quant_all_implies(set_in(context.Bvar0,ctx_lift(fun_domain(graph))),set_in(fun_apply(ctx_lift(graph),context.Bvar0),ctx_lift(a)));
  arrow(fun_range_subset(graph,a),and(fun_function(graph),values),set_subset(fun_image(graph),a));
  arrow(fun_range_evaluation(graph),fun_function(graph),eq_value(fun_image(graph),set_image(fun_domain(graph),fun_apply(ctx_lift(graph),context.Bvar0))));
  arrow(fun_apply_range(graph,a),and(fun_function(graph),set_in(a,fun_domain(graph))),set_in(fun_apply(graph,a),fun_image(graph)));
  equation(fun_inverse_relation(graph),boolean.True,fun_relation(fun_inverse(graph)));
  arrow(fun_inverse_value(graph,a),and(fun_injective(graph),set_in(a,fun_domain(graph))),eq_value(fun_apply(fun_inverse(graph),fun_apply(graph,a)),a));
  equation(fun_injective_criteria(graph),fun_injective(graph),fun_injective_conditions(graph));
  arrow(fun_inverse_subset(a,graph),set_subset(a,graph),set_subset(fun_inverse(a),fun_inverse(graph)));
  arrow(fun_subset_function(a,graph),and(set_subset(a,graph),fun_function(graph)),fun_function(a));
  arrow(fun_subset_injective(a,graph),and(set_subset(a,graph),fun_injective(graph)),fun_injective(a));
  arrow(fun_restrict_injective(graph,a),fun_injective(graph),fun_injective(fun_restrict(graph,a)));
  equation(fun_insert_range(graph,a,b,X),set_in(X,fun_image(fun_insert(graph,a,b))),
    term(boolean.Or,set_in(X,fun_image(graph)),eq_value(X,b)));
  equation(fun_inverse_insert(graph,a,b),fun_inverse(fun_insert(graph,a,b)),fun_insert(fun_inverse(graph),b,a));
  arrow(fun_insert_injective(graph,a,b),and(fun_injective(graph),
    and(unary(boolean.Not,set_in(a,fun_domain(graph))),unary(boolean.Not,set_in(b,fun_image(graph))))),
    fun_injective(fun_insert(graph,a,b)));
  equation(set_union_empty(a),set_union2(boolean.False,a),a);
  equation(set_union_insert(a,b,graph),set_union2(a,set_union2(b,set_singleton(graph))),set_union2(set_union2(a,b),set_singleton(graph)));
  arrow(set_disjoint_insert_parts(a,b,graph),set_disjoint(a,set_union2(b,set_singleton(graph))),and(set_disjoint(a,b),unary(boolean.Not,set_in(graph,a))));
  equation(fun_restrict_domain_intersection(graph,a),fun_domain(fun_restrict(graph,a)),set_intersect2(fun_domain(graph),a));
  Symbol involution_value=fun_apply(ctx_lift(graph),context.Bvar0);
  Symbol involution=quant_all_implies(set_in(context.Bvar0,ctx_lift(fun_domain(graph))),
    and(set_in(involution_value,ctx_lift(fun_domain(graph))),
        eq_value(fun_apply(ctx_lift(graph),involution_value),context.Bvar0)));
  arrow(fun_involution_range(graph),and(fun_function(graph),involution),eq_value(fun_image(graph),fun_domain(graph)));
  Symbol involution_guard=and(fun_function(graph),fun_involution_condition(graph));
  arrow(fun_involution_injective(graph),involution_guard,fun_injective(graph));
  Symbol half=fun_involution_half(graph),rest=set_difference(fun_domain(graph),half),restricted=fun_restrict(graph,half);
  arrow(fun_involution_half_flip(graph,a),and(fun_involution_condition(graph),set_in(a,fun_domain(graph))),
    eq_value(set_in(a,half),unary(boolean.Not,set_in(fun_apply(graph,a),half))));
  arrow(fun_involution_halves(graph),involution_guard,and(fun_injective(restricted),
    and(eq_value(fun_domain(restricted),half),eq_value(fun_image(restricted),rest))));
  arrow(fun_restrict_domain_exact(graph,a),set_subset(a,fun_domain(graph)),eq_value(fun_domain(fun_restrict(graph,a)),a));
  equation(fun_insert_projections(graph,a,b),boolean.True,and(
    eq_value(fun_domain(fun_insert(graph,a,b)),set_union2(fun_domain(graph),set_singleton(a))),
    eq_value(fun_image(fun_insert(graph,a,b)),set_union2(fun_image(graph),set_singleton(b)))));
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
static void product_lemmas(Symbol graph,Symbol a,Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  Symbol identity_on_pairs=term(boolean.Pair,context.Bvar0,context.Tail);
  Symbol rebound=ctx_comp(graph,identity_on_pairs);
  equation(fol_equal(set_image(a,graph),set_image(a,rebound)),set_image(a,graph),set_image(a,rebound));
  arrow(set_insert_absorb(a,b),set_in(b,a),eq_value(set_union2(a,set_singleton(b)),a));
  Symbol pa=fun_graph_injectivity_predicate(a,graph),pb=fun_graph_injectivity_predicate(b,graph);
  arrow(fun_graph_injectivity_union(a,b,graph),and(pa,and(pb,set_disjoint(set_image(a,graph),set_image(b,graph)))),fun_graph_injectivity_predicate(set_union2(a,b),graph));
  Symbol rowbody=ctx_let(term(boolean.Pair,ctx_lift(a),context.Bvar0),ctx_comp(graph,ctx_keep(context.Tail)));
  equation(set_product_row_image(a,b,graph),set_image(term(sets.CartProd,set_singleton(a),b),graph),set_image(b,rowbody));
  equation(set_image_union(a,b,graph),set_image(set_union2(a,b),graph),set_union2(set_image(a,graph),set_image(b,graph)));
  Symbol composed=ctx_let(graph,ctx_comp(b,ctx_keep(context.Tail)));
  equation(set_image_composition(a,graph,b),set_image(set_image(a,graph),b),set_image(a,composed));
  equation(set_bigunion_empty(),set_bigunion(boolean.False),boolean.False);
  equation(set_bigunion_image(a,graph),set_bigunion(set_image(a,graph)),set_iunion(a,graph));
  equation(set_powerset_context(a,b),ctx_comp(set_powerset(a),b),set_powerset(ctx_comp(a,b)));
  equation(fol_equal(ctx_comp(set_powerset(a),b),set_powerset(ctx_comp(a,b))),ctx_comp(set_powerset(a),b),set_powerset(ctx_comp(a,b)));
  equation(fol_value(a,set_powerset(context.Bvar0)),ctx_let(a,set_powerset(context.Bvar0)),set_powerset(a));
  equation(set_image_singleton(a,graph),set_image(set_singleton(a),graph),set_singleton(ctx_let(a,graph)));
  equation(set_image_empty(graph),set_image(boolean.False,graph),boolean.False);
  equation(set_select_empty(graph),set_select(boolean.False,graph),boolean.False);
  equation(set_select_insert(a,graph,b),set_select(set_union2(a,set_singleton(b)),graph),ite(ctx_let(b,graph),set_union2(set_select(a,graph),set_singleton(b)),set_select(a,graph)));
  equation(set_image_insert(a,graph,b),set_image(set_union2(a,set_singleton(b)),graph),set_union2(set_image(a,graph),set_singleton(ctx_let(b,graph))));
  equation(set_product_empty_right(a),term(sets.CartProd,a,boolean.False),boolean.False);
  arrow(set_product_projection(a,b,graph,false),set_in(graph,b),eq_value(set_image(term(sets.CartProd,a,b),unary(boolean.P0,context.Bvar0)),a));
  arrow(set_product_projection(a,b,graph,true),set_in(graph,a),eq_value(set_image(term(sets.CartProd,a,b),unary(boolean.P1,context.Bvar0)),b));
  equation(set_union_empty_right(a),set_union2(a,boolean.False),a);
  Symbol prod=term(sets.CartProd,a,b),p0=unary(boolean.P0,graph),p1=unary(boolean.P1,graph);
  equation(set_product_membership(graph,a,b),set_in(graph,prod),and(eq_value(graph,term(boolean.Pair,p0,p1)),and(set_in(p0,a),set_in(p1,b))));
  equation(set_product_empty(b),term(sets.CartProd,boolean.False,b),boolean.False);
  equation(set_product_insert(a,b,graph),term(sets.CartProd,set_union2(a,set_singleton(graph)),b),set_union2(prod,term(sets.CartProd,set_singleton(graph),b)));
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

static void named_graph(DefinitionState *definitions,Symbol a,Symbol body,Symbol x) {
  ScratchMark mark=theory_scratch_mark();
  Symbol graph=fun_graph(definitions,a,body);
  equation(fun_graph_function(definitions,a,body),boolean.True,fun_function(graph));
  equation(fun_graph_range(definitions,a,body),boolean.True,eq_value(fun_image(graph),set_image(a,body)));
  arrow(fun_graph_range_subset(definitions,a,body,x),quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),set_in(body,ctx_lift(x))),set_subset(fun_image(graph),x));
  arrow(fun_graph_injective(definitions,a,body),fun_graph_injectivity_predicate(a,body),fun_injective(graph));
  equation(fun_graph_domain(definitions,a,body),boolean.True,eq_value(fun_domain(graph),a));
  arrow(fun_graph_value(definitions,a,body,x),set_in(x,a),eq_value(fun_apply(graph,x),ctx_let(x,body)));
  Symbol edge=term(boolean.Pair,x,get_thm(fol_value(x,body))->f);
  Theorem membership=fun_graph_membership(definitions,a,body,edge);
  Symbol expected=quant_exists_and(set_in(context.Bvar0,ctx_lift(a)),
    eq_value(ctx_lift(edge),term(boolean.Pair,context.Bvar0,body)));
  equation(membership,set_in(edge,graph),expected);
  equation(fun_graph_identity_range(definitions,a),boolean.True,
           eq_value(fun_image(fun_graph(definitions,a,context.Bvar0)),a));
  theory_scratch_reset(mark);
}
static void named_graph_checks(Symbol a,Symbol b) {
  TheoremMetadata metadata={0};
  theory_require(theorem_metadata_add_symbol_id(&metadata,"context.Bvar0",context.Bvar0) &&
    theorem_metadata_add_symbol_id(&metadata,"bool.Pair",boolean.Pair) &&
    theorem_metadata_add_symbol_id(&metadata,"bool.P1",boolean.P1) &&
    theorem_metadata_add_symbol_id(&metadata,"set.Image",sets.Image),"graph definition foundation identifiers");
  DefinitionState *definitions=prover_definitions_begin(&metadata);
  Symbol op=require_function_graph(definitions);
  theory_require(require_function_graph(definitions)==op,"graph definition sharing");
  bool syntax=false;
  for(size_t i=0;i<metadata.syntax_count;++i)
    if(metadata.syntax[i].symbol==op)syntax=metadata.syntax[i].arity==2 && metadata.syntax[i].bind_mask==2;
  theory_require(syntax,"functionGraph binds its second argument only");
  /* First use under a binder-fold scope used to depend on preparation order. */
  FolFold graphFold;fol_fold_binder_begin(&graphFold,op,2);
  Symbol named=fun_graph(definitions,a,context.Bvar0);
  arrow(fun_graph_range_subset(definitions,a,context.Bvar0,b),
        quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),set_in(context.Bvar0,ctx_lift(b))),
        set_subset(fun_image(named),b));
  arrow(fun_graph_injective(definitions,a,context.Bvar0),
        fun_graph_injectivity_predicate(a,context.Bvar0),fun_injective(named));
  arrow(fun_graph_value(definitions,a,context.Bvar0,b),set_in(b,a),
        eq_value(fun_apply(named,b),ctx_let(b,context.Bvar0)));
  equation(fun_graph_singleton(definitions,a,b),fun_graph(definitions,set_singleton(a),b),set_singleton(term(boolean.Pair,a,ctx_let(a,b))));
  fol_fold_end(&graphFold);
  named_graph(definitions,X,Y,a);
  Symbol body=term(boolean.Pair,context.Bvar0,ctx_lift(a));
  named_graph(definitions,a,body,b);
  size_t reserved=theory_reserved_count(),symbols=theory_symbol_count();
  named_graph(definitions,a,body,b);
  theory_require(theory_reserved_count()==reserved && theory_symbol_count()==symbols,"named graph laws share prepared terms and theorems");
  /* Range recipes survive later registration and folding of the unary image
   * alias. The public recipe still returns its raw image conclusion. */
  (void)fun_apply_range(a,b);
  Symbol image=require_function_image(definitions);
  FolFold imageFold;fol_fold_begin(&imageFold,image);
  arrow(fun_apply_range(a,b),and(fun_function(a),set_in(b,fun_domain(a))),set_in(fun_apply(a,b),fun_image(a)));
  arrow(fun_apply_range(X,Y),and(fun_function(X),set_in(Y,fun_domain(X))),set_in(fun_apply(X,Y),fun_image(X)));
  fol_fold_end(&imageFold);
  definitions_end(definitions);free_theorem_metadata(&metadata);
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
    if (!strcmp(argv[1],"diagnostic-budget")) {
      Symbol odd=theory_opaque("diagnostic\n\"\\name"),left=odd,right=a;
      for(unsigned i=0;i<100;++i){left=term(boolean.Pair,left,left);right=term(boolean.Pair,right,right);}
      size_t slots=theory_reserved_count(),symbols=theory_symbol_count();ScratchMark scratch=theory_scratch_mark();
      theory_diagnose_terms("bounded shared DAG",left,right);
      theory_diagnose_terms("escaped name",odd,a);
      theory_require(slots==theory_reserved_count() && symbols==theory_symbol_count() && scratch==theory_scratch_mark(),"diagnostics must be read-only");
      return 0;
    } else if (!strcmp(argv[1],"diagnostic-named-profile")) {
      proof_profile_begin();proof_profile_target(42);
      proof_profile_step(2); /* outside */
      proof_profile_lemma_begin("target",42);proof_profile_step(2);
      char key[]="child\n|";
      proof_profile_lemma_begin(key,43);key[0]='X'; /* profiler owns its key */
      proof_profile_step(3);
      proof_profile_lemma_prepare("recipe");proof_profile_step(4);
      proof_profile_diagnose(stderr);
      proof_profile_lemma_end();
      proof_profile_lemma_begin("recipe",44);proof_profile_lemma_end();
      proof_profile_lemma_end();
      proof_profile_lemma_hit("child\n|",0);
      proof_profile_lemma_hit("saved",1);
      proof_profile_step(5);proof_profile_lemma_end();
      proof_profile_step(6);
      proof_profile_report(stdout);return 0;
    } else if (!strcmp(argv[1],"diagnostic-profile")) {
      proof_profile_begin();
      proof_profile_enter("outer proof phase");
      for(unsigned i=0;i<40;++i)proof_profile_enter("nested phase");
      proof_profile_enter("inner\nphase");
      size_t slots=theory_reserved_count(),symbols=theory_symbol_count();ScratchMark scratch=theory_scratch_mark();
      theory_diagnose_terms("profile scopes",a,b);
      theory_require(slots==theory_reserved_count() && symbols==theory_symbol_count() && scratch==theory_scratch_mark(),"scope diagnostics must be read-only");
      for(unsigned i=0;i<42;++i)proof_profile_leave();
      proof_profile_report(stdout);
      return 0;
    } else if (!strcmp(argv[1],"bad-proof-profile")) {
      proof_profile_begin();proof_profile_enter("failed theorem phase");
      fol_equal(a,b);
    } else if (!strcmp(argv[1],"bad-proof-view"))
      proof_fact_view(proof_refl(a));
    else if (!strcmp(argv[1],"bad-proof-compose"))
      bool_implication_transitive(logic_assume(a),logic_assume(b));
    else if (!strcmp(argv[1],"bad-proof-compose-shape"))
      bool_implication_transitive(proof_refl(a),logic_assume(b));
    else if (!strcmp(argv[1],"bad-proof-apply"))
      logic_apply(logic_from_truth(a,proof_equation(bool_and_projection(a,b,false))),logic_assume(a));
    else if (!strcmp(argv[1],"bad-proof-contradiction"))
      logic_contradiction(logic_assume(a),logic_assume(a),boolean.False);
    else if (!strcmp(argv[1],"bad-proof-rewrite"))
      logic_rewrite(logic_assume(a),proof_refl(b));
    else if (!strcmp(argv[1],"bad-proof-match")) {
      FolFold fold;fol_fold_begin(&fold,boolean.Or);fol_equal(a,b);
    } else if (!strcmp(argv[1],"bad-projection-value"))
      fun_projection_intro(graph,graph,b,false,member,equality);
    else if (!strcmp(argv[1],"bad-projection-member"))
      fun_projection_intro(a,a,b,false,member,equality);
    else if (!strcmp(argv[1],"bad-projection-guard"))
      fun_projection_intro(graph,a,b,false,member,logic_assume(eq_value(a,value)));
    else if (!strcmp(argv[1],"bad-image-body"))
      fol_equal(set_image(a,boolean.False),set_image(a,boolean.True));
    else theory_require(false,"unknown projection negative test option");
    return 0;
  }
  ProofEquation identity=proof_equation_view(proof_refl(a));
  equation(proof_equation_chain(identity,identity).theorem,a,a);
  ProofGuardedEquality same=proof_guarded_from_equation(b,identity);
  arrow(same.theorem,b,eq_value(a,a));
  ProofFact reflexive=proof_fact_from_application(eq_reflexive(a));
  ProofGuarded fact=proof_guarded_from_fact(b,reflexive);
  arrow(proof_guarded_rewrite(fact,proof_equation_view(proof_refl(eq_value(a,a)))).theorem,b,eq_value(a,a));
  theory_scratch_reset(outer);
  named_graph_checks(a,b); /* Exercise first use before raw image-graph recipes exist. */
  theory_scratch_reset(outer);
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
  /* Bounded caches may release old entries on reuse. Require no growth,
   * rather than requiring them to keep dead entries alive. */
  theory_require(theory_reserved_count()<=reserved && theory_symbol_count()==symbols,
                 "function proofs retain no intermediate theorems");
  theory_require(theory_scratch_mark()==outer,"function scratch released");
  product_lemmas(graph,a,b);product_lemmas(X,Y,boolean.False);
  proof_recipes_end(); proof_constants_end(); proof_cache_end();
  theory_require(theory_scratch_mark()==0,"function optimization scopes released");
  printf("Passed %u graph-function and binder checks; no new axioms or retained intermediates.\n",checks);
  return 0;
}
