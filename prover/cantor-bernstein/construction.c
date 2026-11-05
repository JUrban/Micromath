#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/cantor-bernstein/construction.h"
#include "prover/logic/guarded.h"
#include "prover/sets/context.h"
#include "prover/logic/fol.h"

/* Cantor--Bernstein development.
 *
 * Given injections f:A->B and g:B->A, use the monotone map
 *   T(S) = A \ g[B \ f[S]]
 * on sets. Select C from A by requiring membership in every prefixed set;
 * this needs neither a powerset bound on candidates nor natural-number iteration.
 * Then g[B\f[C]]=A\C, and the desired graph is
 *   f restricted to C  union  inverse(g restricted to B\f[C]).
 * Equivalently, keep g-edges whose second coordinate is outside C and swap
 * their coordinates. Pair's two projection laws suffice for the encoding.
 *
 * The order, bound, and least-fixed-point lemmas below are kernel proofs.
 * The graph-bijection proof is in proving-cantor-bernstein-graph.c.
 * cb_theorem combines it with the fixed point and introduces the resulting
 * graph as an existential witness. No _set_thm or new logical axioms.
 */

static Symbol lift2(Symbol a) { return ctx_lift(ctx_lift(a)); }
static Symbol and(Symbol a, Symbol b) { return term(boolean.And, a, b); }
static Symbol implies(Symbol a, Symbol b) { return term(boolean.Impl, a, b); }
static Symbol p0(Symbol a) { return unary(boolean.P0, a); }
static Symbol p1(Symbol a) { return unary(boolean.P1, a); }
static Symbol pair(Symbol a, Symbol b) { return term(boolean.Pair, a, b); }

/* body already lives under the newly bound element. */
static Symbol all_in(Symbol set, Symbol body) {
  return quant_all_implies(set_in(context.Bvar0, ctx_lift(set)), body);
}

static Symbol graph_unique(Symbol graph, Symbol key, Symbol value) {
  Symbol first = p0(context.Bvar0), second = p1(context.Bvar0);
  Symbol agrees = eq_value(unary(key, first), unary(key, second));
  Symbol result = eq_value(unary(value, first), unary(value, second));
  Symbol members = and(set_in(first,ctx_lift(graph)),set_in(second,ctx_lift(graph)));
  return quant_all_implies(members, implies(agrees, result));
}

Symbol cb_injection(Symbol domain, Symbol codomain, Symbol graph) {
  Symbol edge = context.Bvar0;
  Symbol reconstructed = eq_value(edge, pair(p0(edge), p1(edge)));
  Symbol typed = and(set_in(p0(edge), ctx_lift(domain)), set_in(p1(edge), ctx_lift(codomain)));
  Symbol well_formed = all_in(graph, and(reconstructed, typed));
  Symbol total = all_in(domain,
    quant_exists_and(set_in(context.Bvar0, lift2(codomain)),
                     set_in(pair(ctx_bvar(1), context.Bvar0), lift2(graph))));
  Symbol functional = graph_unique(graph, boolean.P0, boolean.P1);
  Symbol injective = graph_unique(graph, boolean.P1, boolean.P0);
  return and(and(well_formed, total), and(functional, injective));
}

Symbol cb_bijection(Symbol domain, Symbol codomain, Symbol graph) {
  Symbol onto = all_in(codomain,
    quant_exists_and(set_in(context.Bvar0, lift2(domain)),
                     set_in(pair(context.Bvar0, ctx_bvar(1)), lift2(graph))));
  return and(cb_injection(domain, codomain, graph), onto);
}

#define CB_FIXED(name) cb_##name
#define CB_FIXED_LABEL ""
#define CB_IMAGE_SOURCE boolean.P0
#define CB_IMAGE_TARGET boolean.P1
#include "prover/cantor-bernstein/fixed-point.inc"

CantorBernstein cb_construct(Symbol a, Symbol b, Symbol forward, Symbol backward) {
  Symbol cut = set_select(a, cut_predicate(a, b, forward, backward));
  Symbol graph = cb_glued_graph(forward, backward, cut);
  Symbol hypothesis = and(cb_injection(a, b, forward), cb_injection(b, a, backward));
  Symbol conclusion = quant_exists(cb_bijection(ctx_lift(a), ctx_lift(b), context.Bvar0));
  return (CantorBernstein){
    .hypothesis = hypothesis, .cut = cut, .graph = graph,
    .fixed_point = eq_value(cb_transform(a, b, forward, backward, cut), cut),
    .candidate_bijective = cb_bijection(a, b, graph),
    .conclusion = conclusion, .statement = implies(hypothesis, conclusion)
  };
}

PROFILE_PROOF(cb_theorem, (Symbol a, Symbol b, Symbol f, Symbol g), (a, b, f, g)) {
  ScratchMark mark=theory_scratch_mark();
  CantorBernstein problem=cb_construct(a,b,f,g);
  Theorem fixed=logic_from_truth(problem.hypothesis,cb_fixed_point(a,b,f,g));
  Theorem premises=bool_implications_conjoin(logic_assume(problem.hypothesis),fixed);
  Theorem bijection=bool_implication_transitive(premises,cb_glued_bijection(a,b,f,g,problem.cut));
  Symbol evaluated=get_thm(fol_evaluate(problem.graph,fol_body(problem.conclusion,true)))->f;
  bijection=logic_rewrite(bijection,fol_equal(problem.candidate_bijective,evaluated));
  Theorem result=fol_exists_intro(problem.conclusion,problem.graph,bijection);
  return theory_scratch_return(mark,proof_equation(result));
}

