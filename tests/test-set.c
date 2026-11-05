#include "prover/core/library.h"
#include "prover/core/setup.h"
#include <stdio.h>
#include "prover/sets/basic.h"
#include "prover/logic/guarded.h"
#include "prover/sets/context.h"
#include "prover/sets/graphs.h"
#include "prover/core/cache.h"
#include "prover/core/constants.h"
#include "prover/core/recipes.h"
#include "prover/logic/ite-rewrite.h"

static unsigned checks;

static void expect(Theorem t, Symbol out, Symbol f, Symbol x, Symbol y) {
  ThmBody h = *get_thm(t);
  if (h.out != out || h.f != f || h.x != x || h.y != y) {
    fprintf(stderr, "Unexpected set theorem after %u checks: ", checks);
    print_thm(t);
    fprintf(stderr, "Expected IDs %llu = %llu(%llu,%llu)\n",
            (unsigned long long)out, (unsigned long long)f,
            (unsigned long long)x, (unsigned long long)y);
    theory_require(false, "set theorem body");
  }
  ++checks;
}

static void exact(Theorem t, Symbol left, Symbol right) { expect(t, left, right, X, Y); }

static void definitions_at(Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  Symbol in_a = set_in(context.Bvar0, ctx_lift(a));
  Symbol in_b = set_in(context.Bvar0, ctx_lift(b));
  exact(set_definition(sets.Subset, a, b), set_subset(a, b), quant_all_implies(in_a, in_b));
  exact(set_definition(sets.Disjoint, a, b), set_disjoint(a, b),
        unary(boolean.Not, quant_exists_and(in_a, in_b)));
  exact(set_definition(sets.Singleton, a, b), set_singleton(a), set_upair(a, a));
  exact(set_definition(prover_select(), a, b), set_select(a, b),
        set_iunion(a, ite(b, set_singleton(context.Bvar0), boolean.False)));
  exact(set_definition(sets.Bigunion, a, b), set_bigunion(a), set_iunion(a, context.Bvar0));
  exact(set_definition(sets.IsTransitiveSet, a, b), set_is_transitive(a), set_subset(set_bigunion(a), a));
  exact(set_definition(sets.Image, a, b), set_image(a, b), set_iunion(a, set_singleton(b)));
  exact(set_definition(sets.Union2, a, b), set_union2(a, b), set_bigunion(set_upair(a, b)));
  exact(set_definition(prover_intersection(), a, b), set_intersect2(a, b), set_select(a, in_b));
  theory_scratch_reset(mark);
}

static void laws_at(Symbol element, Symbol a, Symbol b, Symbol body) {
  ScratchMark mark = theory_scratch_mark();
  exact(set_in_proposition(element, a), set_in(element, a), ite_round(set_in(element, a)));
  exact(set_upair_membership(element, a, b), set_in(element, set_upair(a, b)),
        term(boolean.Or, eq_value(element, a), eq_value(element, b)));
  exact(set_iunion_membership(element, a, body), set_in(element, set_iunion(a, body)),
        quant_exists_and(set_in(context.Bvar0, ctx_lift(a)), set_in(ctx_lift(element), body)));
  exact(set_extensionality(a, b), term(boolean.And, set_subset(a, b), set_subset(b, a)), eq_value(a, b));
  exact(set_powerset_membership(a, b), set_subset(a, b), set_in(a, set_powerset(b)));
  exact(set_empty(element), set_in(element, boolean.False), boolean.False);
  expect(set_regularity(a), boolean.True, boolean.Impl, unary(boolean.Not, eq_value(a, boolean.False)),
         quant_exists_and(set_in(context.Bvar0, ctx_lift(a)), set_disjoint(context.Bvar0, ctx_lift(a))));
  expect(set_transitive_cover(a), boolean.True, quantifiers.ExistsAnd,
         set_subset(ctx_lift(a), context.Bvar0), set_is_transitive(context.Bvar0));
  exact(set_singleton_contains(a), set_in(a, set_singleton(a)), boolean.True);
  exact(set_singleton_membership(element, a), set_in(element, set_singleton(a)), eq_value(element, a));
  exact(set_image_membership(element, a, body), set_in(element, set_image(a, body)),
        quant_exists_and(set_in(context.Bvar0, ctx_lift(a)), eq_value(ctx_lift(element), body)));
  exact(set_union2_membership(element, a, b), set_in(element, set_union2(a, b)),
        term(boolean.Or, set_in(element, a), set_in(element, b)));
  exact(set_select_membership(element, a, body), set_in(element, set_select(a, body)),
        term(boolean.And, set_in(element, a), ite_round(ctx_let(element, body))));
  exact(logic_proposition(term(boolean.Impl, set_in(element, a), set_in(element, b))),
        term(boolean.Impl, set_in(element, a), set_in(element, b)),
        ite_round(term(boolean.Impl, set_in(element, a), set_in(element, b))));
  expect(set_subset_eliminate(element, a, b), boolean.True, boolean.Impl, set_subset(a, b),
         term(boolean.Impl, set_in(element, a), set_in(element, b)));
  exact(set_subset_reflexive(a), boolean.True, set_subset(a, a));
  expect(set_subset_transitive(a, b, element), boolean.True, boolean.Impl,
         term(boolean.And, set_subset(a, b), set_subset(b, element)), set_subset(a, element));
  exact(set_select_subset(a, body), boolean.True, set_subset(set_select(a, body), a));
  exact(set_difference_membership(element, a, b), set_in(element, set_difference(a, b)),
        term(boolean.And, set_in(element, a), unary(boolean.Not, set_in(element, b))));
  expect(set_difference_antitone(a, b, element), boolean.True, boolean.Impl, set_subset(a, b),
         set_subset(set_difference(element, b), set_difference(element, a)));
  expect(set_image_monotone(a, b, body), boolean.True, boolean.Impl, set_subset(a, b),
         set_subset(set_image(a, body), set_image(b, body)));
  exact(set_iunion_context(a, body, boolean.False),
        ctx_comp(set_iunion(a, body), boolean.False),
        set_iunion(ctx_comp(a, boolean.False), quant_rebase(body, boolean.False)));
  Symbol env = ctx_extend(element);
  Theorem inverse = ctx_normalize(context.Tail, env);
  exact(set_subset_compose(a, b, env, context.Tail, inverse),
        ctx_comp(set_subset(a, b), env), set_subset(ctx_comp(a, env), ctx_comp(b, env)));
  exact(set_select_compose(a, body, env, context.Tail, inverse),
        ctx_comp(set_select(a, body), env), set_select(ctx_comp(a, env), quant_rebase(body, env)));
  exact(set_image_compose(a, body, env, context.Tail, inverse),
        ctx_comp(set_image(a, body), env), set_image(ctx_comp(a, env), quant_rebase(body, env)));

  /* Membership obtains ite propagation from the existing let axiom;
   * neither this proof nor the set setup adds an ite congruence axiom. */
  exact(ite_congruence(sets.In, body, element, a, a, b),
        set_in(ite(body, element, a), ite(body, a, b)),
        ite(body, set_in(element, a), set_in(a, b)));
  exact(ctx_congruence(sets.In, element, a, body), ctx_comp(set_in(element, a), body),
        set_in(ctx_comp(element, body), ctx_comp(a, body)));
  theory_scratch_reset(mark);
}

static void binding_scopes(Symbol element, Symbol a, Symbol index) {
  ScratchMark mark = theory_scratch_mark();
  /* Evaluate the indexed-union predicate at an actual index. The free
   * element and set survive the binder, while body=bvar0 becomes index. */
  Symbol predicate = term(boolean.And, set_in(context.Bvar0, ctx_lift(a)),
                                       set_in(ctx_lift(element), context.Bvar0));
  exact(ctx_assign(index, predicate), ctx_let(index, predicate),
        term(boolean.And, set_in(index, a), set_in(element, index)));

  /* A body lifted from the outer context differs from body=bvar0. This
   * checks that indexed union actually uses F, rather than always b. */
  Symbol constant_body = ctx_lift(a);
  predicate = set_in(ctx_lift(element), constant_body);
  exact(ctx_assign(index, predicate), ctx_let(index, predicate), set_in(element, a));
  exact(set_iunion_membership(element, a, constant_body), set_in(element, set_iunion(a, constant_body)),
        quant_exists_and(set_in(context.Bvar0, ctx_lift(a)), set_in(ctx_lift(element), constant_body)));

  /* Inside disjoint(b,A), the inner bound element is bvar0, the outer
   * witness b becomes bvar1, and free A is lifted twice. */
  Symbol outer_a = ctx_lift(a);
  exact(set_definition(sets.Disjoint, context.Bvar0, outer_a), set_disjoint(context.Bvar0, outer_a),
        unary(boolean.Not, quant_exists_and(set_in(context.Bvar0, ctx_bvar(1)),
                                            set_in(context.Bvar0, ctx_lift(outer_a)))));
  theory_scratch_reset(mark);
}

static void unrestricted_context(Symbol a,Symbol body,Symbol env) {
  ScratchMark mark=theory_scratch_mark();
  Symbol shifted=quant_rebase(body,env),source=ctx_comp(a,env);
  exact(set_singleton_context(a,env),ctx_comp(set_singleton(a),env),set_singleton(source));
  exact(set_image_context(a,body,env),ctx_comp(set_image(a,body),env),set_image(source,shifted));
  exact(set_select_context(a,body,env),ctx_comp(set_select(a,body),env),set_select(source,shifted));
  theory_scratch_reset(mark);
}

static void restriction_domain(Symbol graph,Symbol domain,Symbol x) {
  ScratchMark mark=theory_scratch_mark();
  /* graph is arbitrary: there is no functionality or relation hypothesis. */
  Symbol left=set_in(x,fun_domain(fun_restrict(graph,domain)));
  Symbol right=term(boolean.And,set_in(x,fun_domain(graph)),set_in(x,domain));
  exact(fun_restrict_domain_membership(graph,domain,x),left,right);
  expect(fun_restrict_domain(graph,domain,x),boolean.True,boolean.Impl,
    fun_function(graph),eq_value(left,right));
  theory_scratch_reset(mark);
}

int main(void) {
  theory_require(init(), "kernel initialization");
  axioms_init();
  proof_cache_begin(4096); proof_constants_begin(64); proof_recipes_begin_standard(96,true);
  conditional_equations_use_ite(true);
  ScratchMark outer = theory_scratch_mark();

  Symbol opaque[] = { sets.In, sets.Upair, sets.Iunion, sets.Powerset };
  for (size_t i = 0; i < sizeof(opaque) / sizeof(opaque[0]); ++i)
    theory_require(theory_node(opaque[i]).definition == 0, "opaque set primitive");
  theory_require(ctx_is_pointwise(sets.In) && !ctx_is_pointwise(sets.Upair) &&
                 !ctx_is_pointwise(sets.Iunion) && !ctx_is_pointwise(sets.Powerset),
                 "only membership has an assumed context law");
  theory_require(axioms_ctx_congruence(sets.Upair) == 0 &&
                 axioms_ctx_congruence(sets.Iunion) == 0 && axioms_ctx_congruence(sets.Powerset) == 0,
                 "no assumed context laws for set constructors");

  Symbol a = theory_opaque("A"), b = theory_opaque("B"), c = theory_opaque("C");
  Symbol f = theory_opaque("F");
  definitions_at(a, b);
  definitions_at(X, Y);
  definitions_at(boolean.True, boolean.False);
  laws_at(c, a, b, f);
  laws_at(X, X, Y, Y);
  laws_at(boolean.False, boolean.True, boolean.False, context.Bvar0);
  binding_scopes(c, a, b);
  unrestricted_context(a,f,b);
  restriction_domain(a,b,c);
  restriction_domain(X,Y,boolean.P0);
  restriction_domain(set_union2(a,b),set_singleton(c),ctx_let(a,f));

  ScratchMark mark = theory_scratch_mark();
  exact(set_truth(), boolean.True, set_upair(boolean.False, boolean.False));
  /* True is {empty}, not the empty set: empty is a member of True. */
  Theorem one = proof_congruence(sets.In, proof_refl(boolean.False), set_truth());
  one = proof_trans(one, set_upair_membership(boolean.False, boolean.False, boolean.False));
  Theorem reflexive = proof_symm(proof_equation(eq_reflexive(boolean.False)));
  one = proof_trans(one, proof_congruence(boolean.Or, reflexive, reflexive));
  exact(proof_trans(one, bool_or_true(boolean.True)), set_in(boolean.False, boolean.True), boolean.True);
  theory_scratch_reset(mark);

  size_t reserved = theory_reserved_count(), symbols = theory_symbol_count();
  for (unsigned i = 0; i < 4; ++i) {
    definitions_at(a, b);
    laws_at(c, a, b, f);
    binding_scopes(c, a, b);
  }
  theory_require(theory_reserved_count() == reserved && theory_symbol_count() == symbols,
                 "set proofs retain no intermediate theorems");
  theory_require(theory_scratch_mark() == outer,
                 "set scratch released");
  proof_recipes_end(); proof_constants_end(); proof_cache_end();
  theory_require(theory_scratch_mark() == 0, "set optimization scopes released");
  printf("Passed %u set checks: membership, definitions, extensionality, regularity, and binder scopes.\n", checks);
  printf("Repeated proofs add no reserved slots; peak live scratch = %zu slots.\n", theory_scratch_peak());
  return 0;
}
