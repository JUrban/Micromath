#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/cantor-bernstein/construction.h"
#include "prover/logic/fol.h"

static Symbol and(Symbol a, Symbol b) { return term(boolean.And, a, b); }
static Symbol p0(Symbol a) { return unary(boolean.P0, a); }
static Symbol p1(Symbol a) { return unary(boolean.P1, a); }
static Symbol pair(Symbol a, Symbol b) { return term(boolean.Pair, a, b); }
static Symbol swap(Symbol e) { return pair(p1(e), p0(e)); }
static Symbol forward_part(Symbol f, Symbol c) {
  return set_select(f, set_in(p0(context.Bvar0), ctx_lift(c)));
}
static Symbol reverse_part(Symbol g, Symbol c) {
  return set_image(set_select(g, unary(boolean.Not, set_in(p1(context.Bvar0), ctx_lift(c)))),
                   swap(context.Bvar0));
}
static Symbol conjunct(Symbol formula, bool right) {
  ThmBody h = *get_thm(theory_node(formula).definition);
  theory_require(h.f == boolean.And, "graph conjunction shape");
  return right ? h.y : h.x;
}
static Symbol consequent(Symbol formula) {
  ThmBody h = *get_thm(theory_node(formula).definition);
  theory_require(h.f == boolean.Impl, "graph implication shape");
  return h.y;
}

Symbol cb_glued_graph(Symbol f, Symbol g, Symbol cut) {
  return set_union2(forward_part(f, cut), reverse_part(g, cut));
}

static Theorem cb_injection_edge_derive(Symbol a, Symbol b, Symbol graph, Symbol edge) {
  ScratchMark mark = theory_scratch_mark();
  Theorem hypothesis = logic_assume(cb_injection(a, b, graph));
  return theory_scratch_return(mark, fol_all_eliminate(logic_and_left(logic_and_left(hypothesis)), edge));
}

PROFILE_PROOF(cb_injection_unique, (Symbol a, Symbol b, Symbol graph, Symbol first, Symbol second, bool injective), (a, b, graph, first, second, injective)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol h = cb_injection(a, b, graph);
  Theorem uniqueness = logic_and_right(logic_assume(h));
  uniqueness = injective ? logic_and_right(uniqueness) : logic_and_left(uniqueness);
  Theorem at_pair = fol_all_eliminate(uniqueness, pair(first,second));
  Symbol conclusion = consequent(get_thm(at_pair)->y);
  return theory_scratch_return(mark, logic_rewrite(at_pair,
    bool_implies_curry(set_in(first,graph),set_in(second,graph),conclusion)));
}

/* Apply the two uniqueness properties together at one pair of edges. */
static Theorem both_unique_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=v[0], b=v[1], g=v[2], e=v[3], d=v[4];
  Theorem both=logic_and_right(logic_assume(cb_injection(a,b,g)));
  both=fol_all_eliminate_both(both,pair(e,d));
  Symbol members=and(set_in(e,g),set_in(d,g));
  Symbol k1=eq_value(p0(e),p0(d)), k2=eq_value(p1(e),p1(d));
  return theory_scratch_return(mark,logic_rewrite_reverse(both,bool_implies_distributive(members,
    term(boolean.Impl,k1,k2),term(boolean.Impl,k2,k1))));
}
Theorem cb_injection_both_unique(Symbol a, Symbol b, Symbol g, Symbol e, Symbol d) {
  static const ProofRecipe recipe={.name="schema both injection uniqueness",.arity=5,.derive_many=both_unique_derive};
  Symbol v[]={a,b,g,e,d};
  return proof_recipe_apply_many(&recipe,v);
}

PROFILE_PROOF(cb_injection_total, (Symbol a, Symbol b, Symbol graph, Symbol element), (a, b, graph, element)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem hypothesis = logic_assume(cb_injection(a, b, graph));
  return theory_scratch_return(mark, fol_all_eliminate(logic_and_right(logic_and_left(hypothesis)), element));
}

/* Apply a nested guarded implication to an argument already proved under
 * a larger explicit guard. No opaque-symbol assumptions are introduced. */
static Theorem edge_under(Symbol guard, Symbol a, Symbol b, Symbol graph, Symbol e, Theorem member) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark,
                               logic_apply(logic_weaken(guard, cb_injection_edge(a, b, graph, e)), member));
}

static Theorem eq_refl_under(Symbol guard, Symbol value) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, logic_from_truth(guard, proof_equation(eq_reflexive(value))));
}

static Theorem eq_trans_under(Theorem first, Theorem second, Symbol a, Symbol b, Symbol c) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(
      mark, bool_implication_transitive(bool_implications_conjoin(first, second), eq_transitivity(a, b, c)));
}

/* If e is in the reversed restriction, its predecessor is an actual
 * g-edge w. Reconstructing w is essential: pair need not be onto. */
PROFILE_PROOF(cb_reverse_edge, (Symbol a, Symbol b, Symbol graph, Symbol cut, Symbol e), (a, b, graph, cut, e)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol predicate = unary(boolean.Not, set_in(p1(context.Bvar0), ctx_lift(cut)));
  Symbol restricted = set_select(graph, predicate), reversed = set_image(restricted, swap(context.Bvar0));
  Symbol hypothesis = cb_injection(b, a, graph), member = set_in(e, reversed);
  Symbol guard = and(hypothesis, member);
  Theorem exists =
      logic_rewrite(logic_extract(guard, member), set_image_membership(e, restricted, swap(context.Bvar0)));
  Symbol w = fol_witness(get_thm(exists)->y, true);
  Theorem pieces = fol_exists_eliminate(exists), equality = logic_and_right(pieces);
  Theorem selected = logic_rewrite(logic_and_left(pieces), set_select_membership(w, graph, predicate));
  Theorem evaluated = logic_round_result(ctx_assign(w, predicate));
  selected = logic_rewrite(selected, proof_congruence(boolean.And, proof_refl(set_in(w, graph)), evaluated));
  Theorem original = edge_under(guard, b, a, graph, w, logic_and_left(selected));
  Theorem first = logic_eq_congruence(boolean.P0, equality, equality);
  Theorem second = logic_eq_congruence(boolean.P1, equality, equality);
  Theorem swapped = logic_eq_congruence(boolean.Pair, second, first);
  Theorem reconstruct_w = logic_and_left(original);
  Theorem w_to_swap =
      eq_trans_under(reconstruct_w, logic_eq_symmetry(swapped), w, pair(p0(w), p1(w)), swap(e));
  Theorem member_swapped = logic_eq_rewrite(
      logic_and_left(selected), logic_eq_argument(sets.In, w_to_swap, graph, false));
  Theorem in_cut = logic_eq_argument(sets.In, logic_eq_symmetry(first), cut, false);
  Theorem not_in_cut = logic_eq_congruence(boolean.Not, in_cut, in_cut);
  not_in_cut = logic_eq_rewrite(logic_and_right(selected), not_in_cut);
  Theorem coordinates =
      logic_eq_congruence(boolean.Pair, logic_eq_symmetry(first), logic_eq_symmetry(second));
  Theorem reconstructed = eq_trans_under(equality, coordinates, e, swap(w), pair(p0(e), p1(e)));
  Theorem result =
      bool_implications_conjoin(reconstructed, bool_implications_conjoin(member_swapped, not_in_cut));
  return theory_scratch_return(mark, logic_curry(result));
}

static Symbol branch(Symbol f, Symbol g, Symbol cut, Symbol e, bool reversed) {
  return reversed ? and(set_in(swap(e), g), unary(boolean.Not, set_in(p0(e), cut)))
                  : and(set_in(e, f), set_in(p0(e), cut));
}

static Theorem glued_edge_derive(Symbol a, Symbol b, Symbol f, Symbol g, Symbol cut, Symbol e) {
  ScratchMark mark = theory_scratch_mark();
  Symbol hypothesis = and(cb_injection(a, b, f), cb_injection(b, a, g));
  Symbol graph = cb_glued_graph(f, g, cut), member = set_in(e, graph), guard = and(hypothesis, member);
  Symbol fp = forward_part(f, cut), rp = reverse_part(g, cut);
  Theorem choices = logic_rewrite(logic_extract(guard, member), set_union2_membership(e, fp, rp));
  Symbol first_guard = and(guard, set_in(e, fp));
  Symbol predicate = set_in(p0(context.Bvar0), ctx_lift(cut));
  Theorem selected =
      logic_rewrite(logic_extract(first_guard, set_in(e, fp)), set_select_membership(e, f, predicate));
  selected = logic_rewrite(selected, proof_congruence(boolean.And, proof_refl(set_in(e, f)),
                                                      logic_round_result(ctx_assign(e, predicate))));
  Theorem original = edge_under(first_guard, a, b, f, e, logic_and_left(selected));
  Theorem first = bool_implications_conjoin(logic_and_left(original),
                                            logic_or_intro(selected, branch(f, g, cut, e, true), false));
  Symbol second_guard = and(guard, set_in(e, rp));
  Theorem second = logic_apply(logic_weaken(second_guard, cb_reverse_edge(a, b, g, cut, e)),
                               logic_extract(second_guard, set_in(e, rp)));
  second = bool_implications_conjoin(
      logic_and_left(second), logic_or_intro(logic_and_right(second), branch(f, g, cut, e, false), true));
  return theory_scratch_return(mark, logic_curry(logic_or_cases(choices, first, second)));
}

static Theorem glued_edge_recipe(const Symbol *v) {
  return glued_edge_derive(v[0],v[1],v[2],v[3],v[4],v[5]);
}
PROFILE_PROOF(cb_glued_edge, (Symbol a, Symbol b, Symbol f, Symbol g, Symbol cut, Symbol e), (a, b, f, g, cut, e)) {
  static const ProofRecipe recipe={.name="schema cb_glued_edge",.arity=6,.derive_many=glued_edge_recipe};
  Symbol arguments[]={a,b,f,g,cut,e};
  return proof_recipe_apply_many(&recipe,arguments);
}

static Theorem glued_edge_under(Symbol guard, Symbol a, Symbol b, Symbol f, Symbol g, Symbol cut, Symbol e) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, logic_apply(logic_weaken(guard, cb_glued_edge(a, b, f, g, cut, e)),
                                                 logic_extract(guard, set_in(e, cb_glued_graph(f, g, cut)))));
}

PROFILE_PROOF(cb_glued_wellformed, (Symbol a, Symbol b, Symbol f, Symbol g, Symbol cut), (a, b, f, g, cut)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol graph = cb_glued_graph(f, g, cut), hypothesis = and(cb_injection(a, b, f), cb_injection(b, a, g));
  Symbol goal = conjunct(conjunct(cb_injection(a, b, graph), false), false);
  Symbol e = fol_witness(goal, false), guard = and(hypothesis, set_in(e, graph));
  Theorem edge = glued_edge_under(guard, a, b, f, g, cut, e);
  Theorem alternatives = logic_and_right(edge), cases[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol selected = branch(f, g, cut, e, i != 0), local = and(guard, selected);
    Theorem member = logic_and_left(logic_extract(local, selected));
    Theorem typed = logic_and_right(i ? edge_under(local, b, a, g, swap(e), member)
                                      : edge_under(local, a, b, f, e, member));
    if (i)
      typed = logic_rewrite(
          typed, proof_equation(proof_instantiate(boolean.commutative, set_in(p1(e), b), set_in(p0(e), a))));
    cases[i] = typed;
  }
  Theorem typed = logic_or_cases(alternatives, cases[0], cases[1]);
  Theorem result = bool_implications_conjoin(logic_and_left(edge), typed);
  return theory_scratch_return(mark, fol_all_intro(goal, logic_curry(result)));
}

PROFILE_STATIC_PROOF(functional_case, (Symbol guard, Symbol a, Symbol b, Symbol f, Symbol g, Symbol cut, Symbol e, Symbol d, bool first_reverse, bool second_reverse), (guard, a, b, f, g, cut, e, d, first_reverse, second_reverse)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem first = logic_extract(guard, branch(f, g, cut, e, first_reverse));
  Theorem second = logic_extract(guard, branch(f, g, cut, d, second_reverse));
  Theorem key = logic_extract(guard, eq_value(p0(e), p0(d)));
  if (first_reverse == second_reverse) {
    Theorem unique = first_reverse ? cb_injection_unique(b, a, g, swap(e), swap(d), true)
                                   : cb_injection_unique(a, b, f, e, d, false);
    unique = logic_apply(logic_weaken(guard, unique), logic_and_left(first));
    unique = logic_apply(unique, logic_and_left(second));
    return theory_scratch_return(mark, logic_apply(unique, key));
  }
  Theorem positive = first_reverse ? logic_and_right(second) : logic_and_right(first);
  Theorem negative = first_reverse ? logic_and_right(first) : logic_and_right(second);
  if (first_reverse)
    key = logic_eq_symmetry(key);
  Theorem rewrite = logic_eq_argument(sets.In, key, cut, false);
  positive = logic_eq_rewrite(positive, rewrite);
  return theory_scratch_return(mark, logic_contradiction(positive, negative, eq_value(p1(e), p1(d))));
}

PROFILE_PROOF(cb_glued_functional, (Symbol a, Symbol b, Symbol f, Symbol g, Symbol cut), (a, b, f, g, cut)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol graph = cb_glued_graph(f, g, cut), hypothesis = and(cb_injection(a, b, f), cb_injection(b, a, g));
  Symbol goal = conjunct(conjunct(cb_injection(a, b, graph), true), false);
  Symbol z = fol_witness(goal, false), e=p0(z), d=p1(z);
  Symbol guard = and(and(hypothesis, and(set_in(e, graph), set_in(d, graph))), eq_value(p0(e), p0(d)));
  Theorem first = logic_and_right(glued_edge_under(guard, a, b, f, g, cut, e));
  Theorem second = logic_and_right(glued_edge_under(guard, a, b, f, g, cut, d));
  Theorem cases[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol local = and(guard, branch(f, g, cut, e, i != 0));
    Theorem subcases[2];
    for (unsigned j = 0; j < 2; ++j)
      subcases[j] =
          functional_case(and(local, branch(f, g, cut, d, j != 0)), a, b, f, g, cut, e, d, i != 0, j != 0);
    cases[i] = logic_or_cases(logic_weaken(local, second), subcases[0], subcases[1]);
  }
  Theorem result = logic_or_cases(first, cases[0], cases[1]);
  return theory_scratch_return(mark, fol_all_intro(goal, logic_curry(logic_curry(result))));
}

PROFILE_STATIC_PROOF(propositional, (Theorem premises, Symbol conclusion, size_t count, const Symbol *atoms), (premises, conclusion, count, atoms)) {
  ScratchMark mark = theory_scratch_mark();
  theory_require(count <= 4, "small propositional graph step");
  Theorem propositions[4];
  for (size_t i = 0; i < count; ++i)
    propositions[i] = logic_proposition(atoms[i]);
  Symbol premise = get_thm(premises)->y;
  Theorem law = ite_tautology(term(boolean.Impl, premise, conclusion), count, propositions);
  return theory_scratch_return(
      mark,
      bool_implication_transitive(premises, proof_as_application(law, boolean.Impl, premise, conclusion)));
}

static Symbol graph_hypothesis(Symbol a, Symbol b, Symbol f, Symbol g) {
  return and(cb_injection(a, b, f), cb_injection(b, a, g));
}
static Symbol fixed_hypothesis(Symbol a, Symbol b, Symbol f, Symbol g, Symbol c) {
  return and(graph_hypothesis(a, b, f, g), eq_value(cb_transform(a, b, f, g, c), c));
}
static Symbol complementary_image(Symbol b, Symbol f, Symbol g, Symbol c) {
  return cb_relation_image(g, set_difference(b, cb_relation_image(f, c)));
}

static Theorem cut_equation_at(Symbol guard, Symbol a, Symbol b, Symbol f, Symbol g, Symbol c, Symbol x) {
  ScratchMark mark = theory_scratch_mark();
  Symbol tc = cb_transform(a, b, f, g, c), image = complementary_image(b, f, g, c);
  Theorem equation = logic_eq_symmetry(logic_extract(guard, eq_value(tc, c)));
  equation = logic_eq_argument(sets.In, equation, x, true);
  return theory_scratch_return(
      mark, logic_rewrite(equation, proof_congruence(equality_axioms.Eq, proof_refl(set_in(x, c)),
                                                     set_difference_membership(x, a, image))));
}

static Theorem selected_member(Theorem member, Theorem predicate, Symbol set, Symbol body, Symbol element) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result =
      bool_implications_conjoin(member, logic_rewrite_reverse(predicate,fol_evaluate(element, body)));
  return theory_scratch_return(mark,
                               logic_rewrite_reverse(result,set_select_membership(element, set, body)));
}

static Theorem forward_member(Symbol f, Symbol g, Symbol c, Symbol e, Theorem member, Theorem in_cut) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = set_in(p0(context.Bvar0), ctx_lift(c)), rp = reverse_part(g, c);
  Theorem result = selected_member(member, in_cut, f, body, e);
  result = logic_or_intro(result, set_in(e, rp), false);
  return theory_scratch_return(
      mark, logic_rewrite_reverse(result,set_union2_membership(e, forward_part(f, c), rp)));
}

static Theorem reverse_member(Symbol f, Symbol g, Symbol c, Symbol w, Theorem member, Theorem outside) {
  ScratchMark mark = theory_scratch_mark();
  Symbol guard = get_thm(member)->x, e = swap(w);
  Symbol body = unary(boolean.Not, set_in(p1(context.Bvar0), ctx_lift(c)));
  Symbol selected = set_select(g, body), reversed = reverse_part(g, c);
  Theorem selected_proof = selected_member(member, outside, g, body, w);
  Theorem membership = set_image_membership(e, selected, swap(context.Bvar0));
  Symbol exists = get_thm(membership)->f;
  Theorem result =
      fol_exists_intro(exists, w, bool_implications_conjoin(selected_proof, eq_refl_under(guard, e)));
  result = logic_rewrite_reverse(result,membership);
  result = logic_or_intro(result, set_in(e, forward_part(f, c)), true);
  return theory_scratch_return(
      mark, logic_rewrite_reverse(result,set_union2_membership(e, forward_part(f, c), reversed)));
}

PROFILE_STATIC_PROOF(relation_witness, (Symbol graph, Symbol set, Symbol x, Theorem member, Symbol *witness), (graph, set, x, member, witness)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = set_in(p0(context.Bvar0), ctx_lift(set)), selected = set_select(graph, body);
  Theorem exists = logic_rewrite(member, set_image_membership(x, selected, p1(context.Bvar0)));
  Symbol w = fol_witness(get_thm(exists)->y, true);
  Theorem parts = fol_exists_eliminate(exists);
  Theorem restricted = logic_rewrite(logic_and_left(parts), set_select_membership(w, graph, body));
  restricted = logic_rewrite(
      restricted, proof_congruence(boolean.And, proof_refl(set_in(w, graph)), fol_evaluate(w, body)));
  *witness = w;
  return theory_scratch_return(mark, bool_implications_conjoin(restricted, logic_and_right(parts)));
}

PROFILE_STATIC_PROOF(total_case, (Symbol guard, Symbol a, Symbol b, Symbol f, Symbol g, Symbol c, Symbol x, Symbol fiber, bool outside), (guard, a, b, f, g, c, x, fiber, outside)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol graph = cb_glued_graph(f, g, c);
  if (!outside) {
    Theorem exists =
        logic_apply(logic_weaken(guard, cb_injection_total(a, b, f, x)), logic_extract(guard, set_in(x, a)));
    Symbol y = fol_witness(get_thm(exists)->y, true);
    Theorem parts = fol_exists_eliminate(exists);
    Theorem member =
        forward_member(f, g, c, pair(x, y), logic_and_right(parts), logic_extract(guard, set_in(x, c)));
    Theorem result = fol_exists_intro(fiber, y, bool_implications_conjoin(logic_and_left(parts), member));
    return theory_scratch_return(mark, result);
  }
  Symbol image = complementary_image(b, f, g, c);
  Theorem equation = cut_equation_at(guard, a, b, f, g, c, x);
  Theorem negation = logic_eq_congruence(boolean.Not, equation, equation);
  negation = logic_eq_rewrite(logic_extract(guard, unary(boolean.Not, set_in(x, c))), negation);
  Theorem premises = bool_implications_conjoin(logic_extract(guard, set_in(x, a)), negation);
  Symbol atoms[] = {set_in(x, a), set_in(x, image)};
  Theorem member = propositional(premises, set_in(x, image), 2, atoms);
  Symbol w;
  Theorem parts = relation_witness(g, set_difference(b, cb_relation_image(f, c)), x, member, &w);
  Theorem in_g = logic_and_left(logic_and_left(parts)), equality = logic_and_right(parts);
  Theorem typed = logic_and_right(edge_under(guard, b, a, g, w, in_g));
  Theorem in_cut = logic_eq_argument(sets.In, equality, c, false);
  Theorem not_in_cut = logic_eq_congruence(boolean.Not, in_cut, in_cut);
  not_in_cut = logic_eq_rewrite(logic_extract(guard, unary(boolean.Not, set_in(x, c))), not_in_cut);
  member = reverse_member(f, g, c, w, in_g, not_in_cut);
  Theorem coords =
      logic_eq_argument(boolean.Pair, logic_eq_symmetry(equality), p0(w), false);
  member = logic_eq_rewrite(member, logic_eq_argument(sets.In, coords, graph, false));
  return theory_scratch_return(
      mark, fol_exists_intro(fiber, p0(w), bool_implications_conjoin(logic_and_left(typed), member)));
}

PROFILE_PROOF(cb_glued_total, (Symbol a, Symbol b, Symbol f, Symbol g, Symbol cut), (a, b, f, g, cut)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol graph = cb_glued_graph(f, g, cut), hypothesis = fixed_hypothesis(a, b, f, g, cut);
  Symbol goal = conjunct(conjunct(cb_injection(a, b, graph), false), true);
  Symbol x = fol_witness(goal, false);
  Symbol fiber = consequent(get_thm(fol_evaluate(x, fol_body(goal, false)))->f);
  Symbol guard = and(hypothesis, set_in(x, a)), condition = set_in(x, cut);
  Theorem choices = logic_from_truth(guard, proof_symm(bool_or_complement(condition)));
  Theorem yes = total_case(and(guard, condition), a, b, f, g, cut, x, fiber, false);
  Theorem no = total_case(and(guard, unary(boolean.Not, condition)), a, b, f, g, cut, x, fiber, true);
  return theory_scratch_return(mark, fol_all_intro(goal, logic_curry(logic_or_cases(choices, yes, no))));
}

PROFILE_STATIC_PROOF(relation_intro, (Symbol graph, Symbol set, Symbol x, Symbol w, Theorem member, Theorem index, Theorem equality), (graph, set, x, w, member, index, equality)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = set_in(p0(context.Bvar0), ctx_lift(set)), selected = set_select(graph, body);
  Theorem restricted = selected_member(member, index, graph, body, w);
  Theorem membership = set_image_membership(x, selected, p1(context.Bvar0));
  Theorem result =
      fol_exists_intro(get_thm(membership)->f, w, bool_implications_conjoin(restricted, equality));
  return theory_scratch_return(mark, logic_rewrite_reverse(result,membership));
}

PROFILE_STATIC_PROOF(outside_image, (Symbol guard, Symbol a, Symbol b, Symbol f, Symbol g, Symbol c, Symbol x, Theorem in_a, Theorem outside), (guard, a, b, f, g, c, x, in_a, outside)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem equation = cut_equation_at(guard, a, b, f, g, c, x);
  Theorem negation = logic_eq_congruence(boolean.Not, equation, equation);
  negation = logic_eq_rewrite(outside, negation);
  Symbol atoms[] = {set_in(x, a), set_in(x, complementary_image(b, f, g, c))};
  return theory_scratch_return(mark,
                               propositional(bool_implications_conjoin(in_a, negation), atoms[1], 2, atoms));
}

PROFILE_STATIC_PROOF(image_outside, (Symbol guard, Symbol a, Symbol b, Symbol f, Symbol g, Symbol c, Symbol x, Theorem in_image), (guard, a, b, f, g, c, x, in_image)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol atoms[] = {set_in(x, a), set_in(x, complementary_image(b, f, g, c))};
  Symbol negative = unary(boolean.Not, and(atoms[0], unary(boolean.Not, atoms[1])));
  Theorem result = propositional(in_image, negative, 2, atoms);
  Theorem equation = cut_equation_at(guard, a, b, f, g, c, x);
  equation = logic_eq_congruence(boolean.Not, equation, equation);
  return theory_scratch_return(mark, logic_eq_rewrite(result, logic_eq_symmetry(equation)));
}

PROFILE_STATIC_PROOF(onto_case, (Symbol guard, Symbol a, Symbol b, Symbol f, Symbol g, Symbol c, Symbol y, Symbol fiber, bool outside), (guard, a, b, f, g, c, y, fiber, outside)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol graph = cb_glued_graph(f, g, c), fc = cb_relation_image(f, c);
  if (!outside) {
    Symbol w;
    Theorem parts = relation_witness(f, c, y, logic_extract(guard, set_in(y, fc)), &w);
    Theorem selected = logic_and_left(parts), equality = logic_and_right(parts);
    Theorem edge = edge_under(guard, a, b, f, w, logic_and_left(selected));
    Theorem member = forward_member(f, g, c, w, logic_and_left(selected), logic_and_right(selected));
    Theorem coords =
        logic_eq_argument(boolean.Pair, logic_eq_symmetry(equality), p0(w), true);
    coords = eq_trans_under(logic_and_left(edge), coords, w, pair(p0(w), p1(w)), pair(p0(w), y));
    member = logic_eq_rewrite(member, logic_eq_argument(sets.In, coords, graph, false));
    return theory_scratch_return(
        mark, fol_exists_intro(fiber, p0(w),
                               bool_implications_conjoin(logic_and_left(logic_and_right(edge)), member)));
  }
  Theorem exists =
      logic_apply(logic_weaken(guard, cb_injection_total(b, a, g, y)), logic_extract(guard, set_in(y, b)));
  Symbol x = fol_witness(get_thm(exists)->y, true), w = pair(y, x);
  Theorem parts = fol_exists_eliminate(exists);
  Theorem index = bool_implications_conjoin(logic_extract(guard, set_in(y, b)),
                                            logic_extract(guard, unary(boolean.Not, set_in(y, fc))));
  index = logic_rewrite_reverse(index,set_difference_membership(y, b, fc));
  Theorem in_image =
      relation_intro(g, set_difference(b, fc), x, w, logic_and_right(parts), index, eq_refl_under(guard, x));
  Theorem not_cut = image_outside(guard, a, b, f, g, c, x, in_image);
  Theorem member = reverse_member(f, g, c, w, logic_and_right(parts), not_cut);
  return theory_scratch_return(
      mark, fol_exists_intro(fiber, x, bool_implications_conjoin(logic_and_left(parts), member)));
}

PROFILE_PROOF(cb_glued_surjective, (Symbol a, Symbol b, Symbol f, Symbol g, Symbol cut), (a, b, f, g, cut)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol graph = cb_glued_graph(f, g, cut), hypothesis = fixed_hypothesis(a, b, f, g, cut);
  Symbol goal = conjunct(cb_bijection(a, b, graph), true), y = fol_witness(goal, false);
  Symbol fiber = consequent(get_thm(fol_evaluate(y, fol_body(goal, false)))->f);
  Symbol guard = and(hypothesis, set_in(y, b)), condition = set_in(y, cb_relation_image(f, cut));
  Theorem choices = logic_from_truth(guard, proof_symm(bool_or_complement(condition)));
  Theorem yes = onto_case(and(guard, condition), a, b, f, g, cut, y, fiber, false);
  Theorem no = onto_case(and(guard, unary(boolean.Not, condition)), a, b, f, g, cut, y, fiber, true);
  return theory_scratch_return(mark, fol_all_intro(goal, logic_curry(logic_or_cases(choices, yes, no))));
}

static Symbol mixed_premises(Symbol a, Symbol b, Symbol f, Symbol g, Symbol c, Symbol u, Symbol v) {
  return and(fixed_hypothesis(a,b,f,g,c),and(branch(f,g,c,u,false),
    and(branch(f,g,c,v,true),eq_value(p1(u),p1(v)))));
}

static Theorem mixed_collision_derive(const Symbol *args) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=args[1], b=args[2], f=args[3], g=args[4], c=args[5], u=args[6], v=args[0];
  Symbol guard=mixed_premises(a,b,f,g,c,u,v);
  Theorem forward=logic_extract(guard,branch(f,g,c,u,false));
  Theorem reverse=logic_extract(guard,branch(f,g,c,v,true));
  Theorem key=logic_extract(guard,eq_value(p1(u),p1(v)));
  Symbol fc = cb_relation_image(f, c), s = set_difference(b, fc), x = p0(v), y = p1(u);
  Theorem in_fc =
      relation_intro(f, c, y, u, logic_and_left(forward), logic_and_right(forward), eq_refl_under(guard, y));
  Theorem typed = logic_and_right(edge_under(guard, b, a, g, swap(v), logic_and_left(reverse)));
  Theorem in_image = outside_image(guard, a, b, f, g, c, x, logic_and_right(typed), logic_and_right(reverse));
  Symbol w;
  Theorem parts = relation_witness(g, s, x, in_image, &w);
  Theorem selected = logic_and_left(parts), equality = logic_and_right(parts);
  Theorem unique = logic_weaken(guard, cb_injection_unique(b, a, g, swap(v), w, true));
  unique = logic_apply(logic_apply(logic_apply(unique, logic_and_left(reverse)), logic_and_left(selected)),
                       equality);
  Theorem values = eq_trans_under(key, unique, y, p1(v), p0(w));
  in_fc = logic_eq_rewrite(in_fc, logic_eq_argument(sets.In, values, fc, false));
  Theorem difference = logic_rewrite(logic_and_right(selected), set_difference_membership(p0(w), b, fc));
  return theory_scratch_return(
      mark, logic_contradiction(in_fc, logic_and_right(difference), boolean.False));
}

PROFILE_PROOF(cb_mixed_collision, (Symbol a, Symbol b, Symbol f, Symbol g, Symbol c, Symbol u, Symbol v), (a,b,f,g,c,u,v)) {
  static const ProofRecipe recipe={.name="schema mixed collision",.arity=7,.derive_many=mixed_collision_derive};
  /* The forward edge gets the shallow p1(Y) parameter. */
  Symbol args[]={v,a,b,f,g,c,u};
  return proof_recipe_apply_many(&recipe,args);
}

PROFILE_STATIC_PROOF(injective_case, (Symbol guard, Symbol a, Symbol b, Symbol f, Symbol g, Symbol c, Symbol e, Symbol d, bool first_reverse, bool second_reverse), (guard, a, b, f, g, c, e, d, first_reverse, second_reverse)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem first = logic_extract(guard, branch(f, g, c, e, first_reverse));
  Theorem second = logic_extract(guard, branch(f, g, c, d, second_reverse));
  Theorem key = logic_extract(guard, eq_value(p1(e), p1(d)));
  if (first_reverse == second_reverse) {
    Theorem unique = first_reverse ? cb_injection_unique(b, a, g, swap(e), swap(d), false)
                                   : cb_injection_unique(a, b, f, e, d, true);
    unique = logic_apply(logic_weaken(guard, unique), logic_and_left(first));
    unique = logic_apply(unique, logic_and_left(second));
    return theory_scratch_return(mark, logic_apply(unique, key));
  }
  /* A mixed collision has a forward value y in f[C] and a reversed
   * g-edge ending at x outside C. The fixed point puts x in g[B\f[C]].
   * Injectivity of g equates the two predecessors of x, placing y both
   * inside and outside f[C]. */
  Symbol u = first_reverse ? d : e, v = first_reverse ? e : d;
  Theorem forward = first_reverse ? second : first, reverse = first_reverse ? first : second;
  if (first_reverse)
    key = logic_eq_symmetry(key);
  Theorem premises=bool_implications_conjoin(logic_extract(guard,fixed_hypothesis(a,b,f,g,c)),
    bool_implications_conjoin(forward,bool_implications_conjoin(reverse,key)));
  Theorem impossible=bool_implication_transitive(premises,cb_mixed_collision(a,b,f,g,c,u,v));
  Theorem truth=logic_from_truth(guard,proof_refl(boolean.True));
  return theory_scratch_return(mark,logic_contradiction(impossible,truth,eq_value(p0(e),p0(d))));
}

PROFILE_PROOF(cb_glued_injective, (Symbol a, Symbol b, Symbol f, Symbol g, Symbol cut), (a, b, f, g, cut)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol graph = cb_glued_graph(f, g, cut), hypothesis = fixed_hypothesis(a, b, f, g, cut);
  Symbol goal = conjunct(conjunct(cb_injection(a, b, graph), true), true);
  Symbol z = fol_witness(goal, false), e=p0(z), d=p1(z);
  Symbol guard = and(and(hypothesis, and(set_in(e, graph), set_in(d, graph))), eq_value(p1(e), p1(d)));
  Theorem first = logic_and_right(glued_edge_under(guard, a, b, f, g, cut, e));
  Theorem second = logic_and_right(glued_edge_under(guard, a, b, f, g, cut, d));
  Theorem cases[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol local = and(guard, branch(f, g, cut, e, i != 0));
    Theorem subcases[2];
    for (unsigned j = 0; j < 2; ++j)
      subcases[j] =
          injective_case(and(local, branch(f, g, cut, d, j != 0)), a, b, f, g, cut, e, d, i != 0, j != 0);
    cases[i] = logic_or_cases(logic_weaken(local, second), subcases[0], subcases[1]);
  }
  Theorem result = logic_or_cases(first, cases[0], cases[1]);
  return theory_scratch_return(mark, fol_all_intro(goal, logic_curry(logic_curry(result))));
}

/* Classify the two edges once, then prove both coordinate implications
 * under each of the four branch combinations at the same bound witness. */
PROFILE_STATIC_PROOF(glued_uniqueness, (Symbol a, Symbol b, Symbol f, Symbol g, Symbol cut), (a,b,f,g,cut)) {
  ScratchMark mark=theory_scratch_mark();
  Symbol graph=cb_glued_graph(f,g,cut), hypothesis=fixed_hypothesis(a,b,f,g,cut);
  Symbol conditions=conjunct(cb_injection(a,b,graph),true);
  Symbol functional=conjunct(conditions,false), injective=conjunct(conditions,true);
  Theorem split=fol_all_conjunction(functional,injective);
  Symbol goal=get_thm(split)->out, z=fol_witness(goal,false), e=p0(z), d=p1(z);
  Symbol members=and(set_in(e,graph),set_in(d,graph));
  Symbol guard=and(hypothesis,members), key1=eq_value(p0(e),p0(d)), key2=eq_value(p1(e),p1(d));
  Theorem first=logic_and_right(glued_edge_under(guard,a,b,f,g,cut,e));
  Theorem second=logic_and_right(glued_edge_under(guard,a,b,f,g,cut,d));
  Theorem cases[2];
  for (unsigned i=0;i<2;++i) {
    Symbol local=and(guard,branch(f,g,cut,e,i!=0));
    Theorem subcases[2];
    for (unsigned j=0;j<2;++j) {
      Symbol both=and(local,branch(f,g,cut,d,j!=0));
      if (i==j) {
        Theorem unique=i ? cb_injection_both_unique(b,a,g,swap(e),swap(d))
                         : cb_injection_both_unique(a,b,f,e,d);
        Theorem first=logic_and_left(logic_extract(both,branch(f,g,cut,e,i!=0)));
        Theorem second=logic_and_left(logic_extract(both,branch(f,g,cut,d,j!=0)));
        unique=logic_apply(logic_weaken(both,unique),bool_implications_conjoin(first,second));
        if (i) unique=logic_rewrite(unique,proof_equation(proof_instantiate(boolean.commutative,
          term(boolean.Impl,key2,key1),term(boolean.Impl,key1,key2))));
        subcases[j]=unique;
      } else {
        Theorem fun=logic_curry(functional_case(and(both,key1),a,b,f,g,cut,e,d,i!=0,j!=0));
        Theorem inj=logic_curry(injective_case(and(both,key2),a,b,f,g,cut,e,d,i!=0,j!=0));
        subcases[j]=bool_implications_conjoin(fun,inj);
      }
    }
    cases[i]=logic_or_cases(logic_weaken(local,second),subcases[0],subcases[1]);
  }
  Theorem result=logic_curry(logic_or_cases(first,cases[0],cases[1]));
  result=logic_rewrite(result,bool_implies_distributive(members,
    term(boolean.Impl,key1,key2),term(boolean.Impl,key2,key1)));
  result=fol_all_intro(goal,result);
  return theory_scratch_return(mark,logic_rewrite(result,split));
}

PROFILE_PROOF(cb_glued_bijection, (Symbol a, Symbol b, Symbol f, Symbol g, Symbol cut), (a, b, f, g, cut)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol guard = fixed_hypothesis(a, b, f, g, cut);
  Theorem wellformed = logic_weaken(guard, cb_glued_wellformed(a, b, f, g, cut));
  Theorem total = cb_glued_total(a, b, f, g, cut);
  Theorem uniqueness = glued_uniqueness(a,b,f,g,cut);
  Theorem injection = bool_implications_conjoin(bool_implications_conjoin(wellformed, total),uniqueness);
  return theory_scratch_return(mark,
                               bool_implications_conjoin(injection, cb_glued_surjective(a, b, f, g, cut)));
}

static Theorem cb_injection_edge_recipe(const Symbol *v) {
  return cb_injection_edge_derive(v[2],v[3],v[0],v[1]);
}
PROFILE_PROOF(cb_injection_edge, (Symbol a, Symbol b, Symbol graph, Symbol edge), (a, b, graph, edge)) {
  static const ProofRecipe recipe={.name="schema cb_injection_edge",.arity=4,
    .equation=false,.derive_many=cb_injection_edge_recipe};
  Symbol arguments[]={graph, edge, a, b};
  return proof_recipe_apply_many(&recipe,arguments);
}
