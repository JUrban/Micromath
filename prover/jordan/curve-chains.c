#include "prover/topology/internal.h"
#include "definitions/jordan/curve-chains.h"

static Symbol both(Symbol a, Symbol b) { return term(boolean.And, a, b); }
static Symbol at(Symbol f, Symbol p) { return term(require_graph_apply(topology_state), f, p); }
static Symbol image(Symbol f) { return unary(require_curve_image(topology_state), f); }
static Symbol successor(Symbol n) { return unary(require_successor(topology_state), n); }
static Symbol realization(Symbol f, Symbol n) { return term(require_arc_chain_realization(topology_state), f, n); }
static Theorem conjoin(Theorem a, Theorem b) { return bool_implications_conjoin(a, b); }
static Theorem eq_under(Symbol g, Symbol a) { return topology_exact_under(g, proof_refl(a)); }
static Theorem rewrite(Theorem fact, Theorem eq) {
  Symbol expected = topology_application(get_thm(eq)->y, equality_axioms.Eq).x;
  return fol_eq_rewrite_bounded(topology_matched(fact, expected), eq, NULL);
}
static Theorem realize_chain(Symbol f, Symbol n, Symbol arc, Theorem data) {
  Theorem definition = topology_opened(require_arc_chain_realization(topology_state), f, n);
  Theorem witness = fol_exists_intro(get_thm(definition)->f, arc, data);
  return fol_rewrite_reverse(witness, definition);
}

/* The inclusive trace at k is the union over indices below k with the
 * image of its kth piece. Every join uses this set equality. */
static Theorem trace_append(Symbol f, Symbol k) {
  Symbol traceOp = require_curve_chain_trace(topology_state), succOp = require_successor(topology_state);
  Theorem definition = topology_opened(traceOp, f, k);
  ThmBody parts = topology_application(get_thm(definition)->f, sets.Iunion);
  Theorem openSucc = topology_opened(succOp, k, k);
  Theorem unionOf = proof_congruence(sets.Iunion, openSucc, proof_refl(parts.y));
  Theorem add = set_iunion_insert(k, parts.y, k);
  return topology_chain(definition, topology_chain(unionOf, add));
}
static Theorem trace_first(Symbol f) {
  Symbol zero = boolean.False;
  Theorem expanded = trace_append(f, zero);
  ThmBody parts = topology_application(get_thm(expanded)->f, sets.Union2);
  ThmBody inside = topology_application(parts.x, sets.Iunion);
  Theorem empty = proof_congruence(sets.Union2, set_iunion_empty(inside.y), fol_value(zero, inside.y));
  return topology_chain(expanded, topology_chain(empty, set_union_empty(image(at(f, zero)))));
}
static Theorem trace_successor(Symbol f, Symbol k, Theorem natural) {
  Symbol g = get_thm(natural)->x, next = unary(require_natural_successor(topology_state), k);
  Theorem expanded = trace_append(f, next);
  ThmBody unionOf = topology_application(get_thm(expanded)->f, sets.Union2);
  ThmBody prefix = topology_application(unionOf.x, sets.Iunion);
  Theorem nextEq = topology_walk_next_as_successor(k, natural);
  Symbol rebased = ctx_comp(prefix.y,ctx_keep(context.Tail));
  Theorem typedPrefix = fol_object_congruence(nextEq, set_iunion(context.Bvar0,rebased));
  Theorem named = topology_exact_under(g, proof_symm(topology_opened(require_curve_chain_trace(topology_state), f, k)));
  Theorem left = topology_equal_chain(typedPrefix, named);
  Theorem atK = topology_exact_under(g, fol_value(next, prefix.y));
  Symbol pairVar = context.Bvar0;
  Theorem unionEq = fol_object_congruence(logic_eq_congruence(boolean.Pair,left,atK),
      set_union2(unary(boolean.P0,pairVar),unary(boolean.P1,pairVar)));
  return topology_equal_chain(topology_exact_under(g, expanded), unionEq);
}

/* Convert the finite predicate rule's rounded function evaluations to the
 * existential realization predicate, keeping the family folded. */
static Theorem realization_label(Symbol n, Symbol body, Symbol index, Theorem member) {
  Symbol g = get_thm(member)->x, domain = successor(n);
  Symbol graph = term(require_function_graph(topology_state), domain, body);
  Theorem value = topology_finite_label_value(domain, body, index, member);
  ThmBody data = topology_application(get_thm(value)->y, equality_axioms.Eq);
  Theorem rounded = fol_object_congruence(value, ite_round(context.Bvar0));
  Theorem props = topology_exact_under(g, proof_symm(logic_proposition(data.y)));
  rounded = topology_equal_chain(rounded, props);
  return topology_equal_chain(topology_exact_under(g, ite_round_definition(at(graph, index))), rounded);
}
static Theorem first_piece(Symbol f, Symbol n, Theorem natural, Theorem pieces) {
  Symbol g = get_thm(natural)->x, zero = boolean.False, first = at(f, zero);
  Theorem index = topology_natural_zero_successor(n, natural);
  Theorem arc = fol_apply_bounded(fol_all_eliminate(pieces, zero), index, NULL);
  Theorem exact = topology_exact_under(g, proof_symm(trace_first(f)));
  Theorem ends = conjoin(eq_under(g, at(first, zero)), conjoin(eq_under(g, at(first, boolean.True)), exact));
  return realize_chain(f, zero, first, conjoin(arc, ends));
}
static Theorem append_piece(Symbol f, Symbol k, Theorem kNat, Theorem before, Theorem newArc, Theorem joinRule) {
  Symbol g = get_thm(before)->x, next = unary(require_natural_successor(topology_state), k);
  Symbol appended = at(f, next), one = boolean.True;
  Theorem definition = topology_opened(require_arc_chain_realization(topology_state), f, k);
  Theorem exists = fol_rewrite(before, definition);
  Symbol prior = fol_witness(get_thm(exists)->y, true);
  Theorem facts = fol_exists_eliminate(exists), baseArc = logic_and_left(facts), rest = logic_and_right(facts);
  Theorem start = logic_and_left(rest), last = logic_and_left(logic_and_right(rest)), traceEq = logic_and_right(logic_and_right(rest));
  Theorem exactJoin = topology_equal_chain(last, logic_and_left(joinRule));
  Symbol nextTrace = image(appended), joint = at(at(f, k), one);
  Theorem replace = topology_guarded_argument(require_intersection(topology_state), logic_eq_symmetry(traceEq), nextTrace, false);
  Theorem bound = rewrite(logic_and_right(joinRule), topology_guarded_argument(sets.Subset, replace, set_singleton(joint), false));
  Theorem moveJoint = fol_object_congruence(logic_eq_symmetry(last), set_singleton(context.Bvar0));
  bound = rewrite(bound, topology_guarded_argument(sets.Subset, moveJoint, set_intersect2(image(prior), nextTrace), true));
  Theorem arc = topology_implication("arc-concat", prior, appended, conjoin(conjoin(baseArc, newArc), conjoin(exactJoin, bound)));
  Symbol joined = term(require_concat_curve(topology_state), prior, appended);
  Theorem ends = logic_from_truth(g, topology_truth("concat-endpoints", prior, appended));
  Theorem init = topology_equal_chain(logic_and_left(ends), start);
  Theorem im = topology_implication("concat-image", prior, appended, exactJoin);
  im = topology_equal_chain(im, topology_guarded_argument(sets.Union2, traceEq, nextTrace, false));
  im = topology_equal_chain(im, logic_eq_symmetry(trace_successor(f,k,kNat)));
  return realize_chain(f, next, joined, conjoin(arc, conjoin(init, conjoin(logic_and_right(ends), im))));
}

static Theorem finite_oriented_arc_chain(void) {
  const char *deps[] = {"finite-predicate-chain", "arc-concat", "concat-endpoints", "concat-image"};
  for (unsigned i = 0; i < sizeof deps / sizeof *deps; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  const char *setDeps[] = {"nat-member", "ordinal-successor-comparison", "successor-membership", "nat-zero", "nat-successor"};
  for (unsigned i = 0; i < sizeof setDeps / sizeof *setDeps; ++i)
    require_set_theory_theorem(topology_state, set_theory_challenge(setDeps[i]));
  (void)fun_graph_value(topology_state, X, Y, X);
  FolFold base[12];
  topology_uniform_scopes(base);
  FolOperator operators[] = {
    {require_curve_chain_trace(topology_state), 0, 2}, {require_arc_chain_realization(topology_state), 0, 2},
    {require_plane_arc(topology_state), 0, 1}, {require_curve_image(topology_state), 0, 1},
    {require_graph_apply(topology_state), 0, 2}, {require_concat_curve(topology_state), 0, 2},
    {require_intersection(topology_state), 0, 2}, {require_function_graph(topology_state), 2, 2},
    {require_natural(topology_state), 0, 1}, {require_successor(topology_state), 0, 1},
    {require_natural_successor(topology_state), 0, 1}, {sets.Union2, 0, 2}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds, sizeof operators / sizeof *operators, operators);
  Symbol challenge = definition_require(topology_state, &jordan_challenge("finite-oriented-arc-chain")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge, X, Y))->f, boolean.Impl);
  Symbol g = law.x, n = Y, f = X;
  Theorem given = logic_assume(g), natural = logic_and_left(given), data = logic_and_right(given);
  Theorem pieces = logic_and_left(data), joins = logic_and_right(data);
  Symbol domain = successor(n), body = realization(ctx_lift(f),context.Bvar0);
  Symbol graph = term(require_function_graph(topology_state), domain, body);
  Theorem basePiece = first_piece(f, n, natural, pieces);
  Theorem atZero = topology_natural_zero_successor(n, natural);
  Theorem initial = rewrite(basePiece, logic_eq_symmetry(realization_label(n, body, boolean.False, atZero)));
  Theorem rule = topology_truth("finite-predicate-chain", n, graph);
  ThmBody chain = topology_application(get_thm(rule)->f, boolean.Impl);
  Symbol all = topology_application(topology_application(chain.x, boolean.And).y, boolean.And).y;
  Symbol k = fol_witness(all, false), next = unary(require_natural_successor(topology_state), k);
  ThmBody step = topology_application(get_thm(fol_evaluate(k, fol_body(all,false)))->f,boolean.Impl);
  ThmBody nextStep = topology_application(step.y,boolean.Impl);
  Symbol h = both(g, step.x), local = both(h,nextStep.x);
  Theorem inN = topology_matched(logic_extract(local,step.x), set_in(k,n));
  Theorem localNatural = logic_weaken(local,natural);
  Theorem oldIndex, newIndex;
  topology_finite_index_bounds(n,k,localNatural,inN,&oldIndex,&newIndex);
  newIndex = topology_matched(newIndex, set_in(next,domain));
  Theorem kNat = topology_walk_set_apply("nat-member",n,k,conjoin(localNatural,inN));
  Theorem induction = fol_rewrite_reverse(logic_and_right(logic_assume(local)), ite_round_definition(at(graph,k)));
  Theorem hypothesis = rewrite(induction,realization_label(n,body,k,oldIndex));
  Theorem arc = fol_apply_bounded(fol_all_eliminate(logic_weaken(local,pieces),next),newIndex,NULL);
  Theorem incidence = fol_apply_bounded(fol_all_eliminate(logic_weaken(local,joins),k),inN,NULL);
  Theorem extended = append_piece(f,k,kNat,hypothesis,arc,incidence);
  Theorem following = rewrite(extended,logic_eq_symmetry(realization_label(n,body,next,newIndex)));
  following = fol_rewrite(following, ite_round_definition(at(graph,next)));
  Theorem every = fol_all_intro(all,logic_curry(logic_curry(topology_matched(following,nextStep.y))));
  Theorem completed = topology_implication("finite-predicate-chain",n,graph,conjoin(natural,conjoin(initial,every)));
  Theorem lastIndex = fol_rewrite_reverse(logic_or_intro(eq_under(g,n),set_in(n,n),true),
                            topology_exact_truth(topology_walk_set_truth("successor-membership",n,n)));
  Theorem result = topology_matched(rewrite(completed,realization_label(n,body,n,lastIndex)),law.y);
  fol_operators_end(folds, sizeof operators / sizeof *operators);
  topology_uniform_end(base);
  return result;
}

TopologyDerivation topology_curve_chains_derivation(const char *name) {
  if (!strcmp(name,"finite-oriented-arc-chain"))
    return finite_oriented_arc_chain;
  return NULL;
}
