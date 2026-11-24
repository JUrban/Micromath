#include "definitions/jordan/embeddings.h"

/* Only the named geometric contracts cross this integration boundary. In
 * particular, no arc, star or embedding body is unfolded here. */
static Theorem jordan_at_most_two_components(void) {
  const char *deps[] = {"three-component-access-family",
                        "three-component-six-stars", "six-stars-k33-embedding",
                        "continuous-k33-obstruction"};
  ac_prepare(deps, 4);
  ACScopes scopes;
  ac_begin(&scopes);
  Symbol pointsOp = require_three_complement_points(topology_state),
         boundOp = require_at_most_two_path_components(topology_state);
  FolOperator ops[] = {{pointsOp, 0, 2},
                       {boundOp, 0, 1},
                       {require_three_component_access(topology_state), 0, 2},
                       {require_six_arc_stars(topology_state), 0, 2},
                       {require_k33_embedding(topology_state), 0, 2},
                       {require_path_joined(topology_state), 0, 2}};
  FolFold folds[6];
  fol_operators_begin(folds, 6, ops);
  ThmBody law = ac_law("jordan-at-most-two-components");
  Symbol g = law.x, boundary = ac_image(X),
         outside = unary(require_plane_complement(topology_state), boundary);
  Theorem def = topology_opened(boundOp, outside, outside);
  Symbol all = get_thm(def)->f, w = fol_witness(all, false);
  ThmBody at = topology_application(
      get_thm(fol_evaluate(w, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, g, at.x),
         bad = term(boolean.And, h, unary(boolean.Not, at.y)),
         pq = unary(boolean.P0, w), p = unary(boolean.P0, pq),
         q = unary(boolean.P1, pq), r = unary(boolean.P1, w),
         triple = af_triple(p, q, r);
  proof_profile_enter("Jordan upper bound: nonjoining triple");
  Theorem members = logic_weaken(bad, logic_and_right(logic_assume(h))),
          absent = logic_and_right(logic_assume(bad));
  ThmBody choices = topology_application(at.y, boolean.Or),
          tail = topology_application(choices.y, boolean.Or);
  absent = fol_rewrite(absent, bool_not_or(choices.x, choices.y));
  Theorem rest =
      fol_rewrite(logic_and_right(absent), bool_not_or(tail.x, tail.y));
  Theorem facts[] = {logic_and_left(logic_and_left(members)),
                     logic_and_right(logic_and_left(members)),
                     logic_and_right(members),
                     logic_and_left(absent),
                     logic_and_left(rest),
                     logic_and_right(rest)};
  Theorem points = fol_rewrite_reverse(
      af_pack(facts, 6), topology_opened(pointsOp, boundary, triple));
  proof_profile_leave();
  proof_profile_enter("Jordan upper bound: access, stars and obstruction");
  Theorem access =
      topology_implication("three-component-access-family", X, triple,
                           af_both(logic_weaken(bad, logic_assume(g)), points));
  Symbol e = fol_witness(get_thm(access)->y, true);
  Theorem family = fol_exists_eliminate(access);
  Theorem stars = topology_implication("three-component-six-stars",
                                       ac_pair(X, triple), e, family);
  Symbol six = fol_witness(get_thm(stars)->y, true);
  Theorem starFacts = fol_exists_eliminate(stars);
  Theorem embedding =
      topology_implication("six-stars-k33-embedding", unary(boolean.P0, six),
                           unary(boolean.P1, six), starFacts);
  Symbol graph = fol_witness(get_thm(embedding)->y, true);
  Theorem contradiction = topology_implication(
      "continuous-k33-obstruction", unary(boolean.P0, graph),
      unary(boolean.P1, graph), fol_exists_eliminate(embedding));
  proof_profile_leave();
  proof_profile_enter("Jordan upper bound: quantified closure");
  Theorem joined = topology_negate_after_contradiction(contradiction);
  joined = fol_rewrite(joined, proof_equation_symm(proof_instantiate(
                                   boolean.involution, at.y, Y)));
  Theorem result =
      fol_rewrite_reverse(fol_all_intro(all, logic_curry(joined)), def);
  proof_profile_leave();
  fol_operators_end(folds, 6);
  ac_end(&scopes);
  return result;
}
