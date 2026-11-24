#include "definitions/jordan/arc-complement.h"
#include "definitions/jordan/chain.h"
#include "definitions/jordan/edge-traversal.h"
#include "definitions/jordan/two-connected.h"
#include "prover/topology/internal.h"

/* Consume the filled neighborhood chain, not merely its edge support. The
 * unbounded component of the total support avoids every filled chain piece. */
static Symbol ae_pair(Symbol a, Symbol b) { return term(boolean.Pair, a, b); }
static Symbol ae_component(Symbol p, Symbol s) {
  return term(require_path_component(topology_state), p, s);
}
static ThmBody ae_statement(const char *name, Symbol x, Symbol y) {
  Symbol c =
      definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c, x, y))->f,
                              boolean.Impl);
}
typedef struct {
  Symbol n, f, grid, domain, family, support, outside, points;
  Theorem natural, each, overlap, separate, exterior, filled;
} ExteriorChain;
static Theorem ae_local_exterior(ExteriorChain *v, Symbol i, Symbol p,
                                 Theorem index, bool second) {
  Symbol g = get_thm(index)->x, a = unary(boolean.P0, v->points),
         b = unary(boolean.P1, v->points);
  Theorem pm = fol_rewrite_reverse(
      logic_or_intro(logic_from_truth(g, proof_equation(eq_reflexive(p))),
                     eq_value(p, second ? a : b), second),
      set_upair_membership(p, a, b));
  return fol_apply_bounded(
      fol_all_eliminate(logic_weaken(g, v->exterior), ae_pair(i, p)),
      bool_implications_conjoin(index, pm), NULL);
}
static Theorem ae_chain_exterior(ExteriorChain *v, Symbol p, bool second) {
  Symbol g = get_thm(v->natural)->x, input = ae_pair(v->n, v->f),
         env = ae_pair(v->grid, p);
  ThmBody law = ae_statement("grid-chain-nontrapping", input, env);
  /* Last two premises are the one-family base case and adjacent exteriors. */
  ThmBody tail = topology_application(law.x, boolean.And);
  for (unsigned k = 0; k < 4; ++k)
    tail = topology_application(tail.y, boolean.And);
  ThmBody base = topology_application(tail.x, boolean.Impl);
  Theorem at0 = ae_local_exterior(
      v, boolean.False, p, topology_natural_zero_successor(v->n, v->natural),
      second);
  Theorem start = logic_curry(
      logic_weaken(term(boolean.And, g, base.x), logic_and_left(at0)));
  Symbol all = tail.y, i = fol_witness(all, false);
  ThmBody at = topology_application(
      get_thm(fol_evaluate(i, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = term(boolean.And, g, at.x);
  Theorem member = logic_and_right(logic_assume(h));
  Theorem successor = topology_walk_set_truth("successor-membership", v->n, i);
  Theorem bound =
      fol_rewrite_reverse(logic_or_intro(member, eq_value(i, v->n), false),
                          topology_exact_truth(successor));
  Theorem local = ae_local_exterior(v, i, p, bound, second);
  Theorem adjacent = fol_apply_bounded(logic_and_right(local), member, NULL);
  Theorem neighbors =
      fol_all_intro(all, logic_curry(topology_matched(adjacent, at.y)));
  Theorem premises = bool_implications_conjoin(
      v->natural,
      bool_implications_conjoin(
          v->each, bool_implications_conjoin(
                       v->overlap, bool_implications_conjoin(
                                       v->separate, bool_implications_conjoin(
                                                        start, neighbors)))));
  Theorem result =
      topology_implication("grid-chain-nontrapping", input, env, premises);
  Symbol pred = term(
      boolean.And,
      set_in(ctx_lift(p), unary(require_plane_complement(topology_state),
                                set_bigunion(context.Bvar0))),
      unary(boolean.Not,
            unary(require_plane_bounded(topology_state),
                  ae_component(ctx_lift(p),
                               unary(require_plane_complement(topology_state),
                                     set_bigunion(context.Bvar0))))));
  Theorem alias = topology_exact_under(
      g, proof_symm(topology_opened(require_finite_family_union(topology_state),
                                    v->domain, v->f)));
  return fol_eq_rewrite_bounded(result, fol_predicate_congruence(alias, pred),
                                NULL);
}
/* A chain member's support is contained in the support of the indexed union. */
static Theorem ae_support_subset(ExteriorChain *v, Symbol i, Theorem index) {
  Symbol g = get_thm(index)->x,
         e = term(require_graph_apply(topology_state), v->f, i),
         z = set_subset_witness(e, v->family),
         h = term(boolean.And, g, set_in(z, e));
  Theorem def = topology_opened(require_finite_family_union(topology_state),
                                v->domain, v->f);
  ThmBody iu = topology_application(get_thm(def)->f, sets.Iunion);
  Theorem member = fol_rewrite_reverse(
      logic_and_right(logic_assume(h)),
      proof_congruence(sets.In, proof_refl(z), fol_value(i, iu.y)));
  Theorem law = set_iunion_membership(z, iu.x, iu.y);
  Theorem inside =
      fol_rewrite_reverse(fol_exists_intro(get_thm(law)->f, i,
                                           bool_implications_conjoin(
                                               logic_weaken(h, index), member)),
                          law);
  inside = fol_rewrite_reverse(inside,
                               proof_congruence(sets.In, proof_refl(z), def));
  Theorem sub = set_subset_intro(e, v->family, logic_curry(inside));
  return bool_implication_transitive(sub, set_bigunion_monotone(e, v->family));
}
static Theorem arc_exterior_witness(void) {
  const char *deps[] = {"arc-neighborhood-chain",
                        "grid-chain-connected",
                        "grid-chain-nontrapping",
                        "grid-family-support-compact",
                        "compact-closed",
                        "compact-unbounded-component",
                        "path-component-open",
                        "path-component-connected",
                        "path-component-subset",
                        "path-component-self",
                        "path-component-common-point",
                        "exterior-antitone"};
  for (unsigned i = 0; i < sizeof(deps) / sizeof(*deps); ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  require_set_theory_theorem(topology_state,
                             set_theory_challenge("successor-membership"));
  FolFold uniform[12], folds[18];
  topology_uniform_scopes(uniform);
  FolOperator ops[] = {{require_arc_neighborhood_chain(topology_state), 0, 2},
                       {require_curve_image(topology_state), 0, 1},
                       {require_plane_arc(topology_state), 0, 1},
                       {require_plane_complement(topology_state), 0, 1},
                       {require_path_component(topology_state), 0, 2},
                       {require_plane_bounded(topology_state), 0, 1},
                       {require_grid_two_connected(topology_state), 0, 2},
                       {require_finite_family_union(topology_state), 0, 2},
                       {require_graph_apply(topology_state), 0, 2},
                       {require_plane_compact(topology_state), 0, 1},
                       {require_plane_closed(topology_state), 0, 1},
                       {require_grid_edge_family(topology_state), 0, 2},
                       {require_plane_open(topology_state), 0, 1},
                       {require_plane_connected(topology_state), 0, 1},
                       {require_open_avoiding_set(topology_state), 0, 2},
                       {sets.Disjoint, 0, 2},
                       {require_intersection(topology_state), 0, 2},
                       {sets.Bigunion, 0, 1}};
  fol_operators_begin(folds, 18, ops);
  ThmBody law = ae_statement("arc-exterior-witness", X, Y);
  Symbol g = law.x, image = unary(require_curve_image(topology_state), X);
  Theorem ex =
      topology_implication("arc-neighborhood-chain", X, Y, logic_assume(g));
  Symbol witness = fol_witness(get_thm(ex)->y, true);
  Theorem chain = fol_exists_eliminate(ex);
  ExteriorChain v = {0};
  Symbol record = unary(boolean.P0, witness);
  v.n = unary(boolean.P0, record);
  v.f = unary(boolean.P1, record);
  v.grid = unary(boolean.P1, witness);
  v.points = Y;
  v.domain = unary(require_successor(topology_state), v.n);
  v.family = term(require_finite_family_union(topology_state), v.domain, v.f);
  v.support = set_bigunion(v.family);
  v.outside = unary(require_plane_complement(topology_state), v.support);
  Theorem rest = fol_rewrite(
      chain, topology_opened(require_arc_neighborhood_chain(topology_state),
                             ae_pair(image, Y), witness));
  Theorem *parts[] = {&v.natural, &v.each, &v.overlap, &v.separate,
                      &v.exterior};
  for (unsigned i = 0; i < 5; ++i) {
    *parts[i] = logic_and_left(rest);
    rest = logic_and_right(rest);
  }
  v.filled = rest;
  Theorem connected = topology_implication(
      "grid-chain-connected", record, v.grid,
      bool_implications_conjoin(v.natural,
                                bool_implications_conjoin(v.each, v.overlap)));
  Theorem geometry = fol_rewrite(
      connected, topology_opened(require_grid_two_connected(topology_state),
                                 v.family, v.grid));
  Theorem compact = topology_implication(
      "grid-family-support-compact", v.family, v.grid,
      bool_implications_conjoin(logic_and_left(geometry),
                                logic_and_left(logic_and_right(geometry))));
  Theorem closed =
      topology_implication("compact-closed", v.support, v.support, compact);
  Theorem opened = logic_and_right(
      fol_rewrite(closed, topology_opened(require_plane_closed(topology_state),
                                          v.support, v.support)));
  Theorem unique = topology_implication("compact-unbounded-component",
                                        v.support, v.support, compact);
  Symbol root = fol_witness(get_thm(unique)->y, true),
         region = ae_component(root, v.outside);
  Theorem chosen = fol_exists_eliminate(unique), tail = logic_and_right(chosen),
          unbounded = logic_and_left(tail), every = logic_and_right(tail);
  Symbol p[] = {unary(boolean.P0, Y), unary(boolean.P1, Y)};
  Theorem inRegion[2];
  for (unsigned i = 0; i < 2; ++i) {
    ScratchMark mark = theory_scratch_mark();
    Theorem exterior = ae_chain_exterior(&v, p[i], i != 0),
            member = logic_and_left(exterior);
    Theorem same = fol_apply_bounded(fol_all_eliminate(every, p[i]),
                                     logic_and_right(exterior), NULL);
    Theorem typed = logic_and_left(
        fol_rewrite(member, topology_complement_member(p[i], v.support)));
    Theorem self =
        topology_implication("path-component-self", p[i], v.outside,
                             bool_implications_conjoin(typed, member));
    inRegion[i] = fol_eq_rewrite_bounded(
        self,
        topology_guarded_argument(sets.In, logic_eq_symmetry(same), p[i], true),
        NULL);
    inRegion[i] = theory_scratch_return(mark, inRegion[i]);
  }
  Theorem op =
      topology_implication("path-component-open", root, v.outside, opened);
  Theorem outsideTyped = logic_and_left(
      fol_rewrite(opened, topology_opened(require_plane_open(topology_state),
                                          v.outside, v.outside)));
  Theorem conn = topology_implication("path-component-connected", root,
                                      v.outside, outsideTyped);
  Symbol complement = unary(require_plane_complement(topology_state), image),
         z = set_subset_witness(region, complement),
         h = term(boolean.And, g, set_in(z, region));
  Theorem zm = logic_and_right(logic_assume(h)),
          sub = logic_from_truth(
              h, topology_truth("path-component-subset", root, v.outside));
  Theorem zmOutside = topology_subset_member(z, region, v.outside, sub, zm),
          zt = logic_and_left(
              fol_rewrite(zmOutside, topology_complement_member(z, v.support)));
  Theorem self = topology_implication("path-component-self", z, v.outside,
                                      bool_implications_conjoin(zt, zmOutside));
  Theorem same = topology_implication("path-component-common-point",
                                      ae_pair(root, z), ae_pair(v.outside, z),
                                      bool_implications_conjoin(zm, self));
  Theorem ub = fol_eq_rewrite_bounded(
      logic_weaken(h, unbounded),
      fol_predicate_congruence(
          same, unary(boolean.Not, unary(require_plane_bounded(topology_state),
                                         context.Bvar0))),
      NULL);
  Theorem exterior = bool_implications_conjoin(zmOutside, ub);
  Symbol bad = term(boolean.And, h, set_in(z, image));
  Theorem covered =
      fol_apply_bounded(fol_all_eliminate(logic_weaken(bad, v.filled), z),
                        logic_and_right(logic_assume(bad)), NULL);
  Symbol i = fol_witness(get_thm(covered)->y, true);
  Theorem cell = fol_exists_eliminate(covered),
          ss = ae_support_subset(&v, i, logic_and_left(cell));
  Symbol e = term(require_graph_apply(topology_state), v.f, i);
  Theorem smaller = fol_apply_bounded(
      topology_implication("exterior-antitone",
                           ae_pair(set_bigunion(e), v.support), z, ss),
      logic_weaken(bad, exterior), NULL);
  Theorem absent = topology_negate_after_contradiction(
      logic_contradiction(smaller, logic_and_right(cell), boolean.False));
  Theorem avoided = fol_rewrite_reverse(bool_implications_conjoin(zt, absent),
                                        topology_complement_member(z, image));
  Theorem contained =
      set_subset_intro(region, complement, logic_curry(avoided));
  Theorem properties = bool_implications_conjoin(
      op, bool_implications_conjoin(
              conn, bool_implications_conjoin(
                        contained,
                        bool_implications_conjoin(inRegion[0], inRegion[1]))));
  Theorem result = fol_rewrite_reverse(
      properties, topology_opened(require_open_avoiding_set(topology_state),
                                  ae_pair(image, Y), region));
  result = fol_exists_intro(law.y, region, result);
  fol_operators_end(folds, 18);
  topology_uniform_end(uniform);
  return result;
}
TopologyDerivation topology_arc_exterior_derivation(const char *name) {
  if (!strcmp(name, "arc-exterior-witness")) return arc_exterior_witness;
  return NULL;
}
