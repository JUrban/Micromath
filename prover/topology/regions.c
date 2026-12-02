#include "internal.h"

static Symbol pair(Symbol a, Symbol b) { return term(boolean.Pair, a, b); }
static Symbol both(Symbol a, Symbol b) { return term(boolean.And, a, b); }
static Symbol neg(Symbol p) { return unary(boolean.Not, p); }
static Theorem conjoin(Theorem a, Theorem b) { return bool_implications_conjoin(a, b); }

static ThmBody region_law(const char *name) {
  Symbol key = definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(key, X, Y))->f, boolean.Impl);
}

static Theorem put_in_both(Symbol p, Symbol a, Symbol b, Theorem inA, Theorem inB) {
  return fol_rewrite_reverse(conjoin(inA, inB), set_intersection_membership(p, a, b));
}

/* The supplied separation is relative to the ambient and uses the order
 * (side, other). The side's own connectedness gives the reverse inclusion. */
Theorem topology_partition_path_component(Symbol p, Symbol ambient, Symbol side, Symbol other,
    Theorem ambientOpen, Theorem connected, Theorem subset, Theorem onSide, Theorem separation) {
  Symbol g = get_thm(onSide)->x, c = require_complex_set(topology_state);
  Symbol component = term(require_path_component(topology_state), p, ambient);
  Symbol open = require_plane_open(topology_state);
  onSide = topology_matched(onSide, set_in(p, side));
  Theorem typed = logic_and_left(fol_rewrite(ambientOpen, topology_opened(open, ambient, ambient)));
  Theorem member = topology_subset_member(p, side, ambient, subset, onSide);
  Theorem point = topology_subset_member(p, ambient, c, typed, member);
  Theorem self = topology_implication("path-component-self", p, ambient, conjoin(point, member));
  self = topology_matched(self, set_in(p, component));
  Theorem componentSubset = logic_from_truth(g, topology_truth("path-component-subset", p, ambient));
  Theorem componentConnected = topology_implication("path-component-connected", p, ambient, typed);
  Theorem upper = topology_connected_subset_side(p, component, ambient, side, other,
                                                componentConnected, componentSubset, self, onSide, separation);
  Theorem lower = topology_implication("connected-subset-component", pair(p, side), ambient,
                                        conjoin(ambientOpen, conjoin(connected, conjoin(subset, onSide))));
  return fol_rewrite(conjoin(upper, lower), set_extensionality(component, side));
}

typedef struct { FolFold base[12], extra[11]; } RegionScopes;
static void region_scopes(RegionScopes *s) {
  topology_uniform_scopes(s->base);
  const FolOperator ops[] = {
    {require_plane_open(topology_state), 0, 1}, {require_plane_connected(topology_state), 0, 1},
    {require_plane_open_in(topology_state), 0, 2}, {require_plane_closure(topology_state), 0, 1},
    {require_path_component(topology_state), 0, 2}, {require_path_joined(topology_state), 0, 2},
    {require_plane_ball(topology_state), 0, 2}, {require_intersection(topology_state), 0, 2},
    {require_select(topology_state), 2, 2}, {sets.Union2, 0, 2}, {sets.Disjoint, 0, 2}};
  fol_operators_begin(s->extra, sizeof ops / sizeof *ops, ops);
}
static void region_end(RegionScopes *s) {
  fol_operators_end(s->extra, sizeof s->extra / sizeof *s->extra);
  topology_uniform_end(s->base);
}

static Theorem path_component_relative_closure(void) {
  const char *deps[] = {"path-component-subset", "path-component-connected", "path-component-self",
                       "connected-closure-component", "path-joined-symmetric"};
  for (unsigned i = 0; i < sizeof deps / sizeof *deps; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  RegionScopes scopes;
  region_scopes(&scopes);
  ThmBody law = region_law("path-component-relative-closure");
  Symbol comp = require_path_component(topology_state), open = require_plane_open(topology_state);
  Symbol region = term(comp, X, Y), closure = unary(require_plane_closure(topology_state), region);
  Symbol common = set_intersect2(closure, Y), p = set_subset_witness(common, region);
  Symbol h = both(law.x, set_in(p, common));
  Theorem assume = logic_assume(h), given = logic_and_left(assume), ambientOpen = logic_and_left(given);
  Theorem typed = logic_and_left(fol_rewrite(ambientOpen, topology_opened(open, Y, Y)));
  Theorem zIn = logic_and_right(given);
  Theorem zTyped = topology_subset_member(X, Y, require_complex_set(topology_state), typed, zIn);
  Theorem self = topology_implication("path-component-self", X, Y, conjoin(zTyped, zIn));
  Theorem conn = topology_implication("path-component-connected", X, Y, typed);
  Theorem subset = logic_from_truth(h, topology_truth("path-component-subset", X, Y));
  Theorem atPoint = fol_rewrite(logic_and_right(assume), set_intersection_membership(p, closure, Y));
  Theorem near = topology_implication("connected-closure-component", pair(p, region), Y,
      conjoin(ambientOpen, conjoin(conn, conjoin(subset, conjoin(logic_and_right(atPoint), logic_and_left(atPoint))))));
  Theorem atZ = topology_subset_member(X, region, term(comp, p, Y), near, self);
  Theorem fromP = logic_and_right(fol_rewrite(atZ, topology_component_member(X, p, Y)));
  Theorem toP = topology_implication("path-joined-symmetric", pair(p, X), Y, fromP);
  Theorem inRegion = fol_rewrite_reverse(conjoin(logic_and_right(atPoint), toP), topology_component_member(p, X, Y));
  Theorem result = set_subset_intro(common, region, logic_curry(inRegion));
  region_end(&scopes);
  return result;
}

/* A typed point outside a closure supplies a positive-radius ball with no
 * witness of intersection. The radius is the bounded-universal counterexample. */
static Theorem avoiding_ball(Symbol p, Symbol region, Theorem typed, Theorem outsideClosure, Symbol *radius) {
  Theorem definition = topology_closure_member(p, region);
  ThmBody body = topology_application(get_thm(definition)->f, boolean.And);
  Theorem absent = fol_rewrite(outsideClosure, proof_diagonal_congruence(boolean.Not, definition));
  Theorem removeTyped = boolean_tautology(term(boolean.Impl,
      both(body.x, neg(both(body.x, body.y))), neg(body.y)), 2, (Symbol[]){body.x, body.y});
  Symbol guard = get_thm(typed)->x;
  Theorem notEvery = logic_apply(logic_from_truth(guard, removeTyped), conjoin(typed, absent));
  Symbol predicate = fol_body(body.y, false), r = fol_witness(body.y, false);
  Theorem test = topology_chain(fol_equal(body.y, unary(quantifiers.All, predicate)),
                                 quant_all_counterexample(predicate));
  test = topology_chain(test, fol_evaluate(r, predicate));
  Theorem failed = fol_rewrite(notEvery, proof_diagonal_congruence(boolean.Not, test));
  ThmBody implication = topology_application(get_thm(test)->f, boolean.Impl);
  failed = fol_rewrite(failed, proof_diagonal_congruence(boolean.Not,
                                bool_implies_not_and(implication.x, implication.y)));
  Symbol conjunction = both(implication.x, neg(implication.y));
  *radius = r;
  return fol_rewrite(failed, proof_equation_symm(proof_instantiate(boolean.involution, conjunction, Y)));
}

static Theorem region_relative_remainder(Symbol region, Symbol ambient, Theorem typed, Theorem cap) {
  Symbol g = get_thm(cap)->x, rest = set_difference(ambient, region), c = require_complex_set(topology_state);
  Symbol closure = unary(require_plane_closure(topology_state), region), common = set_intersect2(closure, ambient);
  Theorem local = topology_exact_truth(topology_truth("relative-open-local", rest, ambient));
  ThmBody parts = topology_application(get_thm(local)->f, boolean.And);
  Symbol all = topology_application(parts.y, boolean.And).y, p = fol_witness(all, false);
  ThmBody claim = topology_application(get_thm(fol_evaluate(p, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = both(g, claim.x);
  Theorem inRest = topology_matched(logic_and_right(logic_assume(h)), set_in(p, rest));
  Theorem data = fol_rewrite(inRest, set_difference_membership(p, ambient, region));
  Theorem inAmbient = logic_and_left(data), outRegion = logic_and_right(data);
  Theorem pTyped = topology_subset_member(p, ambient, c, logic_weaken(h, typed), inAmbient);
  Symbol bad = both(h, set_in(p, closure));
  Theorem intersection = put_in_both(p, closure, ambient, logic_and_right(logic_assume(bad)), logic_weaken(bad, inAmbient));
  Theorem inRegion = topology_subset_member(p, common, region, logic_weaken(bad, cap), intersection);
  Theorem offClosure = topology_negate_after_contradiction(logic_contradiction(inRegion, logic_weaken(bad, outRegion), boolean.False));
  Symbol r;
  Theorem avoidance = avoiding_ball(p, region, pTyped, offClosure, &r);
  Symbol ball = term(require_plane_ball(topology_state), p, r), localRegion = set_intersect2(ball, ambient);
  Symbol q = set_subset_witness(localRegion, rest), k = both(h, set_in(q, localRegion));
  Theorem membership = fol_rewrite(logic_and_right(logic_assume(k)), set_intersection_membership(q, ball, ambient));
  Symbol l = both(k, set_in(q, region));
  Theorem noWitness = logic_weaken(l, logic_and_right(avoidance));
  Symbol noExists = topology_application(get_thm(noWitness)->y, boolean.Not).x;
  Theorem witness = fol_exists_intro(noExists, q, conjoin(logic_weaken(l, logic_and_left(membership)),
                                                         logic_and_right(logic_assume(l))));
  Theorem off = topology_negate_after_contradiction(logic_contradiction(witness, noWitness, boolean.False));
  Theorem inRemainder = fol_rewrite_reverse(conjoin(logic_and_right(membership), off),
                                           set_difference_membership(q, ambient, region));
  Theorem neighborhood = set_subset_intro(localRegion, rest, logic_curry(inRemainder));
  Theorem radius = fol_exists_intro(claim.y, r, conjoin(logic_and_left(avoidance), neighborhood));
  Theorem every = fol_all_intro(all, logic_curry(radius));
  Theorem sub = logic_from_truth(g, set_difference_subset(ambient, region));
  Theorem restTyped = topology_subset_chain(rest, ambient, c, sub, typed);
  return fol_rewrite_reverse(conjoin(sub, conjoin(restTyped, every)), local);
}

static Theorem open_region_path_component(void) {
  const char *deps[] = {"relative-open-local", "open-relative", "relative-open-restrict",
                        "path-component-self", "path-component-subset", "path-component-connected",
                        "connected-subset-component"};
  for (unsigned i = 0; i < sizeof deps / sizeof *deps; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  RegionScopes scopes;
  region_scopes(&scopes);
  ThmBody law = region_law("open-region-path-component");
  Symbol g = law.x, region = unary(boolean.P0, X), p = unary(boolean.P1, X);
  Symbol rest = set_difference(Y, region), open = require_plane_open(topology_state);
  Theorem given = logic_assume(g), ambientOpen = logic_and_left(given), tail = logic_and_right(given);
  Theorem regionOpen = logic_and_left(tail);
  tail = logic_and_right(tail);
  Theorem connected = logic_and_left(tail);
  tail = logic_and_right(tail);
  Theorem sub = topology_matched(logic_and_left(tail), set_subset(region, Y));
  Theorem points = logic_and_right(tail);
  Theorem typed = logic_and_left(fol_rewrite(ambientOpen, topology_opened(open, Y, Y)));
  Theorem left = topology_implication("open-relative", region, Y, conjoin(regionOpen, sub));
  Theorem right = region_relative_remainder(region, Y, typed, logic_and_right(points));
  Theorem cover = topology_equal_chain(topology_exact_under(g, set_union_difference(region, Y)),
      bool_implication_transitive(sub, set_lattice_selected(true, region, Y)));
  Theorem disjoint = logic_from_truth(g, set_disjoint_difference(region, Y));
  Theorem sep = conjoin(conjoin(left, right), conjoin(disjoint, cover));
  Theorem result = topology_partition_path_component(p, Y, region, rest, ambientOpen,
                                                      connected, sub, logic_and_left(points), sep);
  region_end(&scopes);
  return result;
}

TopologyDerivation topology_regions_derivation(const char *name) {
  if (!strcmp(name, "open-region-path-component"))
    return open_region_path_component;
  if (!strcmp(name, "path-component-relative-closure"))
    return path_component_relative_closure;
  return NULL;
}
