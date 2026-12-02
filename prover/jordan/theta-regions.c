#include "prover/topology/internal.h"
#include "definitions/jordan/complementary-arcs.h"
#include "definitions/jordan/theta-regions.h"

typedef struct {
  Symbol set;
  Theorem open, connected, nonempty;
} Region;

typedef struct {
  Symbol ambient;
  Region side[2];
  Theorem disjoint, cover;
} Partition;

typedef struct {
  Symbol arm[3], trace[3], openTrace[3], endpoint[2], endpoints, wholeTrace, outside;
  Theorem arc[3], ends[3][2], apart, contact[3][3];
} Theta;

typedef struct {
  unsigned retained[2];
  Symbol boundary;
  Partition partition;
  Theorem containsThird, closure, outside;
} ThetaPair;

static Symbol pair(Symbol a, Symbol b) { return term(boolean.Pair, a, b); }
static Symbol triple(Symbol a, Symbol b, Symbol c) { return pair(a, pair(b, c)); }
static Symbol both(Symbol a, Symbol b) { return term(boolean.And, a, b); }
static Symbol either(Symbol a, Symbol b) { return term(boolean.Or, a, b); }
static Symbol neg(Symbol p) { return unary(boolean.Not, p); }
static Symbol fst(Symbol p) { return unary(boolean.P0, p); }
static Symbol snd(Symbol p) { return unary(boolean.P1, p); }
static Symbol image(Symbol f) { return unary(require_curve_image(topology_state), f); }
static Symbol closure(Symbol a) { return unary(require_plane_closure(topology_state), a); }
static Symbol outside(Symbol a) { return unary(require_plane_complement(topology_state), a); }
static Symbol at(Symbol f, unsigned end) {
  return term(require_graph_apply(topology_state), f, end ? boolean.True : boolean.False);
}
static Theorem conjoin(Theorem a, Theorem b) { return bool_implications_conjoin(a, b); }
static Theorem three(Theorem a, Theorem b, Theorem c) { return conjoin(a, conjoin(b, c)); }
static Theorem eq_under(Symbol g, Symbol a) { return topology_exact_under(g, proof_refl(a)); }
static Theorem rewrite(Theorem fact, Theorem eq) { return fol_eq_rewrite_bounded(fact, eq, NULL); }
static Theorem in_set_replace(Theorem member, Symbol point, Theorem eq) {
  return rewrite(member, topology_guarded_argument(sets.In, eq, point, true));
}
static Theorem in_point_replace(Theorem member, Symbol set, Theorem eq) {
  return rewrite(member, topology_guarded_argument(sets.In, eq, set, false));
}
static Theorem sub_at(Symbol p, Symbol a, Symbol b, Theorem subset, Theorem member) {
  return topology_subset_member(p, a, b, logic_weaken(get_thm(member)->x, subset), member);
}
static Theorem union_member(Symbol p, Symbol a, Symbol b, bool second, Theorem fact) {
  fact = logic_or_intro(fact, set_in(p, second ? a : b), second);
  return fol_rewrite_reverse(fact, set_union2_membership(p, a, b));
}
static Theorem intersect_member(Symbol p, Symbol a, Symbol b, Theorem left, Theorem right) {
  return fol_rewrite_reverse(conjoin(left, right), set_intersection_membership(p, a, b));
}
static Theorem subset_from_eq(Symbol a, Theorem eq) {
  Theorem self = logic_from_truth(get_thm(eq)->x, set_subset_reflexive(a));
  return rewrite(self, topology_guarded_argument(sets.Subset, eq, a, true));
}
static Theorem in_union_bound(Symbol a, Symbol b, bool second, Symbol g) {
  Symbol smaller = second ? b : a, bigger = set_union2(a, b);
  Symbol p = set_subset_witness(smaller, bigger), h = both(g, set_in(p, smaller));
  Theorem member = union_member(p, a, b, second, logic_and_right(logic_assume(h)));
  return set_subset_intro(smaller, bigger, logic_curry(member));
}
static Theorem no_member(Theorem yes, Theorem no) {
  return logic_contradiction(yes, topology_matched(no, neg(get_thm(yes)->y)), boolean.False);
}
static Theorem choose(Theorem exists, Symbol *witness) {
  *witness = fol_witness(get_thm(exists)->y, true);
  return fol_exists_eliminate(exists);
}
static ThmBody law(const char *name) {
  Symbol key = definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(key, X, Y))->f, boolean.Impl);
}
static Theorem infer(Theorem evidence, Symbol goal, size_t count, const Symbol *atoms) {
  ThmBody facts = *get_thm(evidence);
  Theorem implication = boolean_tautology(term(boolean.Impl, facts.y, goal), count, atoms);
  return logic_apply(logic_from_truth(facts.x, implication), evidence);
}
static Theorem closed_outside(Symbol trace, Theorem compact) {
  Theorem closed = topology_implication("compact-closed", trace, trace, compact);
  return logic_and_right(fol_rewrite(closed, topology_opened(require_plane_closed(topology_state), trace, trace)));
}
static Theorem compact_union(Symbol a, Symbol b, Theorem ac, Theorem bc) {
  return topology_implication("compact-union", a, b, conjoin(ac, bc));
}
static Theorem open_typed(Symbol set, Theorem open) {
  return logic_and_left(fol_rewrite(open, topology_opened(require_plane_open(topology_state), set, set)));
}
static Theorem in_complement(Symbol p, Symbol s, Theorem typed, Theorem absent) {
  return fol_rewrite_reverse(conjoin(typed, absent), topology_complement_member(p, s));
}
static Theorem member_of_nonempty(Symbol set, Theorem nonempty) {
  return bool_implication_transitive(topology_matched(nonempty, neg(eq_value(set, boolean.False))), set_nonempty_member(set));
}

typedef struct { FolFold base[12], extra[23]; } ThetaScopes;
static void theta_scopes(ThetaScopes *s, const char *const *deps, size_t count) {
  for (size_t i = 0; i < count; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  topology_uniform_scopes(s->base);
  const FolOperator ops[] = {
    {require_plane_arc(topology_state), 0, 1}, {require_curve_image(topology_state), 0, 1},
    {require_graph_apply(topology_state), 0, 2}, {require_concat_curve(topology_state), 0, 2},
    {require_reversed_curve(topology_state), 0, 1}, {require_simple_closed_curve(topology_state), 0, 1},
    {require_arc_decomposition(topology_state), 0, 2}, {require_theta_arms(topology_state), 0, 1},
    {require_two_plane_components(topology_state), 0, 2}, {require_three_plane_components(topology_state), 0, 2},
    {require_plane_complement(topology_state), 0, 1}, {require_plane_closure(topology_state), 0, 1},
    {require_plane_open(topology_state), 0, 1}, {require_plane_connected(topology_state), 0, 1},
    {require_plane_open_in(topology_state), 0, 2}, {require_plane_closed(topology_state), 0, 1},
    {require_plane_compact(topology_state), 0, 1}, {require_path_component(topology_state), 0, 2},
    {require_path_joined(topology_state), 0, 2}, {require_select(topology_state), 2, 2},
    {require_intersection(topology_state), 0, 2}, {sets.Union2, 0, 2}, {sets.Disjoint, 0, 2}};
  fol_operators_begin(s->extra, sizeof ops / sizeof *ops, ops);
}
static void theta_end(ThetaScopes *s) {
  fol_operators_end(s->extra, sizeof s->extra / sizeof *s->extra);
  topology_uniform_end(s->base);
}
static void read_theta(Theta *t, Symbol f, Symbol q, Symbol r, Theorem raw) {
  t->arm[0] = f;
  t->arm[1] = q;
  t->arm[2] = r;
  t->endpoint[0] = at(f, 0);
  t->endpoint[1] = at(f, 1);
  t->endpoints = set_upair(t->endpoint[0], t->endpoint[1]);
  Symbol g = get_thm(raw)->x;
  Theorem rest = logic_and_right(raw), arcs = logic_and_left(raw);
  t->arc[0] = logic_and_left(arcs);
  t->arc[1] = logic_and_left(logic_and_right(arcs));
  t->arc[2] = logic_and_right(logic_and_right(arcs));
  t->apart = logic_and_left(rest);
  rest = logic_and_right(rest);
  for (unsigned j = 0; j < 2; ++j)
    t->ends[0][j] = eq_under(g, t->endpoint[j]);
  for (unsigned i = 1; i < 3; ++i) {
    Theorem ends = logic_and_left(rest);
    t->ends[i][0] = logic_and_left(ends);
    t->ends[i][1] = logic_and_right(ends);
    rest = logic_and_right(rest);
  }
  t->contact[0][1] = logic_and_left(rest);
  t->contact[0][2] = logic_and_left(logic_and_right(rest));
  t->contact[1][2] = logic_and_right(logic_and_right(rest));
  for (unsigned i = 0; i < 3; ++i) {
    t->trace[i] = image(t->arm[i]);
    t->openTrace[i] = set_difference(t->trace[i], t->endpoints);
  }
  t->wholeTrace = set_union2(t->trace[0], set_union2(t->trace[1], t->trace[2]));
  t->outside = outside(t->wholeTrace);
}
static Theorem end_pair(const Theta *t, unsigned i) {
  return fol_object_congruence(logic_eq_congruence(boolean.Pair, t->ends[i][0], t->ends[i][1]),
                               set_upair(fst(context.Bvar0), snd(context.Bvar0)));
}
static Theorem at_endpoint(const Theta *t, unsigned i, unsigned end, Symbol g) {
  Theorem parts = logic_from_truth(g, topology_truth("curve-endpoints", t->arm[i], t->arm[i]));
  Theorem member = end ? logic_and_right(parts) : logic_and_left(parts);
  return in_point_replace(member, t->trace[i], logic_weaken(g, t->ends[i][end]));
}
static Theorem contact(const Theta *t, unsigned i, unsigned j) {
  if (i < j)
    return t->contact[i][j];
  Theorem eq = t->contact[j][i];
  return topology_equal_chain(topology_exact_under(get_thm(eq)->x,
      set_lattice_commutative(false, t->trace[i], t->trace[j])), eq);
}
static Theorem theta_reorder(const Theta *t, unsigned i, unsigned j, unsigned k) {
  Symbol f = t->arm[i], q = t->arm[j], r = t->arm[k];
  Theorem equalities[2][2];
  Theorem apart = rewrite(t->apart, fol_predicate_congruence(logic_eq_symmetry(
      logic_eq_congruence(boolean.Pair, t->ends[i][0], t->ends[i][1])),
      neg(eq_value(fst(context.Bvar0), snd(context.Bvar0)))));
  const unsigned others[] = {j, k};
  for (unsigned n = 0; n < 2; ++n)
    for (unsigned end = 0; end < 2; ++end)
      equalities[n][end] = topology_equal_chain(t->ends[others[n]][end], logic_eq_symmetry(t->ends[i][end]));
  Theorem newEndPair = logic_eq_symmetry(end_pair(t, i));
  Theorem contacts = three(topology_equal_chain(contact(t, i, j), newEndPair),
                            topology_equal_chain(contact(t, i, k), newEndPair),
                            topology_equal_chain(contact(t, j, k), newEndPair));
  Theorem raw = conjoin(three(t->arc[i], t->arc[j], t->arc[k]), conjoin(apart,
      three(conjoin(equalities[0][0], equalities[0][1]), conjoin(equalities[1][0], equalities[1][1]), contacts)));
  Symbol input = triple(f, q, r), arms = require_theta_arms(topology_state);
  return fol_rewrite_reverse(raw, topology_opened(arms, input, input));
}

static Partition read_partition(Symbol ambient, Symbol witness, Theorem claim) {
  Theorem shape = fol_rewrite(claim, topology_opened(require_two_plane_components(topology_state), ambient, witness));
  Theorem opens = logic_and_left(shape), parts = logic_and_right(shape);
  Theorem connected = logic_and_left(parts);
  parts = logic_and_right(parts);
  Theorem nonempty = logic_and_left(parts), cover = logic_and_right(parts);
  return (Partition){ambient,
      {{fst(witness), logic_and_left(opens), logic_and_left(connected), logic_and_left(nonempty)},
       {snd(witness), logic_and_right(opens), logic_and_right(connected), logic_and_right(nonempty)}},
       logic_and_left(cover), logic_and_right(cover)};
}
static Theorem make_partition(Symbol ambient, Symbol witness, Region a, Region b, Theorem disjoint, Theorem cover) {
  Theorem raw = conjoin(conjoin(a.open, b.open), conjoin(conjoin(a.connected, b.connected),
      three(conjoin(a.nonempty, b.nonempty), disjoint, cover)));
  return fol_rewrite_reverse(raw, topology_opened(require_two_plane_components(topology_state), ambient, witness));
}
static Theorem partition_subset(const Partition *p, unsigned side, Symbol g) {
  Symbol a = p->side[0].set, b = p->side[1].set;
  Theorem sub = in_union_bound(a, b, side != 0, g);
  return rewrite(sub, topology_guarded_argument(sets.Subset, logic_weaken(g, p->cover), p->side[side].set, true));
}
static Theorem partition_open(const Partition *p, Symbol g) {
  Theorem joined = topology_implication("open-union", p->side[0].set, p->side[1].set,
                    conjoin(logic_weaken(g, p->side[0].open), logic_weaken(g, p->side[1].open)));
  return rewrite(joined, fol_predicate_congruence(logic_weaken(g, p->cover),
                                    unary(require_plane_open(topology_state), context.Bvar0)));
}
static Theorem partition_cases(const Partition *p, Symbol point, Theorem member) {
  Theorem pairMember = in_set_replace(member, point, logic_eq_symmetry(logic_weaken(get_thm(member)->x, p->cover)));
  return fol_rewrite(pairMember, set_union2_membership(point, p->side[0].set, p->side[1].set));
}
static Theorem flipped_cover(const Partition *p, Symbol g) {
  return topology_equal_chain(topology_exact_under(g, set_lattice_commutative(true, p->side[1].set, p->side[0].set)),
                              logic_weaken(g, p->cover));
}
static Theorem flipped_disjoint(const Partition *p, Symbol g) {
  return fol_rewrite(logic_weaken(g, p->disjoint), set_disjoint_symmetric(p->side[0].set, p->side[1].set));
}
static Theorem partition_separation(const Partition *p, unsigned side, Symbol g) {
  Theorem relatives[2];
  for (unsigned i = 0; i < 2; ++i) {
    unsigned j = i ? 1 - side : side;
    relatives[i] = topology_implication("open-relative", p->side[j].set, p->ambient,
                         conjoin(logic_weaken(g, p->side[j].open), partition_subset(p, j, g)));
  }
  Theorem disjoint = side ? flipped_disjoint(p, g) : logic_weaken(g, p->disjoint);
  Theorem cover = side ? flipped_cover(p, g) : logic_weaken(g, p->cover);
  return conjoin(conjoin(relatives[0], relatives[1]), conjoin(disjoint, cover));
}
static Theorem partition_component(const Partition *p, unsigned side, Symbol point, Theorem member) {
  Symbol g = get_thm(member)->x;
  return topology_partition_path_component(point, p->ambient, p->side[side].set, p->side[1 - side].set,
      partition_open(p, g), logic_weaken(g, p->side[side].connected), partition_subset(p, side, g), member,
      partition_separation(p, side, g));
}

/* Exact pairwise contacts exclude the open third arm from both retained traces. */
static Theorem third_outside(const Theta *t, unsigned i, unsigned j, unsigned k, Theorem typed) {
  Symbol a = t->trace[i], b = t->trace[j], third = t->trace[k], openTrace = t->openTrace[k];
  Symbol boundary = set_union2(a, b), exterior = outside(boundary), g = get_thm(typed)->x;
  Symbol p = set_subset_witness(openTrace, exterior), h = both(g, set_in(p, openTrace));
  Theorem data = fol_rewrite(logic_and_right(logic_assume(h)), set_difference_membership(p, third, t->endpoints));
  Theorem onThird = logic_and_left(data), offEnds = logic_and_right(data);
  Theorem misses[2];
  const unsigned retained[] = {i, j};
  for (unsigned s = 0; s < 2; ++s) {
    unsigned other = retained[s];
    Symbol l = both(h, set_in(p, t->trace[other]));
    Theorem shared = intersect_member(p, t->trace[other], third, logic_and_right(logic_assume(l)), logic_weaken(l, onThird));
    Theorem onEnds = in_set_replace(shared, p, logic_weaken(l, contact(t, other, k)));
    misses[s] = topology_negate_after_contradiction(no_member(onEnds, logic_weaken(l, offEnds)));
  }
  Theorem off = fol_rewrite_reverse(conjoin(misses[0], misses[1]), bool_not_or(set_in(p, a), set_in(p, b)));
  off = fol_rewrite_reverse(off, proof_diagonal_congruence(boolean.Not, set_union2_membership(p, a, b)));
  Theorem point = sub_at(p, third, require_complex_set(topology_state), typed, onThird);
  return set_subset_intro(openTrace, exterior, logic_curry(in_complement(p, boundary, point, off)));
}

static Theorem closed_pair_curve(const Theta *t, Symbol *curve, Theorem *traceEq) {
  Symbol f = t->arm[0], q = t->arm[1], g = get_thm(t->arc[0])->x;
  Symbol reverse = unary(require_reversed_curve(topology_state), q), revTrace = image(reverse);
  *curve = term(require_concat_curve(topology_state), f, reverse);
  Theorem arc = topology_implication("arc-reversed", q, q, t->arc[1]);
  Theorem ends = logic_from_truth(g, topology_truth("reversed-endpoints", q, q));
  Theorem first = topology_equal_chain(logic_and_left(ends), t->ends[1][1]);
  Theorem last = topology_equal_chain(logic_and_right(ends), t->ends[1][0]);
  Theorem revEq = logic_from_truth(g, topology_truth("reversed-image", q, q));
  Theorem contactEq = topology_equal_chain(topology_guarded_argument(require_intersection(topology_state), revEq, t->trace[0], true), t->contact[0][1]);
  Theorem endSwap = topology_exact_under(g, set_upair_commutative(t->endpoint[0], t->endpoint[1]));
  Theorem contactBound = subset_from_eq(set_intersect2(t->trace[0], revTrace), topology_equal_chain(contactEq, endSwap));
  Theorem simple = topology_implication("arc-cycle", f, reverse,
      conjoin(conjoin(t->arc[0], arc), conjoin(conjoin(logic_eq_symmetry(first), logic_eq_symmetry(last)), contactBound)));
  Theorem im = topology_implication("concat-image", f, reverse, logic_eq_symmetry(first));
  *traceEq = topology_equal_chain(im, topology_guarded_argument(sets.Union2, revEq, t->trace[0], true));
  return simple;
}

static Theorem compact_arc(Symbol f, Theorem arc) {
  return topology_implication("arc-compact", f, f, arc);
}
static Theorem compact_typed(Symbol trace, Theorem compact) {
  return logic_and_left(fol_rewrite(compact, topology_opened(require_plane_compact(topology_state), trace, trace)));
}
static Theorem arc_interior_change(const Theta *theta, unsigned i) {
  return fol_object_congruence(end_pair(theta, i), set_difference(ctx_lift(theta->trace[i]), context.Bvar0));
}

static Theorem theta_pair_sides(void) {
  const char *deps[] = {"arc-reversed", "reversed-endpoints", "reversed-image", "arc-cycle", "concat-image",
    "jordan-curve", "jordan-common-boundary", "arc-compact", "arc-interior-connected", "arc-interior-nonempty",
    "open-relative", "relative-open-restrict"};
  ThetaScopes scopes;
  theta_scopes(&scopes, deps, sizeof deps / sizeof *deps);
  ThmBody statement = law("theta-pair-sides");
  Symbol g = statement.x, f = fst(X), q = snd(X), r = Y, input = triple(f, q, r);
  Symbol arms = require_theta_arms(topology_state), two = require_two_plane_components(topology_state);
  Theorem raw = fol_rewrite(logic_assume(g), topology_opened(arms, input, input));
  Theta theta = {0};
  read_theta(&theta, f, q, r, raw);
  Symbol curve;
  Theorem traceEq;
  Theorem simple = closed_pair_curve(&theta, &curve, &traceEq);
  Symbol trace = set_union2(theta.trace[0], theta.trace[1]), ambient = outside(trace);
  Symbol sides;
  Theorem actual = choose(topology_implication("jordan-curve", curve, curve, simple), &sides);
  Theorem closures = topology_implication("jordan-common-boundary", curve, sides, conjoin(simple, actual));
  Theorem outEq = fol_object_congruence(traceEq, outside(context.Bvar0));
  Theorem pairFact = rewrite(actual, topology_guarded_argument(two, outEq, sides, false));
  Partition partition = read_partition(ambient, sides, pairFact);
  Theorem interiorEq = arc_interior_change(&theta, 2);
  Theorem connected = topology_implication("arc-interior-connected", r, r, theta.arc[2]);
  connected = rewrite(connected, fol_predicate_congruence(interiorEq, unary(require_plane_connected(topology_state), context.Bvar0)));
  Theorem nonempty = topology_implication("arc-interior-nonempty", r, r, theta.arc[2]);
  nonempty = rewrite(nonempty, fol_predicate_congruence(interiorEq, neg(eq_value(context.Bvar0, boolean.False))));
  Symbol interior = theta.openTrace[2], p = set_nonempty_witness(interior);
  Theorem onThird = member_of_nonempty(interior, nonempty);
  Theorem typed = compact_typed(theta.trace[2], compact_arc(r, theta.arc[2]));
  Theorem subset = third_outside(&theta, 0, 1, 2, typed);
  Theorem inAmbient = sub_at(p, interior, ambient, subset, onThird);
  Theorem cases = partition_cases(&partition, p, inAmbient), branches[2];
  for (unsigned i = 0; i < 2; ++i) {
    unsigned other = 1 - i;
    Region filled = partition.side[i], empty = partition.side[other];
    Symbol h = both(g, set_in(p, filled.set));
    Theorem contains = topology_connected_subset_side(p, interior, ambient, filled.set, empty.set,
        logic_weaken(h, connected), logic_weaken(h, subset), logic_weaken(h, onThird),
        logic_and_right(logic_assume(h)), partition_separation(&partition, i, h));
    contains = rewrite(contains, topology_guarded_argument(sets.Subset, logic_eq_symmetry(logic_weaken(h, interiorEq)), filled.set, false));
    Symbol witness = pair(empty.set, filled.set);
    Theorem cover = !i ? flipped_cover(&partition, h) : logic_weaken(h, partition.cover);
    Theorem disjoint = !i ? flipped_disjoint(&partition, h) : logic_weaken(h, partition.disjoint);
    empty = (Region){empty.set, logic_weaken(h, empty.open), logic_weaken(h, empty.connected), logic_weaken(h, empty.nonempty)};
    filled = (Region){filled.set, logic_weaken(h, filled.open), logic_weaken(h, filled.connected), logic_weaken(h, filled.nonempty)};
    Theorem ordered = make_partition(ambient, witness, empty, filled, disjoint, cover);
    Theorem farClosure = other ? logic_and_right(closures) : logic_and_left(closures);
    farClosure = topology_equal_chain(logic_weaken(h, farClosure),
        topology_guarded_argument(sets.Union2, logic_weaken(h, traceEq), empty.set, true));
    branches[i] = fol_exists_intro(statement.y, witness, three(ordered, contains, farClosure));
  }
  Theorem result = logic_or_cases(cases, branches[0], branches[1]);
  theta_end(&scopes);
  return result;
}

static const unsigned retained[3][2] = {{1, 2}, {0, 2}, {0, 1}};

static Theorem whole_member(const Theta *t, unsigned i, Symbol p, Theorem fact) {
  Symbol a = t->trace[0], b = t->trace[1], c = t->trace[2];
  if (i)
    fact = union_member(p, b, c, i == 2, fact);
  return union_member(p, a, set_union2(b, c), i != 0, fact);
}
static Theorem outside_arm(const Theta *t, unsigned i, Symbol p, Theorem inOutside) {
  Symbol g = get_thm(inOutside)->x, a = t->trace[i], h = both(g, set_in(p, a));
  Theorem off = logic_and_right(fol_rewrite(inOutside, topology_complement_member(p, t->wholeTrace)));
  Theorem hit = whole_member(t, i, p, logic_and_right(logic_assume(h)));
  return topology_negate_after_contradiction(no_member(hit, logic_weaken(h, off)));
}
static Theorem outside_pair(const ThetaPair *d, const Theta *t, Symbol p, Theorem inOutside) {
  unsigned i = d->retained[0], j = d->retained[1];
  Symbol a = t->trace[i], b = t->trace[j];
  Theorem neither = fol_rewrite_reverse(conjoin(outside_arm(t, i, p, inOutside), outside_arm(t, j, p, inOutside)),
                                        bool_not_or(set_in(p, a), set_in(p, b)));
  return fol_rewrite_reverse(neither, proof_diagonal_congruence(boolean.Not, set_union2_membership(p, a, b)));
}
static Theorem outside_endpoints(const Theta *t, unsigned i, Symbol p, Theorem offTrace) {
  Symbol g = get_thm(offTrace)->x, h = both(g, set_in(p, t->endpoints));
  Theorem parts = fol_rewrite(logic_and_right(logic_assume(h)), set_upair_membership(p, t->endpoint[0], t->endpoint[1]));
  Theorem branches[2];
  for (unsigned n = 0; n < 2; ++n) {
    Symbol k = both(h, eq_value(p, t->endpoint[n]));
    Theorem eq = logic_eq_symmetry(logic_and_right(logic_assume(k)));
    Theorem hit = in_point_replace(at_endpoint(t, i, n, k), t->trace[i], eq);
    branches[n] = no_member(hit, logic_weaken(k, offTrace));
  }
  return topology_negate_after_contradiction(logic_or_cases(parts, branches[0], branches[1]));
}
static Theorem outside_third(const Theta *t, unsigned i, const ThetaPair *d, Symbol point,
                             Theorem inAway, Theorem offRetained) {
  Symbol away = d->partition.side[0].set, occupied = d->partition.side[1].set;
  Symbol g = get_thm(inAway)->x, third = t->trace[i], h = both(g, set_in(point, third));
  Theorem offEnds = outside_endpoints(t, d->retained[0], point, logic_weaken(h, offRetained));
  Theorem inOpenTrace = fol_rewrite_reverse(conjoin(logic_and_right(logic_assume(h)), offEnds),
                                           set_difference_membership(point, third, t->endpoints));
  Theorem inOccupied = sub_at(point, t->openTrace[i], occupied, d->containsThird, inOpenTrace);
  Theorem no = set_disjoint_member(away, occupied, point, logic_weaken(h, d->partition.disjoint), logic_weaken(h, inAway));
  return topology_negate_after_contradiction(no_member(inOccupied, no));
}
static Theorem away_in_theta(const Theta *t, const ThetaPair *d, unsigned i) {
  const Partition *ps = &d->partition;
  Symbol away = ps->side[0].set, g = get_thm(ps->cover)->x;
  Symbol p = set_subset_witness(away, t->outside), h = both(g, set_in(p, away));
  Theorem inAway = logic_and_right(logic_assume(h));
  Theorem inside = sub_at(p, away, ps->ambient, partition_subset(ps, 0, g), inAway);
  Theorem point = fol_rewrite(inside, topology_complement_member(p, d->boundary));
  unsigned a = d->retained[0], b = d->retained[1];
  Theorem neither = fol_rewrite(logic_and_right(point), proof_diagonal_congruence(boolean.Not,
                                                set_union2_membership(p, t->trace[a], t->trace[b])));
  neither = fol_rewrite(neither, bool_not_or(set_in(p, t->trace[a]), set_in(p, t->trace[b])));
  Theorem off[3];
  off[a] = logic_and_left(neither);
  off[b] = logic_and_right(neither);
  off[i] = outside_third(t, i, d, p, inAway, off[a]);
  Symbol tail = set_union2(t->trace[1], t->trace[2]);
  Theorem offTail = fol_rewrite_reverse(conjoin(off[1], off[2]), bool_not_or(set_in(p, t->trace[1]), set_in(p, t->trace[2])));
  offTail = fol_rewrite_reverse(offTail, proof_diagonal_congruence(boolean.Not, set_union2_membership(p, t->trace[1], t->trace[2])));
  Theorem offAll = fol_rewrite_reverse(conjoin(off[0], offTail), bool_not_or(set_in(p, t->trace[0]), set_in(p, tail)));
  offAll = fol_rewrite_reverse(offAll, proof_diagonal_congruence(boolean.Not, set_union2_membership(p, t->trace[0], tail)));
  Theorem member = in_complement(p, t->wholeTrace, logic_and_left(point), offAll);
  return set_subset_intro(away, t->outside, logic_curry(member));
}
static ThetaPair choose_away(const Theta *t, unsigned i) {
  ThetaPair d = {.retained = {retained[i][0], retained[i][1]}};
  unsigned j = d.retained[0], k = d.retained[1];
  d.boundary = set_union2(t->trace[j], t->trace[k]);
  Symbol sides;
  Theorem proof = choose(topology_implication("theta-pair-sides", pair(t->arm[j], t->arm[k]), t->arm[i],
      theta_reorder(t, j, k, i)), &sides);
  d.partition = read_partition(outside(d.boundary), sides, logic_and_left(proof));
  Theorem data = logic_and_right(proof);
  d.closure = logic_and_right(data);
  Theorem extent = logic_and_left(data);
  d.containsThird = rewrite(extent, topology_guarded_argument(sets.Subset, arc_interior_change(t, i), d.partition.side[1].set, false));
  d.outside = away_in_theta(t, &d, i);
  return d;
}

static Theorem meet_is_region(Symbol region, Symbol ambient, Symbol boundary, Symbol p,
                              Theorem closedEq, Theorem inClosure, Theorem offBoundary) {
  Theorem joined = in_set_replace(inClosure, p, logic_weaken(get_thm(inClosure)->x, closedEq));
  Theorem cases = fol_rewrite(joined, set_union2_membership(p, region, boundary));
  Symbol atoms[] = {set_in(p, region), set_in(p, boundary)};
  (void)ambient;
  return infer(conjoin(cases, offBoundary), atoms[0], 2, atoms);
}
static Theorem common_open_component(Symbol point, Symbol ambient, Region region, Theorem open,
                                     Theorem sub, Theorem member, Theorem cap) {
  Symbol g = get_thm(member)->x;
  return topology_implication("open-region-path-component", pair(region.set, point), ambient,
      conjoin(open, three(logic_weaken(g, region.open), logic_weaken(g, region.connected),
              three(logic_weaken(g, sub), member, logic_weaken(g, cap)))));
}
static Theorem away_cap_in_theta(const Theta *t, const ThetaPair *d) {
  Symbol a = d->partition.side[0].set, bar = closure(a), h0 = get_thm(d->closure)->x;
  Symbol common = set_intersect2(bar, t->outside), p = set_subset_witness(common, a);
  Symbol h = both(h0, set_in(p, common));
  Theorem data = fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(p, bar, t->outside));
  Theorem off = outside_pair(d, t, p, logic_and_right(data));
  Theorem member = meet_is_region(a, t->outside, d->boundary, p, d->closure, logic_and_left(data), off);
  return set_subset_intro(common, a, logic_curry(member));
}
static Theorem any_outside_pair(const Theta *t, const ThetaPair *d, Symbol point, Theorem inOutside) {
  Theorem typed = logic_and_left(fol_rewrite(inOutside, topology_complement_member(point, t->wholeTrace)));
  return in_complement(point, d->boundary, typed, outside_pair(d, t, point, inOutside));
}
static Theorem outside_pair_subset(const Theta *t, const ThetaPair *d) {
  Symbol q = set_subset_witness(t->outside, d->partition.ambient);
  Symbol h = both(get_thm(d->closure)->x, set_in(q, t->outside));
  Theorem there = any_outside_pair(t, d, q, logic_and_right(logic_assume(h)));
  return set_subset_intro(t->outside, d->partition.ambient, logic_curry(there));
}
static Theorem open_arm_nonempty(const Theta *theta, unsigned i) {
  Theorem exists = topology_implication("arc-interior-nonempty", theta->arm[i], theta->arm[i], theta->arc[i]);
  return rewrite(exists, fol_predicate_congruence(arc_interior_change(theta, i), neg(eq_value(context.Bvar0, boolean.False))));
}
static Theorem trace_cases(const Theta *t, Symbol p, Theorem member) {
  Symbol x = set_in(p, t->trace[0]), tail = set_union2(t->trace[1], t->trace[2]);
  Theorem head = fol_rewrite(member, set_union2_membership(p, t->trace[0], tail));
  return fol_rewrite(head, proof_congruence(boolean.Or, proof_refl(x), set_union2_membership(p, t->trace[1], t->trace[2])));
}
static Theorem finish_three_cases(Theorem cases, const Symbol atoms[3], const Theorem branch[3]) {
  Symbol g = get_thm(cases)->x, tail = both(g, either(atoms[1], atoms[2]));
  Theorem latter[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = both(tail, atoms[i + 1]);
    latter[i] = logic_apply(logic_weaken(h, logic_curry(branch[i + 1])), logic_and_right(logic_assume(h)));
  }
  Theorem other = logic_or_cases(logic_and_right(logic_assume(tail)), latter[0], latter[1]);
  return logic_or_cases(cases, branch[0], other);
}
static Theorem closed_component_cap(const Theta *t, const ThetaPair *d, unsigned i, Symbol region,
                                    Theorem noContact, Theorem cap) {
  Symbol g = get_thm(noContact)->x, exterior = d->partition.ambient, bar = closure(region);
  Symbol common = set_intersect2(bar, exterior), q = set_subset_witness(common, region);
  Symbol h = both(g, set_in(q, common));
  Theorem parts = fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(q, bar, exterior));
  Theorem closedMember = logic_and_left(parts);
  Theorem exteriorPoint = fol_rewrite(logic_and_right(parts), topology_complement_member(q, d->boundary));
  Theorem off = logic_and_right(exteriorPoint);
  unsigned j = d->retained[0], k = d->retained[1];
  Theorem away = fol_rewrite(off, proof_diagonal_congruence(boolean.Not, set_union2_membership(q, t->trace[j], t->trace[k])));
  away = fol_rewrite(away, bool_not_or(set_in(q, t->trace[j]), set_in(q, t->trace[k])));
  Symbol inFull = set_in(q, t->wholeTrace), inRegion = set_in(q, region);
  Symbol yes = both(h, inFull), no = both(h, neg(inFull));
  Theorem cases = trace_cases(t, q, logic_and_right(logic_assume(yes)));
  Symbol atoms[] = {set_in(q, t->trace[0]), set_in(q, t->trace[1]), set_in(q, t->trace[2])};
  Theorem onOmitted = infer(conjoin(cases, logic_weaken(yes, away)), atoms[i], 3, atoms);
  Theorem noEnds = outside_endpoints(t, j, q, logic_weaken(yes, logic_and_left(away)));
  Theorem interior = fol_rewrite_reverse(conjoin(onOmitted, noEnds), set_difference_membership(q, t->trace[i], t->endpoints));
  Theorem cannot = set_disjoint_member(t->openTrace[i], bar, q, logic_weaken(yes, noContact), interior);
  Theorem firstBranch = logic_contradiction(logic_weaken(yes, closedMember), cannot, inRegion);
  Theorem inOutside = in_complement(q, t->wholeTrace, logic_weaken(no, logic_and_left(exteriorPoint)),
                                    logic_and_right(logic_assume(no)));
  Theorem inCap = intersect_member(q, bar, t->outside, logic_weaken(no, closedMember), inOutside);
  Theorem secondBranch = sub_at(q, set_intersect2(bar, t->outside), region, cap, inCap);
  Theorem alternatives = logic_from_truth(h, proof_symm(bool_or_complement(inFull)));
  Theorem result = logic_or_cases(alternatives, firstBranch, secondBranch);
  return set_subset_intro(common, region, logic_curry(result));
}
static Theorem classify_at_omitted(const Theta *t, const ThetaPair *d, unsigned i, Symbol z, Region region,
                                  Theorem root, Theorem self, Theorem sub, Theorem cap, Theorem noContact) {
  Symbol g = get_thm(root)->x, ambient = d->partition.ambient;
  Symbol away = d->partition.side[0].set, occupied = d->partition.side[1].set;
  Theorem local = any_outside_pair(t, d, z, root);
  Theorem ambientOpen = partition_open(&d->partition, g);
  Theorem larger = topology_subset_chain(region.set, t->outside, ambient, sub, logic_weaken(g, outside_pair_subset(t, d)));
  Theorem upper = closed_component_cap(t, d, i, region.set, noContact, cap);
  Theorem whole = common_open_component(z, ambient, region, ambientOpen, larger, self, upper);
  Theorem cases = partition_cases(&d->partition, z, local);
  Symbol h = both(g, set_in(z, occupied));
  Theorem inSecond = logic_and_right(logic_assume(h));
  Theorem eq = partition_component(&d->partition, 1, z, inSecond);
  eq = topology_equal_chain(logic_eq_symmetry(eq), logic_weaken(h, whole));
  Symbol interior = t->openTrace[i], p = set_nonempty_witness(interior);
  Theorem there = logic_weaken(h, member_of_nonempty(interior, open_arm_nonempty(t, i)));
  Theorem inOccupied = sub_at(p, interior, occupied, d->containsThird, there);
  Theorem inRegion = in_set_replace(inOccupied, p, eq);
  Theorem onOldTrace = sub_at(p, region.set, t->outside, sub, inRegion);
  Theorem off = outside_arm(t, i, p, onOldTrace);
  Theorem meets = logic_and_left(fol_rewrite(there, set_difference_membership(p, t->trace[i], t->endpoints)));
  Theorem impossible = logic_contradiction(meets, off, set_in(z, away));
  return logic_or_cases(cases, logic_and_right(logic_assume(both(g, set_in(z, away)))), impossible);
}

static Theorem theta_cover_at(const Theta *t, const ThetaPair d[3], Symbol z, Theorem exterior, Theorem outsideOpen) {
  Symbol g = get_thm(exterior)->x, component = term(require_path_component(topology_state), z, t->outside);
  Symbol clos = closure(component), c = require_complex_set(topology_state), s[3];
  for (unsigned i = 0; i < 3; ++i)
    s[i] = d[i].partition.side[0].set;
  Theorem typed = open_typed(t->outside, outsideOpen);
  Theorem zTyped = sub_at(z, t->outside, c, typed, exterior);
  Theorem self = topology_implication("path-component-self", z, t->outside, conjoin(zTyped, exterior));
  Theorem sub = logic_from_truth(g, topology_truth("path-component-subset", z, t->outside));
  Theorem cap = topology_implication("path-component-relative-closure", z, t->outside, conjoin(outsideOpen, exterior));
  Region region = {component, topology_implication("path-component-open", z, t->outside, outsideOpen),
                             topology_implication("path-component-connected", z, t->outside, typed), 0};
  Theorem top = conjoin(three(t->arc[0], t->arc[1], t->arc[2]), conjoin(t->apart,
      conjoin(conjoin(t->ends[1][0], t->ends[1][1]), conjoin(conjoin(t->ends[2][0], t->ends[2][1]),
         conjoin(three(t->contact[0][1], t->contact[0][2], t->contact[1][2]), exterior)))));
  Symbol tripleArms = triple(t->arm[0], t->arm[1], t->arm[2]);
  Theorem miss = topology_implication("theta-component-misses-arm", tripleArms, z, top);
  Symbol atoms[3];
  for (unsigned i = 0; i < 3; ++i)
    atoms[i] = set_disjoint(t->openTrace[i], clos);
  miss = topology_matched(miss, either(atoms[0], either(atoms[1], atoms[2])));
  Theorem branches[3];
  for (unsigned i = 0; i < 3; ++i) {
    Symbol h = both(g, atoms[i]);
    Theorem located = classify_at_omitted(t, &d[i], i, z, region, logic_weaken(h, exterior),
        logic_weaken(h, self), logic_weaken(h, sub), logic_weaken(h, cap), logic_and_right(logic_assume(h)));
    if (i)
      located = union_member(z, s[1], s[2], i == 2, located);
    branches[i] = union_member(z, s[0], set_union2(s[1], s[2]), i != 0, located);
  }
  return finish_three_cases(miss, atoms, branches);
}
static Theorem disjoint_from_same_component(const Theta *t, const ThetaPair d[3], const Theorem caps[3],
                                            unsigned i, unsigned j, Theorem open) {
  Symbol a = d[i].partition.side[0].set, b = d[j].partition.side[0].set, g = get_thm(open)->x;
  Theorem disjoint = set_disjoint_definition(a, b);
  Symbol all = get_thm(disjoint)->f, z = fol_witness(all, false);
  ThmBody local = topology_application(get_thm(fol_evaluate(z, fol_body(all, false)))->f, boolean.Impl);
  Symbol h = both(g, local.x), k = both(h, set_in(z, b));
  Theorem inA = topology_matched(logic_extract(k, local.x), set_in(z, a)), inB = logic_and_right(logic_assume(k));
  Theorem aIs = common_open_component(z, t->outside, d[i].partition.side[0], logic_weaken(k, open), d[i].outside, inA, caps[i]);
  Theorem bIs = common_open_component(z, t->outside, d[j].partition.side[0], logic_weaken(k, open), d[j].outside, inB, caps[j]);
  Theorem eq = topology_equal_chain(logic_eq_symmetry(bIs), aIs);
  Symbol openArm = t->openTrace[i], p = set_nonempty_witness(openArm);
  Theorem pIn = logic_weaken(k, member_of_nonempty(openArm, open_arm_nonempty(t, i)));
  Theorem pOn = logic_and_left(fol_rewrite(pIn, set_difference_membership(p, t->trace[i], t->endpoints)));
  bool second = d[j].retained[1] == i;
  Theorem pOnB = union_member(p, t->trace[d[j].retained[0]], t->trace[d[j].retained[1]], second, pOn);
  Theorem closeB = in_set_replace(union_member(p, b, d[j].boundary, true, pOnB), p,
                                logic_eq_symmetry(logic_weaken(k, d[j].closure)));
  Theorem closeA = in_set_replace(closeB, p, fol_object_congruence(eq, closure(context.Bvar0)));
  Theorem pOffA = sub_at(p, openArm, d[i].partition.ambient,
      third_outside(t, d[i].retained[0], d[i].retained[1], i,
           compact_typed(t->trace[i], compact_arc(t->arm[i], t->arc[i]))), pIn);
  Theorem offBoundary = logic_and_right(fol_rewrite(pOffA, topology_complement_member(p, d[i].boundary)));
  Theorem inWrong = meet_is_region(a, d[i].partition.ambient, d[i].boundary, p, d[i].closure, closeA, offBoundary);
  Theorem outsideAll = sub_at(p, a, t->outside, d[i].outside, inWrong);
  Theorem absent = outside_arm(t, i, p, outsideAll);
  Theorem no = topology_negate_after_contradiction(no_member(pOn, absent));
  Theorem every = fol_all_intro(all, logic_curry(topology_matched(no, local.y)));
  return fol_rewrite_reverse(every, disjoint);
}
static Theorem make_three_partition(Symbol ambient, Symbol witness, const Region side[3],
                                    Theorem disjoint, Theorem cover) {
  Theorem raw = conjoin(three(side[0].open, side[1].open, side[2].open),
      conjoin(three(side[0].connected, side[1].connected, side[2].connected),
        three(three(side[0].nonempty, side[1].nonempty, side[2].nonempty), disjoint, cover)));
  return fol_rewrite_reverse(raw, topology_opened(require_three_plane_components(topology_state), ambient, witness));
}
static Theorem theta_component_classification(void) {
  const char *deps[] = {"theta-pair-sides", "theta-component-misses-arm", "open-region-path-component",
    "path-component-relative-closure", "path-component-subset", "path-component-open", "path-component-connected",
    "path-component-self", "connected-subset-component", "curve-endpoints", "arc-interior-nonempty", "arc-compact",
    "compact-union", "compact-closed", "open-union", "open-relative", "relative-open-restrict"};
  ThetaScopes scopes;
  theta_scopes(&scopes, deps, sizeof deps / sizeof *deps);
  ThmBody statement = law("theta-component-classification");
  Symbol g = statement.x, arms = require_theta_arms(topology_state);
  Theta theta = {0};
  read_theta(&theta, fst(X), fst(snd(X)), snd(snd(X)), fol_rewrite(logic_assume(g), topology_opened(arms, X, X)));
  ThetaPair pairs[3];
  Region side[3];
  Theorem compact[3], caps[3];
  for (unsigned i = 0; i < 3; ++i) {
    pairs[i] = choose_away(&theta, i);
    side[i] = pairs[i].partition.side[0];
    compact[i] = compact_arc(theta.arm[i], theta.arc[i]);
    caps[i] = away_cap_in_theta(&theta, &pairs[i]);
  }
  Symbol tail = set_union2(theta.trace[1], theta.trace[2]);
  Theorem rest = compact_union(theta.trace[1], theta.trace[2], compact[1], compact[2]);
  Theorem open = closed_outside(theta.wholeTrace, compact_union(theta.trace[0], tail, compact[0], rest));
  Theorem disjoint[3];
  disjoint[0] = disjoint_from_same_component(&theta, pairs, caps, 0, 1, open);
  disjoint[1] = disjoint_from_same_component(&theta, pairs, caps, 0, 2, open);
  disjoint[2] = disjoint_from_same_component(&theta, pairs, caps, 1, 2, open);
  Symbol s0 = side[0].set, s1 = side[1].set, s2 = side[2].set;
  Symbol tailSets = set_union2(s1, s2), unionSets = set_union2(s0, tailSets);
  Theorem tailSubset = bool_implication_transitive(conjoin(pairs[1].outside, pairs[2].outside),
                                                   set_union_subset(s1, s2, theta.outside));
  Theorem unionSubset = bool_implication_transitive(conjoin(pairs[0].outside, tailSubset),
                                                   set_union_subset(s0, tailSets, theta.outside));
  Symbol z = set_subset_witness(theta.outside, unionSets), h = both(g, set_in(z, theta.outside));
  Theta local = theta;
  for (unsigned i = 0; i < 3; ++i) {
    local.arc[i] = logic_weaken(h, theta.arc[i]);
    for (unsigned j = 0; j < 2; ++j)
      local.ends[i][j] = logic_weaken(h, theta.ends[i][j]);
    for (unsigned j = i + 1; j < 3; ++j)
      local.contact[i][j] = logic_weaken(h, theta.contact[i][j]);
  }
  local.apart = logic_weaken(h, theta.apart);
  Theorem atPoint = theta_cover_at(&local, pairs, z, logic_and_right(logic_assume(h)), logic_weaken(h, open));
  Theorem covers = set_subset_intro(theta.outside, unionSets, logic_curry(atPoint));
  Theorem cover = fol_rewrite(conjoin(unionSubset, covers), set_extensionality(unionSets, theta.outside));
  Symbol witness = triple(s0, s1, s2);
  Theorem result = make_three_partition(theta.outside, witness, side, three(disjoint[0], disjoint[1], disjoint[2]), cover);
  result = fol_exists_intro(statement.y, witness, conjoin(result, three(pairs[0].closure, pairs[1].closure, pairs[2].closure)));
  theta_end(&scopes);
  return result;
}

static Theorem any_endpoint_member(Symbol p, Symbol a, Symbol b, Symbol set,
                                   Theorem inPair, Theorem inA, Theorem inB) {
  Symbol g = get_thm(inPair)->x;
  Theorem cases = fol_rewrite(inPair, set_upair_membership(p, a, b));
  Symbol first = both(g, eq_value(p, a)), last = both(g, eq_value(p, b));
  Theorem left = in_point_replace(logic_weaken(first, inA), set, logic_eq_symmetry(logic_and_right(logic_assume(first))));
  Theorem right = in_point_replace(logic_weaken(last, inB), set, logic_eq_symmetry(logic_and_right(logic_assume(last))));
  return logic_or_cases(cases, left, right);
}
static Theorem endpoint_arc_member(Symbol f, unsigned end, Symbol point, Theorem equality) {
  Symbol g = get_thm(equality)->x;
  Theorem members = logic_from_truth(g, topology_truth("curve-endpoints", f, f));
  Theorem pointMember = topology_matched(end ? logic_and_right(members) : logic_and_left(members), set_in(at(f, end), image(f)));
  return topology_matched(in_point_replace(pointMember, image(f), equality), set_in(point, image(f)));
}
static Theorem restrict_contact(Symbol j, Symbol p, Symbol f, Symbol a, Symbol b, Theorem sub,
                               Theorem originalContact, const Theorem endsF[2], const Theorem endsP[2]) {
  Symbol ends = set_upair(a, b), inter = set_intersect2(f, p), g = get_thm(sub)->x;
  Symbol q = set_subset_witness(inter, ends), h = both(g, set_in(q, inter));
  Theorem data = fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(q, f, p));
  Theorem onJ = sub_at(q, f, j, sub, logic_and_left(data));
  Theorem common = intersect_member(q, j, p, onJ, logic_and_right(data));
  Theorem member = in_set_replace(common, q, logic_weaken(h, originalContact));
  Theorem upper = set_subset_intro(inter, ends, logic_curry(topology_matched(member, set_in(q, ends))));
  q = set_subset_witness(ends, inter);
  h = both(g, set_in(q, ends));
  Theorem witness = logic_and_right(logic_assume(h));
  Theorem onF = any_endpoint_member(q, a, b, f, witness, endsF[0], endsF[1]);
  Theorem onP = any_endpoint_member(q, a, b, p, witness, endsP[0], endsP[1]);
  Theorem lower = set_subset_intro(ends, inter, logic_curry(intersect_member(q, f, p, onF, onP)));
  return fol_rewrite(conjoin(upper, lower), set_extensionality(inter, ends));
}

static Theorem contacts_with_boundary(Symbol f, Symbol p, Symbol a, Symbol b, Theorem contact,
                                      Theorem members[2]) {
  Symbol j = image(f), cut = image(p), g = get_thm(contact)->x;
  const Symbol points[] = {a, b};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol q = points[i];
    Theorem same = eq_under(g, q), inEnds = logic_or_intro(same, eq_value(q, points[1 - i]), i != 0);
    inEnds = fol_rewrite_reverse(inEnds, set_upair_membership(q, a, b));
    Theorem inBoth = in_set_replace(inEnds, q, logic_eq_symmetry(contact));
    members[i] = logic_and_left(fol_rewrite(inBoth, set_intersection_membership(q, j, cut)));
  }
  return conjoin(members[0], members[1]);
}

static Theorem cut_theta(Symbol j, Symbol p, Symbol ab, Theorem decomposition, Theorem cutEndpoints,
                         Theorem arc, Theorem exactContact, Theorem distinct, Theorem *unionEq) {
  Symbol a = at(p, 0), b = at(p, 1), A = fst(ab), B = snd(ab), revB = unary(require_reversed_curve(topology_state), B);
  Symbol g = get_thm(arc)->x, aTrace = image(A), bTrace = image(B), rTrace = image(revB), pTrace = image(p);
  Theorem opened = fol_rewrite(decomposition, topology_opened(require_arc_decomposition(topology_state), j, ab));
  Theorem arcs = logic_and_left(opened), rest = logic_and_right(opened), bEnds = logic_and_left(rest);
  Theorem aEnds[] = {logic_and_left(cutEndpoints), logic_and_right(cutEndpoints)};
  Theorem orientation = logic_from_truth(g, topology_truth("reversed-endpoints", B, B));
  Theorem starts = topology_equal_chain(logic_and_left(orientation), topology_equal_chain(logic_and_right(bEnds), aEnds[0]));
  Theorem stops = topology_equal_chain(logic_and_right(orientation), topology_equal_chain(logic_and_left(bEnds), aEnds[1]));
  Theorem rEq = logic_from_truth(g, topology_truth("reversed-image", B, B));
  Theorem reversedArc = topology_implication("arc-reversed", B, B, logic_and_right(arcs));
  Theorem tracesEq = logic_and_left(logic_and_right(rest));
  Theorem abSeen = logic_and_right(logic_and_right(rest));
  Theorem eqEnds = fol_object_congruence(logic_eq_congruence(boolean.Pair, aEnds[0], aEnds[1]),
                                        set_upair(fst(context.Bvar0), snd(context.Bvar0)));
  Theorem abContact = topology_equal_chain(topology_guarded_argument(require_intersection(topology_state), rEq, aTrace, true),
                                           topology_equal_chain(abSeen, eqEnds));
  Theorem bound[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol boundary = i ? bTrace : aTrace;
    bound[i] = rewrite(in_union_bound(aTrace, bTrace, i != 0, g), topology_guarded_argument(sets.Subset, tracesEq, boundary, true));
  }
  bound[1] = rewrite(bound[1], topology_guarded_argument(sets.Subset, logic_eq_symmetry(rEq), j, false));
  Theorem endP[] = {endpoint_arc_member(p, 0, a, eq_under(g, a)), endpoint_arc_member(p, 1, b, eq_under(g, b))};
  Theorem endA[] = {endpoint_arc_member(A, 0, a, aEnds[0]), endpoint_arc_member(A, 1, b, aEnds[1])};
  Theorem endB[] = {endpoint_arc_member(revB, 0, a, starts), endpoint_arc_member(revB, 1, b, stops)};
  Theorem ap = restrict_contact(j, pTrace, aTrace, a, b, bound[0], exactContact, endA, endP);
  Theorem bp = restrict_contact(j, pTrace, rTrace, a, b, bound[1], exactContact, endB, endP);
  Theorem guard = logic_eq_congruence(boolean.Pair, logic_eq_symmetry(aEnds[0]), logic_eq_symmetry(aEnds[1]));
  distinct = rewrite(distinct, fol_predicate_congruence(guard, neg(eq_value(fst(context.Bvar0), snd(context.Bvar0)))));
  abContact = topology_equal_chain(abContact, logic_eq_symmetry(eqEnds));
  ap = topology_equal_chain(ap, logic_eq_symmetry(eqEnds));
  bp = topology_equal_chain(bp, logic_eq_symmetry(eqEnds));
  Theorem first = topology_equal_chain(starts, logic_eq_symmetry(aEnds[0]));
  Theorem last = topology_equal_chain(stops, logic_eq_symmetry(aEnds[1]));
  Theorem raw = conjoin(three(logic_and_left(arcs), reversedArc, arc), conjoin(distinct,
      three(conjoin(first, last), conjoin(logic_eq_symmetry(aEnds[0]), logic_eq_symmetry(aEnds[1])), three(abContact, ap, bp))));
  Symbol means = triple(A, revB, p);
  *unionEq = topology_equal_chain(topology_guarded_argument(sets.Union2, rEq, aTrace, true), tracesEq);
  return fol_rewrite_reverse(raw, topology_opened(require_theta_arms(topology_state), means, means));
}

static void read_three_partition(Symbol ambient, Symbol witness, Theorem facts, Region out[3],
                                 Theorem disjoint[3], Theorem *cover) {
  Theorem raw = fol_rewrite(facts, topology_opened(require_three_plane_components(topology_state), ambient, witness));
  Theorem opens = logic_and_left(raw), tail = logic_and_right(raw), connected = logic_and_left(tail);
  tail = logic_and_right(tail);
  Theorem nonempty = logic_and_left(tail);
  tail = logic_and_right(tail);
  Theorem sep = logic_and_left(tail);
  const Symbol sets[] = {fst(witness), fst(snd(witness)), snd(snd(witness))};
  for (unsigned i = 0; i < 3; ++i) {
    out[i] = (Region){sets[i], i == 2 ? opens : logic_and_left(opens),
                               i == 2 ? connected : logic_and_left(connected),
                               i == 2 ? nonempty : logic_and_left(nonempty)};
    disjoint[i] = i == 2 ? sep : logic_and_left(sep);
    if (i < 2) {
      opens = logic_and_right(opens);
      connected = logic_and_right(connected);
      nonempty = logic_and_right(nonempty);
      sep = logic_and_right(sep);
    }
  }
  *cover = logic_and_right(tail);
}
/* The region opposite the crosscut is a whole side of the original Jordan
 * curve. It cannot equal the side containing the nonempty open crosscut. */
static Theorem identify_away(const Partition *original, Region away, Symbol j, Symbol p,
                             Symbol total, Theorem inTotal, Theorem closedEq, Theorem openP,
                             Theorem nonemptyP, Symbol openTrace, Symbol endpoints) {
  Symbol g = get_thm(inTotal)->x, mark = set_nonempty_witness(away.set);
  Symbol ambient = original->ambient, a = original->side[0].set, b = original->side[1].set;
  Theorem monotone = topology_implication("plane-complement-antitone", j, set_union2(j, p), in_union_bound(j, p, false, g));
  Theorem sub = topology_subset_chain(away.set, total, ambient, inTotal, monotone);
  Theorem markIn = member_of_nonempty(away.set, away.nonempty);
  Theorem markSide = sub_at(mark, away.set, ambient, sub, markIn);
  Symbol bar = closure(away.set), meet = set_intersect2(bar, ambient), q = set_subset_witness(meet, away.set);
  Symbol h = both(g, set_in(q, meet));
  Theorem near = fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(q, bar, ambient));
  Theorem off = logic_and_right(fol_rewrite(logic_and_right(near), topology_complement_member(q, j)));
  Theorem inRegion = meet_is_region(away.set, ambient, j, q, closedEq, logic_and_left(near), off);
  Theorem cap = set_subset_intro(meet, away.set, logic_curry(inRegion));
  Theorem whole = common_open_component(mark, ambient, away, partition_open(original, g), sub, markIn, cap);
  Theorem cases = partition_cases(original, mark, markSide), branches[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol side = original->side[i].set, k = both(g, set_in(mark, side));
    Theorem identified = partition_component(original, i, mark, logic_and_right(logic_assume(k)));
    Theorem eq = topology_equal_chain(logic_eq_symmetry(logic_weaken(k, whole)), identified);
    if (i) {
      branches[i] = eq;
    } else {
      Symbol chosen = set_nonempty_witness(openTrace);
      Theorem onOpen = logic_weaken(k, member_of_nonempty(openTrace, nonemptyP));
      Theorem pMember = sub_at(chosen, openTrace, p,
          logic_from_truth(k, set_difference_subset(p, endpoints)), onOpen);
      Theorem insideA = sub_at(chosen, openTrace, a, openP, onOpen);
      Theorem insideAway = in_set_replace(insideA, chosen, logic_eq_symmetry(eq));
      Theorem exterior = sub_at(chosen, away.set, total, inTotal, insideAway);
      Theorem offTotal = logic_and_right(fol_rewrite(exterior, topology_complement_member(chosen, set_union2(j, p))));
      Theorem hit = union_member(chosen, j, p, true, pMember);
      branches[i] = logic_contradiction(hit, offTotal, eq_value(away.set, b));
    }
  }
  return logic_or_cases(cases, branches[0], branches[1]);
}

static Theorem new_ambient(const Partition *original, Symbol j, Symbol p, Symbol z, Theorem inU, Theorem offP) {
  Symbol u = original->side[0].set, g = get_thm(inU)->x;
  Theorem old = sub_at(z, u, original->ambient, partition_subset(original, 0, g), inU);
  Theorem typed = fol_rewrite(old, topology_complement_member(z, j));
  Theorem off = fol_rewrite_reverse(conjoin(logic_and_right(typed), offP), bool_not_or(set_in(z, j), set_in(z, p)));
  off = fol_rewrite_reverse(off, proof_diagonal_congruence(boolean.Not, set_union2_membership(z, j, p)));
  return in_complement(z, set_union2(j, p), logic_and_left(typed), off);
}
static Theorem cut_side_cover(const Partition *old, const Region part[3], Symbol j, Symbol p,
                              Theorem aOffV, Theorem bOffV, Theorem cover) {
  Symbol g = get_thm(cover)->x, u = old->side[0].set, v = old->side[1].set;
  Symbol a = part[0].set, b = part[1].set;
  Symbol two = set_union2(a, b), remaining = set_difference(u, p), whole = set_union2(j, p);
  Symbol z = set_subset_witness(two, remaining), h = both(g, set_in(z, two));
  Theorem all = bool_implication_transitive(conjoin(aOffV, bOffV), set_disjoint_union(a, b, v));
  Theorem member = logic_and_right(logic_assume(h));
  Theorem offV = set_disjoint_member(two, v, z, logic_weaken(h, all), member);
  Theorem outside = in_set_replace(union_member(z, two, v, false, member), z, logic_weaken(h, cover));
  Theorem point = fol_rewrite(outside, topology_complement_member(z, whole));
  Theorem neither = fol_rewrite(logic_and_right(point), proof_diagonal_congruence(boolean.Not, set_union2_membership(z, j, p)));
  neither = fol_rewrite(neither, bool_not_or(set_in(z, j), set_in(z, p)));
  Theorem oldOutside = in_complement(z, j, logic_and_left(point), logic_and_left(neither));
  Theorem inU = infer(conjoin(partition_cases(old, z, oldOutside), offV), set_in(z, u), 2,
                      (Symbol[]){set_in(z, u), set_in(z, v)});
  Theorem inCutSide = fol_rewrite_reverse(conjoin(inU, logic_and_right(neither)), set_difference_membership(z, u, p));
  Theorem first = set_subset_intro(two, remaining, logic_curry(inCutSide));
  z = set_subset_witness(remaining, two);
  h = both(g, set_in(z, remaining));
  Theorem local = fol_rewrite(logic_and_right(logic_assume(h)), set_difference_membership(z, u, p));
  Theorem exterior = new_ambient(old, j, p, z, logic_and_left(local), logic_and_right(local));
  Theorem choices = in_set_replace(exterior, z, logic_eq_symmetry(logic_weaken(h, cover)));
  choices = fol_rewrite(choices, set_union2_membership(z, two, v));
  offV = set_disjoint_member(u, v, z, logic_weaken(h, old->disjoint), logic_and_left(local));
  Theorem inEither = infer(conjoin(choices, offV), set_in(z, two), 2, (Symbol[]){set_in(z, two), set_in(z, v)});
  Theorem second = set_subset_intro(remaining, two, logic_curry(inEither));
  return fol_rewrite(conjoin(first, second), set_extensionality(two, remaining));
}
typedef struct { Symbol children; Theorem two, whole, boundaries; } CrosscutRegions;

static CrosscutRegions classify_crosscut(const Partition *old, Symbol j, Symbol p, Symbol ab, Theorem decomp,
                                         Theorem ends, Theorem arc, Theorem contact, Theorem openP, Theorem distinct) {
  Symbol g = get_thm(arc)->x, pTrace = image(p);
  Symbol a = at(p, 0), b = at(p, 1), endpoints = set_upair(a, b), interior = set_difference(pTrace, endpoints);
  Symbol allOutside = outside(set_union2(j, pTrace));
  Theorem boundaryEq;
  Theorem theta = cut_theta(j, p, ab, decomp, ends, arc, contact, distinct, &boundaryEq);
  Symbol A = fst(ab), B = snd(ab), revB = unary(require_reversed_curve(topology_state), B);
  Symbol thetaInput = triple(A, revB, p), q = image(A), r = image(revB);
  Symbol thetaOutside = outside(set_union2(q, set_union2(r, pTrace))), selected;
  Theorem classification = choose(topology_implication("theta-component-classification", thetaInput, Y, theta), &selected);
  Region labels[3];
  Theorem separations[3], cover;
  read_three_partition(thetaOutside, selected, logic_and_left(classification), labels, separations, &cover);
  Theorem closures = logic_and_right(classification);
  Theorem clA = logic_and_left(logic_and_right(closures));
  Theorem clB = logic_and_left(closures), clAway = logic_and_right(logic_and_right(closures));
  Theorem reversedTrace = logic_from_truth(g, topology_truth("reversed-image", B, B));
  clB = topology_equal_chain(clB, topology_guarded_argument(sets.Union2,
      topology_guarded_argument(sets.Union2, reversedTrace, pTrace, false), labels[0].set, true));
  clAway = topology_equal_chain(clAway, topology_guarded_argument(sets.Union2, boundaryEq, labels[2].set, true));
  Theorem assoc = topology_exact_under(g, set_lattice_associative(true, q, r, pTrace));
  Theorem unionEq = topology_equal_chain(logic_eq_symmetry(assoc), topology_guarded_argument(sets.Union2, boundaryEq, pTrace, false));
  Theorem outsideEq = fol_object_congruence(unionEq, outside(context.Bvar0));
  Theorem coverTotal = topology_equal_chain(cover, outsideEq);
  Symbol c0 = labels[0].set, c1 = labels[1].set, c2 = labels[2].set, v = old->side[1].set;
  Symbol c12 = set_union2(c1, c2);
  Theorem tailSubset = in_union_bound(c0, c12, true, g);
  tailSubset = rewrite(tailSubset, topology_guarded_argument(sets.Subset, coverTotal, c12, true));
  Theorem awayIn = topology_subset_chain(c2, c12, allOutside, in_union_bound(c1, c2, true, g), tailSubset);
  Theorem nonemptyP = topology_implication("arc-interior-nonempty", p, p, arc);
  Theorem awayEq = identify_away(old, labels[2], j, pTrace, allOutside, awayIn, clAway, openP, nonemptyP, interior, endpoints);
  Theorem aOffV = rewrite(separations[2], topology_guarded_argument(sets.Disjoint, awayEq, c1, true));
  Theorem bOffV = rewrite(separations[1], topology_guarded_argument(sets.Disjoint, awayEq, c0, true));
  Theorem bothApart = fol_rewrite(separations[0], set_disjoint_symmetric(c0, c1));
  Theorem flip = topology_exact_under(g, set_lattice_commutative(true, c1, c0));
  Theorem move = topology_equal_chain(topology_guarded_argument(sets.Union2, flip, v, false),
      topology_guarded_argument(sets.Union2, logic_eq_symmetry(awayEq), set_union2(c0, c1), true));
  Theorem fold = topology_exact_under(g, set_lattice_associative(true, c0, c1, c2));
  Theorem ordered = topology_equal_chain(move, topology_equal_chain(fold, coverTotal));
  Region orderedLabels[3] = {labels[1], labels[0], old->side[1]};
  Theorem innerCover = cut_side_cover(old, orderedLabels, j, pTrace, aOffV, bOffV, ordered);
  Symbol children = pair(c1, c0), remaining = set_difference(old->side[0].set, pTrace);
  Theorem inner = make_partition(remaining, children, labels[1], labels[0], bothApart, innerCover);
  Theorem orderedRight = topology_equal_chain(topology_exact_under(g,
      proof_symm(set_lattice_associative(true, c1, c0, v))), ordered);
  Theorem whole = make_three_partition(allOutside, triple(c1, c0, v), orderedLabels, three(bothApart, aOffV, bOffV), orderedRight);
  return (CrosscutRegions){children,inner,whole,conjoin(clA,clB)};
}

static Theorem jordan_crosscut_with_arcs(bool supplied) {
  const char *deps[] = {"theta-component-classification", "arc-endpoints-distinct",
    "arc-reversed", "reversed-image", "reversed-endpoints", "curve-endpoints", "open-region-path-component",
    "plane-complement-antitone", "arc-interior-nonempty", "open-union", "open-relative", "relative-open-restrict",
    "path-component-self", "path-component-connected", "path-component-subset", "connected-subset-component"};
  if (!supplied)
    require_topology_theorem(topology_state,jordan_challenge("closed-curve-cut-points"));
  ThetaScopes scopes;
  theta_scopes(&scopes,deps,sizeof deps / sizeof *deps);
  ThmBody statement = law(supplied ? "jordan-crosscut-with-boundary-arcs" : "jordan-crosscut");
  Symbol input = supplied ? fst(X) : X, f = fst(input), p = snd(input), j = image(f);
  Theorem given = logic_assume(statement.x), main = supplied ? logic_and_left(given) : given;
  Theorem simple = logic_and_left(main), data = logic_and_right(main);
  Partition old = read_partition(outside(j),Y,logic_and_left(data));
  Theorem cut = logic_and_right(data), arc = logic_and_left(cut), constraint = logic_and_right(cut);
  Theorem contact = logic_and_left(constraint), openP = logic_and_right(constraint);
  Theorem distinct = topology_implication("arc-endpoints-distinct",p,p,arc);
  Symbol ab;
  Theorem cutBoundary;
  if (supplied) {
    ab = snd(X);
    cutBoundary = logic_and_right(given);
  } else {
    Symbol a = at(p,0), b = at(p,1);
    Theorem marks[2];
    Theorem endpoints = contacts_with_boundary(f,p,a,b,contact,marks);
    cutBoundary = choose(topology_implication("closed-curve-cut-points",f,pair(a,b),
        conjoin(simple,conjoin(endpoints,distinct))),&ab);
  }
  Theorem decomp = logic_and_left(cutBoundary), ends = logic_and_right(cutBoundary);
  CrosscutRegions children = classify_crosscut(&old,j,p,ab,decomp,ends,arc,contact,openP,distinct);
  Theorem found = conjoin(children.two,conjoin(children.whole,children.boundaries));
  Symbol witness = supplied ? children.children : pair(ab,children.children);
  if (!supplied)
    found = conjoin(decomp,conjoin(ends,found));
  Theorem result = fol_exists_intro(statement.y,witness,found);
  theta_end(&scopes);
  return result;
}

static Theorem jordan_crosscut(void) { return jordan_crosscut_with_arcs(false); }
static Theorem jordan_crosscut_with_boundary_arcs(void) { return jordan_crosscut_with_arcs(true); }

#include "supplied-arcs-cover.inc"
#include "drawn-face-crosscut.inc"

TopologyDerivation topology_theta_regions_derivation(const char *name) {
  if (!strcmp(name, "theta-pair-sides"))
    return theta_pair_sides;
  if (!strcmp(name, "theta-component-classification"))
    return theta_component_classification;
  if (!strcmp(name, "jordan-crosscut"))
    return jordan_crosscut;
  if (!strcmp(name, "jordan-crosscut-with-boundary-arcs"))
    return jordan_crosscut_with_boundary_arcs;
  if (!strcmp(name, "covering-arcs-decompose-jordan"))
    return covering_arcs_decompose_jordan;
  if (!strcmp(name, "jordan-region-side"))
    return jordan_region_side;
  if (!strcmp(name, "drawn-face-crosscut"))
    return drawn_face_crosscut;
  if (!strcmp(name, "drawn-face-crosscut-with-boundary-arcs"))
    return drawn_face_crosscut_with_boundary_arcs;
  return NULL;
}
