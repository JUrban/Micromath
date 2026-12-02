#include "embedding-assembly.h"
#include "subarc-internal.h"
#include "definitions/jordan/embeddings.h"
#include "definitions/jordan/first-contact.h"
#include "definitions/jordan/star-surgery.h"
#include "definitions/jordan/subarcs.h"
#include "definitions/lists.h"

typedef struct {
  Symbol z, trace, outside, component, closure, endpoints;
  Symbol arm[3], image[3], interior[3];
  Theorem arc[3], ends[3][2], pairContact[3][3], compact[3];
  Theorem onArm[2][3], closedTrace, planeTrace, startOutside;
  Theorem componentSubset, componentConnected, componentStart;
  Symbol incoming[3];
  Theorem incomingArc[3], incomingStart[3], incomingContact[3];
  Theorem leafOn[3], leafOff[3][3];
  Theorem spokeContact[3], starContact[3], splitContact[3];
  Theorem halfImage[6], halfSubset[6], halfOmit[6];
  K33Assembly drawing;
} Theta;

static Symbol pair(Symbol a, Symbol b) { return term(boolean.Pair, a, b); }
static Symbol both(Symbol a, Symbol b) { return term(boolean.And, a, b); }
static Symbol neg(Symbol p) { return unary(boolean.Not, p); }
static Symbol fst(Symbol p) { return unary(boolean.P0, p); }
static Symbol snd(Symbol p) { return unary(boolean.P1, p); }
static Symbol trace(Symbol f) { return unary(require_curve_image(topology_state), f); }
static Symbol outside(Symbol s) { return unary(require_plane_complement(topology_state), s); }
static Symbol at(Symbol f, Symbol t) { return term(require_graph_apply(topology_state), f, t); }
static Theorem conjoin(Theorem p, Theorem q) { return bool_implications_conjoin(p, q); }
static Theorem rewrite(Theorem fact, Theorem equality) {
  return fol_eq_rewrite_bounded(fact, equality, NULL);
}
static Theorem point_replace(Theorem member, Theorem equality, Symbol set) {
  return rewrite(member, topology_guarded_argument(sets.In, equality, set, false));
}
static Theorem set_replace(Theorem member, Theorem equality, Symbol point) {
  return rewrite(member, topology_guarded_argument(sets.In, equality, point, true));
}
static Theorem refute(Theorem yes, Theorem no) {
  return logic_contradiction(yes, topology_matched(no, neg(get_thm(yes)->y)), boolean.False);
}
static Theorem subset_member(Symbol p, Symbol a, Symbol b, Theorem subset, Theorem member) {
  return topology_subset_member(p, a, b, logic_weaken(get_thm(member)->x, subset), member);
}
static Theorem in_intersection(Symbol p, Symbol a, Symbol b, Theorem left, Theorem right) {
  return fol_rewrite_reverse(conjoin(left, right), set_intersection_membership(p, a, b));
}
static Theorem not_member_replace(Theorem absent, Theorem equality, Symbol set) {
  return rewrite(absent, fol_predicate_congruence(
      equality, neg(set_in(context.Bvar0, ctx_lift(set)))));
}
static Theorem distinct(Symbol p, Symbol q, Symbol set, Theorem present, Theorem absent) {
  Symbol h = both(get_thm(present)->x, eq_value(p, q));
  Theorem hit = point_replace(logic_weaken(h, present), logic_and_right(logic_assume(h)), set);
  return topology_negate_after_contradiction(refute(hit, logic_weaken(h, absent)));
}
static Theorem not_equal_symmetry(Symbol p, Symbol q, Theorem inequality) {
  return fol_rewrite(inequality, proof_diagonal_congruence(boolean.Not, eq_symmetric_values(p, q)));
}
static Theorem end_member(Symbol f, unsigned end, Symbol guard) {
  Theorem endpoints = logic_from_truth(guard, topology_truth("curve-endpoints", f, f));
  return topology_matched(end ? logic_and_right(endpoints) : logic_and_left(endpoints),
                         set_in(at(f, end ? boolean.True : boolean.False), trace(f)));
}

static Symbol union3(const Symbol s[3]) {
  return set_union2(s[0], set_union2(s[1], s[2]));
}
static Theorem union3_member(Symbol p, const Symbol s[3], unsigned i, Theorem member) {
  Symbol rest = set_union2(s[1], s[2]);
  if (i) {
    member = logic_or_intro(member, set_in(p, s[i == 1 ? 2 : 1]), i == 2);
    member = fol_rewrite_reverse(member, set_union2_membership(p, s[1], s[2]));
  }
  member = logic_or_intro(member, set_in(p, i ? s[0] : rest), i != 0);
  return fol_rewrite_reverse(member, set_union2_membership(p, s[0], rest));
}
static Theorem union3_cases(Symbol p, const Symbol s[3], Theorem member) {
  Symbol first = set_in(p, s[0]), rest = set_union2(s[1], s[2]);
  Theorem cases = fol_rewrite(member, set_union2_membership(p, s[0], rest));
  return fol_rewrite(cases, proof_congruence(boolean.Or, proof_refl(first),
                                            set_union2_membership(p, s[1], s[2])));
}
static Theorem three_cases(Symbol p, const Symbol s[3], Theorem cases, const Theorem branch[3]) {
  Symbol remaining = term(boolean.Or, set_in(p, s[1]), set_in(p, s[2]));
  Symbol h = get_thm(cases)->x, tail = both(h, remaining);
  Theorem lifted[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol guard = both(tail, set_in(p, s[i + 1]));
    lifted[i] = logic_apply(logic_weaken(guard, logic_curry(branch[i + 1])),
                            logic_and_right(logic_assume(guard)));
  }
  return logic_or_cases(cases, branch[0], logic_or_cases(logic_and_right(logic_assume(tail)),
                                                       lifted[0], lifted[1]));
}
static Theorem other_union_subset(const Theta *theta, unsigned j, unsigned k) {
  Symbol a = theta->image[j], b = theta->image[k], small = set_union2(a, b);
  Symbol p = set_subset_witness(small, theta->trace), h = both(theta->drawing.g, set_in(p, small));
  Theorem cases = fol_rewrite(logic_and_right(logic_assume(h)), set_union2_membership(p, a, b));
  Theorem left = union3_member(p, theta->image, j, logic_and_right(logic_assume(both(h, set_in(p, a)))));
  Theorem right = union3_member(p, theta->image, k, logic_and_right(logic_assume(both(h, set_in(p, b)))));
  return set_subset_intro(small, theta->trace, logic_curry(logic_or_cases(cases, left, right)));
}
static Theorem both_arms_at(const Theta *theta, unsigned i, unsigned j, Symbol p,
                            Theorem inI, Theorem inJ) {
  if (i > j)
    return both_arms_at(theta, j, i, p, inJ, inI);
  Theorem meet = in_intersection(p, theta->image[i], theta->image[j], inI, inJ);
  return set_replace(meet, logic_weaken(get_thm(meet)->x, theta->pairContact[i][j]), p);
}
static Theorem omit_other_arm(const Theta *theta, unsigned i, unsigned j, Symbol p,
                                 Theorem onArm, Theorem offEndpoints) {
  Symbol h = both(get_thm(onArm)->x, set_in(p, theta->image[j]));
  Theorem hit = both_arms_at(theta, i, j, p, logic_weaken(h, onArm), logic_and_right(logic_assume(h)));
  return topology_negate_after_contradiction(refute(hit, logic_weaken(h, offEndpoints)));
}
static Theorem compact_union(Symbol a, Symbol b, Theorem ac, Theorem bc) {
  return topology_implication("compact-union", a, b, conjoin(ac, bc));
}
static Theorem closed(Symbol a, Theorem compact) {
  return topology_implication("compact-closed", a, a, compact);
}
static Theorem compact_arc(Symbol f, Theorem arc) {
  return topology_implication("arc-compact", f, f, arc);
}
static Theorem closed_parts(Symbol a, Theorem fact) {
  return fol_rewrite(fact, topology_opened(require_plane_closed(topology_state), a, a));
}

/* The library definition exposes disjointness as the negation of the
 * existential witness in the intersection. */
static Theorem overlap_exists(Symbol a, Symbol b, Theorem notDisjoint) {
  Theorem definition = set_definition(sets.Disjoint, a, b);
  Symbol exists = topology_application(get_thm(definition)->f, boolean.Not).x;
  Theorem twice = fol_rewrite(notDisjoint, proof_diagonal_congruence(boolean.Not, definition));
  return fol_rewrite(twice, proof_equation_symm(proof_instantiate(boolean.involution, exists, Y)));
}
static Theorem overlap_intro(Symbol a, Symbol b, Symbol point, Theorem inA, Theorem inB) {
  Theorem definition = set_definition(sets.Disjoint, a, b);
  Symbol exists = topology_application(get_thm(definition)->f, boolean.Not).x;
  Theorem witness = fol_exists_intro(exists, point, conjoin(inA, inB));
  witness = fol_rewrite_reverse(witness, proof_equation_symm(proof_instantiate(boolean.involution, exists, Y)));
  return fol_rewrite_reverse(witness, proof_diagonal_congruence(boolean.Not, definition));
}

static void read_theta(Theta *theta, Theorem given) {
  Symbol g = theta->drawing.g, a = theta->drawing.points[0], b = theta->drawing.points[1];
  Theorem arcs = logic_and_left(given), data = logic_and_right(given);
  theta->arc[0] = logic_and_left(arcs);
  theta->arc[1] = logic_and_left(logic_and_right(arcs));
  theta->arc[2] = logic_and_right(logic_and_right(arcs));
  theta->drawing.apart[0][1] = logic_and_left(data);
  data = logic_and_right(data);
  theta->ends[0][0] = topology_exact_under(g, proof_refl(a));
  theta->ends[0][1] = topology_exact_under(g, proof_refl(b));
  for (unsigned i = 1; i < 3; ++i) {
    Theorem ends = logic_and_left(data);
    theta->ends[i][0] = logic_and_left(ends);
    theta->ends[i][1] = logic_and_right(ends);
    data = logic_and_right(data);
  }
  Theorem contacts = logic_and_left(data);
  theta->pairContact[0][1] = logic_and_left(contacts);
  theta->pairContact[0][2] = logic_and_left(logic_and_right(contacts));
  theta->pairContact[1][2] = logic_and_right(logic_and_right(contacts));
  theta->startOutside = logic_and_right(data);
  for (unsigned i = 0; i < 3; ++i) {
    theta->compact[i] = compact_arc(theta->arm[i], theta->arc[i]);
    for (unsigned j = 0; j < 2; ++j)
      theta->onArm[j][i] = point_replace(end_member(theta->arm[i], j, g), theta->ends[i][j], theta->image[i]);
  }
  Symbol tail = set_union2(theta->image[1], theta->image[2]);
  Theorem compactTail = compact_union(theta->image[1], theta->image[2], theta->compact[1], theta->compact[2]);
  theta->closedTrace = closed(theta->trace, compact_union(theta->image[0], tail, theta->compact[0], compactTail));
  theta->planeTrace = logic_and_left(closed_parts(theta->trace, theta->closedTrace));
  Symbol c = require_complex_set(topology_state), z = theta->z, u = theta->outside;
  Theorem parts = fol_rewrite(theta->startOutside, topology_complement_member(z, theta->trace));
  theta->componentStart = topology_implication("path-component-self", z, u,
                                               conjoin(logic_and_left(parts), theta->startOutside));
  theta->componentSubset = logic_from_truth(g, topology_truth("path-component-subset", z, u));
  Symbol open = require_plane_open(topology_state);
  Theorem opened = logic_and_right(closed_parts(theta->trace, theta->closedTrace));
  Theorem plane = logic_and_left(fol_rewrite(opened, topology_opened(open, u, u)));
  theta->componentConnected = topology_implication("path-component-connected", z, u,
                                                    topology_matched(plane, set_subset(u, c)));
}

/* Work in the complement of the two sibling traces. Closure in the
 * original component lets us join the proposed contact to z there. */
static void approach_arm(Theta *theta, unsigned i, Theorem notDisjoint) {
  unsigned j = i == 0 ? 1 : 0, k = i == 2 ? 1 : 2;
  Symbol g = theta->drawing.g, z = theta->z, a = theta->image[j], b = theta->image[k];
  Symbol siblingTrace = set_union2(a, b), v = outside(siblingTrace), component = require_path_component(topology_state);
  Theorem vOpen = logic_and_right(closed_parts(siblingTrace,
      closed(siblingTrace, compact_union(a, b, theta->compact[j], theta->compact[k]))));
  Theorem exists = overlap_exists(theta->interior[i], theta->closure, notDisjoint);
  Symbol p = fol_witness(get_thm(exists)->y, true);
  Theorem witness = fol_exists_eliminate(exists);
  Theorem interior = fol_rewrite(logic_and_left(witness), set_difference_membership(p, theta->image[i], theta->endpoints));
  Theorem onArm = logic_and_left(interior), offEnds = logic_and_right(interior);
  Theorem offA = omit_other_arm(theta, i, j, p, onArm, offEnds);
  Theorem offB = omit_other_arm(theta, i, k, p, onArm, offEnds);
  Theorem offSiblings = fol_rewrite_reverse(conjoin(offA, offB), bool_not_or(set_in(p, a), set_in(p, b)));
  offSiblings = fol_rewrite_reverse(offSiblings, proof_diagonal_congruence(boolean.Not, set_union2_membership(p, a, b)));
  Theorem inT = union3_member(p, theta->image, i, onArm);
  Theorem typed = subset_member(p, theta->trace, require_complex_set(topology_state), theta->planeTrace, inT);
  Theorem inV = fol_rewrite_reverse(conjoin(typed, offSiblings), topology_complement_member(p, siblingTrace));
  Theorem widened = topology_implication("plane-complement-antitone", siblingTrace, theta->trace,
                                          other_union_subset(theta, j, k));
  Theorem componentInV = bool_implication_transitive(conjoin(theta->componentSubset, widened),
      set_subset_transitive(theta->component, theta->outside, v));
  Theorem accessible = topology_implication("connected-closure-component", pair(p, theta->component), v,
      conjoin(vOpen, conjoin(theta->componentConnected, conjoin(componentInV, conjoin(inV, logic_and_right(witness))))));
  Theorem zIn = subset_member(z, theta->component, term(component, p, v), accessible, theta->componentStart);
  Theorem joined = logic_and_right(fol_rewrite(zIn, topology_component_member(z, p, v)));
  joined = topology_implication("path-joined-symmetric", pair(p, z), v, joined);
  Theorem zOff = logic_and_right(fol_rewrite(theta->startOutside, topology_complement_member(z, theta->trace)));
  Theorem distinctEnds = not_equal_symmetry(p, z, distinct(p, z, theta->trace, inT, zOff));
  Theorem arcJoined = topology_implication("open-path-joined-arc", pair(z, p), v,
                                            conjoin(conjoin(vOpen, joined), distinctEnds));
  exists = fol_rewrite(arcJoined, topology_opened(require_arc_joined(topology_state), pair(z, p), v));
  Symbol f = fol_witness(get_thm(exists)->y, true), im = trace(f);
  Theorem path = fol_exists_eliminate(exists), shape = logic_and_right(path);
  Theorem pathSubset = logic_and_right(fol_rewrite(logic_and_left(path), topology_opened(require_path_in(topology_state), f, v)));
  Theorem arc = logic_and_left(shape), ends = logic_and_right(shape);
  Theorem startOff = not_member_replace(zOff, logic_eq_symmetry(logic_and_left(ends)), theta->trace);
  Theorem includesP = point_replace(end_member(f, 1, g), logic_and_right(ends), im);
  Theorem meets = overlap_intro(im, theta->trace, p, includesP, inT);
  Theorem restriction = topology_implication("first-contact-restriction", f, theta->trace,
      conjoin(arc, conjoin(theta->closedTrace, conjoin(startOff, meets))));
  Symbol approach = term(require_first_contact_arc(topology_state), f, theta->trace), leaf = at(approach, boolean.True);
  theta->incoming[i] = approach;
  theta->drawing.points[i + 3] = leaf;
  theta->incomingArc[i] = logic_and_left(restriction);
  Theorem tail = logic_and_right(restriction);
  theta->incomingStart[i] = topology_equal_chain(logic_and_left(tail), logic_and_left(ends));
  tail = logic_and_right(tail);
  Theorem leafInT = logic_and_left(tail);
  theta->drawing.typed[i + 3] = subset_member(leaf, theta->trace, require_complex_set(topology_state),
                                            theta->planeTrace, leafInT);
  tail = logic_and_right(tail);
  theta->incomingContact[i] = logic_and_left(logic_and_right(tail));
  Theorem leafIm = subset_member(leaf, trace(approach), im, logic_and_left(tail), end_member(approach, 1, g));
  Theorem leafV = subset_member(leaf, im, v, pathSubset, leafIm);
  Theorem leafOffSiblings = logic_and_right(fol_rewrite(leafV, topology_complement_member(leaf, siblingTrace)));
  Theorem offBoth = fol_rewrite(leafOffSiblings, proof_diagonal_congruence(boolean.Not, set_union2_membership(leaf, a, b)));
  offBoth = fol_rewrite(offBoth, bool_not_or(set_in(leaf, a), set_in(leaf, b)));
  theta->leafOff[i][j] = logic_and_left(offBoth);
  theta->leafOff[i][k] = logic_and_right(offBoth);
  Theorem armCases = union3_cases(leaf, theta->image, leafInT), branches[3];
  for (unsigned n = 0; n < 3; ++n) {
    Symbol h = both(g, set_in(leaf, theta->image[n]));
    Theorem member = logic_and_right(logic_assume(h));
    branches[n] = n == i ? member : logic_contradiction(member, logic_weaken(h, theta->leafOff[i][n]),
                                                        set_in(leaf, theta->image[i]));
  }
  theta->leafOn[i] = three_cases(leaf, theta->image, armCases, branches);
}

static Theorem singleton_contact(Symbol p, Symbol a, Symbol b, Symbol point,
                                 Theorem contact, Theorem inA, Theorem inB) {
  Theorem meet = in_intersection(p, a, b, inA, inB);
  Theorem member = set_replace(meet, logic_weaken(get_thm(meet)->x, contact), p);
  return fol_rewrite(member, set_singleton_membership(p, point));
}

static Theorem excludes_leaf(const Theta *theta, unsigned i, unsigned j) {
  Symbol p = theta->drawing.points[j + 3], q = theta->drawing.points[i + 3];
  Symbol im = trace(theta->incoming[i]), h = both(theta->drawing.g, set_in(p, im));
  Theorem inT = union3_member(p, theta->image, j, logic_weaken(h, theta->leafOn[j]));
  Theorem equal = singleton_contact(p, im, theta->trace, q, theta->incomingContact[i],
                                    logic_and_right(logic_assume(h)), inT);
  Theorem different = i < j ? not_equal_symmetry(q, p, theta->drawing.apart[i + 3][j + 3])
                          : theta->drawing.apart[j + 3][i + 3];
  return topology_negate_after_contradiction(refute(equal, logic_weaken(h, different)));
}

static void leaf_distinctness(Theta *theta) {
  Symbol c = require_complex_set(topology_state);
  for (unsigned end = 0; end < 2; ++end) {
    Symbol p = theta->drawing.points[end];
    Theorem inT = union3_member(p, theta->image, 0, theta->onArm[end][0]);
    theta->drawing.typed[end] = subset_member(p, theta->trace, c, theta->planeTrace, inT);
    for (unsigned i = 0; i < 3; ++i) {
      unsigned j = (i + 1) % 3;
      theta->drawing.apart[end][i + 3] = distinct(p, theta->drawing.points[i + 3],
          theta->image[j], theta->onArm[end][j], theta->leafOff[i][j]);
    }
  }
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = i + 1; j < 3; ++j)
      theta->drawing.apart[i + 3][j + 3] = distinct(theta->drawing.points[i + 3],
          theta->drawing.points[j + 3], theta->image[i], theta->leafOn[i], theta->leafOff[j][i]);
}

/* The only points of the total theta trace in the old access arcs are their
 * leaves. The new star excludes the other leaves on each of its spokes. */
static Theorem bound_spoke(const Theta *theta, unsigned i, const Symbol seedImage[3],
                           Theorem subset, const Theorem omit[3]) {
  Symbol im = trace(theta->drawing.curves[6 + i]), leaf = theta->drawing.points[3 + i];
  Symbol meet = set_intersect2(im, theta->trace), single = set_singleton(leaf);
  Symbol p = set_subset_witness(meet, single), h = both(theta->drawing.g, set_in(p, meet));
  Theorem bothSets = fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(p, im, theta->trace));
  Theorem inSpoke = logic_and_left(bothSets), inTrace = logic_and_right(bothSets);
  Theorem inSeeds = subset_member(p, im, union3(seedImage), subset, inSpoke);
  Theorem cases = union3_cases(p, seedImage, inSeeds), branches[3];
  for (unsigned j = 0; j < 3; ++j) {
    Symbol branch = both(h, set_in(p, seedImage[j]));
    Theorem equal = singleton_contact(p, seedImage[j], theta->trace, theta->drawing.points[3 + j],
        theta->incomingContact[j], logic_and_right(logic_assume(branch)), logic_weaken(branch, inTrace));
    if (i == j) {
      branches[j] = fol_rewrite_reverse(equal, set_singleton_membership(p, leaf));
    } else {
      Theorem hit = point_replace(logic_weaken(branch, inSpoke), equal, im);
      branches[j] = logic_contradiction(hit, logic_weaken(branch, omit[j]), set_in(p, single));
    }
  }
  return set_subset_intro(meet, single, logic_curry(three_cases(p, seedImage, cases, branches)));
}

static void make_star(Theta *theta) {
  K33Assembly *d = &theta->drawing;
  Symbol g = d->g, f = theta->incoming[0], gh = pair(theta->incoming[1], theta->incoming[2]);
  Symbol arms = require_three_arc_arms(topology_state), star = require_three_arc_star(topology_state);
  const Theorem *arcs = theta->incomingArc;
  Theorem starts[2];
  Theorem avoid[3];
  for (unsigned i = 0; i < 3; ++i) {
    unsigned j = i == 0 ? 1 : 0, k = i == 2 ? 1 : 2;
    avoid[i] = conjoin(excludes_leaf(theta, i, j), excludes_leaf(theta, i, k));
    if (i)
      starts[i - 1] = topology_equal_chain(theta->incomingStart[i], logic_eq_symmetry(theta->incomingStart[0]));
  }
  Theorem inputs = conjoin(conjoin(arcs[0], conjoin(arcs[1], arcs[2])),
      conjoin(conjoin(starts[0], starts[1]), conjoin(avoid[0], conjoin(avoid[1], avoid[2]))));
  inputs = fol_rewrite_reverse(inputs, topology_opened(arms, pair(f, gh), pair(f, gh)));
  Theorem exists = topology_implication("three-arcs-disjoint-star", f, gh, inputs);
  Symbol spokes = fol_witness(get_thm(exists)->y, true);
  Theorem witness = fol_exists_eliminate(exists), shape = logic_and_left(witness);
  Theorem shapeParts = fol_rewrite(shape, topology_opened(star, spokes, spokes));
  Theorem starArcs = logic_and_left(shapeParts), tail = logic_and_right(shapeParts);
  Theorem starStarts = logic_and_left(tail), distances = logic_and_left(logic_and_right(tail));
  Theorem contacts = logic_and_right(logic_and_right(tail));
  Theorem leaves = logic_and_left(logic_and_right(witness));
  Theorem subsets = logic_and_right(logic_and_right(witness));
  Theorem starArms = topology_implication("three-arc-star-arms", spokes, spokes, shape);
  starArms = fol_rewrite(starArms, topology_opened(arms, spokes, spokes));
  Theorem away = logic_and_right(logic_and_right(starArms));
  Theorem otherLeaf[3] = {logic_and_left(away), logic_and_left(logic_and_right(away)),
                         logic_and_right(logic_and_right(away))};
  Symbol seedImage[3] = {trace(theta->incoming[0]), trace(theta->incoming[1]), trace(theta->incoming[2])};
  d->curves[6] = fst(spokes);
  d->curves[7] = fst(snd(spokes));
  d->curves[8] = snd(snd(spokes));
  Symbol center = d->points[2] = at(d->curves[6], boolean.False);
  d->start[6] = topology_exact_under(g, proof_refl(center));
  d->start[7] = logic_and_left(starStarts);
  d->start[8] = logic_and_right(starStarts);
  for (unsigned i = 0; i < 3; ++i) {
    unsigned e = 6 + i;
    d->arc[e] = i == 0 ? logic_and_left(starArcs) : i == 1 ? logic_and_left(logic_and_right(starArcs)) : logic_and_right(logic_and_right(starArcs));
    d->end[e] = i == 0 ? logic_and_left(leaves) : i == 1 ? logic_and_left(logic_and_right(leaves)) : logic_and_right(logic_and_right(leaves));
    Theorem different = i == 0 ? logic_and_left(distances) : i == 1 ? logic_and_left(logic_and_right(distances)) : logic_and_right(logic_and_right(distances));
    d->apart[2][3 + i] = rewrite(different, fol_predicate_congruence(d->end[e],
                                            neg(eq_value(ctx_lift(center), context.Bvar0))));
  }
  for (unsigned i = 0; i < 3; ++i) {
    unsigned j = i == 0 ? 1 : 0, k = i == 2 ? 1 : 2;
    Theorem omit[3] = {0};
    Symbol im = trace(d->curves[6 + i]);
    omit[j] = not_member_replace(logic_and_left(otherLeaf[i]), d->end[6 + j], im);
    omit[k] = not_member_replace(logic_and_right(otherLeaf[i]), d->end[6 + k], im);
    Theorem sub = i == 0 ? logic_and_left(subsets) : i == 1 ? logic_and_left(logic_and_right(subsets)) : logic_and_right(logic_and_right(subsets));
    theta->spokeContact[i] = bound_spoke(theta, i, seedImage, sub, omit);
  }
  Symbol im = trace(d->curves[6]), leaf = d->points[3];
  Theorem inSpoke = end_member(d->curves[6], 0, g);
  Theorem plane = logic_and_left(closed_parts(im, closed(im, compact_arc(d->curves[6], d->arc[6]))));
  d->typed[2] = subset_member(center, im, require_complex_set(topology_state), plane, inSpoke);
  Symbol h = both(g, set_in(center, theta->trace)), meet = set_intersect2(im, theta->trace);
  Theorem member = in_intersection(center, im, theta->trace, logic_weaken(h, inSpoke), logic_and_right(logic_assume(h)));
  member = subset_member(center, meet, set_singleton(leaf), theta->spokeContact[0], member);
  Theorem equal = fol_rewrite(member, set_singleton_membership(center, leaf));
  Theorem offTrace = topology_negate_after_contradiction(refute(equal, logic_weaken(h, d->apart[2][3])));
  for (unsigned i = 0; i < 2; ++i) {
    Symbol p = d->points[i];
    Theorem inT = union3_member(p, theta->image, 0, theta->onArm[i][0]);
    d->apart[i][2] = distinct(p, center, theta->trace, inT, offTrace);
  }
  /* The three equalities are consumed as singleton bounds in edge_contacts. */
  theta->starContact[0] = logic_and_left(contacts);
  theta->starContact[1] = logic_and_left(logic_and_right(contacts));
  theta->starContact[2] = logic_and_right(logic_and_right(contacts));
}

static void split_arm(Theta *theta, unsigned i) {
  K33Assembly *d = &theta->drawing;
  Symbol g = d->g, f = theta->arm[i], leaf = d->points[3 + i], unit = require_real_unit_interval(topology_state);
  Symbol image = require_curve_image(topology_state), on = require_curve_image_on(topology_state);
  Theorem imageEq = topology_chain(topology_opened(image, f, f), proof_symm(topology_opened(on, f, unit)));
  Theorem member = fol_rewrite(theta->leafOn[i], proof_congruence(sets.In, proof_refl(leaf), imageEq));
  Theorem exists = fol_rewrite(member, curve_image_member(leaf, f, unit));
  Symbol t = fol_witness(get_thm(exists)->y, true);
  Theorem parameter = fol_exists_eliminate(exists), inUnit = logic_and_left(parameter);
  Theorem value = topology_matched(logic_eq_symmetry(logic_and_right(parameter)), eq_value(at(f, t), leaf));
  Symbol ends[2] = {boolean.False, boolean.True};
  Theorem ne[2];
  for (unsigned k = 0; k < 2; ++k) {
    Symbol h = both(g, eq_value(t, ends[k]));
    Theorem evaluation = topology_guarded_argument(require_graph_apply(topology_state), logic_and_right(logic_assume(h)), f, true);
    Theorem equalEnd = topology_equal_chain(logic_eq_symmetry(logic_weaken(h, value)),
        topology_equal_chain(evaluation, logic_weaken(h, theta->ends[i][k])));
    Theorem distinctEnd = not_equal_symmetry(d->points[k], leaf, d->apart[k][i + 3]);
    ne[k] = topology_negate_after_contradiction(refute(equalEnd, logic_weaken(h, distinctEnd)));
  }
  Theorem split = topology_implication("arc-split-interior", f, t, conjoin(theta->arc[i], conjoin(inUnit, conjoin(ne[0], ne[1]))));
  Theorem arcs = logic_and_left(split), tail = logic_and_right(split), endpoints = logic_and_left(tail);
  tail = logic_and_right(tail);
  Theorem subsets = logic_and_left(tail), away = logic_and_left(logic_and_right(tail));
  Theorem contact = logic_and_right(logic_and_right(tail));
  theta->splitContact[i] = topology_equal_chain(contact, fol_object_congruence(value, set_singleton(context.Bvar0)));
  for (unsigned k = 0; k < 2; ++k) {
    unsigned e = 3 * k + i;
    Symbol half = term(require_subarc(topology_state), f, pair(t, ends[k]));
    d->curves[e] = unary(require_reversed_curve(topology_state), half);
    Theorem arc = k ? logic_and_right(arcs) : logic_and_left(arcs);
    d->arc[e] = topology_implication("arc-reversed", half, half, arc);
    Theorem endsReversed = logic_from_truth(g, topology_truth("reversed-endpoints", half, half));
    Theorem originalEnds = k ? logic_and_right(endpoints) : logic_and_left(endpoints);
    d->start[e] = topology_equal_chain(logic_and_left(endsReversed),
        topology_equal_chain(logic_and_right(originalEnds), theta->ends[i][k]));
    d->end[e] = topology_equal_chain(logic_and_right(endsReversed),
        topology_equal_chain(logic_and_left(originalEnds), value));
    Theorem imEq = logic_from_truth(g, topology_truth("reversed-image", half, half));
    theta->halfImage[e] = imEq;
    Theorem sub = k ? logic_and_right(subsets) : logic_and_left(subsets);
    theta->halfSubset[e] = rewrite(sub, topology_guarded_argument(sets.Subset, logic_eq_symmetry(imEq), theta->image[i], false));
    Theorem omit = k ? logic_and_right(away) : logic_and_left(away);
    omit = not_member_replace(omit, theta->ends[i][1 - k], trace(half));
    theta->halfOmit[e] = rewrite(omit, fol_predicate_congruence(logic_eq_symmetry(imEq),
                                                              neg(set_in(ctx_lift(d->points[1 - k]), context.Bvar0))));
  }
}

static Symbol incident_vertices(const K33Assembly *d, unsigned e) {
  return set_upair(d->points[e / 3], d->points[3 + e % 3]);
}
static Theorem shared_vertex(const K33Assembly *d, unsigned e, unsigned f, unsigned vertex,
                             Symbol p, Theorem equal) {
  Theorem first = subarc_pair_member(p, d->points[e / 3], d->points[3 + e % 3], equal, vertex >= 3);
  Theorem second = subarc_pair_member(p, d->points[f / 3], d->points[3 + f % 3], equal, vertex >= 3);
  return in_intersection(p, incident_vertices(d, e), incident_vertices(d, f), first, second);
}

static Theorem star_contact(const Theta *theta, unsigned i, unsigned j) {
  return theta->starContact[i == 0 ? j - 1 : 2];
}

static Theorem edge_overlap(const Theta *theta, unsigned e, unsigned f, Symbol p,
                            Theorem inE, Theorem inF, Symbol goal) {
  const K33Assembly *d = &theta->drawing;
  Symbol ei = trace(d->curves[e]), fi = trace(d->curves[f]), h = get_thm(inE)->x;
  unsigned i = e % 3, j = f % 3;
  if (e >= 6) {
    Theorem equal = singleton_contact(p, ei, fi, d->points[2], star_contact(theta, i, j), inE, inF);
    return shared_vertex(d, e, f, 2, p, equal);
  }
  Theorem inArm = subset_member(p, ei, theta->image[i], theta->halfSubset[e], inE);
  if (f >= 6) {
    Symbol meet = set_intersect2(fi, theta->trace), leaf = d->points[3 + j];
    Theorem inT = union3_member(p, theta->image, i, inArm);
    Theorem bothSets = in_intersection(p, fi, theta->trace, inF, inT);
    Theorem leafMember = subset_member(p, meet, set_singleton(leaf), theta->spokeContact[j], bothSets);
    Theorem equal = fol_rewrite(leafMember, set_singleton_membership(p, leaf));
    if (i == j)
      return shared_vertex(d, e, f, 3 + j, p, equal);
    Theorem hit = point_replace(inArm, equal, theta->image[i]);
    return logic_contradiction(hit, logic_weaken(h, theta->leafOff[j][i]), goal);
  }
  if (i == j) {
    Theorem oldE = set_replace(inE, logic_weaken(h, theta->halfImage[e]), p);
    Theorem oldF = set_replace(inF, logic_weaken(h, theta->halfImage[f]), p);
    Theorem equal = singleton_contact(p, topology_application(get_thm(oldE)->y, sets.In).y,
        topology_application(get_thm(oldF)->y, sets.In).y, d->points[3 + i], theta->splitContact[i], oldE, oldF);
    return shared_vertex(d, e, f, 3 + i, p, equal);
  }
  Theorem otherArm = subset_member(p, fi, theta->image[j], theta->halfSubset[f], inF);
  Theorem endpoints = both_arms_at(theta, i, j, p, inArm, otherArm);
  Theorem cases = fol_rewrite(endpoints, set_upair_membership(p, d->points[0], d->points[1]));
  Theorem branch[2];
  for (unsigned end = 0; end < 2; ++end) {
    Symbol k = both(h, eq_value(p, d->points[end]));
    Theorem equal = logic_and_right(logic_assume(k));
    if (end == e / 3 && end == f / 3) {
      branch[end] = shared_vertex(d, e, f, end, p, equal);
    } else {
      unsigned omit = end != e / 3 ? e : f;
      Theorem hit = point_replace(logic_weaken(k, omit == e ? inE : inF), equal, trace(d->curves[omit]));
      branch[end] = logic_contradiction(hit, logic_weaken(k, theta->halfOmit[omit]), goal);
    }
  }
  return logic_or_cases(cases, branch[0], branch[1]);
}

static void edge_contacts(Theta *theta) {
  K33Assembly *d = &theta->drawing;
  for (unsigned e = 0; e < 9; ++e) {
    for (unsigned f = e + 1; f < 9; ++f) {
      ScratchMark mark = theory_scratch_mark();
      Symbol ei = trace(d->curves[e]), fi = trace(d->curves[f]);
      Symbol meet = set_intersect2(ei, fi), allowed = set_intersect2(incident_vertices(d, e), incident_vertices(d, f));
      Symbol p = set_subset_witness(meet, allowed), h = both(d->g, set_in(p, meet));
      Theorem members = fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(p, ei, fi));
      Theorem atPoint = edge_overlap(theta, e, f, p, logic_and_left(members), logic_and_right(members), set_in(p, allowed));
      d->contacts[e][f] = theory_scratch_return(mark, set_subset_intro(meet, allowed, logic_curry(atPoint)));
    }
  }
}

static Theorem theta_component_misses_arm(void) {
  const char *deps[] = {"arc-compact", "compact-union", "compact-closed", "curve-endpoints",
    "path-component-self", "path-component-subset", "path-component-connected",
    "plane-complement-antitone", "connected-closure-component", "path-joined-symmetric",
    "open-path-joined-arc", "first-contact-restriction", "three-arcs-disjoint-star",
    "three-arc-star-arms", "arc-split-interior", "arc-reversed", "reversed-endpoints",
    "reversed-image", "continuous-k33-obstruction"};
  for (unsigned i = 0; i < sizeof deps / sizeof *deps; ++i)
    require_topology_theorem(topology_state, jordan_challenge(deps[i]));
  FolFold base[12];
  topology_uniform_scopes(base);
  FolOperator operators[] = {
    {require_plane_arc(topology_state),0,1},{require_graph_apply(topology_state),0,2},
    {require_curve_image(topology_state),0,1},{require_intersection(topology_state),0,2},
    {require_plane_complement(topology_state),0,1},{require_plane_closure(topology_state),0,1},
    {require_path_component(topology_state),0,2},{require_select(topology_state),2,2},
    {sets.Union2,0,2},{sets.Disjoint,0,2},
    {require_plane_compact(topology_state),0,1},{require_plane_closed(topology_state),0,1},
    {require_plane_open(topology_state),0,1},{require_plane_connected(topology_state),0,1},
    {require_path_joined(topology_state),0,2},{require_arc_joined(topology_state),0,2},
    {require_path_in(topology_state),0,2},{require_first_contact_arc(topology_state),0,2},
    {require_real_half_unit_interval(topology_state),0,0},{require_real_unit_interval(topology_state),0,0},
    {require_real_interval(topology_state),0,2},{require_curve_image_on(topology_state),0,2},
    {require_subarc(topology_state),0,2},{require_reversed_curve(topology_state),0,1},
    {require_three_arc_arms(topology_state),0,1},{require_three_arc_star(topology_state),0,1},
    {require_k33_embedding(topology_state),0,2},{require_k33_vertices(topology_state),0,1},
    {require_function_graph(topology_state),2,2},{require_function(topology_state),0,1},
    {require_function_domain(topology_state),0,1},{require_is_list(topology_state),0,1},
    {require_natural(topology_state),0,1},{require_successor(topology_state),0,1}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds, sizeof operators / sizeof *operators, operators);
  Symbol challenge = definition_require(topology_state, &jordan_challenge("theta-component-misses-arm")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(challenge, X, Y))->f, boolean.Impl);
  Theta theta = {.arm = {fst(X), fst(snd(X)), snd(snd(X))}, .z = Y};
  K33Assembly *d = &theta.drawing;
  d->points[0] = at(theta.arm[0], boolean.False);
  d->points[1] = at(theta.arm[0], boolean.True);
  theta.endpoints = set_upair(d->points[0], d->points[1]);
  for (unsigned i = 0; i < 3; ++i) {
    theta.image[i] = trace(theta.arm[i]);
    theta.interior[i] = set_difference(theta.image[i], theta.endpoints);
  }
  theta.trace = union3(theta.image);
  theta.outside = outside(theta.trace);
  theta.component = term(require_path_component(topology_state), theta.z, theta.outside);
  theta.closure = unary(require_plane_closure(topology_state), theta.component);
  Symbol misses[3];
  for (unsigned i = 0; i < 3; ++i)
    misses[i] = set_disjoint(theta.interior[i], theta.closure);
  Symbol allTouch = both(neg(misses[0]), both(neg(misses[1]), neg(misses[2])));
  d->g = both(law.x, allTouch);
  Theorem given = logic_assume(d->g);
  proof_profile_enter("theta: three closure access arcs");
  read_theta(&theta, logic_and_left(given));
  for (unsigned i = 0; i < 3; ++i)
    approach_arm(&theta, i, logic_extract(d->g, neg(misses[i])));
  proof_profile_leave();
  proof_profile_enter("theta: star and three arm splits");
  leaf_distinctness(&theta);
  make_star(&theta);
  for (unsigned i = 0; i < 3; ++i)
    split_arm(&theta, i);
  proof_profile_leave();
  proof_profile_enter("theta: 36 edge contacts and embedding");
  edge_contacts(&theta);
  Symbol vertices, family;
  Theorem embedded = topology_k33_assemble(d, &vertices, &family);
  Theorem contradiction = topology_implication("continuous-k33-obstruction", vertices, family, embedded);
  proof_profile_leave();
  Theorem excluded = topology_negate_after_contradiction(contradiction);
  Symbol joined = term(boolean.Or, misses[0], term(boolean.Or, misses[1], misses[2]));
  Theorem deMorgan = boolean_tautology(term(boolean.Impl, neg(allTouch), joined), 3, misses);
  Theorem result = topology_matched(logic_apply(logic_from_truth(law.x, deMorgan), excluded), law.y);
  fol_operators_end(folds, sizeof operators / sizeof *operators);
  topology_uniform_end(base);
  return result;
}

TopologyDerivation topology_theta_derivation(const char *name) {
  if (!strcmp(name, "theta-component-misses-arm"))
    return theta_component_misses_arm;
  return NULL;
}
