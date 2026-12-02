#include "definitions/jordan/oriented-lines.h"
#include "definitions/jordan/subarcs.h"
#include "definitions/jordan/complementary-arcs.h"
#include "prover/jordan/subarc-internal.h"

static void require_lemmas(const char *const *names, size_t count) {
  for (size_t i = 0; i < count; ++i)
    require_topology_theorem(topology_state, jordan_challenge(names[i]));
}

static ThmBody local_statement(const char *name) {
  Symbol key = definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(key, X, Y))->f, boolean.Impl);
}

static Theorem inclusion_side(Symbol a, Symbol b, bool second, Symbol guard) {
  Symbol from = second ? b : a, target = set_union2(a, b);
  Symbol z = set_subset_witness(from, target), h = term(boolean.And, guard, set_in(z, from));
  Theorem either = logic_or_intro(logic_and_right(logic_assume(h)), set_in(z, second ? a : b), second);
  Theorem inside = fol_rewrite_reverse(either, set_union2_membership(z, a, b));
  return set_subset_intro(from, target, logic_curry(inside));
}

static Theorem infer(Theorem parts, Symbol conclusion, size_t count, const Symbol *atoms) {
  ThmBody evidence = *get_thm(parts);
  Theorem law = boolean_tautology(term(boolean.Impl, evidence.y, conclusion), count, atoms);
  return logic_apply(logic_from_truth(evidence.x, law), parts);
}

static Theorem real_reflexive(Symbol a, Symbol guard) {
  return logic_from_truth(guard, le_reflexive(a));
}

static Theorem strict_then_strict(Symbol a, Symbol b, Symbol c, Theorem ab, Theorem bc) {
  return topology_strict_weak(a, b, c, ab, topology_strict_to_weak(b, c, bc));
}

typedef struct {
  Symbol center, delta;
  Theorem positive, control;
} ContinuityWindow;

typedef struct {
  Symbol parameter;
  Theorem real, lower, upper, close;
} InteriorParameter;

static ContinuityWindow continuity_window(Symbol f, Symbol t, Symbol r, Theorem continuous,
                                           Theorem realT, Theorem radius) {
  Symbol cont = require_real_complex_continuous(topology_state), at = require_real_complex_continuous_at(topology_state);
  Theorem every = logic_and_right(fol_rewrite(continuous, topology_opened(cont, f, f)));
  Theorem local = fol_apply_bounded(fol_all_eliminate(every, t), realT, NULL);
  local = fol_rewrite(local, topology_opened(at, f, t));
  Theorem exists = fol_apply_bounded(fol_all_eliminate(local, r), radius, NULL);
  Symbol delta = fol_witness(get_thm(exists)->y, true);
  Theorem witness = fol_exists_eliminate(exists);
  return (ContinuityWindow){t, delta, logic_and_right(logic_and_left(witness)), logic_and_right(witness)};
}

static InteriorParameter interior_parameter(Symbol lo, Symbol hi, const ContinuityWindow *window,
                                             Theorem order, Theorem loT, Theorem tHi) {
  Theorem exists = topology_implication("interval-interior-approximation", term(boolean.Pair, lo, hi),
      term(boolean.Pair, window->center, window->delta),
      bool_implications_conjoin(order, bool_implications_conjoin(bool_implications_conjoin(loT, tHi), window->positive)));
  Symbol parameter = fol_witness(get_thm(exists)->y, true);
  Theorem facts = fol_exists_eliminate(exists), bounds = logic_and_right(facts);
  return (InteriorParameter){parameter, logic_and_left(facts), logic_and_left(logic_and_left(bounds)),
                             logic_and_right(logic_and_left(bounds)), logic_and_right(bounds)};
}

static Theorem window_center_close(const ContinuityWindow *window) {
  Symbol t = window->center, r = window->delta, g = get_thm(window->positive)->x;
  Theorem order = topology_add_positive_above(t, r, window->positive);
  Symbol pair = term(boolean.Pair, t, t);
  Theorem ball = topology_implication("real-right-ball", pair, r,
      bool_implications_conjoin(window->positive, bool_implications_conjoin(real_reflexive(t, g), order)));
  return fol_rewrite(ball, topology_exact_truth(topology_truth("ball-real-axis", pair, r)));
}

/* The whole closed interval is in the continuity window when both endpoints are. */
static Theorem window_image(Symbol f, Symbol p, Symbol r, Symbol a, Symbol b,
                            const ContinuityWindow *window, Theorem atCenter,
                            Theorem continuous, Theorem firstClose, Theorem lastClose) {
  Symbol interval = require_real_interval(topology_state), on = require_curve_image_on(topology_state),
         at = require_graph_apply(topology_state), ball = require_plane_ball(topology_state),
         min = require_real_min(topology_state), max = require_real_max(topology_state),
         dist = require_plane_distance(topology_state), lt = require_real_less(topology_state),
         points = term(interval, a, b), trace = term(on, f, points), region = term(ball, p, r),
         g = get_thm(continuous)->x, z = set_subset_witness(trace, region), h = term(boolean.And, g, set_in(z, trace));
  Theorem exists = fol_rewrite(logic_and_right(logic_assume(h)), curve_image_member(z, f, points));
  Symbol s = fol_witness(get_thm(exists)->y, true), lo = term(min, a, b), hi = term(max, a, b);
  Theorem witness = fol_exists_eliminate(exists);
  Theorem data = fol_rewrite(logic_and_left(witness), topology_interval_member(s, a, b));
  Theorem realS = logic_and_left(data), limits = logic_and_right(data);
  Theorem lower = topology_transitive(lo, a, s, logic_from_truth(h, topology_minimum_bound(a, b, false)), logic_and_left(limits));
  Theorem upper = topology_transitive(s, b, hi, logic_and_right(limits), logic_from_truth(h, topology_maximum_bound(a, b, true)));
  Theorem range = fol_rewrite_reverse(bool_implications_conjoin(realS, bool_implications_conjoin(lower, upper)),
                                      topology_interval_member(s, lo, hi));
  Theorem near = topology_implication("interval-distance-bound", term(boolean.Pair, a, b),
      term(boolean.Pair, s, term(boolean.Pair, window->center, window->delta)),
      bool_implications_conjoin(range, bool_implications_conjoin(logic_weaken(h, firstClose), logic_weaken(h, lastClose))));
  Theorem close = fol_apply_bounded(fol_all_eliminate(logic_weaken(h, window->control), s),
                                   bool_implications_conjoin(realS, near), NULL);
  Symbol fs = term(at, f, s), ft = term(at, f, window->center);
  Theorem equal = topology_matched(logic_and_right(witness), eq_value(z, fs));
  Theorem replace = topology_guarded_argument(dist, logic_eq_symmetry(equal), ft, false);
  replace = topology_equal_chain(replace, topology_guarded_argument(dist, logic_weaken(h, atCenter), z, true));
  close = fol_eq_rewrite_bounded(close, topology_guarded_argument(lt, replace, r, false), NULL);
  Theorem input = fol_rewrite_reverse(realS, real_equation(topology_state, "real-set-membership", s, s));
  Theorem typed = topology_curve_map_output(f, s, logic_weaken(h, continuous), input);
  typed = fol_eq_rewrite_bounded(typed, topology_guarded_argument(sets.In, logic_eq_symmetry(equal),
                                 require_complex_set(topology_state), false), NULL);
  Theorem inside = fol_rewrite_reverse(bool_implications_conjoin(typed, close), topology_ball_membership(z, p, r));
  return set_subset_intro(trace, region, logic_curry(inside));
}

static Theorem cover_with_arc(Symbol f, Symbol p, Symbol r, Symbol target,
                              InteriorParameter a, InteriorParameter b, Theorem positiveA,
                              Theorem beforeOneB, Theorem order, Theorem simple, Theorem small,
                              bool seam) {
  Symbol image = require_curve_image(topology_state), on = require_curve_image_on(topology_state),
         interval = require_real_interval(topology_state), ball = require_plane_ball(topology_state),
         decomp = require_arc_decomposition(topology_state), g = get_thm(simple)->x,
         zero = boolean.False, one = boolean.True, ends = term(boolean.Pair, a.parameter, b.parameter),
         ordinary = term(require_subarc(topology_state), f, ends), wrapped = term(require_wrapped_subarc(topology_state), f, ends),
         trace = unary(image, f), region = term(ball, p, r), first = unary(image, ordinary), second = unary(image, wrapped);
  Theorem ah = subarc_half_intro(a.parameter, a.real, topology_strict_to_weak(zero, a.parameter, positiveA),
                                strict_then_strict(a.parameter, b.parameter, one, order, beforeOneB));
  Theorem bh = subarc_half_intro(b.parameter, b.real,
                                topology_strict_to_weak(zero, b.parameter, strict_then_strict(zero, a.parameter, b.parameter, positiveA, order)),
                                beforeOneB);
  Theorem guard = bool_implications_conjoin(simple, bool_implications_conjoin(bool_implications_conjoin(ah, bh), order));
  Theorem arcs = topology_implication("closed-curve-two-arcs", f, ends, guard);
  arcs = fol_rewrite(arcs, topology_opened(decomp, trace, term(boolean.Pair, ordinary, wrapped)));
  Theorem unionEq = logic_and_left(logic_and_right(logic_and_right(arcs)));
  Symbol kept = seam ? first : second, omit = seam ? second : first;
  Theorem keptSubset = fol_eq_rewrite_bounded(inclusion_side(first, second, !seam, g),
      topology_guarded_argument(sets.Subset, unionEq, kept, true), NULL);
  Theorem omitEq;
  if (seam) {
    Theorem wrappedProps = topology_implication("closed-wrapped-subarc", f, ends, guard);
    omitEq = logic_and_right(logic_and_right(wrappedProps));
    Symbol span = require_wrapped_parameter_span(topology_state),
           tail = term(interval, b.parameter, one), head = term(interval, zero, a.parameter),
           test = eq_value(a.parameter, zero);
    Theorem different = fol_rewrite(topology_strict_unequal(zero, a.parameter, positiveA),
        proof_diagonal_congruence(boolean.Not, eq_symmetric_values(zero, a.parameter)));
    Theorem form = topology_exact_under(g, topology_opened(span, a.parameter, b.parameter));
    Theorem pieces = topology_paste_selection(test, tail, set_union2(tail, head), false);
    Theorem change = topology_equal_chain(form, bool_implication_transitive(different, pieces));
    omitEq = topology_equal_chain(omitEq, topology_guarded_argument(on, change, f, true));
    omitEq = topology_equal_chain(omitEq, topology_exact_under(g, subarc_curve_image_union(f, tail, head)));
  } else {
    omitEq = subarc_ordered_image(f, a.parameter, b.parameter, order);
  }
  Theorem smallSubset = fol_eq_rewrite_bounded(small, topology_guarded_argument(sets.Subset,
                                                    logic_eq_symmetry(omitEq), region, false), NULL);
  Symbol cover = set_union2(kept, region);
  Theorem keepInCover = inclusion_side(kept, region, false, g);
  Theorem omitInCover = topology_subset_chain(omit, region, cover, smallSubset, inclusion_side(kept, region, true, g));
  Theorem both = bool_implications_conjoin(seam ? keepInCover : omitInCover, seam ? omitInCover : keepInCover);
  Theorem covered = bool_implication_transitive(both, set_union_subset(first, second, cover));
  covered = fol_eq_rewrite_bounded(covered, topology_guarded_argument(sets.Subset, unionEq, cover, false), NULL);
  Theorem arc = seam ? logic_and_left(logic_and_left(arcs)) : logic_and_right(logic_and_left(arcs));
  return fol_exists_intro(target, seam ? ordinary : wrapped,
                          bool_implications_conjoin(arc, bool_implications_conjoin(keptSubset, covered)));
}

static Theorem arc_cover_interior(Symbol f, Symbol p, Symbol r, Symbol target, Symbol t,
                                  Theorem simple, Theorem continuous, Theorem atCenter,
                                  Theorem radius, Theorem realT, Theorem positive, Theorem beforeOne) {
  Symbol zero = boolean.False, one = boolean.True, g = get_thm(simple)->x;
  ContinuityWindow window = continuity_window(f, t, r, continuous, realT, radius);
  InteriorParameter a = interior_parameter(zero, t, &window, positive, topology_strict_to_weak(zero, t, positive), real_reflexive(t, g));
  InteriorParameter b = interior_parameter(t, one, &window, beforeOne, real_reflexive(t, g), topology_strict_to_weak(t, one, beforeOne));
  Theorem order = strict_then_strict(a.parameter, t, b.parameter, a.upper, b.lower);
  Theorem small = window_image(f, p, r, a.parameter, b.parameter, &window, atCenter, continuous, a.close, b.close);
  return cover_with_arc(f, p, r, target, a, b, a.lower, b.upper, order, simple, small, false);
}

static Theorem arc_cover_seam(Symbol f, Symbol p, Symbol r, Symbol target, Theorem simple,
                              Theorem continuous, Theorem closing, Theorem atZero, Theorem radius) {
  Symbol zero = boolean.False, one = boolean.True, g = get_thm(simple)->x,
         interval = require_real_interval(topology_state), on = require_curve_image_on(topology_state),
         mid = unary(require_real_inv(topology_state), term(require_real_add(topology_state), one, one));
  Theorem half = logic_from_truth(g, topology_truth("unit-midpoint", X, Y));
  Theorem aboveZero = logic_and_left(logic_and_right(half)), belowOne = logic_and_left(logic_and_right(logic_and_right(half)));
  ContinuityWindow first = continuity_window(f, zero, r, continuous, subarc_real_constant(zero, g), radius);
  ContinuityWindow last = continuity_window(f, one, r, continuous, subarc_real_constant(one, g), radius);
  InteriorParameter a = interior_parameter(zero, mid, &first, aboveZero, real_reflexive(zero, g), topology_strict_to_weak(zero, mid, aboveZero));
  InteriorParameter b = interior_parameter(mid, one, &last, belowOne, topology_strict_to_weak(mid, one, belowOne), real_reflexive(one, g));
  Theorem atOne = topology_equal_chain(logic_eq_symmetry(closing), atZero);
  Theorem head = window_image(f, p, r, zero, a.parameter, &first, atZero, continuous, window_center_close(&first), a.close);
  Theorem tail = window_image(f, p, r, b.parameter, one, &last, atOne, continuous, b.close, window_center_close(&last));
  Symbol headTrace = term(on, f, term(interval, zero, a.parameter)), tailTrace = term(on, f, term(interval, b.parameter, one)),
         region = term(require_plane_ball(topology_state), p, r);
  Theorem small = bool_implication_transitive(bool_implications_conjoin(tail, head), set_union_subset(tailTrace, headTrace, region));
  Theorem order = strict_then_strict(a.parameter, mid, b.parameter, a.upper, b.lower);
  return cover_with_arc(f, p, r, target, a, b, a.lower, b.upper, order, simple, small, true);
}

static Theorem jordan_arc_outside_ball(void) {
  const char *names[] = {"closed-curve-half-parameter", "closed-curve-two-arcs", "closed-wrapped-subarc", "subarc-image",
    "unit-midpoint", "interval-interior-approximation", "interval-distance-bound", "real-right-ball", "ball-real-axis"};
  require_lemmas(names, sizeof names / sizeof *names);
  SubarcScopes scopes;
  subarc_begin(&scopes);
  Symbol closed = require_simple_closed_curve(topology_state), at = require_graph_apply(topology_state),
         half = require_real_half_unit_interval(topology_state), lt = require_real_less(topology_state),
         p = unary(boolean.P0, Y), r = unary(boolean.P1, Y), zero = boolean.False;
  fol_prove_constant(half);
  FolOperator operators[] = {{require_arc_decomposition(topology_state), 0, 2}, {require_plane_ball(topology_state), 0, 2},
    {require_real_complex_continuous_at(topology_state), 0, 2}, {require_real_abs(topology_state), 0, 1},
    {require_plane_distance(topology_state), 0, 2}, {require_real_sub(topology_state), 0, 2},
    {require_real_min(topology_state), 0, 2}, {require_real_max(topology_state), 0, 2}, {lt, 0, 2},
    {require_real_le(topology_state), 0, 2}, {require_to_real(topology_state), 0, 1}, {half, 0, 0}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds, sizeof operators / sizeof *operators, operators);
  ThmBody statement = local_statement("jordan-arc-outside-ball");
  Symbol g = statement.x;
  Theorem given = logic_assume(g), simple = logic_and_left(given), data = logic_and_right(given), radius = logic_and_right(data);
  Theorem shape = fol_rewrite(simple, topology_opened(closed, X, X));
  Theorem continuous = logic_and_left(shape), closing = logic_and_left(logic_and_right(shape));
  Theorem parameter = topology_implication("closed-curve-half-parameter", X, p,
                                            bool_implications_conjoin(simple, logic_and_left(data)));
  Symbol t = fol_witness(get_thm(parameter)->y, true);
  Theorem point = fol_exists_eliminate(parameter), ordered = subarc_half_parts(t, logic_and_left(point));
  Theorem realT = logic_and_left(ordered), bounds = logic_and_right(ordered), ft = logic_and_right(point);
  Symbol same = eq_value(t, zero), different = unary(boolean.Not, same), h = term(boolean.And, g, same), k = term(boolean.And, g, different);
  Theorem atZero = topology_equal_chain(topology_guarded_argument(at, logic_eq_symmetry(logic_and_right(logic_assume(h))), X, true), logic_weaken(h, ft));
  Theorem seam = arc_cover_seam(X, p, r, statement.y, logic_weaken(h, simple), logic_weaken(h, continuous),
                                logic_weaken(h, closing), atZero, logic_weaken(h, radius));
  Theorem neq = fol_rewrite(logic_and_right(logic_assume(k)), proof_diagonal_congruence(boolean.Not, eq_symmetric_values(t, zero)));
  Theorem positive = subarc_strict_from_unequal(zero, t, subarc_real_constant(zero, k), logic_weaken(k, realT),
                                               logic_weaken(k, logic_and_left(bounds)), neq);
  Theorem ordinary = arc_cover_interior(X, p, r, statement.y, t, logic_weaken(k, simple), logic_weaken(k, continuous),
      logic_weaken(k, ft), logic_weaken(k, radius), logic_weaken(k, realT), positive, logic_weaken(k, logic_and_right(bounds)));
  Theorem result = logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(same))), seam, ordinary);
  fol_operators_end(folds, sizeof operators / sizeof *operators);
  subarc_end(&scopes);
  return result;
}


typedef struct {
  Symbol trace, outside, side[2];
  Theorem simple, open[2], nonempty[2], disjoint, unionEq;
} JordanComponents;

static JordanComponents component_witness(Symbol f, Symbol record, Theorem simple, Theorem witness) {
  Symbol trace = unary(require_curve_image(topology_state), f), outside = unary(require_plane_complement(topology_state), trace),
         two = require_two_plane_components(topology_state);
  Theorem data = fol_rewrite(witness, topology_opened(two, outside, record));
  Theorem opens = logic_and_left(data), tail = logic_and_right(logic_and_right(data)),
          occupied = logic_and_left(tail), cover = logic_and_right(tail);
  return (JordanComponents){trace, outside, {unary(boolean.P0, record), unary(boolean.P1, record)},
      simple, {logic_and_left(opens), logic_and_right(opens)}, {logic_and_left(occupied), logic_and_right(occupied)},
      logic_and_left(cover), logic_and_right(cover)};
}

static Theorem partition_open(Symbol a, Symbol b, Symbol ambient, Theorem aOpen, Theorem bOpen,
                             Theorem disjoint, Theorem unionEq) {
  Symbol g = get_thm(aOpen)->x;
  Theorem opens[2];
  Symbol parts[] = {a, b};
  Theorem given[] = {aOpen, bOpen};
  for (unsigned i = 0; i < 2; ++i) {
    Theorem sub = inclusion_side(a, b, i != 0, g);
    sub = fol_eq_rewrite_bounded(sub, topology_guarded_argument(sets.Subset, unionEq, parts[i], true), NULL);
    opens[i] = topology_implication("open-relative", parts[i], ambient, bool_implications_conjoin(given[i], sub));
  }
  return bool_implications_conjoin(bool_implications_conjoin(opens[0], opens[1]),
                                   bool_implications_conjoin(disjoint, unionEq));
}

static Theorem disjoint_when_ball_misses(Symbol ball, Symbol side, Symbol ex, Theorem absent) {
  Theorem shape = set_disjoint_definition(ball, side);
  Symbol g = get_thm(absent)->x, all = get_thm(shape)->f, z = fol_witness(all, false),
         near = set_in(z, ball), inSide = set_in(z, side), h = term(boolean.And, g, near),
         bad = term(boolean.And, h, inSide);
  Theorem candidate = fol_exists_intro(ex, z, bool_implications_conjoin(logic_extract(bad, near), logic_extract(bad, inSide)));
  Theorem no = topology_negate_after_contradiction(logic_contradiction(candidate, logic_weaken(bad, absent), boolean.False));
  return fol_rewrite_reverse(fol_all_intro(all, logic_curry(no)), shape);
}

static Theorem plane_complement_transfer(Symbol z, Symbol a, Symbol b, Theorem subset, Theorem outsideB) {
  Symbol comp = require_plane_complement(topology_state);
  Theorem smaller = topology_implication("plane-complement-antitone", a, b, subset);
  return topology_subset_member(z, unary(comp, b), unary(comp, a), smaller, outsideB);
}

/* The connected arc complement lies in U union (V union ball). A point of the
 * arc complement on J must be in the ball, and any other point is in U or V. */
static Theorem avoiding_arc_cover(const JordanComponents *components, unsigned side, Symbol arcTrace, Symbol region,
                                  Theorem covered, Theorem unionEq) {
  Symbol u = components->side[side], v = components->side[1 - side], trace = components->trace,
         comp = require_plane_complement(topology_state),
         free = unary(comp, arcTrace), rest = set_union2(v, region), ambient = set_union2(u, rest),
         g = get_thm(covered)->x, z = set_subset_witness(free, ambient), h = term(boolean.And, g, set_in(z, free));
  Theorem freeData = fol_rewrite(logic_and_right(logic_assume(h)), topology_complement_member(z, arcTrace));
  Symbol onTrace = set_in(z, trace), k = term(boolean.And, h, onTrace), l = term(boolean.And, h, unary(boolean.Not, onTrace));
  Theorem near = topology_subset_member(z, trace, set_union2(arcTrace, region), logic_weaken(k, covered), logic_and_right(logic_assume(k)));
  near = fol_rewrite(near, set_union2_membership(z, arcTrace, region));
  Symbol atoms[] = {set_in(z, arcTrace), set_in(z, region)};
  near = infer(bool_implications_conjoin(logic_weaken(k, logic_and_right(freeData)), near), atoms[1], 2, atoms);
  Theorem throughBall = fol_rewrite_reverse(logic_or_intro(near, set_in(z, v), true), set_union2_membership(z, v, region));
  throughBall = fol_rewrite_reverse(logic_or_intro(throughBall, set_in(z, u), true), set_union2_membership(z, u, rest));
  Theorem complement = fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(l, logic_and_left(freeData)), logic_and_right(logic_assume(l))),
                                         topology_complement_member(z, trace));
  Theorem member = fol_eq_rewrite_bounded(complement, topology_guarded_argument(sets.In, logic_eq_symmetry(logic_weaken(l, unionEq)), z, true), NULL);
  member = fol_rewrite(member, set_union2_membership(z, u, v));
  Symbol choices[] = {set_in(z, u), set_in(z, v), set_in(z, region)};
  Theorem target = topology_chain(set_union2_membership(z, u, rest),
      proof_congruence(boolean.Or, proof_refl(choices[0]), set_union2_membership(z, v, region)));
  Theorem throughOutside = fol_rewrite_reverse(infer(member, get_thm(target)->f, 3, choices), target);
  Theorem cases = logic_from_truth(h, proof_symm(bool_or_complement(onTrace)));
  return set_subset_intro(free, ambient, logic_curry(logic_or_cases(cases, throughBall, throughOutside)));
}

static Theorem ball_meets_component(const JordanComponents *components, unsigned side, Symbol center, Symbol radius, Symbol ex,
                                    Theorem arc, Theorem smallTrace, Theorem covered, Symbol kept) {
  Symbol u = components->side[side], v = components->side[1 - side], image = require_curve_image(topology_state),
         comp = require_plane_complement(topology_state), ball = require_plane_ball(topology_state), region = term(ball, center, radius),
         g = get_thm(arc)->x, noPoint = unary(boolean.Not, ex), h = term(boolean.And, g, noPoint),
         arcTrace = unary(image, kept), free = unary(comp, arcTrace), rest = set_union2(v, region), ambient = set_union2(u, rest);
  Theorem unionEq = logic_weaken(h, components->unionEq), disjoint = logic_weaken(h, components->disjoint);
  if (side) {
    unionEq = topology_equal_chain(topology_exact_under(h, set_lattice_commutative(true, u, v)), unionEq);
    disjoint = fol_rewrite(disjoint, set_disjoint_symmetric(v, u));
  }
  Theorem apart = disjoint_when_ball_misses(region, u, ex, logic_and_right(logic_assume(h)));
  Theorem flip = fol_rewrite(disjoint, set_disjoint_symmetric(u, v));
  Theorem separated = bool_implication_transitive(bool_implications_conjoin(flip, apart), set_disjoint_union(v, region, u));
  separated = fol_rewrite(separated, set_disjoint_symmetric(rest, u));
  Theorem restOpen = topology_implication("open-union", v, region, bool_implications_conjoin(logic_weaken(h, components->open[1 - side]),
                                         logic_from_truth(h, topology_truth("ball-open", center, radius))));
  Theorem separation = partition_open(u, rest, ambient, logic_weaken(h, components->open[side]), restOpen,
                                       separated, topology_exact_under(h, proof_refl(ambient)));
  Theorem conn = topology_implication("arc-complement-connected", kept, kept, logic_weaken(h, arc));
  Theorem sub = avoiding_arc_cover(components, side, arcTrace, region, logic_weaken(h, covered), unionEq);
  Symbol points[] = {set_nonempty_witness(u), set_nonempty_witness(v)}, sides[] = {u, v};
  Theorem onSide[2], inFree[2];
  for (unsigned i = 0; i < 2; ++i) {
    onSide[i] = bool_implication_transitive(logic_weaken(h, components->nonempty[i ? 1 - side : side]), set_nonempty_member(sides[i]));
    Theorem inUnion = fol_rewrite_reverse(logic_or_intro(onSide[i], set_in(points[i], sides[1 - i]), i != 0), set_union2_membership(points[i], u, v));
    Theorem outside = fol_eq_rewrite_bounded(inUnion, topology_guarded_argument(sets.In, unionEq, points[i], true), NULL);
    inFree[i] = plane_complement_transfer(points[i], arcTrace, components->trace, logic_weaken(h, smallTrace), outside);
  }
  Theorem inU = topology_connected_subset_side(points[0], free, ambient, u, rest, conn, sub, inFree[0], onSide[0], separation);
  Theorem bad = topology_subset_member(points[1], free, u, inU, inFree[1]);
  Theorem absent = set_disjoint_member(v, u, points[1], flip, onSide[1]);
  Theorem twice = topology_negate_after_contradiction(logic_contradiction(bad, absent, boolean.False));
  return infer(twice, ex, 1, &ex);
}

static Theorem trace_in_closure(Symbol f, const JordanComponents *components, unsigned side) {
  Symbol u = components->side[side], trace = components->trace, g = get_thm(components->simple)->x,
         closed = unary(require_plane_closure(topology_state), u), p = set_subset_witness(trace, closed),
         h = term(boolean.And, g, set_in(p, trace));
  Theorem definition = topology_closure_member(p, u);
  ThmBody parts = topology_application(get_thm(definition)->f, boolean.And);
  Symbol all = parts.y, r = fol_witness(all, false);
  ThmBody local = topology_application(get_thm(fol_evaluate(r, fol_body(all, false)))->f, boolean.Impl);
  Symbol k = term(boolean.And, h, local.x);
  Theorem radius = logic_and_right(logic_assume(k)), simple = logic_weaken(k, components->simple);
  Theorem exists = topology_implication("jordan-arc-outside-ball", f, term(boolean.Pair, p, r),
                    bool_implications_conjoin(simple, bool_implications_conjoin(logic_extract(k, set_in(p, trace)), radius)));
  Symbol arc = fol_witness(get_thm(exists)->y, true);
  Theorem data = fol_exists_eliminate(exists), bounds = logic_and_right(data);
  Theorem meets = ball_meets_component(components, side, p, r, local.y, logic_and_left(data),
                                      logic_and_left(bounds), logic_and_right(bounds), arc);
  Theorem every = fol_all_intro(all, logic_curry(meets));
  Theorem continuous = logic_and_left(fol_rewrite(logic_weaken(h, components->simple),
      topology_opened(require_simple_closed_curve(topology_state), f, f)));
  Theorem compact = topology_implication("continuous-curve-compact", f, f, continuous);
  Theorem compactDef = topology_opened(require_plane_compact(topology_state), trace, trace);
  Theorem traceTyped = logic_and_left(fol_rewrite(compact, compactDef));
  Theorem typed = topology_subset_member(p, trace, require_complex_set(topology_state), traceTyped, logic_and_right(logic_assume(h)));
  Theorem result = fol_rewrite_reverse(bool_implications_conjoin(typed, every), definition);
  return set_subset_intro(trace, closed, logic_curry(result));
}

static Theorem closure_avoids_open(Symbol u, Symbol v, Symbol p, Theorem adherent, Theorem inside,
                                   Theorem open, Theorem disjoint, Symbol result) {
  Symbol g = get_thm(adherent)->x;
  Theorem radius = topology_open_radius(v, p, open, inside);
  Symbol r = fol_witness(get_thm(radius)->y, true), ball = term(require_plane_ball(topology_state), p, r);
  Theorem local = fol_exists_eliminate(radius);
  Theorem all = logic_and_right(fol_rewrite(adherent, topology_closure_member(p, u)));
  Theorem exists = fol_apply_bounded(fol_all_eliminate(all, r), logic_and_left(local), NULL);
  Symbol z = fol_witness(get_thm(exists)->y, true);
  Theorem inBall = fol_exists_eliminate(exists);
  Theorem zv = topology_subset_member(z, ball, v, logic_and_right(local), logic_and_left(inBall));
  Theorem absent = set_disjoint_member(u, v, z, logic_weaken(g, disjoint), logic_and_right(inBall));
  return logic_contradiction(zv, absent, result);
}

static Theorem closure_in_union(const JordanComponents *components, unsigned side) {
  Symbol u = components->side[side], v = components->side[1 - side], trace = components->trace,
         g = get_thm(components->simple)->x,
         closure = unary(require_plane_closure(topology_state), u), target = set_union2(u, trace),
         z = set_subset_witness(closure, target), h = term(boolean.And, g, set_in(z, closure)),
         onTrace = set_in(z, trace), k = term(boolean.And, h, onTrace), l = term(boolean.And, h, unary(boolean.Not, onTrace));
  Theorem traceBranch = fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(k)), set_in(z, u), true), set_union2_membership(z, u, trace));
  Theorem typed = logic_and_left(fol_rewrite(logic_extract(l, set_in(z, closure)), topology_closure_member(z, u)));
  Theorem outsideTrace = fol_rewrite_reverse(bool_implications_conjoin(typed, logic_and_right(logic_assume(l))), topology_complement_member(z, trace));
  Theorem covered = fol_eq_rewrite_bounded(outsideTrace,
      topology_guarded_argument(sets.In, logic_eq_symmetry(logic_weaken(l, components->unionEq)), z, true), NULL);
  Theorem split = fol_rewrite(covered, set_union2_membership(z, components->side[0], components->side[1]));
  Symbol m = term(boolean.And, l, set_in(z, u)), n = term(boolean.And, l, set_in(z, v));
  Theorem own = fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(m)), onTrace, false), set_union2_membership(z, u, trace));
  Theorem apart = logic_weaken(n, components->disjoint);
  if (side) apart = fol_rewrite(apart, set_disjoint_symmetric(v, u));
  Theorem impossible = closure_avoids_open(u, v, z, logic_extract(n, set_in(z, closure)),
      logic_and_right(logic_assume(n)), logic_weaken(n, components->open[1 - side]), apart, set_in(z, target));
  Theorem outsideBranch = logic_or_cases(split, side ? impossible : own, side ? own : impossible);
  Theorem cases = logic_from_truth(h, proof_symm(bool_or_complement(onTrace)));
  return set_subset_intro(closure, target, logic_curry(logic_or_cases(cases, traceBranch, outsideBranch)));
}

static Theorem jordan_common_boundary(void) {
  const char *names[] = {"jordan-arc-outside-ball", "arc-complement-connected", "plane-complement-antitone",
    "ball-open", "open-union", "open-relative", "relative-open-restrict", "continuous-curve-compact", "closure-contains"};
  require_lemmas(names, sizeof names / sizeof *names);
  SubarcScopes scopes;
  subarc_begin(&scopes);
  FolOperator operators[] = {{require_plane_open(topology_state), 0, 1}, {require_plane_open_in(topology_state), 0, 2},
    {require_plane_connected(topology_state), 0, 1}, {require_plane_closure(topology_state), 0, 1},
    {require_plane_complement(topology_state), 0, 1}, {require_two_plane_components(topology_state), 0, 2},
    {require_plane_compact(topology_state), 0, 1}, {require_plane_ball(topology_state), 0, 2},
    {require_real_less(topology_state), 0, 2}, {require_plane_distance(topology_state), 0, 2}, {sets.Disjoint, 0, 2}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds, sizeof operators / sizeof *operators, operators);
  ThmBody law = local_statement("jordan-common-boundary");
  Theorem given = logic_assume(law.x);
  JordanComponents components = component_witness(X, Y, logic_and_left(given), logic_and_right(given));
  Theorem equalities[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol u = components.side[i], closure = unary(require_plane_closure(topology_state), u), target = set_union2(u, components.trace);
    Theorem typed = logic_and_left(fol_rewrite(components.open[i], topology_opened(require_plane_open(topology_state), u, u)));
    Theorem self = topology_implication("closure-contains", u, u, typed);
    Theorem boundary = trace_in_closure(X, &components, i);
    Theorem lower = bool_implication_transitive(bool_implications_conjoin(self, boundary), set_union_subset(u, components.trace, closure));
    equalities[i] = fol_rewrite(bool_implications_conjoin(closure_in_union(&components, i), lower), set_extensionality(closure, target));
  }
  Theorem result = topology_matched(bool_implications_conjoin(equalities[0], equalities[1]), law.y);
  fol_operators_end(folds, sizeof operators / sizeof *operators);
  subarc_end(&scopes);
  return result;
}
/* The second affine traversal may be degenerate. Its two projections are the
 * projections of the center, which suffices for the totalized distance. */
static Theorem constant_affine_distance(Symbol z, Symbol center, Symbol t) {
  (void)require_plane_distance(topology_state);
  Symbol abs = require_real_abs(topology_state),
         sub = require_real_sub(topology_state), max = require_real_max(topology_state),
         tn = unary(require_to_real(topology_state), t);
  Theorem form = topology_affine_coordinates(term(boolean.Pair, center, center), t);
  Symbol point = get_thm(form)->out;
  Theorem axes[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol proj = i ? require_complex_imag_part(topology_state) : require_complex_real_part(topology_state),
           c = unary(proj, center);
    Symbol atoms[] = {c, tn};
    Theorem norms[] = {complex_coordinate_normalized(topology_state, i != 0, center),
                       real_equation(topology_state, "real-normalize-idempotent", t, t)};
    Theorem coord = topology_affine_projection(form, i != 0);
    coord = topology_chain(coord, real_polynomial_equal(topology_state, get_thm(coord)->f, c, 2, atoms, norms));
    axes[i] = proof_diagonal_congruence(abs, proof_congruence(sub, proof_refl(unary(proj, z)), coord));
  }
  Theorem finish = topology_chain(topology_distance_coordinates(z, point), proof_congruence(max, axes[0], axes[1]));
  return topology_chain(finish, proof_symm(topology_distance_coordinates(z, center)));
}

static Theorem plane_segment_in_ball(void) {
  const char *names[] = {"plane-segment-curve", "plane-segment-value", "plane-affine-displacement-bound", "maximum-strict-upper"};
  require_lemmas(names, sizeof names / sizeof *names);
  SubarcScopes scopes;
  subarc_begin(&scopes);
  Symbol p = boolean.P0, q = boolean.P1, c = unary(p, Y), r = unary(q, Y), dist = require_plane_distance(topology_state),
         ball = require_plane_ball(topology_state), seg = require_plane_segment_curve(topology_state),
         path = require_path_in(topology_state), off = require_plane_line_offset(topology_state),
         image = require_curve_image(topology_state), on = require_curve_image_on(topology_state),
         at = require_graph_apply(topology_state), unit = require_real_unit_interval(topology_state),
         le = require_real_le(topology_state), lt = require_real_less(topology_state),
         max = require_real_max(topology_state), plane = require_complex_set(topology_state),
         f = term(seg, p, q), trace = unary(image, f), region = term(ball, c, r);
  FolOperator operators[] = {{ball, 0, 2}, {seg, 0, 2}, {off, 0, 2}, {path, 0, 2},
    {dist, 0, 2}, {le, 0, 2}, {lt, 0, 2}, {max, 0, 2}, {require_to_real(topology_state), 0, 1}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds, sizeof operators / sizeof *operators, operators);
  ThmBody law = local_statement("plane-segment-in-ball");
  Symbol g = law.x, z = set_subset_witness(trace, region), h = term(boolean.And, g, set_in(z, trace)),
         d0 = term(dist, p, c), d1 = term(dist, q, c), margin = term(max, d0, d1);
  Theorem input = logic_assume(g), ends = logic_and_left(input), distinct = logic_and_right(input);
  Theorem a = fol_rewrite(logic_and_left(ends), topology_ball_membership(p, c, r));
  Theorem b = fol_rewrite(logic_and_right(ends), topology_ball_membership(q, c, r));
  Theorem valid = bool_implications_conjoin(logic_and_left(a), logic_and_left(b));
  Theorem continuous = logic_and_left(topology_implication("plane-segment-curve", p, q, bool_implications_conjoin(valid, distinct)));
  Theorem strict = fol_rewrite_reverse(bool_implications_conjoin(logic_and_right(a), logic_and_right(b)),
      topology_exact_truth(topology_truth("maximum-strict-upper", term(boolean.Pair, d0, d1), r)));
  Theorem imageEq = topology_chain(topology_opened(image, f, f), proof_symm(topology_opened(on, f, unit)));
  Theorem member = fol_rewrite(logic_and_right(logic_assume(h)), proof_congruence(sets.In, proof_refl(z), imageEq));
  Theorem exists = fol_rewrite(member, curve_image_member(z, f, unit));
  Symbol t = fol_witness(get_thm(exists)->y, true);
  Theorem selected = fol_exists_eliminate(exists), inUnit = logic_and_left(selected), rt = subarc_real(t, inUnit);
  Symbol param = term(boolean.Pair, t, boolean.False), cEnds = term(boolean.Pair, c, c),
         af = term(off, X, param), cf = term(off, cEnds, param);
  Theorem first = logic_from_truth(h, topology_maximum_bound(d0, d1, false)),
          last = logic_from_truth(h, topology_maximum_bound(d0, d1, true));
  Theorem bound = topology_implication("plane-affine-displacement-bound", term(boolean.Pair, X, cEnds), term(boolean.Pair, t, margin),
      bool_implications_conjoin(inUnit, bool_implications_conjoin(first, last)));
  Theorem close = topology_weak_strict(term(dist, af, cf), margin, r, bound, logic_weaken(h, strict));
  Theorem value = topology_implication("plane-segment-value", X, t,
      bool_implications_conjoin(logic_weaken(h, valid), bool_implications_conjoin(logic_weaken(h, distinct), rt)));
  Theorem zValue = topology_matched(logic_and_right(selected), eq_value(z, term(at, f, t)));
  value = topology_equal_chain(zValue, value);
  Theorem change = topology_guarded_argument(dist, logic_eq_symmetry(value), cf, false);
  change = topology_equal_chain(change, topology_exact_under(h, constant_affine_distance(z, c, t)));
  close = fol_eq_rewrite_bounded(close, topology_guarded_argument(lt, change, r, false), NULL);
  Theorem realMember = fol_rewrite_reverse(rt, real_equation(topology_state, "real-set-membership", t, t));
  Theorem typed = topology_curve_map_output(f, t, logic_weaken(h, continuous), realMember);
  typed = fol_eq_rewrite_bounded(typed, topology_guarded_argument(sets.In, logic_eq_symmetry(zValue), plane, false), NULL);
  Theorem inside = fol_rewrite_reverse(bool_implications_conjoin(typed, close), topology_ball_membership(z, c, r));
  Theorem subset = set_subset_intro(trace, region, logic_curry(inside));
  Theorem result = fol_rewrite_reverse(bool_implications_conjoin(continuous, subset), topology_opened(path, f, region));
  fol_operators_end(folds, sizeof operators / sizeof *operators);
  subarc_end(&scopes);
  return result;
}

static Theorem intersection_projection(Symbol a, Symbol b, bool second, Symbol guard) {
  Symbol source = set_intersect2(a, b), target = second ? b : a,
         z = set_subset_witness(source, target), h = term(boolean.And, guard, set_in(z, source));
  Theorem parts = fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(z, a, b));
  return set_subset_intro(source, target, logic_curry(second ? logic_and_right(parts) : logic_and_left(parts)));
}

static Theorem intersection_contains(Symbol source, Symbol a, Symbol b, Theorem inA, Theorem inB) {
  Symbol target = set_intersect2(a, b), z = set_subset_witness(source, target),
         g = get_thm(inA)->x, h = term(boolean.And, g, set_in(z, source));
  Theorem member = logic_and_right(logic_assume(h));
  Theorem first = topology_subset_member(z, source, a, logic_weaken(h, inA), member);
  Theorem second = topology_subset_member(z, source, b, logic_weaken(h, inB), member);
  Theorem both = fol_rewrite_reverse(bool_implications_conjoin(first, second), set_intersection_membership(z, a, b));
  return set_subset_intro(source, target, logic_curry(both));
}

static Theorem plane_half_ball_connected(void) {
  const char *names[] = {"plane-segment-in-ball", "plane-segment-left", "plane-segment-curve", "path-joined-reflexive", "path-connected", "ball-open"};
  require_lemmas(names, sizeof names / sizeof *names);
  SubarcScopes scopes;
  subarc_begin(&scopes);
  Symbol p = unary(boolean.P0, Y), r = unary(boolean.P1, Y), ball = require_plane_ball(topology_state),
         left = require_plane_left_side(topology_state), seg = require_plane_segment_curve(topology_state),
         path = require_path_in(topology_state), pc = require_path_connected(topology_state),
         joined = require_path_joined(topology_state), img = require_curve_image(topology_state),
         region = term(ball, p, r), half = unary(left, X), set = set_intersect2(region, half), plane = require_complex_set(topology_state);
  FolOperator operators[] = {{ball, 0, 2}, {left, 0, 1}, {seg, 0, 2}, {path, 0, 2}, {pc, 0, 1},
    {joined, 0, 2}, {require_intersection(topology_state), 0, 2}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds, sizeof operators / sizeof *operators, operators);
  Theorem definition = topology_opened(pc, set, set);
  Symbol all = topology_application(get_thm(definition)->f, boolean.And).y, w = fol_witness(all, false);
  ThmBody at = topology_application(get_thm(fol_evaluate(w, fol_body(all, false)))->f, boolean.Impl);
  Symbol g = term(boolean.And, boolean.True, at.x), a = unary(boolean.P0, w), b = unary(boolean.P1, w),
         equal = eq_value(a, b), h = term(boolean.And, g, equal), k = term(boolean.And, g, unary(boolean.Not, equal)),
         f = term(seg, a, b), trace = unary(img, f);
  Theorem points = topology_matched(logic_and_right(logic_assume(g)), term(boolean.And, set_in(a, set), set_in(b, set)));
  Theorem am = logic_and_left(points), bm = logic_and_right(points);
  Theorem sides[2] = {fol_rewrite(am, set_intersection_membership(a, region, half)),
                      fol_rewrite(bm, set_intersection_membership(b, region, half))};
  Theorem typed[2] = {logic_and_left(fol_rewrite(logic_and_left(sides[0]), topology_ball_membership(a, p, r))),
                      logic_and_left(fol_rewrite(logic_and_left(sides[1]), topology_ball_membership(b, p, r)))};
  Theorem stay = topology_implication("path-joined-reflexive", a, set, logic_weaken(h, bool_implications_conjoin(typed[0], am)));
  Theorem other = topology_guarded_argument(boolean.Pair, logic_and_right(logic_assume(h)), a, true);
  stay = fol_eq_rewrite_bounded(stay, topology_guarded_argument(joined, other, set, false), NULL);
  Theorem distinct = logic_and_right(logic_assume(k));
  Theorem inBall = topology_implication("plane-segment-in-ball", w, Y,
      bool_implications_conjoin(logic_weaken(k, bool_implications_conjoin(logic_and_left(sides[0]), logic_and_left(sides[1]))), distinct));
  Theorem inSide = topology_implication("plane-segment-left", X, w,
      bool_implications_conjoin(logic_weaken(k, bool_implications_conjoin(logic_and_right(sides[0]), logic_and_right(sides[1]))), distinct));
  Theorem ballData = fol_rewrite(inBall, topology_opened(path, f, region));
  Theorem sideData = fol_rewrite(inSide, topology_opened(path, f, half));
  Theorem sub = intersection_contains(trace, region, half, logic_and_right(ballData), logic_and_right(sideData));
  Theorem inside = fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(ballData), sub), topology_opened(path, f, set));
  Theorem ends = topology_implication("plane-segment-curve", a, b,
      bool_implications_conjoin(logic_weaken(k, bool_implications_conjoin(typed[0], typed[1])), distinct));
  Theorem markDef = topology_opened(joined, w, set);
  Theorem travel = fol_rewrite_reverse(fol_exists_intro(get_thm(markDef)->f, f,
      bool_implications_conjoin(inside, logic_and_right(ends))), markDef);
  Theorem projected = topology_chain(topology_opened(joined, term(boolean.Pair, a, b), set), proof_symm(markDef));
  stay = topology_matched(fol_rewrite(stay, projected), at.y);
  travel = topology_matched(travel, at.y);
  Theorem cases = logic_from_truth(g, proof_symm(bool_or_complement(equal)));
  Theorem every = fol_all_intro(all, logic_curry(logic_or_cases(cases, stay, travel)));
  Theorem openBall = logic_from_truth(boolean.True, topology_truth("ball-open", p, r));
  Theorem typedBall = logic_and_left(fol_rewrite(openBall, topology_opened(require_plane_open(topology_state), region, region)));
  Theorem subPlane = topology_subset_chain(set, region, plane, intersection_projection(region, half, false, boolean.True), typedBall);
  Theorem connected = fol_rewrite_reverse(bool_implications_conjoin(subPlane, every), definition);
  Theorem result = logic_close(topology_implication("path-connected", set, set, connected));
  fol_operators_end(folds, sizeof operators / sizeof *operators);
  subarc_end(&scopes);
  return result;
}

typedef struct {
  Symbol center, radius, region, line[2], left[2], half[2];
  Theorem diameter, radiusPositive, centerTyped;
} TransverseBall;

static Theorem negate_after_reversal(Symbol line, Symbol z, Theorem sign, bool wasPositive) {
  Symbol side = require_plane_side_value(topology_state), lt = require_real_less(topology_state), zero = boolean.False,
         val = term(side, line, z), negative = unary(require_real_neg(topology_state), val);
  Theorem reversed = topology_exact_truth(topology_truth("plane-side-reversal", line, z));
  Theorem negated = topology_strict_negation(wasPositive ? zero : val, wasPositive ? val : zero, sign);
  Theorem restoreZero = real_negative_zero(topology_state), restoreSide = proof_symm(reversed);
  negated = fol_rewrite(negated, proof_congruence(lt, wasPositive ? proof_refl(negative) : restoreZero,
                                                   wasPositive ? restoreZero : proof_refl(negative)));
  return fol_rewrite(negated, proof_congruence(lt, wasPositive ? restoreSide : proof_refl(zero),
                                                 wasPositive ? proof_refl(zero) : restoreSide));
}

static Theorem nonzero_side_cases(Symbol line, Symbol z, Theorem nonzero) {
  Symbol zero = boolean.False, g = get_thm(nonzero)->x, value = term(require_plane_side_value(topology_state), line, z),
         lt = require_real_less(topology_state), le = require_real_le(topology_state);
  Theorem realForm = topology_chain(real_truth(topology_state, "real-normalize-valid", value, value),
      proof_diagonal_congruence(require_real(topology_state), topology_side_fixed(line, z)));
  Theorem linear = logic_from_truth(g, real_truth(topology_state, "real-le-linear", zero, value));
  Symbol a[] = {zero, value}, b[] = {value, zero};
  Theorem cases[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol order = term(le, a[i], b[i]), h = term(boolean.And, g, order);
    Theorem realV = logic_from_truth(h, realForm), real0 = subarc_real_constant(zero, h),
            different = logic_weaken(h, nonzero);
    if (!i) different = fol_rewrite(different, proof_diagonal_congruence(boolean.Not, eq_symmetric_values(value, zero)));
    Theorem strict = subarc_strict_from_unequal(a[i], b[i], i ? realV : real0, i ? real0 : realV,
                                               logic_and_right(logic_assume(h)), different);
    cases[i] = logic_or_intro(strict, term(lt, b[i], a[i]), i != 0);
  }
  return logic_or_cases(linear, cases[0], cases[1]);
}

static Theorem half_ball_member(const TransverseBall *ball, Symbol z, unsigned side, Theorem near, Theorem sign) {
  Symbol g = get_thm(near)->x;
  Theorem typed = logic_and_left(fol_rewrite(near, topology_ball_membership(z, ball->center, ball->radius)));
  if (side) sign = negate_after_reversal(ball->line[0], z, sign, false);
  Theorem left = fol_rewrite_reverse(bool_implications_conjoin(typed, logic_weaken(g, sign)), topology_left_member(ball->line[side], z));
  return fol_rewrite_reverse(bool_implications_conjoin(near, left), set_intersection_membership(z, ball->region, ball->left[side]));
}

static Theorem point_half_cases(const TransverseBall *ball, Symbol trace, Symbol z, Theorem near, Theorem outside) {
  Symbol g = get_thm(near)->x, value = term(require_plane_side_value(topology_state), ball->line[0], z), zero = boolean.False;
  Theorem noTrace = logic_and_right(fol_rewrite(outside, topology_complement_member(z, trace)));
  Theorem onLine = fol_apply_bounded(fol_all_eliminate(logic_weaken(g, ball->diameter), z), near, NULL);
  Symbol onTrace = set_in(z, trace), onZero = eq_value(value, zero);
  onLine = topology_matched(onLine, eq_value(onTrace, onZero));
  Theorem notEqual = fol_object_congruence(onLine, unary(boolean.Not, context.Bvar0));
  Theorem noZero = fol_eq_rewrite_bounded(noTrace, notEqual, NULL);
  Theorem signs = nonzero_side_cases(ball->line[0], z, noZero), choices[2];
  ThmBody branches = topology_application(get_thm(signs)->y, boolean.Or);
  Symbol sign[] = {branches.x, branches.y};
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, sign[i]);
    Theorem member = half_ball_member(ball, z, i, logic_weaken(h, near), logic_and_right(logic_assume(h)));
    choices[i] = logic_or_intro(member, set_in(z, ball->half[1 - i]), i != 0);
  }
  return logic_or_cases(signs, choices[0], choices[1]);
}

static Theorem half_ball_avoids_trace(const TransverseBall *ball, const JordanComponents *components,
                                      unsigned side, Symbol guard) {
  Symbol half = ball->half[side], trace = components->trace, outside = components->outside,
         z = set_subset_witness(half, outside), h = term(boolean.And, guard, set_in(z, half));
  Theorem parts = fol_rewrite(logic_and_right(logic_assume(h)), set_intersection_membership(z, ball->region, ball->left[side]));
  Theorem left = fol_rewrite(logic_and_right(parts), topology_left_member(ball->line[side], z));
  Theorem sign = logic_and_right(left);
  Symbol val = term(require_plane_side_value(topology_state), ball->line[0], z), zero = boolean.False;
  if (side) sign = negate_after_reversal(ball->line[1], z, sign, true);
  Theorem unequal = topology_strict_unequal(side ? val : zero, side ? zero : val, sign);
  if (!side) unequal = fol_rewrite(unequal, proof_diagonal_congruence(boolean.Not, eq_symmetric_values(zero, val)));
  Theorem onLine = fol_apply_bounded(fol_all_eliminate(logic_weaken(h, ball->diameter), z), logic_and_left(parts), NULL);
  onLine = topology_matched(onLine, eq_value(set_in(z, trace), eq_value(val, zero)));
  Theorem change = fol_object_congruence(logic_eq_symmetry(onLine), unary(boolean.Not, context.Bvar0));
  Theorem noTrace = fol_eq_rewrite_bounded(unequal, change, NULL);
  Theorem member = fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(left), noTrace), topology_complement_member(z, trace));
  return set_subset_intro(half, outside, logic_curry(member));
}

static Theorem center_on_trace(const TransverseBall *ball, Symbol trace) {
  Symbol p = ball->center, r = ball->radius, lt = require_real_less(topology_state), zero = boolean.False,
         g = get_thm(ball->diameter)->x;
  Theorem positive = logic_and_right(ball->radiusPositive);
  Theorem near = fol_rewrite_reverse(positive, proof_congruence(lt, topology_distance_self(p), proof_refl(r)));
  Theorem inBall = fol_rewrite_reverse(bool_implications_conjoin(ball->centerTyped, near), topology_ball_membership(p, p, r));
  Theorem zeroAt = logic_and_left(logic_from_truth(g, topology_truth("plane-side-endpoints", ball->line[0], ball->line[0])));
  Theorem property = fol_apply_bounded(fol_all_eliminate(ball->diameter, p), inBall, NULL);
  property = topology_matched(property, eq_value(set_in(p, trace), eq_value(term(require_plane_side_value(topology_state), ball->line[0], p), zero)));
  return fol_eq_rewrite_bounded(zeroAt, logic_eq_symmetry(property), NULL);
}

static Theorem ball_meets_supplied_side(const TransverseBall *ball, const JordanComponents *components,
                                       unsigned side, Theorem closureEq, Theorem centerOnTrace) {
  Symbol u = components->side[side], j = components->trace, p = ball->center,
         g = get_thm(closureEq)->x;
  Theorem unionMember = fol_rewrite_reverse(logic_or_intro(centerOnTrace, set_in(p, u), true), set_union2_membership(p, u, j));
  Theorem closure = fol_eq_rewrite_bounded(unionMember, topology_guarded_argument(sets.In, logic_eq_symmetry(closureEq), p, true), NULL);
  Theorem every = logic_and_right(fol_rewrite(closure, topology_closure_member(p, u)));
  return fol_apply_bounded(fol_all_eliminate(every, ball->radius), logic_weaken(g, ball->radiusPositive), NULL);
}

static Theorem given_component_outside(const JordanComponents *components, unsigned side, Symbol p, Theorem member) {
  Symbol u = components->side[0], v = components->side[1], g = get_thm(member)->x;
  Theorem either = logic_or_intro(member, set_in(p, components->side[1 - side]), side != 0);
  Theorem unionMember = fol_rewrite_reverse(either, set_union2_membership(p, u, v));
  return fol_eq_rewrite_bounded(unionMember, topology_guarded_argument(sets.In, logic_weaken(g, components->unionEq), p, true), NULL);
}

static Theorem forbid_crossing(const JordanComponents *components, unsigned firstSide, Symbol marks,
                              Theorem firstMember, Theorem lastMember, Theorem separation, Theorem disjoint) {
  Symbol joined = require_path_joined(topology_state), path = require_path_in(topology_state),
         img = require_curve_image(topology_state),
         g = get_thm(firstMember)->x, outside = components->outside, u = components->side[firstSide], v = components->side[1 - firstSide],
         tested = term(joined, marks, outside), h = term(boolean.And, g, tested),
         a = unary(boolean.P0, marks), b = unary(boolean.P1, marks);
  Theorem exists = fol_rewrite(logic_and_right(logic_assume(h)), topology_opened(joined, marks, outside));
  Symbol f = fol_witness(get_thm(exists)->y, true), trace = unary(img, f);
  Theorem witness = fol_exists_eliminate(exists), inComplement = logic_and_left(witness), values = logic_and_right(witness);
  Theorem endpoints = logic_from_truth(h, topology_truth("curve-endpoints", f, f));
  Theorem inTraceA = fol_eq_rewrite_bounded(logic_and_left(endpoints), topology_guarded_argument(sets.In, logic_and_left(values), trace, false), NULL);
  Theorem inTraceB = fol_eq_rewrite_bounded(logic_and_right(endpoints), topology_guarded_argument(sets.In, logic_and_right(values), trace, false), NULL);
  Theorem connected = topology_implication("path-image-connected", f, outside, inComplement);
  Theorem traceSubset = logic_and_right(fol_rewrite(inComplement, topology_opened(path, f, outside)));
  Theorem contained = topology_connected_subset_side(a, trace, outside, u, v, connected, traceSubset, inTraceA,
                                                    logic_weaken(h, firstMember), logic_weaken(h, separation));
  Theorem inU = topology_subset_member(b, trace, u, contained, inTraceB), apart = logic_weaken(h, disjoint);
  Theorem noV = set_disjoint_member(u, v, b, apart, inU);
  return topology_negate_after_contradiction(logic_contradiction(logic_weaken(h, lastMember), noV, boolean.False));
}

/* The half containing the first component's ball witness is fixed. The
 * second component's witness must be in the other half. */
static Theorem separation_for_half_assignment(const TransverseBall *ball, const JordanComponents *components,
      unsigned firstHalf, Symbol request, Symbol witness[2], Theorem firstHalfMember, Theorem secondChoice,
      Theorem onComponent[2], Theorem halfSubset[2], Theorem connected[2], Theorem separation[2], Theorem disjoint[2],
      Theorem marksInBall, Theorem signs) {
  unsigned otherHalf = 1 - firstHalf;
  Symbol u = components->side[0], v = components->side[1], g = get_thm(firstHalfMember)->x;
  Theorem subset[2];
  subset[firstHalf] = topology_connected_subset_side(witness[0], ball->half[firstHalf], components->outside, u, v,
      logic_weaken(g, connected[firstHalf]), logic_weaken(g, halfSubset[firstHalf]), firstHalfMember,
      logic_weaken(g, onComponent[0]), logic_weaken(g, separation[0]));
  Symbol target = set_in(witness[1], ball->half[otherHalf]), refused = set_in(witness[1], ball->half[firstHalf]),
         m = term(boolean.And, g, refused);
  Theorem wrong = topology_subset_member(witness[1], ball->half[firstHalf], u, logic_weaken(m, subset[firstHalf]), logic_and_right(logic_assume(m)));
  Theorem absent = set_disjoint_member(v, u, witness[1], logic_weaken(m, disjoint[1]), logic_weaken(m, onComponent[1]));
  Theorem notSame = topology_negate_after_contradiction(logic_contradiction(wrong, absent, boolean.False));
  Symbol atoms[] = {refused, target};
  Theorem other = infer(bool_implications_conjoin(logic_weaken(g, secondChoice), notSame), target, 2, atoms);
  subset[otherHalf] = topology_connected_subset_side(witness[1], ball->half[otherHalf], components->outside, v, u,
      logic_weaken(g, connected[otherHalf]), logic_weaken(g, halfSubset[otherHalf]), other,
      logic_weaken(g, onComponent[1]), logic_weaken(g, separation[1]));
  Symbol a = unary(boolean.P0, request), b = unary(boolean.P1, request);
  ThmBody options = topology_application(get_thm(signs)->y, boolean.Or);
  Symbol order[] = {options.x, options.y};
  Theorem results[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, order[i]);
    Theorem ordered = logic_and_right(logic_assume(h)), inBall = logic_weaken(h, marksInBall);
    Theorem aHalf = half_ball_member(ball, a, i, logic_and_left(inBall), logic_and_left(ordered));
    Theorem bHalf = half_ball_member(ball, b, 1 - i, logic_and_right(inBall), logic_and_right(ordered));
    unsigned orientation = i == firstHalf ? 0 : 1;
    Theorem first = topology_subset_member(a, ball->half[i], components->side[orientation], logic_weaken(h, subset[i]), aHalf);
    Theorem last = topology_subset_member(b, ball->half[1 - i], components->side[1 - orientation], logic_weaken(h, subset[1 - i]), bHalf);
    results[i] = forbid_crossing(components, orientation, request, first, last, separation[orientation], disjoint[orientation]);
  }
  return logic_or_cases(logic_weaken(g, signs), results[0], results[1]);
}

static Theorem jordan_transverse_separation_with_components(void) {
  const char *names[] = {"jordan-common-boundary", "plane-half-ball-connected", "plane-side-reversal", "plane-side-endpoints",
    "distance-zero", "open-relative", "relative-open-restrict", "curve-endpoints", "path-image-connected"};
  require_lemmas(names, sizeof names / sizeof *names);
  require_real_theorem(topology_state, real_challenge("real-le-linear"));
  SubarcScopes scopes;
  subarc_begin(&scopes);
  Symbol ballOp = require_plane_ball(topology_state), left = require_plane_left_side(topology_state),
         side = require_plane_side_value(topology_state), f = boolean.P0, record = boolean.P1,
         geometry = unary(boolean.P0, Y), request = unary(boolean.P1, Y), p = unary(boolean.P0, geometry),
         qr = unary(boolean.P1, geometry), q = unary(boolean.P0, qr), r = unary(boolean.P1, qr),
         line = term(boolean.Pair, p, q), reversed = term(boolean.Pair, q, p), region = term(ballOp, p, r);
  FolOperator operators[] = {{ballOp, 0, 2}, {left, 0, 1}, {side, 0, 2},
    {require_plane_open(topology_state), 0, 1}, {require_plane_open_in(topology_state), 0, 2},
    {require_plane_connected(topology_state), 0, 1}, {require_plane_closure(topology_state), 0, 1},
    {require_plane_complement(topology_state), 0, 1}, {require_two_plane_components(topology_state), 0, 2},
    {require_path_in(topology_state), 0, 2}, {require_path_joined(topology_state), 0, 2},
    {require_intersection(topology_state), 0, 2}, {sets.Disjoint, 0, 2},
    {require_real_less(topology_state), 0, 2}, {require_real_le(topology_state), 0, 2},
    {require_real_neg(topology_state), 0, 1}, {require_plane_distance(topology_state), 0, 2}, {require_to_real(topology_state), 0, 1}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds, sizeof operators / sizeof *operators, operators);
  ThmBody law = local_statement("jordan-transverse-separation-with-components");
  Symbol g = law.x;
  Theorem given = logic_assume(g), curve = logic_and_left(given), data = logic_and_right(given),
          disk = logic_and_left(data), marks = logic_and_right(data), valid = logic_and_left(disk);
  JordanComponents components = component_witness(f, record, logic_and_left(curve), logic_and_right(curve));
  TransverseBall ball = {p, r, region, {line, reversed}, {unary(left, line), unary(left, reversed)}, {0, 0},
      logic_and_right(disk), logic_and_right(logic_and_right(valid)), logic_and_left(logic_and_left(valid))};
  for (unsigned i = 0; i < 2; ++i) ball.half[i] = set_intersect2(region, ball.left[i]);
  Theorem closure = topology_implication("jordan-common-boundary", f, record, curve),
          center = center_on_trace(&ball, components.trace);
  Theorem members[2], onComponent[2], choices[2], connected[2], halfSubset[2], separated[2], disjoint[2];
  Symbol witness[2], u = components.side[0], v = components.side[1];
  disjoint[0] = components.disjoint;
  disjoint[1] = fol_rewrite(components.disjoint, set_disjoint_symmetric(u, v));
  Theorem reverseUnion = topology_equal_chain(topology_exact_under(g, set_lattice_commutative(true, v, u)), components.unionEq);
  separated[0] = partition_open(u, v, components.outside, components.open[0], components.open[1], disjoint[0], components.unionEq);
  separated[1] = partition_open(v, u, components.outside, components.open[1], components.open[0], disjoint[1], reverseUnion);
  for (unsigned i = 0; i < 2; ++i) {
    Theorem exists = ball_meets_supplied_side(&ball, &components, i, i ? logic_and_right(closure) : logic_and_left(closure), center);
    witness[i] = fol_witness(get_thm(exists)->y, true);
    members[i] = fol_exists_eliminate(exists);
    onComponent[i] = logic_and_right(members[i]);
    Theorem outside = given_component_outside(&components, i, witness[i], onComponent[i]);
    choices[i] = point_half_cases(&ball, components.trace, witness[i], logic_and_left(members[i]), outside);
    connected[i] = logic_from_truth(g, topology_truth("plane-half-ball-connected", ball.line[i], term(boolean.Pair, p, r)));
    halfSubset[i] = half_ball_avoids_trace(&ball, &components, i, g);
  }
  Theorem cases[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol h = term(boolean.And, g, set_in(witness[0], ball.half[i]));
    cases[i] = separation_for_half_assignment(&ball, &components, i, request, witness, logic_and_right(logic_assume(h)),
        choices[1], onComponent, halfSubset, connected, separated, disjoint, logic_and_left(marks), logic_and_right(marks));
  }
  Theorem result = topology_matched(logic_or_cases(choices[0], cases[0], cases[1]), law.y);
  fol_operators_end(folds, sizeof operators / sizeof *operators);
  subarc_end(&scopes);
  return result;
}

static Theorem jordan_transverse_separation(void) {
  const char *names[] = {"jordan-transverse-separation-with-components", "jordan-curve"};
  require_lemmas(names, sizeof names / sizeof *names);
  SubarcScopes scopes;
  subarc_begin(&scopes);
  FolOperator operators[] = {{require_plane_complement(topology_state), 0, 1}, {require_two_plane_components(topology_state), 0, 2},
    {require_plane_ball(topology_state), 0, 2}, {require_plane_side_value(topology_state), 0, 2},
    {require_real_less(topology_state), 0, 2}, {require_path_joined(topology_state), 0, 2}};
  FolFold folds[sizeof operators / sizeof *operators];
  fol_operators_begin(folds, sizeof operators / sizeof *operators, operators);
  ThmBody law = local_statement("jordan-transverse-separation");
  Theorem given = logic_assume(law.x), simple = logic_and_left(given);
  Theorem exists = topology_implication("jordan-curve", X, X, simple);
  Symbol record = fol_witness(get_thm(exists)->y, true);
  Theorem witness = fol_exists_eliminate(exists);
  Theorem result = topology_implication("jordan-transverse-separation-with-components", term(boolean.Pair, X, record), Y,
      bool_implications_conjoin(bool_implications_conjoin(simple, witness), logic_and_right(given)));
  result = topology_matched(result, law.y);
  fol_operators_end(folds, sizeof operators / sizeof *operators);
  subarc_end(&scopes);
  return result;
}

TopologyDerivation topology_local_separation_derivation(const char *name) {
  if (!strcmp(name, "jordan-arc-outside-ball")) return jordan_arc_outside_ball;
  if (!strcmp(name, "jordan-common-boundary")) return jordan_common_boundary;
  if (!strcmp(name, "plane-segment-in-ball")) return plane_segment_in_ball;
  if (!strcmp(name, "plane-half-ball-connected")) return plane_half_ball_connected;
  if (!strcmp(name, "jordan-transverse-separation-with-components")) return jordan_transverse_separation_with_components;
  if (!strcmp(name, "jordan-transverse-separation")) return jordan_transverse_separation;
  return NULL;
}
