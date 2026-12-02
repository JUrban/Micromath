#include "definitions/jordan/square-boundary.h"
#include "subarc-internal.h"
/* A small rectangle interface keeps each side folded throughout the loop
 * assembly. Opposite-side exclusion and adjacent-side contact use projections.
 */
static ThmBody sb_law(const char *name) {
  Symbol c =
      definition_require(topology_state, &jordan_challenge(name)->recipe);
  return topology_application(get_thm(topology_opened(c, X, Y))->f,
                              boolean.Impl);
}
static void sb_prepare(const char **names, size_t n) {
  for (size_t i = 0; i < n; ++i)
    require_topology_theorem(topology_state, jordan_challenge(names[i]));
}
static Theorem sb_value(Symbol f, Symbol t, Theorem unit) {
  return topology_implication("clamped-value", f, t, unit);
}
static Theorem simple_closed_clamped(void) {
  const char *deps[] = {"continuous-clamped", "clamped-value",
                        "half-unit-bounds"};
  sb_prepare(deps, 3);
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold folds[2];
  FolOperator ops[] = {{require_clamped_curve(topology_state), 0, 1},
                       {require_real_half_unit_interval(topology_state), 0, 0}};
  fol_operators_begin(folds, 2, ops);
  ThmBody law = sb_law("simple-closed-clamped");
  Symbol g = law.x, simple = require_simple_closed_curve(topology_state),
         apply = require_graph_apply(topology_state),
         clamped = unary(require_clamped_curve(topology_state), X);
  Theorem given = fol_rewrite(logic_assume(g), topology_opened(simple, X, X)),
          rest = logic_and_right(given);
  Theorem continuous =
      topology_implication("continuous-clamped", X, X, logic_and_left(given));
  Theorem ends = topology_equal_chain(
      sb_value(X, boolean.False, subarc_unit_endpoint(boolean.False, g)),
      topology_equal_chain(
          logic_and_left(rest),
          logic_eq_symmetry(sb_value(X, boolean.True,
                                     subarc_unit_endpoint(boolean.True, g)))));
  Theorem def = topology_opened(simple, clamped, clamped);
  Symbol all = topology_application(
                   topology_application(get_thm(def)->f, boolean.And).y,
                   boolean.And)
                   .y,
         w = fol_witness(all, false), a = unary(boolean.P0, w),
         b = unary(boolean.P1, w);
  ThmBody clause = topology_application(
              get_thm(fol_evaluate(w, fol_body(all, false)))->f, boolean.Impl),
          arrow = topology_application(clause.y, boolean.Impl);
  Symbol h = term(boolean.And, term(boolean.And, g, clause.x), arrow.x);
  Theorem members = logic_and_right(logic_and_left(logic_assume(h)));
  Theorem au = logic_and_left(topology_implication("half-unit-bounds", a, a,
                                                   logic_and_left(members))),
          bu = logic_and_left(topology_implication("half-unit-bounds", b, b,
                                                   logic_and_right(members)));
  Theorem equal = topology_equal_chain(
      logic_eq_symmetry(sb_value(X, a, au)),
      topology_equal_chain(logic_and_right(logic_assume(h)),
                           sb_value(X, b, bu)));
  Theorem source = fol_apply_bounded(
      fol_all_eliminate(logic_weaken(h, logic_and_right(rest)), w), members,
      NULL);
  Theorem inject = fol_all_intro(
      all, logic_curry(logic_curry(fol_apply_bounded(source, equal, NULL))));
  Theorem result = fol_rewrite_reverse(
      bool_implications_conjoin(continuous,
                                bool_implications_conjoin(ends, inject)),
      def);
  (void)apply;
  fol_operators_end(folds, 2);
  subarc_end(&scope);
  return result;
}
typedef struct {
  Symbol g, coords[4], side[4], trace[4], corner[4];
  Theorem typed[4], strict[2], fixed[4], arc[4], ends[4], image[4];
} Rectangle;
static Theorem sb_fixed(Symbol x, Theorem real) {
  return fol_apply_bounded(
      logic_from_truth(get_thm(real)->x,
                       real_truth(topology_state, "real-normalize", x, x)),
      real, NULL);
}
static Theorem sb_member_set(Theorem m, Symbol p, Theorem eq) {
  return fol_eq_rewrite_bounded(
      m, topology_guarded_argument(sets.In, eq, p, true), NULL);
}
static Theorem sb_pair_point(Symbol p, Theorem real, Theorem imag,
                             Theorem typed) {
  Symbol g = get_thm(typed)->x, pair = require_complex_pair(topology_state),
         im = unary(require_complex_imag_part(topology_state), p);
  Theorem out = topology_equal_chain(
      logic_eq_symmetry(complex_fixed(p, typed)),
      topology_exact_under(
          g, proof_symm(complex_equation(topology_state, "cpx-pair-roundtrip",
                                         p, p))));
  out = topology_equal_chain(out,
                             topology_guarded_argument(pair, real, im, false));
  Symbol x = topology_application(get_thm(real)->y, equality_axioms.Eq).y;
  return topology_equal_chain(out,
                              topology_guarded_argument(pair, imag, x, true));
}
static void sb_rectangle(Rectangle *r, Theorem input) {
  memset(r, 0, sizeof(*r));
  r->g = get_thm(input)->x;
  r->coords[0] = boolean.P0;
  r->coords[1] = boolean.P1;
  r->coords[2] = unary(boolean.P0, Y);
  r->coords[3] = unary(boolean.P1, Y);
  Theorem first = logic_and_left(input), rest = logic_and_right(input),
          second = logic_and_left(rest), strict = logic_and_right(rest);
  r->typed[0] = logic_and_left(first);
  r->typed[1] = logic_and_right(first);
  r->typed[2] = logic_and_left(second);
  r->typed[3] = logic_and_right(second);
  r->strict[0] = logic_and_left(strict);
  r->strict[1] = logic_and_right(strict);
  for (unsigned i = 0; i < 4; ++i)
    r->fixed[i] = sb_fixed(r->coords[i], r->typed[i]);
  Symbol pair = require_complex_pair(topology_state),
         h = require_horizontal_segment(topology_state),
         v = require_vertical_segment(topology_state),
         rev = require_reversed_curve(topology_state),
         image = require_curve_image(topology_state),
         at = require_graph_apply(topology_state);
  unsigned xs[] = {0, 1, 1, 0}, ys[] = {2, 2, 3, 3};
  for (unsigned i = 0; i < 4; ++i)
    r->corner[i] = term(pair, r->coords[xs[i]], r->coords[ys[i]]);
  for (unsigned i = 0; i < 4; ++i) {
    bool vertical = i % 2;
    Symbol span = vertical ? Y : X,
           c = r->coords[vertical ? (i == 1 ? 1 : 0) : (i == 0 ? 2 : 3)],
           raw = term(vertical ? v : h, span, c);
    r->side[i] = i < 2 ? raw : unary(rev, raw);
    r->trace[i] = unary(image, r->side[i]);
    Theorem a = topology_implication(vertical ? "vertical-segment-arc"
                                              : "horizontal-segment-arc",
                                     span, c, r->strict[vertical]);
    Theorem ends = logic_from_truth(
        r->g, topology_truth(vertical ? "vertical-segment-endpoints"
                                      : "horizontal-segment-endpoints",
                             span, c));
    r->arc[i] = i < 2 ? a : topology_implication("arc-reversed", raw, raw, a);
    if (i >= 2) {
      Theorem swaps = logic_from_truth(
          r->g, topology_truth("reversed-endpoints", raw, raw));
      ends = bool_implications_conjoin(
          topology_equal_chain(logic_and_left(swaps), logic_and_right(ends)),
          topology_equal_chain(logic_and_right(swaps), logic_and_left(ends)));
      r->image[i] =
          logic_from_truth(r->g, topology_truth("reversed-image", raw, raw));
    }
    r->ends[i] = ends;
    (void)at;
  }
}
/* Membership on an oriented side determines its stationary coordinate. */
static Theorem sb_stationary(Rectangle *r, unsigned i, Symbol p,
                             Theorem member) {
  Symbol g = get_thm(member)->x,
         c = r->coords[i % 2 ? (i == 1 ? 1 : 0) : (i == 0 ? 2 : 3)],
         span = i % 2 ? Y : X;
  if (i >= 2)
    member = sb_member_set(member, p, logic_weaken(g, r->image[i]));
  Theorem coordinates = topology_implication(
      i % 2 ? "vertical-segment-coordinates" : "horizontal-segment-coordinates",
      span, term(boolean.Pair, c, p), member);
  return topology_equal_chain(
      logic_and_left(coordinates),
      logic_weaken(g, r->fixed[i % 2 ? (i == 1 ? 1 : 0) : (i == 0 ? 2 : 3)]));
}
/* Prove a common point is the shared corner (adjacent), or false (opposite). */
static Theorem sb_contact(Rectangle *r, unsigned i, unsigned j, Symbol p,
                          Theorem first, Theorem second) {
  Symbol g = get_thm(first)->x;
  Theorem a = sb_stationary(r, i, p, first), b = sb_stationary(r, j, p, second);
  if (i % 2 == j % 2) {
    Theorem same = topology_equal_chain(logic_eq_symmetry(a), b);
    Symbol low = r->coords[i % 2 ? 0 : 2], high = r->coords[i % 2 ? 1 : 3];

    /* For vertical sides the increasing side order is high then low. */
    if (i % 2 || i > j)
      same = logic_eq_symmetry(same);
    Theorem ne = logic_weaken(
        g, topology_strict_unequal(low, high, r->strict[i % 2 ? 0 : 1]));
    return logic_contradiction(same, ne, boolean.False);
  }
  Theorem cont = logic_and_left(
      fol_rewrite(logic_weaken(g, r->arc[i]),
                  topology_opened(require_plane_arc(topology_state), r->side[i],
                                  r->side[i])));
  Theorem connected = topology_implication("continuous-curve-image", r->side[i],
                                           r->side[i], cont);
  Theorem sub = logic_and_left(fol_rewrite(
      connected, topology_opened(require_plane_connected(topology_state),
                                 r->trace[i], r->trace[i])));
  Theorem typed = topology_subset_member(
      p, r->trace[i], require_complex_set(topology_state), sub, first);
  return sb_pair_point(p, i % 2 ? a : b, i % 2 ? b : a, typed);
}
static Theorem sb_contact_subset(Rectangle *r, unsigned i, unsigned j) {
  unsigned k = (i + 1) % 4 == j ? j : i;
  Symbol both = set_intersect2(r->trace[i], r->trace[j]),
         single = set_singleton(r->corner[k]),
         p = set_subset_witness(both, single),
         g = term(boolean.And, r->g, set_in(p, both));
  Theorem members =
      fol_rewrite(logic_and_right(logic_assume(g)),
                  set_intersection_membership(p, r->trace[i], r->trace[j]));
  Theorem eq =
      sb_contact(r, i, j, p, logic_and_left(members), logic_and_right(members));
  return set_subset_intro(both, single,
                          logic_curry(fol_rewrite_reverse(
                              eq, set_singleton_membership(p, r->corner[k]))));
}
static Theorem rectangle_boundary_simple(void) {
  const char *deps[] = {"simple-closed-clamped",
                        "horizontal-segment-arc",
                        "vertical-segment-arc",
                        "horizontal-segment-endpoints",
                        "vertical-segment-endpoints",
                        "arc-reversed",
                        "reversed-endpoints",
                        "reversed-image",
                        "horizontal-segment-coordinates",
                        "vertical-segment-coordinates",
                        "continuous-curve-image",
                        "arc-concat",
                        "arc-cycle",
                        "concat-endpoints",
                        "concat-image"};
  sb_prepare(deps, sizeof(deps) / sizeof(*deps));
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold folds[5];
  FolOperator ops[] = {{require_horizontal_segment(topology_state), 0, 2},
                       {require_vertical_segment(topology_state), 0, 2},
                       {require_concat_curve(topology_state), 0, 2},
                       {require_clamped_curve(topology_state), 0, 1},
                       {require_rectangle_boundary_loop(topology_state), 0, 2}};
  fol_operators_begin(folds, 5, ops);
  ThmBody law = sb_law("rectangle-boundary-simple");
  Rectangle r;
  sb_rectangle(&r, logic_assume(law.x));
  Symbol g = r.g, join = require_concat_curve(topology_state),
         at = require_graph_apply(topology_state),
         image = require_curve_image(topology_state);
  Theorem arcs[2], images[2], ends[2];
  Symbol halves[2];
  for (unsigned k = 0; k < 2; ++k) {
    unsigned i = 2 * k, j = i + 1;
    halves[k] = term(join, r.side[i], r.side[j]);
    Theorem same =
        topology_equal_chain(logic_and_right(r.ends[i]),
                             logic_eq_symmetry(logic_and_left(r.ends[j])));
    Theorem only = sb_contact_subset(&r, i, j);
    only = fol_eq_rewrite_bounded(
        only,
        topology_guarded_argument(
            sets.Subset,
            fol_object_congruence(logic_eq_symmetry(logic_and_right(r.ends[i])),
                                  unary(sets.Singleton, context.Bvar0)),
            set_intersect2(r.trace[i], r.trace[j]), true),
        NULL);
    arcs[k] = topology_implication(
        "arc-concat", r.side[i], r.side[j],
        bool_implications_conjoin(bool_implications_conjoin(r.arc[i], r.arc[j]),
                                  bool_implications_conjoin(same, only)));
    images[k] =
        topology_implication("concat-image", r.side[i], r.side[j], same);
    Theorem e = logic_from_truth(
        g, topology_truth("concat-endpoints", r.side[i], r.side[j]));
    ends[k] = bool_implications_conjoin(
        topology_equal_chain(logic_and_left(e), logic_and_left(r.ends[i])),
        topology_equal_chain(logic_and_right(e), logic_and_right(r.ends[j])));
  }
  Symbol traces[] = {unary(image, halves[0]), unary(image, halves[1])},
         both = set_intersect2(traces[0], traces[1]),
         target = term(sets.Upair, term(at, halves[0], boolean.True),
                       term(at, halves[0], boolean.False)),
         p = set_subset_witness(both, target),
         h = term(boolean.And, g, set_in(p, both));
  Theorem members =
      fol_rewrite(logic_and_right(logic_assume(h)),
                  set_intersection_membership(p, traces[0], traces[1]));
  Theorem choices[2];
  for (unsigned k = 0; k < 2; ++k)
    choices[k] = fol_rewrite(
        sb_member_set(k ? logic_and_right(members) : logic_and_left(members), p,
                      logic_weaken(h, images[k])),
        set_union2_membership(p, r.trace[2 * k], r.trace[2 * k + 1]));
  Theorem branches[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol hi = term(boolean.And, h, set_in(p, r.trace[i]));
    Theorem bs[2];
    for (unsigned j = 2; j < 4; ++j) {
      Symbol hj = term(boolean.And, hi, set_in(p, r.trace[j]));
      Theorem eq =
          sb_contact(&r, i, j, p, logic_extract(hj, set_in(p, r.trace[i])),
                     logic_and_right(logic_assume(hj)));
      if (i % 2 == j % 2)
        bs[j - 2] = logic_contradiction(
            eq,
            logic_from_truth(
                hj,
                boolean_tautology(unary(boolean.Not, boolean.False), 0, NULL)),
            set_in(p, target));
      else {
        unsigned corner = (i + 1) % 4 == j ? j : i;
        Theorem end =
            corner == 2 ? logic_and_right(ends[0]) : logic_and_left(ends[0]);
        eq = topology_equal_chain(eq, logic_eq_symmetry(logic_weaken(hj, end)));
        bs[j - 2] = subarc_pair_member(p, term(at, halves[0], boolean.True),
                                       term(at, halves[0], boolean.False), eq,
                                       corner == 0);
      }
    }
    branches[i] = logic_or_cases(logic_weaken(hi, choices[1]), bs[0], bs[1]);
  }
  Theorem subset = set_subset_intro(
      both, target,
      logic_curry(logic_or_cases(choices[0], branches[0], branches[1])));
  Theorem matching = bool_implications_conjoin(
      topology_equal_chain(logic_and_right(ends[0]),
                           logic_eq_symmetry(logic_and_left(ends[1]))),
      topology_equal_chain(logic_and_left(ends[0]),
                           logic_eq_symmetry(logic_and_right(ends[1]))));
  Theorem cycle = topology_implication(
      "arc-cycle", halves[0], halves[1],
      bool_implications_conjoin(bool_implications_conjoin(arcs[0], arcs[1]),
                                bool_implications_conjoin(matching, subset)));
  cycle = topology_implication("simple-closed-clamped",
                               term(join, halves[0], halves[1]), Y, cycle);
  cycle = fol_rewrite(
      cycle, proof_diagonal_congruence(
                 require_simple_closed_curve(topology_state),
                 proof_symm(topology_opened(
                     require_rectangle_boundary_loop(topology_state), X, Y))));
  fol_operators_end(folds, 5);
  subarc_end(&scope);
  return cycle;
}
#include "square-boundary-coordinates.inc"
#include "square-boundary-image.inc"
#include "square-boundary-ports.inc"
#include "square-boundary-radius.inc"

TopologyDerivation topology_square_boundary_derivation(const char *name) {
  if (!strcmp(name, "square-port-frame"))return square_port_frame;
  if (!strcmp(name, "square-boundary-ports"))
    return square_boundary_ports;
  if (!strcmp(name, "rectangle-boundary-image"))
    return rectangle_boundary_image;
  if (!strcmp(name, "square-boundary-loop"))
    return square_boundary_loop_law;
  if (!strcmp(name, "closed-curve-half-parameter"))
    return closed_curve_half_parameter;
  if (!strcmp(name, "square-boundary-coordinates"))
    return square_boundary_coordinates;
  if (!strcmp(name, "square-boundary-radius"))
    return square_boundary_radius;
  if (!strcmp(name, "square-boundary-value-radius"))
    return square_boundary_value_radius;
  if (!strcmp(name, "simple-closed-clamped"))
    return simple_closed_clamped;
  if (!strcmp(name, "rectangle-boundary-simple"))
    return rectangle_boundary_simple;
  return NULL;
}
