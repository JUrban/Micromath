/* Boundary interfaces reuse the half-open preimage selection above. */
static Theorem closed_curve_cut_points(void) {
  const char *deps[] = {"closed-curve-two-arcs", "subarc-endpoints"};
  ca_prepare(deps, sizeof deps / sizeof *deps);
  require_real_theorem(topology_state, real_challenge("real-le-linear"));
  require_real_theorem(topology_state, real_challenge("real-le-antisymmetric"));
  real_one_positive(topology_state);
  SubarcScopes scopes;
  subarc_begin(&scopes);
  FolOperator ops[] = {{require_arc_decomposition(topology_state), 0, 2},
                       {require_wrapped_subarc(topology_state), 0, 2},
                       {require_intersection(topology_state), 0, 2}};
  FolFold folds[3];
  fol_operators_begin(folds, 3, ops);
  ThmBody law = ca_law("closed-curve-cut-points");
  Symbol g = law.x, f = X,
         whole = unary(require_curve_image(topology_state), f),
         points[] = {unary(boolean.P0, Y), unary(boolean.P1, Y)};
  Theorem given = logic_assume(g), closed = logic_and_left(given),
          tail = logic_and_right(given), members = logic_and_left(tail);
  ClosedParameter param[] = {
      ca_closed_parameter(f, points[0], closed, logic_and_left(members)),
      ca_closed_parameter(f, points[1], closed, logic_and_right(members))};
  Symbol t = param[0].parameter, u = param[1].parameter;
  Theorem parts[] = {subarc_half_parts(t, param[0].member),
                     subarc_half_parts(u, param[1].member)};
  Symbol bad = term(boolean.And, g, eq_value(t, u));
  Theorem same = topology_equal_chain(
      logic_weaken(bad, param[0].value),
      topology_guarded_argument(require_graph_apply(topology_state),
                                logic_and_right(logic_assume(bad)), f, true));
  same = topology_equal_chain(
      same, logic_eq_symmetry(logic_weaken(bad, param[1].value)));
  Theorem ne = topology_negate_after_contradiction(logic_contradiction(
      same, logic_weaken(bad, logic_and_right(tail)), boolean.False));
  Symbol le = require_real_le(topology_state);
  Theorem answers[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol lo = param[i].parameter, hi = param[1 - i].parameter,
           h = term(boolean.And, g, term(le, lo, hi)), env = ca_pair(lo, hi),
           r = term(require_subarc(topology_state), f, env),
           s = term(require_wrapped_subarc(topology_state), f, env);
    Theorem neq = logic_weaken(h, ne);
    if (i)
      neq = fol_rewrite(neq, proof_diagonal_congruence(
                                 boolean.Not, eq_symmetric_values(t, u)));
    Theorem order = subarc_strict_from_unequal(
        lo, hi, logic_weaken(h, logic_and_left(parts[i])),
        logic_weaken(h, logic_and_left(parts[1 - i])),
        logic_and_right(logic_assume(h)), neq);
    Theorem decomp = topology_implication(
        "closed-curve-two-arcs", f, env,
        bool_implications_conjoin(
            logic_weaken(h, closed),
            bool_implications_conjoin(
                bool_implications_conjoin(logic_weaken(h, param[i].member),
                                          logic_weaken(h, param[1 - i].member)),
                order)));
    Theorem data = fol_rewrite(
                decomp,
                topology_opened(require_arc_decomposition(topology_state),
                                whole, ca_pair(r, s))),
            arcs = logic_and_left(data), rest = logic_and_right(data),
            ends = logic_and_left(rest),
            cover = logic_and_left(logic_and_right(rest)),
            contact = logic_and_right(logic_and_right(rest));
    Theorem rend = topology_implication(
        "subarc-endpoints", f, env,
        bool_implications_conjoin(
            logic_weaken(h, logic_and_left(parts[i])),
            logic_weaken(h, logic_and_left(parts[1 - i]))));
    Theorem start = topology_equal_chain(
                logic_and_left(rend),
                logic_eq_symmetry(logic_weaken(h, param[i].value))),
            end = topology_equal_chain(
                logic_and_right(rend),
                logic_eq_symmetry(logic_weaken(h, param[1 - i].value)));
    Symbol witness = ca_pair(r, s);
    if (i) {
      witness = ca_pair(s, r);
      Symbol ri = unary(require_curve_image(topology_state), r),
             si = unary(require_curve_image(topology_state), s);
      cover = topology_equal_chain(
          topology_exact_under(h, set_lattice_commutative(true, si, ri)),
          cover);
      contact = topology_equal_chain(
          topology_exact_under(h, set_lattice_commutative(false, si, ri)),
          contact);
      Theorem newEnds =
          ca_pair_congruence(logic_and_right(ends), logic_and_left(ends));
      newEnds = topology_equal_chain(
          topology_exact_under(
              h, set_upair_commutative(ca_value(s, boolean.False),
                                       ca_value(s, boolean.True))),
          newEnds);
      contact = topology_equal_chain(contact, logic_eq_symmetry(newEnds));
      Theorem reversed =
          bool_implications_conjoin(logic_eq_symmetry(logic_and_right(ends)),
                                    logic_eq_symmetry(logic_and_left(ends)));
      decomp = fol_rewrite_reverse(
          bool_implications_conjoin(
              bool_implications_conjoin(logic_and_right(arcs),
                                        logic_and_left(arcs)),
              bool_implications_conjoin(
                  reversed, bool_implications_conjoin(cover, contact))),
          topology_opened(require_arc_decomposition(topology_state), whole,
                          witness));
      Theorem oldStart = start;
      start = topology_equal_chain(logic_and_left(ends), end);
      end = topology_equal_chain(logic_and_right(ends), oldStart);
    }
    answers[i] =
        fol_exists_intro(law.y, witness,
                         bool_implications_conjoin(
                             decomp, bool_implications_conjoin(start, end)));
  }
  Theorem result = logic_or_cases(
      logic_from_truth(g, real_truth(topology_state, "real-le-linear", t, u)),
      answers[0], answers[1]);
  fol_operators_end(folds, 3);
  subarc_end(&scopes);
  return result;
}

#include "definitions/jordan/boundary-windows.h"
#include "definitions/numerals.h"
#include "prover/rationals/calculation.h"
#include "prover/rationals/theorems.h"

static Theorem cw_real(RationalCalculator *c, RationalNumber n) {
  Symbol v = rational_number_value(c, n);
  return topology_chain(
      real_truth(topology_state, "real-rational", v, v),
      proof_diagonal_congruence(require_real(topology_state),
                                rational_number_normalized(c, n)));
}
static Theorem cw_fixed(RationalCalculator *c, RationalNumber n) {
  Symbol v = rational_number_value(c, n);
  return topology_exact_truth(logic_close(fol_apply_bounded(
      logic_from_truth(boolean.True,
                       real_truth(topology_state, "real-normalize", v, v)),
      logic_from_truth(boolean.True, cw_real(c, n)), NULL)));
}
/* Positive difference, then translation of order. Arithmetic stays in the
 * rational calculator; the real proof only uses the embedding and ring laws. */
static Theorem cw_less(RationalCalculator *c, RationalNumber an,
                       RationalNumber bn) {
  Symbol a = rational_number_value(c, an), b = rational_number_value(c, bn),
         sub = require_real_sub(topology_state),
         lt = require_real_less(topology_state),
         rs = require_rational_sub(topology_state),
         ra = require_rational_add(topology_state),
         difference = term(sub, b, a);
  RationalNumber minus, delta, z = {boolean.False, boolean.True};
  Theorem neg = rational_calculate_negate(c, an, &minus);
  Theorem calc = topology_chain(rational_open(topology_state, rs, b, a),
                                proof_congruence(ra, proof_refl(b), neg));
  calc = topology_chain(calc, rational_calculate_add(c, bn, minus, &delta));
  Theorem equation =
      proof_congruence(sub, proof_symm(rational_number_normalized(c, bn)),
                       proof_symm(rational_number_normalized(c, an)));
  equation = topology_chain(
      equation, real_equation(topology_state, "real-sub-rational", b, a));
  equation = topology_chain(equation, calc);
  Symbol d = rational_number_value(c, delta);
  Theorem pos = rational_number_not_le_zero(c, delta);
  theory_require(pos != 0, "strictly ordered boundary window parameters");
  pos = topology_chain(
      pos, proof_symm(rational_open(topology_state,
                                    require_rational_less(topology_state),
                                    boolean.False, d)));
  Theorem embed =
      proof_congruence(lt, proof_symm(rational_number_normalized(c, z)),
                       proof_symm(rational_number_normalized(c, delta)));
  embed =
      topology_chain(embed, real_equation(topology_state, "real-less-rational",
                                          boolean.False, d));
  pos = topology_chain(pos, proof_symm(embed));
  pos = topology_chain(pos, proof_congruence(lt, proof_refl(boolean.False),
                                             proof_symm(equation)));
  Theorem shifted = topology_strict_add(boolean.False, difference, a,
                                        logic_from_truth(boolean.True, pos));
  Theorem left = topology_chain(
      real_equation(topology_state, "real-add-comm", boolean.False, a),
      real_equation(topology_state, "real-add-zero", a, a));
  left = topology_chain(left, cw_fixed(c, an));
  Theorem right =
      topology_chain(topology_subtract_add_cancel(b, a), cw_fixed(c, bn));
  return logic_close(fol_rewrite(shifted, proof_congruence(lt, left, right)));
}
/* A closed interval stays in the half-open injection domain if its upper
 * endpoint is strictly below 1. No continuity or curve premise is needed. */
static Theorem cw_half_subset(Symbol a, Symbol b, Theorem low, Theorem high) {
  Symbol g = get_thm(low)->x, interval = ca_interval(a, b),
         half = require_real_half_unit_interval(topology_state),
         z = set_subset_witness(interval, half),
         h = term(boolean.And, g, set_in(z, interval));
  Theorem data = fol_rewrite(logic_and_right(logic_assume(h)),
                             topology_interval_member(z, a, b)),
          bounds = logic_and_right(data);
  Theorem l = topology_transitive(boolean.False, a, z, logic_weaken(h, low),
                                  logic_and_left(bounds)),
          u = topology_weak_strict(z, b, boolean.True, logic_and_right(bounds),
                                   logic_weaken(h, high));
  Theorem member = subarc_half_intro(z, logic_and_left(data), l, u);
  return set_subset_intro(interval, half, logic_curry(member));
}
static Theorem closed_curve_three_windows(void) {
  const char *deps[] = {"closed-interval-arc", "subarc-contained",
                        "subarc-image", "injective-curve-disjoint-images",
                        "separated-intervals-disjoint"};
  ca_prepare(deps, sizeof deps / sizeof *deps);
  RationalCalculator *calculator = rational_calculator_begin(topology_state);
  const unsigned numerators[] = {0, 1, 1, 3, 1, 5, 3, 1},
                 denominators[] = {1, 8, 4, 8, 2, 8, 4, 1};
  RationalNumber n[8];
  Symbol v[8];
  Theorem real[8], lt[8][8] = {{0}};
  for (unsigned i = 0; i < 8; ++i) {
    n[i] = (RationalNumber){
        definition_numeral_u64(topology_state, numerators[i]),
        definition_numeral_u64(topology_state, denominators[i])};
    v[i] = rational_number_value(calculator, n[i]);
    real[i] = cw_real(calculator, n[i]);
    if (i)
      lt[i - 1][i] = cw_less(calculator, n[i - 1], n[i]);
  }
  for (unsigned gap = 2; gap < 8; ++gap)
    for (unsigned i = 0; i + gap < 8; ++i) {
      unsigned j = i + gap;
      lt[i][j] = logic_close(topology_strict_weak(
          v[i], v[j - 1], v[j], logic_from_truth(boolean.True, lt[i][j - 1]),
          topology_strict_to_weak(
              v[j - 1], v[j], logic_from_truth(boolean.True, lt[j - 1][j]))));
    }
  SubarcScopes scopes;
  subarc_begin(&scopes);
  FolOperator ops[] = {{sets.Disjoint, 0, 2},
                       {require_three_boundary_windows(topology_state), 0, 2},
                       {require_closed_curve_windows(topology_state), 0, 1}};
  FolFold folds[3];
  fol_operators_begin(folds, 3, ops);
  ThmBody law = ca_law("closed-curve-three-windows");
  Symbol g = law.x, f = X,
         half = require_real_half_unit_interval(topology_state),
         image = require_curve_image(topology_state), whole = unary(image, f),
         at = require_graph_apply(topology_state), mid = v[4];
  Theorem closed = logic_assume(g), unit[8];
  for (unsigned i = 1; i < 7; ++i)
    unit[i] = subarc_unit_intro(
        v[i], logic_from_truth(g, real[i]),
        topology_strict_to_weak(boolean.False, v[i],
                                logic_from_truth(g, lt[0][i])),
        topology_strict_to_weak(v[i], boolean.True,
                                logic_from_truth(g, lt[i][7])));
  Theorem inject = logic_and_right(logic_and_right(fol_rewrite(
      closed,
      topology_opened(require_simple_closed_curve(topology_state), f, f))));
  inject = fol_rewrite_reverse(
      inject,
      topology_opened(require_graph_injective_on(topology_state), f, half));
  Symbol arcs[3], traces[3], marks[3], intervals[3];
  Theorem fact[3], members[3], subsets[3], images[3];
  for (unsigned i = 0; i < 3; ++i) {
    unsigned a = 2 * i + 1, b = 2 * i + 2;
    Symbol env = ca_pair(v[a], v[b]);
    arcs[i] = term(require_subarc(topology_state), f, env);
    traces[i] = unary(image, arcs[i]);
    marks[i] = term(at, arcs[i], mid);
    intervals[i] = ca_interval(v[a], v[b]);
    Theorem order = logic_from_truth(g, lt[a][b]);
    Theorem arc = topology_implication(
        "closed-interval-arc", f, env,
        bool_implications_conjoin(
            closed, bool_implications_conjoin(
                        bool_implications_conjoin(unit[a], unit[b]),
                        bool_implications_conjoin(
                            order, logic_or_intro(
                                       logic_from_truth(g, lt[0][a]),
                                       term(require_real_less(topology_state),
                                            v[b], boolean.True),
                                       false)))));
    Theorem contained =
        topology_implication("subarc-contained", f, env,
                             bool_implications_conjoin(unit[a], unit[b]));
    Theorem memberEq = curve_image_member(
        marks[i], arcs[i], require_real_unit_interval(topology_state));
    Symbol ex = get_thm(memberEq)->f;
    members[i] = fol_exists_intro(
        ex, mid,
        bool_implications_conjoin(
            unit[4],
            logic_from_truth(g, proof_equation(eq_reflexive(marks[i])))));
    members[i] = fol_rewrite_reverse(members[i], memberEq);
    members[i] = fol_rewrite_reverse(
        members[i], proof_congruence(sets.In, proof_refl(marks[i]),
                                     ca_image_unit(arcs[i])));
    fact[i] = bool_implications_conjoin(
        arc, bool_implications_conjoin(contained, members[i]));
    subsets[i] =
        cw_half_subset(v[a], v[b],
                       topology_strict_to_weak(boolean.False, v[a],
                                               logic_from_truth(g, lt[0][a])),
                       logic_from_truth(g, lt[b][7]));
    images[i] = subarc_ordered_image(f, v[a], v[b], order);
  }
  Theorem dis[3], ne[3];
  unsigned k = 0;
  for (unsigned i = 0; i < 3; ++i)
    for (unsigned j = i + 1; j < 3; ++j) {
      Theorem separated = topology_implication(
          "separated-intervals-disjoint", ca_pair(v[2 * i + 1], v[2 * i + 2]),
          ca_pair(v[2 * j + 1], v[2 * j + 2]),
          logic_from_truth(g, lt[2 * i + 2][2 * j + 1]));
      dis[k] = topology_implication(
          "injective-curve-disjoint-images", ca_pair(f, half),
          ca_pair(intervals[i], intervals[j]),
          bool_implications_conjoin(
              inject, bool_implications_conjoin(
                          bool_implications_conjoin(subsets[i], subsets[j]),
                          separated)));
      Theorem pairEq = logic_eq_congruence(boolean.Pair, images[i], images[j]);
      Theorem converted = fol_object_congruence(
          pairEq, term(sets.Disjoint, unary(boolean.P0, context.Bvar0),
                       unary(boolean.P1, context.Bvar0)));
      dis[k] =
          fol_eq_rewrite_bounded(dis[k], logic_eq_symmetry(converted), NULL);
      Symbol bad = term(boolean.And, g, eq_value(marks[i], marks[j]));
      Theorem notMember = set_disjoint_member(traces[i], traces[j], marks[i],
                                              logic_weaken(bad, dis[k]),
                                              logic_weaken(bad, members[i]));
      Theorem member = ca_member_rewrite(
          logic_weaken(bad, members[j]),
          logic_eq_symmetry(logic_and_right(logic_assume(bad))), traces[j]);
      ne[k++] = topology_negate_after_contradiction(
          logic_contradiction(member, notMember, boolean.False));
    }
  Theorem low = topology_strict_unequal(boolean.False, mid,
                                        logic_from_truth(g, lt[0][4]));
  low = fol_rewrite(
      low, proof_diagonal_congruence(boolean.Not,
                                     eq_symmetric_values(boolean.False, mid)));
  Theorem interior = bool_implications_conjoin(
      unit[4], bool_implications_conjoin(
                   low, topology_strict_unequal(
                            mid, boolean.True, logic_from_truth(g, lt[4][7]))));
  Theorem result = bool_implications_conjoin(
      interior, bool_implications_conjoin(
                    bool_implications_conjoin(
                        fact[0], bool_implications_conjoin(fact[1], fact[2])),
                    bool_implications_conjoin(
                        bool_implications_conjoin(
                            dis[0], bool_implications_conjoin(dis[1], dis[2])),
                        bool_implications_conjoin(
                            ne[0], bool_implications_conjoin(ne[1], ne[2])))));
  Symbol tuple = ca_pair(arcs[0], ca_pair(arcs[1], arcs[2]));
  result = fol_rewrite_reverse(
      result, topology_opened(require_three_boundary_windows(topology_state),
                              whole, tuple));
  result = fol_rewrite_reverse(
      result,
      proof_congruence(
          require_three_boundary_windows(topology_state), proof_refl(whole),
          topology_opened(require_closed_curve_windows(topology_state), f, f)));
  fol_operators_end(folds, 3);
  subarc_end(&scopes);
  rational_calculator_end(calculator);
  return result;
}
