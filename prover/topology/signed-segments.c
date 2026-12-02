#include "definitions/jordan/oriented-lines.h"
#include "prover/jordan/subarc-internal.h"

Theorem topology_left_member(Symbol line, Symbol z) {
  Theorem def = topology_opened(require_plane_left_side(topology_state), line, line);
  ThmBody select = topology_application(get_thm(def)->f, require_select(topology_state));
  Theorem member = set_select_membership(z, select.x, select.y);
  Theorem expanded = topology_chain(proof_congruence(sets.In, proof_refl(z), def), member);
  return topology_chain(expanded,
      proof_congruence(boolean.And, proof_refl(set_in(z, select.x)), fol_evaluate(z, select.y)));
}

Theorem topology_side_fixed(Symbol line, Symbol z) {
  Symbol sub = require_real_sub(topology_state), to = require_to_real(topology_state);
  Theorem form = topology_opened(require_plane_side_value(topology_state), line, z);
  ThmBody body = topology_application(get_thm(form)->f, sub);
  Theorem normalized = real_operation_normalized(topology_state, sub, body.x, body.y);
  return topology_chain(topology_chain(proof_diagonal_congruence(to, form), normalized), proof_symm(form));
}

/* Align the real interval traversal of the two side values with the
 * determinant interpolation, without opening either real value. */
static Theorem segment_side_parameter(Symbol line, Symbol ends, Symbol t, Theorem realT) {
  Symbol side = require_plane_side_value(topology_state),
         a = unary(boolean.P0, ends), b = unary(boolean.P1, ends),
         x = term(side, line, a), y = term(side, line, b),
         mul = require_real_mul(topology_state), sub = require_real_sub(topology_state),
         add = require_real_add(topology_state), to = require_to_real(topology_state),
         tn = unary(to, t), weight = term(sub, boolean.True, t),
         g = get_thm(realT)->x;
  Theorem interval = topology_implication("segment-parameter-value", term(boolean.Pair, x, y), t, realT);
  Theorem weights = topology_interpolation_convex(x, y, t);
  Theorem commuteX = real_equation(topology_state, "real-mul-comm", x, weight);
  Theorem commuteY = real_equation(topology_state, "real-mul-comm", y, t);
  Theorem normalizedWeight = proof_symm(real_sub_inputs_normalized(topology_state, boolean.True, t));
  normalizedWeight = topology_chain(normalizedWeight, proof_congruence(sub, real_one_normalized(topology_state), proof_refl(tn)));
  Theorem simplifyX = topology_chain(commuteX, proof_congruence(mul, normalizedWeight, proof_refl(x)));
  Theorem normalizedProduct = proof_symm(real_mul_inputs_normalized(topology_state, t, y));
  normalizedProduct = topology_chain(normalizedProduct, proof_congruence(mul, proof_refl(tn), topology_side_fixed(line, b)));
  Theorem simplifyY = topology_chain(commuteY, normalizedProduct);
  weights = topology_chain(weights, proof_congruence(add, simplifyX, simplifyY));
  Theorem measured = topology_equal_chain(interval, topology_exact_under(g, weights));
  Theorem oriented = logic_from_truth(g, topology_truth("plane-side-interpolation", line, term(boolean.Pair, ends, t)));
  return topology_equal_chain(measured, logic_eq_symmetry(oriented));
}

static Theorem plane_segment_left(void) {
  const char *names[] = {"plane-segment-curve", "plane-segment-value", "plane-side-interpolation",
                         "segment-parameter-value", "segment-parameter-range"};
  for (size_t i = 0; i < sizeof names / sizeof *names; ++i)
    require_topology_theorem(topology_state, jordan_challenge(names[i]));
  require_real_theorem(topology_state, real_challenge("real-set-membership"));
  require_real_theorem(topology_state, real_challenge("real-mul-comm"));
  SubarcScopes scopes;
  subarc_begin(&scopes);

  Symbol left = require_plane_left_side(topology_state), side = require_plane_side_value(topology_state),
         seg = require_plane_segment_curve(topology_state), offset = require_plane_line_offset(topology_state),
         path = require_path_in(topology_state), img = require_curve_image(topology_state),
         imageOn = require_curve_image_on(topology_state), to = require_to_real(topology_state),
         add = require_real_add(topology_state), sub = require_real_sub(topology_state),
         mul = require_real_mul(topology_state), at = require_graph_apply(topology_state),
         comp = require_plane_complement(topology_state), lt = require_real_less(topology_state);
  FolOperator operators[] = {{left, 0, 1}, {side, 0, 2}, {seg, 0, 2}, {offset, 0, 2},
                             {path, 0, 2}, {sets.Image, 2, 2}, {to, 0, 1}, {add, 0, 2},
                             {sub, 0, 2}, {mul, 0, 2}, {comp, 0, 1}};
  FolFold folds[11];
  fol_operators_begin(folds, 11, operators);

  const DefinitionChallenge *challenge = jordan_challenge("plane-segment-left");
  Symbol stmt = definition_require(topology_state, &challenge->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(stmt, X, Y))->f, boolean.Impl);
  Symbol a = unary(boolean.P0, Y), b = unary(boolean.P1, Y),
         ca = term(side, X, a), cb = term(side, X, b),
         f = term(seg, a, b), region = unary(left, X), trace = unary(img, f),
         unit = require_real_unit_interval(topology_state),
         g = law.x, z = set_subset_witness(trace, region), h = term(boolean.And, g, set_in(z, trace));
  Theorem given = logic_assume(g), marked = logic_and_left(given);
  Theorem aSide = fol_rewrite(logic_and_left(marked), topology_left_member(X, a));
  Theorem bSide = fol_rewrite(logic_and_right(marked), topology_left_member(X, b));
  Theorem typed = bool_implications_conjoin(logic_and_left(aSide), logic_and_left(bSide));
  Theorem distinct = logic_and_right(given);
  Theorem sa = logic_and_right(aSide), sb = logic_and_right(bSide);
  Theorem curve = topology_implication("plane-segment-curve", a, b, bool_implications_conjoin(typed, distinct));
  Theorem continuous = logic_and_left(curve);
  Theorem imageForm = topology_chain(topology_opened(img, f, f), proof_symm(topology_opened(imageOn, f, unit)));
  Theorem inside = fol_rewrite(logic_and_right(logic_assume(h)), proof_congruence(sets.In, proof_refl(z), imageForm));
  Theorem ex = fol_rewrite(inside, curve_image_member(z, f, unit));
  Symbol t = fol_witness(get_thm(ex)->y, true);
  Theorem witness = fol_exists_eliminate(ex), unitT = logic_and_left(witness), realT = subarc_real(t, unitT);
  Theorem zValue = topology_matched(logic_and_right(witness), eq_value(z, term(at, f, t)));
  Theorem value = topology_implication("plane-segment-value", Y, t,
      bool_implications_conjoin(logic_weaken(h, typed), bool_implications_conjoin(logic_weaken(h, distinct), realT)));
  value = topology_equal_chain(zValue, value);

  Symbol min = term(require_real_min(topology_state), ca, cb), max = term(require_real_max(topology_state), ca, cb),
         parameter = term(at, term(require_segment_parameter(topology_state), ca, cb), t), zero = boolean.False;
  Theorem interval = topology_implication("segment-parameter-range", term(boolean.Pair, ca, cb), t, unitT);
  Theorem bounds = logic_and_right(fol_rewrite(interval, topology_interval_member(parameter, min, max)));
  Theorem positiveMin = topology_minimum_positive(ca, cb, sa, sb);
  Theorem sign = topology_strict_weak(zero, min, parameter, logic_weaken(h, positiveMin), logic_and_left(bounds));
  Theorem interpolated = segment_side_parameter(X, Y, t, realT);
  Theorem measured = topology_guarded_argument(side, value, X, true);
  Theorem equal = topology_equal_chain(interpolated, logic_eq_symmetry(measured));
  sign = fol_eq_rewrite_bounded(sign, topology_guarded_argument(lt, equal, zero, true), NULL);

  Theorem input = fol_rewrite_reverse(realT, real_equation(topology_state, "real-set-membership", t, t));
  Theorem member = topology_curve_map_output(f, t, logic_weaken(h, continuous), input);
  member = fol_eq_rewrite_bounded(member,
      topology_guarded_argument(sets.In, logic_eq_symmetry(zValue), require_complex_set(topology_state), false), NULL);
  Theorem inSide = fol_rewrite_reverse(bool_implications_conjoin(member, sign), topology_left_member(X, z));
  Theorem subset = set_subset_intro(trace, region, logic_curry(topology_matched(inSide, set_in(z, region))));
  Theorem result = fol_rewrite_reverse(bool_implications_conjoin(continuous, subset), topology_opened(path, f, region));
  fol_operators_end(folds, 11);
  subarc_end(&scopes);
  return result;
}

TopologyDerivation topology_signed_segments_derivation(const char *name) {
  if (!strcmp(name, "plane-segment-left")) return plane_segment_left;
  return NULL;
}
