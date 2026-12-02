#include "definitions/jordan/oriented-lines.h"
#include "definitions/jordan/annulus.h"
#include "definitions/jordan/fan.h"
#include "internal.h"
#include "prover/jordan/subarc-internal.h"

static Symbol determinant(const Symbol coords[6], unsigned tail, unsigned head) {
  Symbol sub = require_real_sub(topology_state), mul = require_real_mul(topology_state);
  Symbol dx = term(sub, coords[head], coords[tail]);
  Symbol dy = term(sub, coords[head + 3], coords[tail + 3]);
  Symbol px = term(sub, coords[2], coords[tail]);
  Symbol py = term(sub, coords[5], coords[tail + 3]);
  return term(sub, term(mul, dx, py), term(mul, dy, px));
}

static Theorem plane_side_reversal(void) {
  Symbol side = require_plane_side_value(topology_state),
         neg = require_real_neg(topology_state),
         swapped = term(boolean.Pair, boolean.P1, boolean.P0);
  Symbol points[] = {boolean.P0, boolean.P1, Y}, atoms[6];
  Theorem normalized[6];
  for (unsigned j = 0; j < 2; ++j) {
    Symbol coord = j ? require_complex_imag_part(topology_state)
                     : require_complex_real_part(topology_state);
    for (unsigned i = 0; i < 3; ++i) {
      atoms[j * 3 + i] = unary(coord, points[i]);
      normalized[j * 3 + i] = complex_coordinate_normalized(topology_state, j != 0, points[i]);
    }
  }
  Symbol reversed = determinant(atoms, 1, 0), forward = unary(neg, determinant(atoms, 0, 1));
  Theorem identity = real_polynomial_equal(topology_state, reversed, forward, 6, atoms, normalized);
  FolOperator operators[] = {{require_complex_real_part(topology_state), 0, 1},
                             {require_complex_imag_part(topology_state), 0, 1},
                             {require_real_sub(topology_state), 0, 2},
                             {require_real_mul(topology_state), 0, 2}, {neg, 0, 1}};
  FolFold folds[5];
  fol_operators_begin(folds, 5, operators);
  Theorem left = topology_opened(side, swapped, Y);
  left = topology_chain(left, fol_equal(get_thm(left)->f, reversed));
  Theorem right = proof_diagonal_congruence(neg, topology_opened(side, X, Y));
  right = topology_chain(right, fol_equal(get_thm(right)->f, forward));
  Theorem result = eq_introduce(topology_chain(topology_chain(left, identity), proof_symm(right)));
  fol_operators_end(folds, 5);
  return result;
}

static Theorem distance_fixed(Symbol a, Symbol b) {
  Symbol max = require_real_max(topology_state), to = require_to_real(topology_state);
  Theorem form = topology_distance_coordinates(a, b);
  ThmBody args = topology_application(get_thm(form)->f, max);
  Theorem normalize = real_operation_normalized(topology_state, max, args.x, args.y);
  return topology_chain(topology_chain(proof_diagonal_congruence(to, form), normalize),
                        proof_symm(form));
}

static Theorem plane_unit_ray(void) {
  const char *names[] = {"distance-positive", "plane-similarity-surjective",
                         "plane-similarity-radius"};
  for (size_t i = 0; i < sizeof names / sizeof *names; ++i)
    require_topology_theorem(topology_state, jordan_challenge(names[i]));
  const char *complexNames[] = {"cpx-normalize", "cpx-set-membership", "cpx-pair-valid"};
  for (size_t i = 0; i < sizeof complexNames / sizeof *complexNames; ++i)
    require_complex_theorem(topology_state, complex_challenge(complexNames[i]));
  real_ordered_product_prepare(topology_state);

  FolFold base[12], folds[5];
  topology_uniform_scopes(base);
  Symbol c = require_complex_set(topology_state), d = require_plane_distance(topology_state),
         unscale = require_plane_unscale(topology_state), sim = require_plane_similarity(topology_state),
         pair = require_complex_pair(topology_state),
         mul = require_real_mul(topology_state), inv = require_real_inv(topology_state),
         zero = boolean.False, one = boolean.True,
         r = term(d, Y, X), data = term(boolean.Pair, X, r), v = term(unscale, data, Y),
         rv = term(d, v, zero);
  FolOperator operators[] = {{unscale, 0, 2}, {sim, 0, 2}, {pair, 0, 2},
                             {mul, 0, 2}, {inv, 0, 1}};
  fol_operators_begin(folds, 5, operators);

  const DefinitionChallenge *challenge = jordan_challenge("plane-unit-ray");
  Symbol statement = definition_require(topology_state, &challenge->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(statement, X, Y))->f, boolean.Impl);
  Symbol g = law.x;
  Theorem given = logic_assume(g), typed = logic_and_left(given),
          xFixed = complex_fixed(X, logic_and_left(typed)), yFixed = complex_fixed(Y, logic_and_right(typed));
  Theorem fixed = fol_object_congruence(
      xFixed, unary(boolean.Not, eq_value(ctx_lift(Y), context.Bvar0)));
  Theorem neq = fol_rewrite(logic_and_right(given), proof_diagonal_congruence(boolean.Not, eq_symmetric_values(X, Y)));
  neq = fol_eq_rewrite_bounded(neq, logic_eq_symmetry(fixed), NULL);
  fixed = fol_object_congruence(
      yFixed, unary(boolean.Not, eq_value(context.Bvar0, ctx_lift(unary(require_to_cpx(topology_state), X)))));
  neq = fol_eq_rewrite_bounded(neq, logic_eq_symmetry(fixed), NULL);
  Theorem pos = topology_implication("distance-positive", Y, X, neq);
  Theorem fromRay = topology_equal_chain(
      topology_implication("plane-similarity-surjective", data, Y, pos), yFixed);
  Theorem radius = topology_implication("plane-similarity-radius", data, v,
                                          topology_strict_to_weak(zero, r, pos));
  Theorem sameRadius = topology_equal_chain(
      topology_guarded_argument(d, logic_eq_symmetry(fromRay), X, false), radius);
  Theorem equation = topology_equal_chain(
      topology_exact_under(g, real_equation(topology_state, "real-mul-comm", rv, r)),
      logic_eq_symmetry(sameRadius));
  equation = topology_guarded_argument(mul, equation, unary(inv, r), false);
  equation = topology_equal_chain(equation, real_positive_inverse_product(topology_state, r, pos));
  Theorem cancel = real_positive_product_cancel(topology_state, rv, r, pos);
  Theorem norm = distance_fixed(v, zero);
  Theorem unit = topology_equal_chain(
      topology_equal_chain(topology_exact_under(g, proof_symm(norm)), logic_eq_symmetry(cancel)),
      equation);

  Theorem form = topology_opened(unscale, data, Y);
  ThmBody coordinate = topology_application(get_thm(form)->f, pair);
  Theorem valid = complex_truth(topology_state, "cpx-pair-valid", coordinate.x, coordinate.y);
  Theorem member = fol_rewrite_reverse(logic_from_truth(g, valid),
                                      complex_equation(topology_state, "cpx-set-membership",
                                                       get_thm(form)->f, get_thm(form)->f));
  member = fol_rewrite_reverse(member, proof_congruence(sets.In, form, proof_refl(c)));
  Theorem result = bool_implications_conjoin(member, bool_implications_conjoin(unit, fromRay));
  fol_operators_end(folds, 5);
  topology_uniform_end(base);
  return result;
}

static Theorem similarity_zero(Symbol p, Symbol v) {
  Symbol sim = require_plane_similarity(topology_state),
         pair = require_complex_pair(topology_state),
         add = require_real_add(topology_state), mul = require_real_mul(topology_state);
  Theorem form = topology_opened(sim, term(boolean.Pair, p, boolean.False), v);
  ThmBody body = topology_application(get_thm(form)->f, pair);
  Symbol project[] = {require_complex_real_part(topology_state), require_complex_imag_part(topology_state)};
  Symbol coords[] = {body.x, body.y};
  Theorem axes[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol origin = unary(project[i], p), direction = unary(project[i], v);
    Theorem product = topology_chain(real_equation(topology_state, "real-mul-comm", boolean.False, direction),
                                     real_equation(topology_state, "real-mul-zero", direction, direction));
    axes[i] = fol_equal(coords[i], term(add, origin, term(mul, boolean.False, direction)));
    axes[i] = topology_chain(axes[i], proof_congruence(add, proof_refl(origin), product));
    axes[i] = topology_chain(axes[i], real_equation(topology_state, "real-add-zero", origin, origin));
    axes[i] = topology_chain(axes[i], complex_coordinate_normalized(topology_state, i != 0, p));
  }
  Theorem zero = topology_chain(form, proof_congruence(pair, axes[0], axes[1]));
  return topology_chain(zero, complex_equation(topology_state, "cpx-pair-roundtrip", p, p));
}

static Theorem segment_scaled_value(Symbol p, Symbol scale, Symbol v, Symbol t,
                                    Theorem vFixed, Theorem realT) {
  Symbol pack = term(boolean.Pair, p, scale),
         constant = unary(require_constant_curve(topology_state), v),
         pair = term(boolean.Pair, p, term(require_graph_apply(topology_state), scale, t));
  Theorem value = topology_implication("scaled-curve-value", term(boolean.Pair, pack, constant), t, realT);
  Theorem direction = topology_implication("constant-value", v, t, realT);
  direction = topology_equal_chain(direction, vFixed);
  return topology_equal_chain(value,
      topology_guarded_argument(require_plane_similarity(topology_state), direction, pair, true));
}

static Theorem plane_segment_curve(void) {
  const char *names[] = {"plane-unit-ray", "continuous-scaled-unit-curve", "continuous-constant",
                         "segment-parameter-continuous", "segment-parameter-endpoints",
                         "constant-value", "scaled-curve-value"};
  for (size_t i = 0; i < sizeof names / sizeof *names; ++i)
    require_topology_theorem(topology_state, jordan_challenge(names[i]));
  require_real_theorem(topology_state, real_challenge("real-mul-comm"));
  require_real_theorem(topology_state, real_challenge("real-mul-zero"));
  require_real_theorem(topology_state, real_challenge("real-add-zero"));
  require_complex_theorem(topology_state, complex_challenge("cpx-pair-roundtrip"));
  SubarcScopes scopes;
  subarc_begin(&scopes);

  Symbol seg = require_plane_segment_curve(topology_state),
         unscale = require_plane_unscale(topology_state), sim = require_plane_similarity(topology_state),
         constant = require_constant_curve(topology_state), scaled = require_scaled_curve(topology_state),
         pair = require_complex_pair(topology_state), at = require_graph_apply(topology_state),
         d = require_plane_distance(topology_state), real = require_real(topology_state),
         le = require_real_le(topology_state), cont = require_real_complex_continuous(topology_state);
  FolOperator operators[] = {{seg, 0, 2}, {unscale, 0, 2}, {sim, 0, 2}, {constant, 0, 1},
                             {scaled, 0, 2}, {pair, 0, 2},
                             {require_complex_real_part(topology_state), 0, 1},
                             {require_complex_imag_part(topology_state), 0, 1},
                             {require_real_mul(topology_state), 0, 2}};
  FolFold folds[9];
  fol_operators_begin(folds, 9, operators);

  Symbol s = definition_require(topology_state, &jordan_challenge("plane-segment-curve")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(s, X, Y))->f, boolean.Impl);
  Symbol g = law.x, zero = boolean.False, one = boolean.True,
         r = term(d, Y, X), data = term(boolean.Pair, X, r), v = term(unscale, data, Y),
         k = unary(constant, v), a = term(require_segment_parameter(topology_state), zero, r),
         pack = term(boolean.Pair, X, a), curve = term(scaled, pack, k);
  Theorem given = logic_assume(g), ray = topology_implication("plane-unit-ray", X, Y, given);
  Theorem vFixed = complex_fixed(v, logic_and_left(ray)),
          norm = logic_and_left(logic_and_right(ray)), atR = logic_and_right(logic_and_right(ray));
  Theorem vBound = logic_from_truth(g, proof_equation(le_reflexive(one)));
  vBound = fol_eq_rewrite_bounded(vBound, topology_guarded_argument(le, logic_eq_symmetry(norm), one, false), NULL);
  Symbol b = context.Bvar0,
         all = quant_all_implies(unary(real, b), term(le, term(d, term(at, ctx_lift(k), b), zero), one));
  Symbol t = fol_witness(all, false), h = term(boolean.And, g, unary(real, t));
  Theorem cv = topology_implication("constant-value", v, t, logic_and_right(logic_assume(h)));
  cv = topology_equal_chain(cv, logic_weaken(h, vFixed));
  Theorem distance = topology_guarded_argument(d, logic_eq_symmetry(cv), zero, false);
  Theorem bound = fol_eq_rewrite_bounded(logic_weaken(h, vBound),
                                         topology_guarded_argument(le, distance, one, false), NULL);
  Theorem every = fol_all_intro(all, logic_curry(bound));
  Theorem scaleContinuous = logic_from_truth(g, topology_truth("segment-parameter-continuous", zero, r));
  Theorem fixedContinuous = logic_from_truth(g, topology_truth("continuous-constant", v, v));
  Theorem continuous = topology_implication("continuous-scaled-unit-curve", pack, k,
      bool_implications_conjoin(bool_implications_conjoin(scaleContinuous, fixedContinuous), every));

  Theorem definition = topology_opened(seg, X, Y);
  definition = topology_chain(definition, fol_equal(get_thm(definition)->f, curve));
  continuous = fol_rewrite_reverse(continuous, proof_diagonal_congruence(cont, definition));
  Theorem radii = logic_from_truth(g, topology_truth("segment-parameter-endpoints", zero, r));
  Theorem ends[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol end = i ? one : zero;
    Theorem valid = subarc_real_constant(end, g);
    Theorem value = segment_scaled_value(X, a, v, end, vFixed, valid);
    Theorem radiusEq = i ? logic_and_right(radii) : logic_and_left(radii);
    radiusEq = topology_equal_chain(radiusEq, topology_exact_under(g, i ? distance_fixed(Y, X)
                                                                        : topology_zero_normalized()));
    Theorem centered = topology_guarded_argument(boolean.Pair, radiusEq, X, true);
    value = topology_equal_chain(value, topology_guarded_argument(sim, centered, v, false));
    Theorem point = i ? atR : topology_equal_chain(topology_exact_under(g, similarity_zero(X, v)),
                                                   complex_fixed(X, logic_and_left(logic_and_left(given))));
    value = topology_equal_chain(value, point);
    ends[i] = topology_equal_chain(topology_exact_under(g, proof_congruence(at, definition, proof_refl(end))), value);
  }
  Theorem result = bool_implications_conjoin(continuous, bool_implications_conjoin(ends[0], ends[1]));
  fol_operators_end(folds, 9);
  subarc_end(&scopes);
  return result;
}

/* Expose the two coordinates of the affine point with zero normal offset. */
Theorem topology_affine_coordinates(Symbol edge, Symbol t) {
  Symbol p = unary(boolean.P0, edge), q = unary(boolean.P1, edge),
         add = require_real_add(topology_state), mul = require_real_mul(topology_state),
         sub = require_real_sub(topology_state), to = require_to_real(topology_state),
         offset = require_plane_line_offset(topology_state),
         pair = require_complex_pair(topology_state), zero = boolean.False,
         tn = unary(to, t), zn = unary(to, zero);
  Symbol project[] = {require_complex_real_part(topology_state), require_complex_imag_part(topology_state)};
  Symbol origin[] = {unary(project[0], p), unary(project[1], p)};
  Symbol delta[] = {term(sub, unary(project[0], q), origin[0]), term(sub, unary(project[1], q), origin[1])};
  Theorem form = topology_opened(offset, edge, term(boolean.Pair, t, zero));
  ThmBody args = topology_application(get_thm(form)->f, pair);
  Symbol coord[] = {args.x, args.y};
  Theorem zeroFixed = topology_zero_normalized(), axes[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol along = term(mul, tn, delta[i]), base = term(add, origin[i], along),
           normal = term(mul, zn, delta[1 - i]), op = i ? add : sub;
    Theorem remove = proof_congruence(mul, zeroFixed, proof_refl(delta[1 - i]));
    Theorem commute = real_equation(topology_state, "real-mul-comm", zero, delta[1 - i]);
    Theorem product = real_equation(topology_state, "real-mul-zero", delta[1 - i], delta[1 - i]);
    remove = topology_chain(topology_chain(remove, commute), product);
    axes[i] = topology_chain(fol_equal(coord[i], term(op, base, normal)),
                             proof_congruence(op, proof_refl(base), remove));
    Theorem simplify = i ? real_equation(topology_state, "real-add-zero", base, base)
                          : real_subtract_zero(topology_state, base);
    axes[i] = topology_chain(axes[i], simplify);
    axes[i] = topology_chain(axes[i], real_operation_normalized(topology_state, add, origin[i], along));
  }
  return topology_chain(form, proof_congruence(pair, axes[0], axes[1]));
}

/* Rewrite the endpoint q to its reconstructed ray value in p + t(q-p). */
static Theorem segment_fraction(Symbol edge, Symbol r, Symbol v, Symbol t,
                                Theorem qFromRay) {
  Symbol p = unary(boolean.P0, edge), q = unary(boolean.P1, edge),
         add = require_real_add(topology_state), mul = require_real_mul(topology_state),
         sub = require_real_sub(topology_state), to = require_to_real(topology_state),
         sim = require_plane_similarity(topology_state), pair = require_complex_pair(topology_state),
         tn = unary(to, t), rt = term(mul, r, tn),
         g = get_thm(qFromRay)->x;
  Symbol project[] = {require_complex_real_part(topology_state), require_complex_imag_part(topology_state)};
  Symbol origin[] = {unary(project[0], p), unary(project[1], p)};
  Theorem atR = topology_opened(sim, term(boolean.Pair, p, r), v);
  Theorem left = topology_opened(sim, term(boolean.Pair, p, rt), v);
  Theorem right = topology_affine_coordinates(edge, t);
  ThmBody radial = topology_application(get_thm(atR)->f, pair),
          lhs = topology_application(get_thm(left)->f, pair),
          rhs = topology_application(get_thm(right)->f, pair);
  Symbol radiusCoords[] = {radial.x, radial.y}, leftCoords[] = {lhs.x, lhs.y};
  Theorem axes[2];
  Theorem tFixed = real_equation(topology_state, "real-normalize-idempotent", t, t),
          rFixed = distance_fixed(q, p);
  for (unsigned i = 0; i < 2; ++i) {
    Symbol o = origin[i], u = unary(project[i], v), ru = term(mul, r, u), far = term(add, o, ru);
    Theorem actual = topology_chain(proof_diagonal_congruence(project[i], atR),
        complex_equation(topology_state, i ? "cpx-pair-imag" : "cpx-pair-real", radial.x, radial.y));
    actual = topology_chain(actual, fol_equal(unary(to, radiusCoords[i]), unary(to, far)));
    actual = topology_chain(actual, real_operation_normalized(topology_state, add, o, ru));
    Theorem endCoord = fol_object_congruence(logic_eq_symmetry(qFromRay), unary(project[i], context.Bvar0));
    endCoord = topology_equal_chain(endCoord, topology_exact_under(g, actual));
    Symbol body = term(add, ctx_lift(o), term(mul, ctx_lift(tn), term(sub, context.Bvar0, ctx_lift(o))));
    Theorem replace = fol_object_congruence(endCoord, body);
    Symbol expanded = term(add, o, term(mul, tn, term(sub, far, o)));
    Symbol affine = term(add, o, term(mul, rt, u));
    Symbol atoms[] = {o, u, r, tn};
    Theorem norms[] = {complex_coordinate_normalized(topology_state, i != 0, p),
                       complex_coordinate_normalized(topology_state, i != 0, v), rFixed, tFixed};
    Theorem polynomial = real_polynomial_equal(topology_state, affine, expanded, 4, atoms, norms);
    Theorem leftAxis = topology_chain(fol_equal(leftCoords[i], affine), polynomial);
    axes[i] = topology_equal_chain(topology_exact_under(g, leftAxis), logic_eq_symmetry(replace));
  }
  Theorem result = topology_equal_chain(topology_exact_under(g, left),
                                       topology_guarded_argument(pair, axes[0], lhs.y, false));
  result = topology_equal_chain(result, topology_guarded_argument(pair, axes[1], rhs.x, true));
  return topology_equal_chain(result, topology_exact_under(g, proof_symm(right)));
}

static Theorem plane_segment_value(void) {
  const char *names[] = {"plane-unit-ray", "segment-parameter-value", "constant-value", "scaled-curve-value"};
  for (size_t i = 0; i < sizeof names / sizeof *names; ++i)
    require_topology_theorem(topology_state, jordan_challenge(names[i]));
  require_real_theorem(topology_state, real_challenge("real-mul-zero"));
  require_real_theorem(topology_state, real_challenge("real-mul-comm"));
  require_real_theorem(topology_state, real_challenge("real-add-zero"));
  require_complex_theorem(topology_state, complex_challenge("cpx-pair-real"));
  require_complex_theorem(topology_state, complex_challenge("cpx-pair-imag"));
  SubarcScopes scopes;
  subarc_begin(&scopes);

  Symbol seg = require_plane_segment_curve(topology_state),
         unscale = require_plane_unscale(topology_state), sim = require_plane_similarity(topology_state),
         constant = require_constant_curve(topology_state), scaled = require_scaled_curve(topology_state),
         offset = require_plane_line_offset(topology_state), pair = require_complex_pair(topology_state),
         distance = require_plane_distance(topology_state), at = require_graph_apply(topology_state),
         add = require_real_add(topology_state), mul = require_real_mul(topology_state),
         sub = require_real_sub(topology_state), to = require_to_real(topology_state);
  FolOperator operators[] = {{seg, 0, 2}, {unscale, 0, 2}, {sim, 0, 2}, {constant, 0, 1}, {scaled, 0, 2},
                             {offset, 0, 2}, {pair, 0, 2}, {to, 0, 1}, {mul, 0, 2},
                             {require_complex_real_part(topology_state), 0, 1},
                             {require_complex_imag_part(topology_state), 0, 1}};
  FolFold folds[11];
  fol_operators_begin(folds, 11, operators);

  Symbol s = definition_require(topology_state, &jordan_challenge("plane-segment-value")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(s, X, Y))->f, boolean.Impl);
  Symbol p = boolean.P0, q = boolean.P1, zero = boolean.False, r = term(distance, q, p),
         v = term(unscale, term(boolean.Pair, p, r), q), a = term(require_segment_parameter(topology_state), zero, r),
         k = unary(constant, v), curve = term(scaled, term(boolean.Pair, p, a), k), g = law.x;
  Theorem given = logic_assume(g), nondegenerate = logic_and_left(logic_and_right(given)),
          realT = logic_and_right(logic_and_right(given));
  Theorem ray = topology_implication("plane-unit-ray", p, q,
      bool_implications_conjoin(logic_and_left(given), nondegenerate));
  Theorem vFixed = complex_fixed(v, logic_and_left(ray)), atR = logic_and_right(logic_and_right(ray));
  Theorem value = segment_scaled_value(p, a, v, Y, vFixed, realT);
  Theorem radius = topology_implication("segment-parameter-value", term(boolean.Pair, zero, r), Y, realT);
  Theorem rFixed = distance_fixed(q, p);
  Theorem subZero = topology_chain(real_subtract_zero(topology_state, r), rFixed);
  Theorem raw = proof_congruence(add, proof_congruence(mul, subZero, proof_refl(Y)), proof_refl(zero));
  raw = topology_chain(raw, real_equation(topology_state, "real-add-zero", term(mul, r, Y), term(mul, r, Y)));
  raw = topology_chain(raw, real_operation_normalized(topology_state, mul, r, Y));
  raw = topology_chain(raw, proof_symm(real_mul_inputs_normalized(topology_state, r, Y)));
  raw = topology_chain(raw, proof_congruence(mul, rFixed, proof_refl(unary(to, Y))));
  radius = topology_equal_chain(radius, topology_exact_under(g, raw));
  Theorem center = topology_guarded_argument(boolean.Pair, radius, p, true);
  value = topology_equal_chain(value, topology_guarded_argument(sim, center, v, false));
  value = topology_equal_chain(value, segment_fraction(X, r, v, Y, atR));
  Theorem form = topology_opened(seg, p, q);
  form = topology_chain(form, fol_equal(get_thm(form)->f, curve));
  Theorem result = topology_equal_chain(topology_exact_under(g, proof_congruence(at, form, proof_refl(Y))), value);
  fol_operators_end(folds, 11);
  subarc_end(&scopes);
  return result;
}

static Theorem plane_side_interpolation(void) {
  const char *reals[] = {"real-mul-comm", "real-mul-zero", "real-add-zero", "real-normalize-idempotent"};
  for (size_t i = 0; i < sizeof reals / sizeof *reals; ++i)
    require_real_theorem(topology_state, real_challenge(reals[i]));
  require_complex_theorem(topology_state, complex_challenge("cpx-pair-real"));
  require_complex_theorem(topology_state, complex_challenge("cpx-pair-imag"));
  Symbol side = require_plane_side_value(topology_state), offset = require_plane_line_offset(topology_state),
         re = require_complex_real_part(topology_state), im = require_complex_imag_part(topology_state),
         pair = require_complex_pair(topology_state), add = require_real_add(topology_state),
         mul = require_real_mul(topology_state), sub = require_real_sub(topology_state),
         to = require_to_real(topology_state), ends = unary(boolean.P0, Y), t = unary(boolean.P1, Y),
         a = unary(boolean.P0, ends), b = unary(boolean.P1, ends),
         tn = unary(to, t), weight = term(sub, boolean.True, tn),
         point = term(offset, ends, term(boolean.Pair, t, boolean.False));
  FolOperator operators[] = {{side, 0, 2}, {offset, 0, 2}, {re, 0, 1}, {im, 0, 1},
                             {pair, 0, 2}, {add, 0, 2}, {mul, 0, 2}, {sub, 0, 2}, {to, 0, 1}};
  FolFold folds[9];
  fol_operators_begin(folds, 9, operators);

  Symbol points[] = {boolean.P0, boolean.P1, a, b}, atoms[10];
  Theorem norms[10];
  for (unsigned i = 0; i < 2; ++i) {
    for (unsigned j = 0; j < 4; ++j) {
      atoms[i * 4 + j] = unary(i ? im : re, points[j]);
      norms[i * 4 + j] = complex_coordinate_normalized(topology_state, i != 0, points[j]);
    }
  }
  atoms[8] = tn;
  atoms[9] = boolean.True;
  norms[8] = real_equation(topology_state, "real-normalize-idempotent", t, t);
  norms[9] = real_one_normalized(topology_state);
  Theorem affine = topology_affine_coordinates(ends, t);
  ThmBody coord = topology_application(get_thm(affine)->f, pair);
  Theorem x = topology_chain(proof_diagonal_congruence(re, affine),
                             complex_equation(topology_state, "cpx-pair-real", coord.x, coord.y));
  Theorem y = topology_chain(proof_diagonal_congruence(im, affine),
                             complex_equation(topology_state, "cpx-pair-imag", coord.x, coord.y));
  ThmBody xa = topology_application(coord.x, add), ya = topology_application(coord.y, add);
  x = topology_chain(x, real_operation_normalized(topology_state, add, xa.x, xa.y));
  y = topology_chain(y, real_operation_normalized(topology_state, add, ya.x, ya.y));
  Symbol dx = term(sub, atoms[1], atoms[0]), dy = term(sub, atoms[5], atoms[4]);
  Theorem xDelta = proof_congruence(sub, x, proof_refl(atoms[0]));
  Theorem yDelta = proof_congruence(sub, y, proof_refl(atoms[4]));
  Theorem left = topology_chain(topology_opened(side, X, point),
      proof_congruence(sub, proof_congruence(mul, proof_refl(dx), yDelta),
                            proof_congruence(mul, proof_refl(dy), xDelta)));

  Theorem right = proof_congruence(add,
      proof_congruence(mul, proof_refl(weight), topology_opened(side, X, a)),
      proof_congruence(mul, proof_refl(tn), topology_opened(side, X, b)));
  Symbol det[] = {
      term(sub, term(mul, dx, term(sub, atoms[6], atoms[4])), term(mul, dy, term(sub, atoms[2], atoms[0]))),
      term(sub, term(mul, dx, term(sub, atoms[7], atoms[4])), term(mul, dy, term(sub, atoms[3], atoms[0])))};
  Symbol interpolation = term(add, term(mul, weight, det[0]), term(mul, tn, det[1]));
  right = topology_chain(right, fol_equal(get_thm(right)->f, interpolation));
  Symbol xValue = term(add, atoms[2], term(mul, tn, term(sub, atoms[3], atoms[2])));
  Symbol yValue = term(add, atoms[6], term(mul, tn, term(sub, atoms[7], atoms[6])));
  Symbol expanded = term(sub, term(mul, dx, term(sub, yValue, atoms[4])),
                              term(mul, dy, term(sub, xValue, atoms[0])));
  left = topology_chain(left, fol_equal(get_thm(left)->f, expanded));
  Theorem algebra = real_polynomial_equal(topology_state, expanded, interpolation, 10, atoms, norms);
  Theorem result = eq_introduce(topology_chain(topology_chain(left, algebra), proof_symm(right)));
  fol_operators_end(folds, 9);
  return result;
}

static Theorem plane_side_endpoints(void) {
  Symbol side = require_plane_side_value(topology_state), sub = require_real_sub(topology_state),
         mul = require_real_mul(topology_state), re = require_complex_real_part(topology_state),
         im = require_complex_imag_part(topology_state), zero = boolean.False;
  Symbol p = boolean.P0, q = boolean.P1, point[] = {p, q}, results[2];
  Symbol basis[] = {unary(re, p), unary(re, q), unary(im, p), unary(im, q)};
  Theorem normalized[] = {complex_coordinate_normalized(topology_state, false, p),
                          complex_coordinate_normalized(topology_state, false, q),
                          complex_coordinate_normalized(topology_state, true, p),
                          complex_coordinate_normalized(topology_state, true, q)};
  Theorem proof[2];
  FolOperator operators[] = {{re, 0, 1}, {im, 0, 1}, {sub, 0, 2}, {mul, 0, 2}};
  FolFold folds[4];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol axes[] = {basis[0], basis[1], basis[i], basis[2], basis[3], basis[i + 2]};
    results[i] = determinant(axes, 0, 1);
    proof[i] = real_polynomial_equal(topology_state, results[i], zero, 4, basis, normalized);
  }
  fol_operators_begin(folds, 4, operators);
  for (unsigned i = 0; i < 2; ++i) {
    Theorem form = topology_opened(side, X, point[i]);
    form = topology_chain(form, fol_equal(get_thm(form)->f, results[i]));
    proof[i] = topology_exact_under(boolean.True, topology_chain(form, proof[i]));
  }
  Theorem result = logic_close(bool_implications_conjoin(proof[0], proof[1]));
  fol_operators_end(folds, 4);
  return result;
}

TopologyDerivation topology_oriented_lines_derivation(const char *name) {
  if (!strcmp(name, "plane-side-reversal")) return plane_side_reversal;
  if (!strcmp(name, "plane-unit-ray")) return plane_unit_ray;
  if (!strcmp(name, "plane-segment-curve")) return plane_segment_curve;
  if (!strcmp(name, "plane-segment-value")) return plane_segment_value;
  if (!strcmp(name, "plane-side-interpolation")) return plane_side_interpolation;
  if (!strcmp(name, "plane-side-endpoints")) return plane_side_endpoints;
  return NULL;
}
