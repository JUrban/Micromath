#include "definitions/jordan/oriented-lines.h"
#include "definitions/jordan/metric-family.h"
#include "prover/jordan/subarc-internal.h"

/* Apply the existing distance formula and keep the two absolute values folded. */
static Theorem coordinate_bound(Symbol p, Symbol q, Symbol r, bool imaginary,
                                 Theorem distanceBound) {
  Symbol le = require_real_le(topology_state), max = require_real_max(topology_state);
  Theorem form = topology_distance_coordinates(p, q);
  ThmBody args = topology_application(get_thm(form)->f, max);
  Theorem below = topology_maximum_bound(args.x, args.y, imaginary);
  Symbol g = get_thm(distanceBound)->x, axis = imaginary ? args.y : args.x;
  distanceBound = fol_rewrite(distanceBound, proof_congruence(le, form, proof_refl(r)));
  return topology_transitive(axis, get_thm(form)->f, r, logic_from_truth(g, below), distanceBound);
}

Theorem topology_affine_projection(Theorem form, bool imaginary) {
  Symbol project = imaginary ? require_complex_imag_part(topology_state)
                             : require_complex_real_part(topology_state);
  ThmBody pair = topology_application(get_thm(form)->f, require_complex_pair(topology_state));
  Symbol add = require_real_add(topology_state);
  ThmBody sum = topology_application(imaginary ? pair.y : pair.x, add);
  Theorem projection = complex_equation(topology_state, imaginary ? "cpx-pair-imag" : "cpx-pair-real", pair.x, pair.y);
  Theorem projected = topology_chain(proof_diagonal_congruence(project, form), projection);
  return topology_chain(projected, real_operation_normalized(topology_state, add, sum.x, sum.y));
}

/* The difference of two scalar affine traversals is the affine traversal of
 * their differences. Feed the latter into the existing real range theorem. */
static Theorem difference_parameter(Symbol axes[4], Theorem normalized[4], Symbol t,
                                    Theorem first, Theorem second, Theorem realT) {
  Symbol add = require_real_add(topology_state), sub = require_real_sub(topology_state),
         mul = require_real_mul(topology_state), to = require_to_real(topology_state),
         g = get_thm(realT)->x, tn = unary(to, t),
         a = term(sub, axes[0], axes[2]), b = term(sub, axes[1], axes[3]),
         diff = term(sub, b, a), product = term(mul, diff, tn),
         target = term(add, product, a);
  Theorem projections = proof_congruence(sub, first, second);
  Symbol atoms[] = {axes[0], axes[1], axes[2], axes[3], tn};
  Theorem norms[] = {normalized[0], normalized[1], normalized[2], normalized[3],
                     real_equation(topology_state, "real-normalize-idempotent", t, t)};
  Theorem algebra = real_polynomial_equal(topology_state, get_thm(projections)->f, target, 5, atoms, norms);
  Theorem radius = topology_implication("segment-parameter-value", term(boolean.Pair, a, b), t, realT);
  Theorem normalizedProduct = proof_symm(real_mul_inputs_normalized(topology_state, diff, t));
  normalizedProduct = topology_chain(normalizedProduct,
      proof_congruence(mul, real_operation_normalized(topology_state, sub, b, a), proof_refl(tn)));
  Theorem shape = proof_congruence(add, normalizedProduct, proof_refl(a));
  Theorem onParameter = topology_equal_chain(radius, topology_exact_under(g, shape));
  return topology_equal_chain(onParameter, topology_exact_under(g, proof_symm(topology_chain(projections, algebra))));
}

static Theorem bounded_parameter(Symbol a, Symbol b, Symbol t, Symbol r,
                                 Theorem ab, Theorem bb, Theorem unitT) {
  Symbol neg = require_real_neg(topology_state), le = require_real_le(topology_state),
         lo = term(require_real_min(topology_state), a, b), hi = term(require_real_max(topology_state), a, b),
         scalar = term(require_graph_apply(topology_state), term(require_segment_parameter(topology_state), a, b), t),
         nr = unary(neg, r), abs = require_real_abs(topology_state), g = get_thm(unitT)->x;
  Symbol vals[] = {a, b};
  Theorem absBounds[] = {ab, bb}, lows[2], highs[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol x = vals[i], ax = unary(abs, x), nx = unary(neg, x);
    highs[i] = topology_transitive(x, ax, r,
        logic_from_truth(g, topology_absolute_bound(x, false)), absBounds[i]);
    Theorem negative = topology_transitive(nx, ax, r,
        logic_from_truth(g, topology_absolute_bound(x, true)), absBounds[i]);
    lows[i] = real_order_negated(topology_state, nx, r, negative);
    lows[i] = fol_rewrite(lows[i], proof_congruence(le, proof_refl(nr), real_negation_twice(topology_state, x)));
    lows[i] = topology_matched(lows[i], term(le, nr, unary(require_to_real(topology_state), x)));
    /* The interval endpoints are real differences. */
    Symbol sub = require_real_sub(topology_state);
    ThmBody delta = topology_application(x, sub);
    lows[i] = fol_rewrite(lows[i], proof_congruence(le, proof_refl(nr),
        real_operation_normalized(topology_state, sub, delta.x, delta.y)));
  }
  Theorem bottom = topology_minimum_lower(a, b, nr, lows[0], lows[1]);
  Theorem top = topology_maximum_upper(a, b, r, highs[0], highs[1]);
  Theorem range = topology_implication("segment-parameter-range", term(boolean.Pair, a, b), t, unitT);
  Theorem bounds = logic_and_right(fol_rewrite(range, topology_interval_member(scalar, lo, hi)));
  Theorem low = topology_transitive(nr, lo, scalar, bottom, logic_and_left(bounds));
  Theorem high = topology_transitive(scalar, hi, r, logic_and_right(bounds), top);
  Theorem opposite = real_order_negated(topology_state, nr, scalar, low);
  opposite = fol_rewrite(opposite, proof_congruence(le, proof_refl(unary(neg, scalar)), real_negation_twice(topology_state, r)));
  Theorem commute = real_comparison_inputs_normalized(topology_state, le, unary(neg, scalar), r);
  Symbol x = unary(neg, scalar), to = require_to_real(topology_state);
  Theorem negType = real_operation_normalized(topology_state, neg, scalar, scalar);
  commute = topology_chain(proof_congruence(le, proof_symm(negType), proof_refl(unary(to, r))), commute);
  opposite = fol_rewrite(opposite, commute);
  return topology_absolute_upper(scalar, r, high, topology_matched(opposite, term(le, x, r)));
}

static Theorem plane_affine_displacement_bound(void) {
  const char *names[] = {"segment-parameter-value", "segment-parameter-range"};
  for (size_t i = 0; i < sizeof names / sizeof *names; ++i)
    require_topology_theorem(topology_state, jordan_challenge(names[i]));
  const char *realNames[] = {"real-add-comm", "real-add-assoc", "real-mul-comm", "real-mul-zero",
                             "real-add-zero", "real-normalize-idempotent", "real-distributive", "real-neg-add"};
  for (size_t i = 0; i < sizeof realNames / sizeof *realNames; ++i)
    require_real_theorem(topology_state, real_challenge(realNames[i]));
  require_complex_theorem(topology_state, complex_challenge("cpx-pair-real"));
  require_complex_theorem(topology_state, complex_challenge("cpx-pair-imag"));
  SubarcScopes scope;
  subarc_begin(&scope);
  Symbol re = require_complex_real_part(topology_state), im = require_complex_imag_part(topology_state),
         pair = require_complex_pair(topology_state), add = require_real_add(topology_state),
         mul = require_real_mul(topology_state), sub = require_real_sub(topology_state),
         to = require_to_real(topology_state), neg = require_real_neg(topology_state),
         abs = require_real_abs(topology_state), max = require_real_max(topology_state),
         le = require_real_le(topology_state);
  FolOperator operators[] = {{re, 0, 1}, {im, 0, 1}, {pair, 0, 2}, {add, 0, 2},
                             {mul, 0, 2}, {sub, 0, 2}, {to, 0, 1}, {neg, 0, 1}, {abs, 0, 1}};
  FolFold folds[9];
  fol_operators_begin(folds, 9, operators);

  Symbol t = unary(boolean.P0, Y), r = unary(boolean.P1, Y),
         p = boolean.P0, q = boolean.P1,
         ends[] = {unary(boolean.P0, p), unary(boolean.P1, p), unary(boolean.P0, q), unary(boolean.P1, q)};
  Symbol statement = definition_require(topology_state, &jordan_challenge("plane-affine-displacement-bound")->recipe);
  ThmBody law = topology_application(get_thm(topology_opened(statement, X, Y))->f, boolean.Impl);
  Theorem given = logic_assume(law.x), unitT = logic_and_left(given), realT = subarc_real(t, unitT),
          endpoint = logic_and_right(given), bounds[] = {logic_and_left(endpoint), logic_and_right(endpoint)};
  Theorem af = topology_affine_coordinates(p, t), bf = topology_affine_coordinates(q, t);
  Symbol u = get_thm(af)->out, v = get_thm(bf)->out;
  Theorem results[2];
  Symbol distances[2];
  for (unsigned i = 0; i < 2; ++i) {
    bool imaginary = i != 0;
    Symbol proj = imaginary ? im : re, axes[4];
    Theorem norms[4];
    for (unsigned j = 0; j < 4; ++j) {
      axes[j] = unary(proj, ends[j]);
      norms[j] = complex_coordinate_normalized(topology_state, imaginary, ends[j]);
    }
    Symbol a = term(sub, axes[0], axes[2]), b = term(sub, axes[1], axes[3]);
    Theorem pa = coordinate_bound(ends[0], ends[2], r, imaginary, bounds[0]);
    Theorem pb = coordinate_bound(ends[1], ends[3], r, imaginary, bounds[1]);
    Theorem bound = bounded_parameter(a, b, t, r, pa, pb, unitT);
    Theorem first = topology_affine_projection(af, imaginary), second = topology_affine_projection(bf, imaginary);
    Theorem affine = difference_parameter(axes, norms, t, first, second, realT);
    Theorem scaled = fol_object_congruence(affine, unary(abs, context.Bvar0));
    results[i] = fol_eq_rewrite_bounded(bound, topology_guarded_argument(le, scaled, r, false), NULL);
    distances[i] = unary(abs, term(sub, unary(proj, u), unary(proj, v)));
  }
  Theorem upper = topology_maximum_upper(distances[0], distances[1], r, results[0], results[1]);
  Theorem d = topology_distance_coordinates(u, v);
  d = topology_chain(d, fol_equal(get_thm(d)->f, term(max, distances[0], distances[1])));
  Theorem result = fol_rewrite_reverse(upper, proof_congruence(le, d, proof_refl(r)));
  fol_operators_end(folds, 9);
  subarc_end(&scope);
  return result;
}

TopologyDerivation topology_affine_clearance_derivation(const char *name) {
  if (!strcmp(name, "plane-affine-displacement-bound")) return plane_affine_displacement_bound;
  return NULL;
}
