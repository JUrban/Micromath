#include "definitions/jordan/annulus.h"
#include "definitions/jordan/fan.h"
#include "definitions/jordan/metric-family.h"
#include "definitions/jordan/trimming.h"
#include "definitions/jordan/square-boundary.h"
#include "subarc-internal.h"
static Theorem an_eq(const char *name, Symbol a, Symbol b) {
  return real_equation(topology_state, name, a, b);
}
static void an_prepare(const char **names, size_t n) {
  for (size_t i = 0; i < n; ++i)
    require_topology_theorem(topology_state, jordan_challenge(names[i]));
}
static Theorem an_fixed(Symbol x, Theorem typed) {
  return fol_apply_bounded(
      logic_from_truth(get_thm(typed)->x,
                       real_truth(topology_state, "real-normalize", x, x)),
      typed, NULL);
}
static Theorem maximum_scale(void) {
  real_ordered_product_prepare(topology_state);
  const char *deps[] = {"real-le-linear", "real-max-comm", "real-mul-valid"};
  for (unsigned i = 0; i < 3; ++i)
    require_real_theorem(topology_state, real_challenge(deps[i]));
  SubarcScopes scope;
  subarc_begin(&scope);
  Symbol a = boolean.P0, b = boolean.P1, c = Y,
         le = require_real_le(topology_state),
         mul = require_real_mul(topology_state),
         max = require_real_max(topology_state), g = term(le, boolean.False, c);
  Theorem branches[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol lo = i ? b : a, hi = i ? a : b,
           h = term(boolean.And, g, term(le, lo, hi)), ac = term(mul, a, c),
           bc = term(mul, b, c);
    Theorem selected = fol_rewrite(logic_and_right(logic_assume(h)),
                                   topology_opened(le, lo, hi));
    if (i)
      selected = topology_equal_chain(
          topology_exact_under(h, an_eq("real-max-comm", a, b)), selected);
    Theorem product = real_order_multiply(topology_state, lo, hi, c,
                                          logic_and_right(logic_assume(h)),
                                          logic_extract(h, g));
    product = fol_rewrite(
        product, topology_opened(le, term(mul, lo, c), term(mul, hi, c)));
    if (i)
      product = topology_equal_chain(
          topology_exact_under(h, an_eq("real-max-comm", ac, bc)), product);
    product = topology_equal_chain(
        product, topology_exact_under(
                     h, real_operation_normalized(topology_state, mul, hi, c)));
    Theorem right = topology_guarded_argument(mul, selected, c, false);
    Theorem norm;
    /* Remove the single normalized first input without touching the second. */
    norm = topology_chain(
        proof_symm(real_mul_inputs_normalized(
            topology_state, unary(require_to_real(topology_state), hi), c)),
        proof_congruence(
            mul, an_eq("real-normalize-idempotent", hi, hi),
            proof_refl(unary(require_to_real(topology_state), c))));
    norm =
        topology_chain(norm, real_mul_inputs_normalized(topology_state, hi, c));
    right = topology_equal_chain(right, topology_exact_under(h, norm));
    branches[i] = topology_equal_chain(product, logic_eq_symmetry(right));
  }
  Theorem result = logic_or_cases(
      logic_from_truth(g, real_truth(topology_state, "real-le-linear", a, b)),
      branches[0], branches[1]);
  subarc_end(&scope);
  (void)max;
  return result;
}
static Theorem absolute_scale(void) {
  const char *deps[] = {"maximum-nonnegative-scale"};
  an_prepare(deps, 1);
  require_real_theorem(topology_state, real_challenge("real-mul-neg"));
  SubarcScopes scope;
  subarc_begin(&scope);
  Symbol mul = require_real_mul(topology_state),
         abs = require_real_abs(topology_state),
         max = require_real_max(topology_state),
         neg = require_real_neg(topology_state),
         g = term(require_real_le(topology_state), boolean.False, Y),
         product = term(mul, X, Y);
  Theorem start =
      topology_chain(topology_opened(abs, product, product),
                     proof_congruence(max, proof_refl(product),
                                      proof_symm(an_eq("real-mul-neg", X, Y))));
  Theorem result = topology_implication("maximum-nonnegative-scale",
                                        term(boolean.Pair, X, unary(neg, X)), Y,
                                        logic_assume(g));
  result = topology_equal_chain(topology_exact_under(g, start), result);
  result = fol_rewrite(
      result, proof_congruence(
                  equality_axioms.Eq, proof_refl(unary(abs, product)),
                  proof_congruence(mul, proof_symm(topology_opened(abs, X, X)),
                                   proof_refl(Y))));
  subarc_end(&scope);
  return result;
}
#include "annulus-metric.inc"
#include "annulus-parameters.inc"
#include "annulus-values.inc"
#include "annulus-injectivity.inc"
#include "annulus-disjoint.inc"
#include "annulus-product-bound.inc"
#include "annulus-continuity.inc"
#include "annulus-arc.inc"
#include "annulus-interior.inc"
#include "annulus-formula.inc"
#include "fan-metric.inc"
#include "fan-traces.inc"
#include "fan-spokes.inc"
#include "fan-ray-intersections.inc"
#include "fan-axes.inc"
#include "fan-assembly.inc"
#include "fan-labels.inc"
#include "fan-consumer.inc"
TopologyDerivation topology_annulus_derivation(const char *name) {
  if (!strcmp(name,"square-fan-arm-geometry"))return fan_arm_geometry;
  if (!strcmp(name, "square-three-arm-fan"))
    return square_three_arm_fan;
  if (!strcmp(name, "ordered-square-fan"))
    return ordered_square_fan;
  if (!strcmp(name, "square-spoke-axes"))
    return square_spoke_axes;
  if (!strcmp(name, "curve-image-extensionality"))
    return curve_image_extensionality;
  if (!strcmp(name, "square-spoke-trace-ray"))
    return spoke_trace_ray;
  if (!strcmp(name, "square-spokes-meet"))
    return spokes_meet;
  if (!strcmp(name, "spoke-connector-contact"))
    return spoke_connector_contact;
  if (!strcmp(name, "square-spoke-value"))
    return spoke_value;
  if (!strcmp(name, "square-spoke-endpoints"))
    return spoke_endpoints;
  if (!strcmp(name, "square-spoke-radius"))
    return spoke_distance;
  if (!strcmp(name, "annulus-trace-radial"))
    return annulus_trace_radial;
  if (!strcmp(name, "scaled-square-coordinates"))
    return scaled_square_coordinates;
  if (!strcmp(name, "plane-similarity-surjective"))
    return similarity_surjective;
  if (!strcmp(name, "closed-square-metric"))
    return closed_square_metric;
  if (!strcmp(name, "open-square-metric"))
    return open_square_metric;
  if (!strcmp(name, "annulus-radius-formula"))
    return radius_formula;
  if (!strcmp(name, "annulus-connector-interior"))
    return connector_interior;
  if (!strcmp(name, "annulus-connector-arc"))
    return connector_arc;
  if (!strcmp(name, "unit-square-global-radius"))
    return unit_square_global_radius;
  if (!strcmp(name, "scaled-curve-value"))
    return scaled_curve_value;
  if (!strcmp(name, "scaled-curve-map"))
    return scaled_curve_map;
  if (!strcmp(name, "continuous-scaled-unit-curve"))
    return continuous_scaled_unit_curve;
  if (!strcmp(name, "plane-similarity-mixed-bound"))
    return similarity_mixed_bound;
  if (!strcmp(name, "square-annulus-connectors"))
    return connector_disjoint;
  if (!strcmp(name, "plane-similarity-injective"))
    return similarity_injective;
  if (!strcmp(name, "annulus-connector-injective"))
    return connector_injective;
  if (!strcmp(name, "segment-parameter-ordered"))
    return segment_ordered;
  if (!strcmp(name, "annulus-connector-radius"))
    return connector_radius;
  if (!strcmp(name, "annulus-connector-endpoints"))
    return connector_endpoints;
  if (!strcmp(name, "segment-half-range"))
    return segment_half_range;
  if (!strcmp(name, "plane-similarity-distance"))
    return similarity_distance;
  if (!strcmp(name, "plane-similarity-radius"))
    return similarity_radius;
  if (!strcmp(name, "maximum-nonnegative-scale"))
    return maximum_scale;
  if (!strcmp(name, "absolute-nonnegative-scale"))
    return absolute_scale;
  return NULL;
}
