static Theorem segment_half_range(void) {
  const char *deps[] = {"segment-parameter-range", "maximum-strict-upper",
                        "half-unit-bounds"};
  an_prepare(deps, 3);
  SubarcScopes scope;
  subarc_begin(&scope);
  FolFold half;
  fol_fold_begin(&half, require_real_half_unit_interval(topology_state));
  Symbol a = boolean.P0, b = boolean.P1, t = Y,
         hu = require_real_half_unit_interval(topology_state),
         unit = require_real_unit_interval(topology_state),
         g = term(boolean.And, term(boolean.And, set_in(a, hu), set_in(b, hu)),
                  set_in(t, unit)),
         min = require_real_min(topology_state),
         max = require_real_max(topology_state), lo = term(min, a, b),
         hi = term(max, a, b), at = require_graph_apply(topology_state),
         v = term(at, term(require_segment_parameter(topology_state), a, b), t);
  Theorem given = logic_assume(g),
          ap = subarc_half_parts(a, logic_and_left(logic_and_left(given))),
          bp = subarc_half_parts(b, logic_and_right(logic_and_left(given)));
  Theorem range = topology_implication("segment-parameter-range", X, t,
                                       logic_and_right(given));
  range = fol_rewrite(range, topology_interval_member(v, lo, hi));
  Theorem bounds = logic_and_right(range);
  Theorem lower = topology_minimum_lower(a, b, boolean.False,
                                         logic_and_left(logic_and_right(ap)),
                                         logic_and_left(logic_and_right(bp)));
  lower =
      topology_transitive(boolean.False, lo, v, lower, logic_and_left(bounds));
  Theorem upper = fol_rewrite_reverse(
      bool_implications_conjoin(logic_and_right(logic_and_right(ap)),
                                logic_and_right(logic_and_right(bp))),
      topology_exact_truth(topology_truth(
          "maximum-strict-upper", term(boolean.Pair, a, b), boolean.True)));
  upper =
      topology_weak_strict(v, hi, boolean.True, logic_and_right(bounds), upper);
  Theorem result = subarc_half_intro(v, logic_and_left(range), lower, upper);
  fol_fold_end(&half);
  subarc_end(&scope);
  return result;
}
static Symbol an_half(void) {
  Symbol two =
      term(require_real_add(topology_state), boolean.True, boolean.True);
  return unary(require_real_inv(topology_state), two);
}
static Theorem an_radius_interval(Symbol r, Theorem real, Theorem positive) {
  Symbol g = get_thm(real)->x, mul = require_real_mul(topology_state),
         h = an_half(), lt = require_real_less(topology_state),
         rh = term(mul, r, h);
  Theorem mid = logic_from_truth(g, topology_truth("unit-midpoint", X, Y)),
          hp = logic_and_left(logic_and_right(mid)),
          hu = logic_and_left(logic_and_right(logic_and_right(mid)));
  Theorem low = real_strict_multiply(topology_state, boolean.False, h, r, hp,
                                     positive),
          high = real_strict_multiply(topology_state, h, boolean.True, r, hu,
                                      positive);
  Theorem hr = an_eq("real-mul-comm", h, r),
          zero = topology_chain(an_eq("real-mul-comm", boolean.False, r),
                                an_eq("real-mul-zero", r, r));
  low = fol_rewrite(low, proof_congruence(lt, zero, hr));
  high = fol_rewrite(
      high,
      proof_congruence(lt, hr,
                       topology_chain(an_eq("real-mul-comm", boolean.True, r),
                                      an_eq("real-mul-one", r, r))));
  high = fol_eq_rewrite_bounded(
      high, topology_guarded_argument(lt, an_fixed(r, real), rh, true), NULL);
  return bool_implications_conjoin(low, high);
}
static Theorem an_radius_range(Symbol r, Symbol t, Theorem real,
                               Theorem positive, Theorem unit) {
  Symbol g = get_thm(unit)->x,
         rh = term(require_real_mul(topology_state), r, an_half()),
         min = require_real_min(topology_state),
         max = require_real_max(topology_state),
         le = require_real_le(topology_state),
         value = term(require_annulus_radius(topology_state), r, t);
  Theorem increasing = an_radius_interval(r, real, positive),
          order = topology_strict_to_weak(rh, r, logic_and_right(increasing));
  Theorem lo = fol_rewrite(order, an_eq("real-le-min", rh, r));
  lo = topology_equal_chain(
      lo, topology_exact_under(
              g, real_operation_normalized(topology_state,
                                           require_real_mul(topology_state), r,
                                           an_half())));
  Theorem hi = fol_rewrite(order, topology_opened(le, rh, r));
  hi = topology_equal_chain(hi, an_fixed(r, real));
  Theorem range = topology_implication("segment-parameter-range",
                                       term(boolean.Pair, rh, r), t, unit);
  range = fol_rewrite(
      range,
      proof_congruence(sets.In,
                       proof_symm(topology_opened(
                           require_annulus_radius(topology_state), r, t)),
                       proof_refl(term(require_real_interval(topology_state),
                                       term(min, rh, r), term(max, rh, r)))));
  range = fol_rewrite(range, topology_interval_member(value, term(min, rh, r),
                                                      term(max, rh, r)));
  Theorem lower = fol_eq_rewrite_bounded(
              logic_and_left(logic_and_right(range)),
              topology_guarded_argument(le, lo, value, false), NULL),
          upper = fol_eq_rewrite_bounded(
              logic_and_right(logic_and_right(range)),
              topology_guarded_argument(le, hi, value, true), NULL);
  Theorem rp = topology_strict_weak(boolean.False, rh, value,
                                    logic_and_left(increasing), lower);
  return bool_implications_conjoin(
      logic_and_left(range),
      bool_implications_conjoin(rp, bool_implications_conjoin(lower, upper)));
}
static Theorem segment_ordered(void) {
  const char *deps[] = {"segment-parameter-value",
                        "segment-parameter-endpoints", "reverse-range"};
  an_prepare(deps, 3);
  real_ordered_product_prepare(topology_state);
  SubarcScopes scope;
  subarc_begin(&scope);
  Symbol a = unary(boolean.P0, boolean.P0), b = unary(boolean.P1, boolean.P0),
         c = unary(boolean.P0, boolean.P1), d = unary(boolean.P1, boolean.P1),
         t = Y, lt = require_real_less(topology_state),
         le = require_real_le(topology_state),
         mul = require_real_mul(topology_state),
         sub = require_real_sub(topology_state),
         add = require_real_add(topology_state),
         at = require_graph_apply(topology_state),
         seg = require_segment_parameter(topology_state),
         unit = require_real_unit_interval(topology_state),
         real = require_real(topology_state),
         g = term(boolean.And,
                  term(boolean.And, term(lt, a, c), term(lt, b, d)),
                  set_in(t, unit));
  Symbol test = term(le, t, boolean.False), h = term(boolean.And, g, test),
         k = term(boolean.And, g, unary(boolean.Not, test)),
         f = term(seg, a, b), q = term(seg, c, d);
  Theorem branches[2];
  Theorem up =
      fol_rewrite(logic_extract(h, set_in(t, unit)), subarc_unit_member(t));
  Theorem zero = subarc_antisymmetric(t, boolean.False, logic_and_left(up),
                                      subarc_real_constant(boolean.False, h),
                                      logic_and_right(logic_assume(h)),
                                      logic_and_left(logic_and_right(up)));
  Theorem values[2];
  Symbol fs[] = {f, q}, lefts[] = {a, c}, rights[] = {b, d};
  for (unsigned i = 0; i < 2; ++i)
    values[i] = topology_equal_chain(
        topology_guarded_argument(at, zero, fs[i], true),
        logic_and_left(
            logic_from_truth(h, topology_truth("segment-parameter-endpoints",
                                               lefts[i], rights[i]))));
  Theorem normalized =
      real_comparison_inputs_normalized(topology_state, lt, a, c);
  Theorem order =
      fol_rewrite_reverse(logic_extract(h, term(lt, a, c)), normalized);
  order = fol_eq_rewrite_bounded(
      order,
      topology_guarded_argument(lt, logic_eq_symmetry(values[0]),
                                unary(require_to_real(topology_state), c),
                                false),
      NULL);
  branches[0] = fol_eq_rewrite_bounded(
      order,
      topology_guarded_argument(lt, logic_eq_symmetry(values[1]),
                                term(at, f, t), true),
      NULL);
  Theorem positive = fol_rewrite_reverse(logic_and_right(logic_assume(k)),
                                         topology_opened(lt, boolean.False, t));
  Symbol complement = term(sub, boolean.True, t);
  Theorem reversed = topology_implication("reverse-range", t, t,
                                          logic_extract(k, set_in(t, unit)));
  reversed = fol_rewrite(
      reversed,
      proof_congruence(
          sets.In, topology_opened(require_unit_reverse(topology_state), t, t),
          proof_refl(unit)));
  Theorem nonnegative = logic_and_left(
      logic_and_right(fol_rewrite(reversed, subarc_unit_member(complement))));
  Theorem first = real_order_multiply(
              topology_state, a, c, complement,
              topology_strict_to_weak(a, c, logic_extract(k, term(lt, a, c))),
              nonnegative),
          second =
              real_strict_multiply(topology_state, b, d, t,
                                   logic_extract(k, term(lt, b, d)), positive);
  order = topology_weak_strict_sum(term(mul, a, complement),
                                   term(mul, c, complement), term(mul, b, t),
                                   term(mul, d, t), first, second);
  for (unsigned i = 0; i < 2; ++i) {
    values[i] = topology_implication(
        "segment-parameter-value", term(boolean.Pair, lefts[i], rights[i]), t,
        logic_and_left(fol_rewrite(logic_extract(k, set_in(t, unit)),
                                   subarc_unit_member(t))));
    values[i] = topology_equal_chain(
        values[i], topology_exact_under(k, topology_interpolation_convex(
                                               lefts[i], rights[i], t)));
  }
  order = fol_eq_rewrite_bounded(
      order,
      topology_guarded_argument(
          lt, logic_eq_symmetry(values[0]),
          term(add, term(mul, c, complement), term(mul, d, t)), false),
      NULL);
  branches[1] = fol_eq_rewrite_bounded(
      order,
      topology_guarded_argument(lt, logic_eq_symmetry(values[1]),
                                term(at, f, t), true),
      NULL);
  Theorem result =
      logic_or_cases(logic_from_truth(g, proof_symm(bool_or_complement(test))),
                     branches[0], branches[1]);
  subarc_end(&scope);
  (void)real;
  return result;
}
