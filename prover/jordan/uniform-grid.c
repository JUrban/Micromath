#include "prover/topology/internal.h"

/* Uniform finite axes. Arithmetic remains folded; the only set expansion is
 * the image membership equation, used once per witness. */
static Theorem ug_real(const char *name, Symbol a, Symbol b, Theorem given) {
  Theorem t = real_truth(topology_state, name, a, b);
  ThmBody d = topology_application(get_thm(t)->f, boolean.Impl);
  return logic_apply(logic_from_truth(get_thm(given)->x, t),
                     topology_matched(given, d.x));
}
static Symbol ug_coord(Symbol k, Symbol data) {
  return term(require_uniform_coordinate(topology_state), k, data);
}
static Symbol ug_succ(Symbol k) {
  return unary(require_successor(topology_state), k);
}
static Symbol ug_nat(Symbol k) {
  return unary(require_natural(topology_state), k);
}
static Theorem ug_natural_successor(Symbol n, Theorem nn) {
  return topology_walk_set_apply("nat-successor", n, n, nn);
}
static Theorem ug_coordinate_typed(Symbol k, Symbol data) {
  Theorem d =
      topology_opened(require_uniform_coordinate(topology_state), k, data);
  ThmBody a =
      topology_application(get_thm(d)->f, require_real_add(topology_state));
  return topology_chain(
      real_truth(topology_state, "real-add-valid", a.x, a.y),
      proof_diagonal_congruence(require_real(topology_state), proof_symm(d)));
}
static Theorem ug_successor(void) {
  Symbol g = ug_nat(X), a = unary(boolean.P0, Y), h = unary(boolean.P1, Y),
         add = require_real_add(topology_state),
         mul = require_real_mul(topology_state),
         to = require_to_real(topology_state);
  Symbol hn = term(mul, h, X), norm = unary(to, h);
  Theorem next = ug_real("real-natural-successor", X, X, logic_assume(g));
  Theorem change = topology_guarded_argument(
      add, topology_guarded_argument(mul, next, h, true), a, true);
  Theorem t = real_equation(topology_state, "real-distributive",
                            term(boolean.Pair, h, X), boolean.True);
  t = topology_chain(
      t, proof_congruence(add, proof_refl(hn),
                          real_equation(topology_state, "real-mul-one", h, h)));
  /* add(h*n,toReal(h)) = add(h*n,h). */
  Theorem right = topology_chain(
      proof_symm(real_add_inputs_normalized(topology_state, hn, h)),
      proof_congruence(add,
                       real_operation_normalized(topology_state, mul, h, X),
                       proof_refl(norm)));
  t = topology_chain(t, proof_symm(right));
  t = topology_chain(proof_congruence(add, proof_refl(a), t),
                     proof_symm(real_equation(topology_state, "real-add-assoc",
                                              term(boolean.Pair, a, hn), h)));
  Theorem result = topology_equal_chain(
      topology_exact_under(
          g, topology_opened(require_uniform_coordinate(topology_state),
                             ug_succ(X), Y)),
      change);
  result = topology_equal_chain(result, topology_exact_under(g, t));
  return topology_equal_chain(
      result, topology_exact_under(
                  g, proof_congruence(
                         add,
                         proof_symm(topology_opened(
                             require_uniform_coordinate(topology_state), X, Y)),
                         proof_refl(h))));
}
/* Translate a weak/strict order of indices by the positive mesh and origin. */
static Theorem ug_order_forward(Symbol i, Symbol j, Symbol data, Theorem order,
                                Theorem positive, bool strict) {
  Symbol h = unary(boolean.P1, data), a = unary(boolean.P0, data),
         mul = require_real_mul(topology_state),
         op = strict ? require_real_less(topology_state)
                     : require_real_le(topology_state);
  Theorem t =
      strict ? real_strict_multiply(topology_state, i, j, h, order, positive)
             : real_order_multiply(
                   topology_state, i, j, h, order,
                   topology_strict_to_weak(boolean.False, h, positive));
  t = logic_rewrite(
      t,
      proof_congruence(op, real_equation(topology_state, "real-mul-comm", i, h),
                       real_equation(topology_state, "real-mul-comm", j, h)));
  Symbol hi = term(mul, h, i), hj = term(mul, h, j);
  t = strict ? topology_strict_add(hi, hj, a, t)
             : real_order_add(topology_state, hi, hj, a, t);
  Theorem l =
      topology_chain(real_equation(topology_state, "real-add-comm", hi, a),
                     proof_symm(topology_opened(
                         require_uniform_coordinate(topology_state), i, data)));
  Theorem r =
      topology_chain(real_equation(topology_state, "real-add-comm", hj, a),
                     proof_symm(topology_opened(
                         require_uniform_coordinate(topology_state), j, data)));
  return logic_rewrite(t, proof_congruence(op, l, r));
}
static Theorem ug_order(void) {
  Symbol i = boolean.P0, j = boolean.P1, h = unary(boolean.P1, Y),
         lt = require_real_less(topology_state),
         g = term(boolean.And, term(boolean.And, ug_nat(i), ug_nat(j)),
                  term(lt, boolean.False, h));
  Symbol p = term(lt, ug_coord(i, Y), ug_coord(j, Y)), q = set_in(i, j),
         forwardGuard = term(boolean.And, g, p),
         backGuard = term(boolean.And, g, q);
  Theorem comparison =
      ug_real("real-natural-less", i, j, logic_and_left(logic_assume(g)));
  Theorem back =
      logic_eq_rewrite(logic_and_right(logic_assume(backGuard)),
                       logic_eq_symmetry(logic_weaken(backGuard, comparison)));
  back = ug_order_forward(
      i, j, Y, back, logic_weaken(backGuard, logic_and_right(logic_assume(g))),
      true);
  Symbol local = term(boolean.And, forwardGuard, unary(boolean.Not, q));
  Theorem absent =
      logic_eq_rewrite(logic_and_right(logic_assume(local)),
                       fol_predicate_congruence(
                           logic_eq_symmetry(logic_weaken(local, comparison)),
                           unary(boolean.Not, context.Bvar0)));
  absent = logic_rewrite(absent, proof_diagonal_congruence(
                                     boolean.Not, topology_opened(lt, i, j)));
  absent = logic_rewrite(
      absent,
      proof_equation_symm(proof_instantiate(
          boolean.involution, term(require_real_le(topology_state), j, i), Y)));
  Theorem reverse = ug_order_forward(
      j, i, Y, absent, logic_weaken(local, logic_and_right(logic_assume(g))),
      false);
  Theorem denied =
      logic_rewrite(logic_extract(local, p),
                    topology_opened(lt, ug_coord(i, Y), ug_coord(j, Y)));
  Theorem contradiction = logic_contradiction(reverse, denied, boolean.False);
  Theorem forward = topology_negate_after_contradiction(contradiction);
  forward = logic_rewrite(forward, proof_equation_symm(proof_instantiate(
                                       boolean.involution, q, Y)));
  return logic_equivalence(logic_curry(forward), logic_curry(back));
}
static Theorem ug_finite(void) {
  Symbol g = ug_nat(X), axis = term(require_uniform_axis(topology_state), X, Y),
         domain = ug_succ(X), finite = require_finite(topology_state),
         card = require_cardinality(topology_state),
         reals = require_real_set(topology_state);
  Theorem nn = ug_natural_successor(X, logic_assume(g)),
          fixed = topology_walk_fixed_natural(domain, nn);
  Theorem cardEq = logic_from_truth(
      g, topology_cardinal_truth("natural-cardinality", domain, domain));
  cardEq = topology_equal_chain(logic_eq_symmetry(fol_object_congruence(
                                    fixed, unary(card, context.Bvar0))),
                                topology_equal_chain(cardEq, fixed));
  Theorem fin = logic_eq_rewrite(
      nn, fol_predicate_congruence(
              logic_eq_symmetry(cardEq),
              unary(require_natural(topology_state), context.Bvar0)));
  fin = logic_rewrite_reverse(fin, topology_opened(finite, domain, domain));
  Theorem d = topology_opened(require_uniform_axis(topology_state), X, Y);
  ThmBody im = topology_application(get_thm(d)->f, sets.Image);
  Theorem law = topology_cardinal_truth("finite-image", domain, im.y);
  ThmBody arrow = topology_application(get_thm(law)->f, boolean.Impl);
  fin = logic_apply(logic_from_truth(g, law), topology_matched(fin, arrow.x));
  Theorem finChange = proof_congruence(finite, d, d);
  fin = logic_rewrite_reverse(topology_matched(fin, get_thm(finChange)->f),
                              finChange);
  Symbol z = set_subset_witness(axis, reals),
         local = term(boolean.And, g, set_in(z, axis));
  Theorem origin = logic_rewrite(logic_and_right(logic_assume(local)),
                                 proof_congruence(sets.In, proof_refl(z), d));
  origin = logic_rewrite(origin, set_image_membership(z, domain, im.y));
  Symbol k = fol_witness(get_thm(origin)->y, true);
  origin = fol_exists_eliminate(origin);
  Theorem same =
      topology_matched(logic_and_right(origin), eq_value(z, ug_coord(k, Y)));
  Theorem real = logic_from_truth(local, ug_coordinate_typed(k, Y));
  real = logic_rewrite_reverse(
      real, real_equation(topology_state, "real-set-membership", ug_coord(k, Y),
                          ug_coord(k, Y)));
  Theorem member = logic_eq_rewrite(
      real, topology_guarded_argument(sets.In, logic_eq_symmetry(same), reals,
                                      false));
  return bool_implications_conjoin(
      fin, set_subset_intro(axis, reals, logic_curry(member)));
}
static Theorem ug_member_at(Symbol n, Symbol k, Symbol data, Theorem member) {
  Symbol g = get_thm(member)->x, c = ug_coord(k, data);
  Theorem d = topology_opened(require_uniform_axis(topology_state), n, data);
  ThmBody im = topology_application(get_thm(d)->f, sets.Image);
  Theorem law = set_image_membership(c, ug_succ(n), im.y);
  Theorem t = fol_exists_intro(
      get_thm(law)->f, k,
      bool_implications_conjoin(
          member, logic_from_truth(g, proof_equation(eq_reflexive(c)))));
  t = logic_rewrite_reverse(t, law);
  return logic_rewrite_reverse(t, proof_congruence(sets.In, proof_refl(c), d));
}
static Theorem ug_member(void) {
  Symbol n = boolean.P0, k = boolean.P1,
         g = term(boolean.And, ug_nat(n), set_in(k, ug_succ(n)));
  return ug_member_at(n, k, Y, logic_and_right(logic_assume(g)));
}
static Theorem ug_comparison(Symbol i, Symbol j, Symbol data, Theorem ni,
                             Theorem nj, Theorem positive) {
  return topology_implication(
      "uniform-coordinate-order", term(boolean.Pair, i, j), data,
      bool_implications_conjoin(bool_implications_conjoin(ni, nj), positive));
}
static Theorem ug_next(void) {
  Symbol n = boolean.P0, k = boolean.P1, sk = ug_succ(k),
         axis = term(require_uniform_axis(topology_state), n, Y),
         lt = require_real_less(topology_state);
  Symbol g = term(boolean.And, ug_nat(n),
                  term(boolean.And, set_in(k, n),
                       term(lt, boolean.False, unary(boolean.P1, Y))));
  Theorem given = logic_assume(g), nn = logic_and_left(given),
          kn = logic_and_left(logic_and_right(given)),
          pos = logic_and_right(logic_and_right(given));
  Theorem nk = topology_walk_set_apply("nat-member", n, k,
                                       bool_implications_conjoin(nn, kn)),
          nsk = ug_natural_successor(k, nk), oldBound, nextBound;
  topology_finite_index_bounds(n, k, nn, kn, &oldBound, &nextBound);
  nextBound = logic_eq_rewrite(
      nextBound,
      topology_guarded_argument(sets.In, topology_walk_next_as_successor(k, nk),
                                ug_succ(n), false));
  Theorem members = bool_implications_conjoin(
      ug_member_at(n, k, Y, oldBound), ug_member_at(n, sk, Y, nextBound));
  Theorem types = bool_implications_conjoin(
      logic_from_truth(g, ug_coordinate_typed(k, Y)),
      logic_from_truth(g, ug_coordinate_typed(sk, Y)));
  Theorem order = logic_eq_rewrite(
      topology_ordinal_self_successor_member(k, g),
      logic_eq_symmetry(ug_comparison(k, sk, Y, nk, nsk, pos)));
  Symbol a = ug_coord(k, Y), b = ug_coord(sk, Y);
  Theorem def = topology_opened(require_next_coordinate(topology_state),
                                term(boolean.Pair, a, b), axis);
  ThmBody parts = topology_application(get_thm(def)->f, boolean.And),
          rest = topology_application(parts.y, boolean.And),
          tail = topology_application(rest.y, boolean.And);
  Symbol all = tail.y, z = fol_witness(all, false),
         local = term(boolean.And, g, set_in(z, axis));
  Theorem image = topology_opened(require_uniform_axis(topology_state), n, Y);
  ThmBody im = topology_application(get_thm(image)->f, sets.Image);
  Theorem origin =
      logic_rewrite(logic_and_right(logic_assume(local)),
                    proof_congruence(sets.In, proof_refl(z), image));
  origin = logic_rewrite(origin, set_image_membership(z, ug_succ(n), im.y));
  Symbol j = fol_witness(get_thm(origin)->y, true);
  origin = fol_exists_eliminate(origin);
  Theorem nj = topology_walk_set_apply(
      "nat-member", ug_succ(n), j,
      bool_implications_conjoin(
          logic_weaken(local, ug_natural_successor(n, nn)),
          topology_matched(logic_and_left(origin), set_in(j, ug_succ(n)))));
  Theorem same =
      topology_matched(logic_and_right(origin), eq_value(z, ug_coord(j, Y)));
  Symbol between = term(boolean.And, term(lt, a, z), term(lt, z, b)),
         h = term(boolean.And, local, between);
  Theorem left = logic_eq_rewrite(
      logic_and_left(logic_and_right(logic_assume(h))),
      topology_guarded_argument(lt, logic_weaken(h, same), a, true));
  Theorem right = logic_eq_rewrite(
      logic_and_right(logic_and_right(logic_assume(h))),
      topology_guarded_argument(lt, logic_weaken(h, same), b, false));
  Theorem kj = logic_eq_rewrite(
      left, ug_comparison(k, j, Y, logic_weaken(h, nk), logic_weaken(h, nj),
                          logic_weaken(h, pos)));
  Theorem jsk = logic_eq_rewrite(
      right, ug_comparison(j, sk, Y, logic_weaken(h, nj), logic_weaken(h, nsk),
                           logic_weaken(h, pos)));
  Theorem cases =
      logic_rewrite(jsk, topology_exact_truth(topology_walk_set_truth(
                             "successor-membership", k, j)));
  Symbol yes = term(boolean.And, h, set_in(j, k)),
         no = term(boolean.And, h, eq_value(j, k));
  Theorem asym = logic_from_truth(
      yes, topology_walk_set_truth("membership-asymmetric", k, j));
  Theorem first = logic_contradiction(
      bool_implications_conjoin(logic_weaken(yes, kj),
                                logic_and_right(logic_assume(yes))),
      asym, boolean.False);
  Theorem self = logic_eq_rewrite(
      logic_weaken(no, kj),
      topology_guarded_argument(sets.In, logic_and_right(logic_assume(no)), k,
                                true));
  Theorem second = logic_contradiction(
      self,
      logic_from_truth(no,
                       topology_walk_set_truth("membership-irreflexive", k, k)),
      boolean.False);
  Theorem excluded =
      topology_negate_after_contradiction(logic_or_cases(cases, first, second));
  Theorem interior = fol_all_intro(all, logic_curry(excluded));
  Theorem facts = bool_implications_conjoin(
      types, bool_implications_conjoin(
                 members, bool_implications_conjoin(order, interior)));
  return logic_rewrite_reverse(topology_matched(facts, get_thm(def)->f), def);
}
static Theorem ug_bracket(void) {
  Symbol n = boolean.P0, t = boolean.P1,
         c = require_uniform_coordinate(topology_state),
         le = require_real_le(topology_state),
         lt = require_real_less(topology_state),
         apply = require_graph_apply(topology_state),
         next = require_natural_successor(topology_state);
  Symbol challenge = definition_require(
      topology_state, &jordan_challenge("uniform-axis-bracket")->recipe);
  ThmBody law = topology_application(
      get_thm(topology_opened(challenge, X, Y))->f, boolean.Impl);
  Symbol g = law.x;
  Theorem given = logic_assume(g),
          nn = topology_matched(logic_and_left(given), ug_nat(n)),
          bounds = logic_and_right(logic_and_right(given));
  Symbol body = term(c, context.Bvar0, ctx_lift(Y)), domain = ug_succ(n),
         graph = term(require_function_graph(topology_state), domain, body);
  FolFold graphFold;
  fol_fold_binder_begin(&graphFold, require_function_graph(topology_state), 2);
  Theorem zero = topology_natural_zero_successor(n, nn),
          last = topology_ordinal_self_successor_member(n, g);
  Theorem firstValue =
              topology_finite_label_value(domain, body, boolean.False, zero),
          lastValue = topology_finite_label_value(domain, body, n, last);
  Theorem lower = logic_eq_rewrite(
      topology_matched(logic_and_left(bounds),
                       term(le, ug_coord(boolean.False, Y), t)),
      topology_guarded_argument(le, logic_eq_symmetry(firstValue), t, false));
  Theorem upper = logic_eq_rewrite(
      topology_matched(logic_and_right(bounds), term(lt, t, ug_coord(n, Y))),
      topology_guarded_argument(lt, logic_eq_symmetry(lastValue), t, true));
  Theorem ex = topology_implication(
      "finite-real-crossing", term(boolean.Pair, n, graph), t,
      bool_implications_conjoin(nn, bool_implications_conjoin(lower, upper)));
  Symbol k = fol_witness(get_thm(ex)->y, true);
  Theorem chosen = fol_exists_eliminate(ex), member = logic_and_left(chosen),
          ends = logic_and_right(chosen), oldBound, nextBound;
  member = topology_matched(member, set_in(k, n));
  topology_finite_index_bounds(n, k, nn, member, &oldBound, &nextBound);
  Theorem a = topology_finite_label_value(domain, body, k, oldBound),
          b = topology_finite_label_value(domain, body, unary(next, k),
                                          nextBound);
  Theorem nk = topology_walk_set_apply("nat-member", n, k,
                                       bool_implications_conjoin(nn, member));
  b = topology_equal_chain(
      b, topology_guarded_argument(c, topology_walk_next_as_successor(k, nk), Y,
                                   false));
  lower = logic_eq_rewrite(topology_matched(logic_and_left(ends),
                                            term(le, term(apply, graph, k), t)),
                           topology_guarded_argument(le, a, t, false));
  upper = logic_eq_rewrite(
      topology_matched(logic_and_right(ends),
                       term(lt, t, term(apply, graph, unary(next, k)))),
      topology_guarded_argument(lt, b, t, true));
  Theorem result =
      fol_exists_intro(law.y, k,
                       bool_implications_conjoin(
                           member, bool_implications_conjoin(lower, upper)));
  fol_fold_end(&graphFold);
  return result;
}

static Theorem ug_size_bound(void) {
  Symbol a = boolean.P0, b = boolean.P1, h = Y,
         lt = require_real_less(topology_state),
         mul = require_real_mul(topology_state),
         inv = require_real_inv(topology_state),
         sub = require_real_sub(topology_state);
  Symbol g = term(lt, boolean.False, h), delta = term(sub, b, a),
         ih = unary(inv, h), q = term(mul, delta, ih);
  Theorem positive = logic_assume(g),
          ex = logic_from_truth(
              g, real_truth(topology_state, "real-archimedean", q, q));
  Symbol n = fol_witness(get_thm(ex)->y, true);
  Theorem chosen = fol_exists_eliminate(ex),
          natural = topology_matched(logic_and_left(chosen), ug_nat(n));
  Theorem upper = real_strict_multiply(
      topology_state, q, n, h,
      topology_matched(logic_and_right(chosen), term(lt, q, n)), positive);
  /* (delta / h)*h = delta. Keep the inverse as an opaque field operand. */
  Theorem swap = real_equation(topology_state, "real-mul-assoc",
                               term(boolean.Pair, delta, ih), h);
  swap = topology_chain(
      swap,
      proof_congruence(mul, proof_refl(delta),
                       real_equation(topology_state, "real-mul-comm", ih, h)));
  swap = topology_chain(
      swap, proof_symm(real_equation(topology_state, "real-mul-assoc",
                                     term(boolean.Pair, delta, h), ih)));
  Theorem cancel = topology_equal_chain(
      topology_exact_under(g, swap),
      real_positive_product_cancel(topology_state, delta, h, positive));
  cancel = topology_equal_chain(
      cancel, topology_exact_under(
                  g, real_operation_normalized(topology_state, sub, b, a)));
  upper = logic_eq_rewrite(
      upper, topology_guarded_argument(lt, cancel, term(mul, n, h), false));
  upper = logic_rewrite(
      upper,
      proof_congruence(lt, proof_refl(delta),
                       real_equation(topology_state, "real-mul-comm", n, h)));
  upper =
      logic_rewrite(upper, topology_subtract_compare(b, a, term(mul, h, n)));
  Symbol data = term(boolean.Pair, a, h);
  Theorem coord =
      topology_opened(require_uniform_coordinate(topology_state), n, data);
  upper = logic_rewrite_reverse(
      topology_matched(upper, term(lt, b, get_thm(coord)->f)),
      proof_congruence(lt, proof_refl(b), coord));
  Theorem d = topology_opened(require_uniform_axis_size(topology_state), X, Y);
  ThmBody choice = topology_application(get_thm(d)->f, quantifiers.Choice);
  Symbol all = quant_exists(choice.x);
  Theorem exists =
      fol_exists_intro(all, n, bool_implications_conjoin(natural, upper));
  Theorem result = fol_exists_eliminate(exists);
  Theorem same = topology_exact_under(g, proof_symm(d));
  Symbol formula = term(boolean.And, ug_nat(context.Bvar0),
                        term(lt, ctx_lift(b),
                             term(require_uniform_coordinate(topology_state),
                                  context.Bvar0, ctx_lift(data))));
  Theorem change = fol_predicate_congruence(same, formula);
  return logic_eq_rewrite(
      topology_matched(
          result,
          topology_application(get_thm(change)->y, equality_axioms.Eq).x),
      change);
}
static Theorem ug_close(void) {
  Symbol i = boolean.P0, j = boolean.P1, data = unary(boolean.P0, Y),
         points = unary(boolean.P1, Y), t = unary(boolean.P0, points),
         u = unary(boolean.P1, points), h = unary(boolean.P1, data);
  Symbol lt = require_real_less(topology_state),
         le = require_real_le(topology_state),
         sub = require_real_sub(topology_state),
         add = require_real_add(topology_state);
  Symbol challenge = definition_require(
             topology_state,
             &jordan_challenge("uniform-bracket-close")->recipe),
         g = topology_application(get_thm(topology_opened(challenge, X, Y))->f,
                                  boolean.Impl)
                 .x;
  Theorem given = logic_assume(g), types = logic_and_left(given),
          rest = logic_and_right(given),
          positive = topology_matched(logic_and_left(rest),
                                      term(lt, boolean.False, h)),
          tail = logic_and_right(rest), bounds = logic_and_left(tail),
          close = logic_and_right(tail);
  Theorem expand = topology_exact_truth(
      topology_truth("absolute-strict-upper", term(sub, t, u), h));
  Theorem near =
      logic_rewrite(topology_matched(close, get_thm(expand)->out), expand);
  Theorem diff[] = {
      logic_and_left(near),
      logic_rewrite(
          logic_and_right(near),
          proof_congruence(lt, topology_subtract_swap(t, u), proof_refl(h)))};
  Symbol indices[] = {i, j}, values[] = {t, u};
  Theorem nat[] = {topology_matched(logic_and_left(types), ug_nat(i)),
                   topology_matched(logic_and_right(types), ug_nat(j))};
  Theorem spans[] = {logic_and_left(bounds), logic_and_right(bounds)},
          result[2];
  for (unsigned side = 0; side < 2; ++side) {
    unsigned other = 1 - side;
    Symbol k = indices[side], l = indices[other], p = values[side],
           q = values[other], sl = ug_succ(l), ssl = ug_succ(sl),
           ck = ug_coord(k, data), cs = ug_coord(sl, data);
    Theorem shift =
        logic_rewrite(diff[side], topology_subtract_compare(p, q, h));
    Theorem lower =
        topology_matched(logic_and_left(spans[side]), term(le, ck, p));
    Theorem first = topology_weak_strict(ck, p, term(add, q, h), lower, shift);
    Theorem upper = topology_strict_add(
        q, cs, h,
        topology_matched(logic_and_right(spans[other]), term(lt, q, cs)));
    Theorem bound = topology_strict_weak(
        ck, term(add, q, h), term(add, cs, h), first,
        topology_strict_to_weak(term(add, q, h), term(add, cs, h), upper));
    Theorem nsl = ug_natural_successor(l, nat[other]),
            nssl = ug_natural_successor(sl, nsl);
    Theorem step =
        topology_implication("uniform-coordinate-successor", sl, data, nsl);
    bound = logic_eq_rewrite(bound, topology_guarded_argument(
                                        lt, logic_eq_symmetry(step), ck, true));
    result[side] = logic_eq_rewrite(
        bound, ug_comparison(k, ssl, data, nat[side], nssl, positive));
  }
  return bool_implications_conjoin(result[0], result[1]);
}

static Symbol ug_margin(Symbol h) {
  Symbol add = require_real_add(topology_state), twice = term(add, h, h);
  return term(add, twice, twice);
}
static void ug_frame(Symbol bounds, Symbol h, Symbol *n, Symbol *data) {
  Theorem d =
      topology_opened(require_uniform_axis_frame(topology_state), bounds, h);
  ThmBody pair = topology_application(get_thm(d)->f, boolean.Pair);
  *n = pair.x;
  *data = pair.y;
}
static Theorem ug_zero_coordinate(Symbol data) {
  Symbol c = require_uniform_coordinate(topology_state),
         add = require_real_add(topology_state), a = unary(boolean.P0, data),
         h = unary(boolean.P1, data);
  Theorem d = topology_opened(c, boolean.False, data);
  d = topology_chain(d, proof_congruence(add, proof_refl(a),
                                         real_equation(topology_state,
                                                       "real-mul-zero", h, h)));
  return topology_chain(d,
                        real_equation(topology_state, "real-add-zero", a, a));
}
static Theorem ug_padding(void) {
  Symbol lt = require_real_less(topology_state),
         add = require_real_add(topology_state),
         sub = require_real_sub(topology_state), h = Y, lo = boolean.P0,
         hi = boolean.P1, margin = ug_margin(h), n, data;
  ug_frame(X, h, &n, &data);
  Symbol origin = unary(boolean.P0, data), g = term(lt, boolean.False, h);
  Theorem selected = topology_implication(
      "uniform-axis-size-bound",
      term(boolean.Pair, origin, term(add, hi, margin)), h, logic_assume(g));
  Theorem nn = topology_matched(logic_and_left(selected), ug_nat(n));
  Theorem finite = topology_implication("uniform-axis-finite", n, data, nn);
  Theorem zero = topology_chain(
      ug_zero_coordinate(data),
      real_operation_normalized(topology_state, sub, lo, margin));
  Theorem lower =
      topology_chain(proof_congruence(add, zero, proof_refl(margin)),
                     topology_subtract_add_cancel(lo, margin));
  Theorem upper =
      topology_matched(logic_and_right(selected),
                       term(lt, term(add, hi, margin), ug_coord(n, data)));
  return bool_implications_conjoin(
      nn, bool_implications_conjoin(
              finite, bool_implications_conjoin(topology_exact_under(g, lower),
                                                upper)));
}
static Theorem ug_margin_positive(Symbol h, Theorem positive) {
  Symbol add = require_real_add(topology_state), twice = term(add, h, h),
         margin = term(add, twice, twice), z = boolean.False;
  Theorem bigger = topology_add_positive_above(h, h, positive);
  Theorem twicePositive = topology_strict_weak(
      z, h, twice, positive, topology_strict_to_weak(h, twice, bigger));
  bigger = topology_add_positive_above(twice, twice, twicePositive);
  return topology_strict_weak(z, twice, margin, twicePositive,
                              topology_strict_to_weak(twice, margin, bigger));
}
static Theorem ug_cover(void) {
  Symbol bounds = boolean.P0, t = boolean.P1, lo = unary(boolean.P0, bounds),
         hi = unary(boolean.P1, bounds), h = Y, n, data,
         lt = require_real_less(topology_state),
         le = require_real_le(topology_state),
         add = require_real_add(topology_state),
         sub = require_real_sub(topology_state);
  ug_frame(bounds, h, &n, &data);
  Symbol origin = unary(boolean.P0, data), margin = ug_margin(h),
         c0 = ug_coord(boolean.False, data), cn = ug_coord(n, data);
  Symbol challenge = definition_require(
      topology_state, &jordan_challenge("uniform-grid-cover")->recipe);
  ThmBody law = topology_application(
      get_thm(topology_opened(challenge, X, Y))->f, boolean.Impl);
  Symbol g = law.x;
  Theorem given = logic_assume(g),
          positive = topology_matched(logic_and_left(given),
                                      term(lt, boolean.False, h)),
          window = logic_and_right(given);
  Theorem padding =
              topology_implication("uniform-grid-padding", bounds, h, positive),
          nn = topology_matched(logic_and_left(padding), ug_nat(n));
  Theorem upper = topology_matched(
      logic_and_right(logic_and_right(logic_and_right(padding))),
      term(lt, term(add, hi, margin), cn));
  Theorem marginPositive = ug_margin_positive(h, positive);
  Theorem before = topology_subtract_positive_below(lo, margin, marginPositive);
  Theorem zero = topology_chain(
      ug_zero_coordinate(data),
      real_operation_normalized(topology_state, sub, lo, margin));
  before = logic_rewrite_reverse(topology_matched(before, term(lt, origin, lo)),
                                 proof_congruence(lt, zero, proof_refl(lo)));
  Theorem lower = topology_transitive(
      c0, lo, t, topology_strict_to_weak(c0, lo, before),
      topology_matched(logic_and_left(window), term(le, lo, t)));
  Theorem after = topology_add_positive_above(hi, margin, marginPositive);
  after = topology_strict_weak(
      hi, term(add, hi, margin), cn, after,
      topology_strict_to_weak(term(add, hi, margin), cn, upper));
  upper = topology_weak_strict(
      t, hi, cn, topology_matched(logic_and_right(window), term(le, t, hi)),
      after);
  Theorem ex = topology_implication(
      "uniform-axis-bracket", term(boolean.Pair, n, t), data,
      bool_implications_conjoin(
          nn, bool_implications_conjoin(
                  positive, bool_implications_conjoin(lower, upper))));
  Symbol k = fol_witness(get_thm(ex)->y, true);
  Theorem chosen = fol_exists_eliminate(ex),
          member = topology_matched(logic_and_left(chosen), set_in(k, n));
  Theorem next = topology_implication(
      "uniform-axis-next", term(boolean.Pair, n, k), data,
      bool_implications_conjoin(nn,
                                bool_implications_conjoin(member, positive)));
  return fol_exists_intro(
      law.y, k,
      bool_implications_conjoin(
          member, bool_implications_conjoin(next, logic_and_right(chosen))));
}

static Symbol ug_advance(Symbol k, unsigned steps) {
  for (unsigned i = 0; i < steps; ++i)
    k = ug_succ(k);
  return k;
}
static Theorem ug_four_steps(void) {
  Symbol k = X, h = unary(boolean.P1, Y), g = ug_nat(X),
         add = require_real_add(topology_state), c = ug_coord(k, Y),
         twice = term(add, h, h);
  Theorem natural = logic_assume(g),
          value = topology_exact_under(g, proof_refl(c));
  for (unsigned i = 0; i < 4; ++i) {
    Theorem next =
        topology_implication("uniform-coordinate-successor", k, Y, natural);
    value = topology_equal_chain(
        next, topology_guarded_argument(add, value, h, false));
    natural = ug_natural_successor(k, natural);
    k = ug_succ(k);
  }
  Symbol ch = term(add, c, h), chh = term(add, ch, h);
  Theorem assoc = real_equation(topology_state, "real-add-assoc",
                                term(boolean.Pair, chh, h), h);
  assoc = topology_chain(
      assoc, proof_congruence(add,
                              real_equation(topology_state, "real-add-assoc",
                                            term(boolean.Pair, c, h), h),
                              proof_refl(twice)));
  assoc =
      topology_chain(assoc, real_equation(topology_state, "real-add-assoc",
                                          term(boolean.Pair, c, twice), twice));
  return topology_equal_chain(value, topology_exact_under(g, assoc));
}
static Theorem ug_interior_indices(void) {
  Symbol bounds = boolean.P0, points = boolean.P1,
         t = unary(boolean.P0, points), k = unary(boolean.P1, points),
         lo = unary(boolean.P0, bounds), hi = unary(boolean.P1, bounds), h = Y,
         n, data;
  ug_frame(bounds, h, &n, &data);
  Symbol lt = require_real_less(topology_state),
         le = require_real_le(topology_state),
         add = require_real_add(topology_state),
         to = require_to_real(topology_state), margin = ug_margin(h),
         ck = ug_coord(k, data), cn = ug_coord(n, data), sk = ug_succ(k),
         ck1 = ug_coord(sk, data);
  Symbol challenge = definition_require(
             topology_state,
             &jordan_challenge("uniform-grid-interior-indices")->recipe),
         g = topology_application(get_thm(topology_opened(challenge, X, Y))->f,
                                  boolean.Impl)
                 .x;
  Theorem given = logic_assume(g),
          pos = topology_matched(logic_and_left(given),
                                 term(lt, boolean.False, h)),
          rest = logic_and_right(given), window = logic_and_left(rest),
          tail = logic_and_right(rest),
          member = topology_matched(logic_and_left(tail), set_in(k, n)),
          bracket = logic_and_right(tail);
  Theorem padding =
              topology_implication("uniform-grid-padding", bounds, h, pos),
          nn = topology_matched(logic_and_left(padding), ug_nat(n)),
          nk = topology_walk_set_apply("nat-member", n, k,
                                       bool_implications_conjoin(nn, member));
  Theorem border = logic_and_right(logic_and_right(padding)),
          start = logic_and_left(border), end = logic_and_right(border);
  Theorem below = topology_weak_strict(
      lo, t, ck1, topology_matched(logic_and_left(window), term(le, lo, t)),
      topology_matched(logic_and_right(bracket), term(lt, t, ck1)));
  below =
      logic_rewrite_reverse(below, topology_strict_first_normalized(lo, ck1));
  Symbol zero = boolean.False, three = ug_advance(zero, 3),
         four = ug_succ(three), fourK = ug_advance(k, 4);
  Theorem nz = logic_from_truth(
              g, topology_walk_set_truth("nat-zero", zero, zero)),
          nthree = nz;
  for (unsigned r = 0; r < 3; ++r)
    nthree = ug_natural_successor(ug_advance(zero, r), nthree);
  Theorem nfour = ug_natural_successor(three, nthree), nfourK = nk;
  for (unsigned r = 0; r < 4; ++r)
    nfourK = ug_natural_successor(ug_advance(k, r), nfourK);
  Theorem begin =
      topology_implication("uniform-coordinate-four-steps", zero, data, nz);
  begin = topology_equal_chain(
      begin,
      topology_matched(start, eq_value(term(add, ug_coord(zero, data), margin),
                                       unary(to, lo))));
  below = logic_eq_rewrite(
      below,
      topology_guarded_argument(lt, logic_eq_symmetry(begin), ck1, false));
  Theorem relation =
      ug_comparison(four, sk, data, nfour, ug_natural_successor(k, nk), pos);
  Theorem lower = logic_eq_rewrite(below, relation);
  Theorem ordthree = logic_and_left(logic_rewrite(
              nthree,
              topology_opened(require_natural(topology_state), three, three))),
          ordk = logic_and_left(logic_rewrite(
              nk, topology_opened(require_natural(topology_state), k, k)));
  lower = logic_eq_rewrite(
      lower,
      topology_walk_set_apply("ordinal-successor-comparison", three, k,
                              bool_implications_conjoin(ordthree, ordk)));
  Theorem upper = topology_transitive(
      ck, t, hi, topology_matched(logic_and_left(bracket), term(le, ck, t)),
      topology_matched(logic_and_right(window), term(le, t, hi)));
  upper = real_order_add(topology_state, ck, hi, margin, upper);
  upper = topology_weak_strict(
      term(add, ck, margin), term(add, hi, margin), cn, upper,
      topology_matched(end, term(lt, term(add, hi, margin), cn)));
  Theorem shift =
      topology_implication("uniform-coordinate-four-steps", k, data, nk);
  upper = logic_eq_rewrite(upper, topology_guarded_argument(
                                      lt, logic_eq_symmetry(shift), cn, false));
  upper =
      logic_eq_rewrite(upper, ug_comparison(fourK, n, data, nfourK, nn, pos));
  return bool_implications_conjoin(lower, upper);
}

static Theorem ug_run(Theorem (*body)(void)) {
  fol_prove_unary(require_successor(topology_state));
  /* Load named dependencies outside this module's folds. Fresh construction
   * must have the same boundaries as continuation from a developed theory. */
  const char *topology[5] = {0};
  const char *real[4] = {0};
  if (body == ug_successor)
    real[0] = "real-natural-successor";
  if (body == ug_order)
    real[0] = "real-natural-less";
  if (body == ug_next) {
    topology[0] = "uniform-coordinate-order";
    topology[1] = "uniform-axis-member";
  }
  if (body == ug_bracket)
    topology[0] = "finite-real-crossing";
  if (body == ug_size_bound)
    real[0] = "real-archimedean";
  if (body == ug_close) {
    topology[0] = "absolute-strict-upper";
    topology[1] = "uniform-coordinate-order";
    topology[2] = "uniform-coordinate-successor";
  }
  if (body == ug_padding) {
    topology[0] = "uniform-axis-size-bound";
    topology[1] = "uniform-axis-finite";
  }
  if (body == ug_cover) {
    topology[0] = "uniform-grid-padding";
    topology[1] = "uniform-axis-bracket";
    topology[2] = "uniform-axis-next";
  }
  if (body == ug_four_steps)
    topology[0] = "uniform-coordinate-successor";
  if (body == ug_interior_indices) {
    topology[0] = "uniform-grid-padding";
    topology[1] = "uniform-coordinate-four-steps";
    topology[2] = "uniform-coordinate-order";
  }
  for (unsigned i = 0; topology[i]; ++i)
    require_topology_theorem(topology_state, jordan_challenge(topology[i]));
  for (unsigned i = 0; real[i]; ++i)
    require_real_theorem(topology_state, real_challenge(real[i]));
  if (body == ug_finite) {
    require_real_theorem(topology_state, real_challenge("real-add-valid"));
    require_cardinal_theorem(topology_state,
                             cardinal_challenge("natural-cardinality"));
    require_cardinal_theorem(topology_state,
                             cardinal_challenge("finite-image"));
    require_real_theorem(topology_state, real_challenge("real-set-membership"));
  }
  if (body == ug_successor || body == ug_size_bound) {
    const char *ring[] = {"real-add-assoc",
                          "real-add-comm",
                          "real-add-zero",
                          "real-add-inverse",
                          "real-add-valid",
                          "real-mul-valid",
                          "real-mul-zero",
                          "real-mul-one",
                          "real-distributive",
                          "real-normalize",
                          "real-normalize-idempotent"};
    for (unsigned i = 0; i < sizeof(ring) / sizeof(*ring); ++i)
      require_real_theorem(topology_state, real_challenge(ring[i]));
    real_add_inputs_normalized(topology_state, X, Y);
  }
  if (body == ug_order || body == ug_size_bound)
    real_ordered_product_prepare(topology_state);
  if (body == ug_bracket)
    fun_graph_value(topology_state, X, Y, X);
  if (body == ug_finite || body == ug_next || body == ug_bracket ||
      body == ug_close || body == ug_interior_indices) {
    const char *setsNeeded[] = {"nat-successor", "nat-member",
                                "successor-membership",
                                "ordinal-successor-comparison"};
    for (unsigned i = 0; i < 4; ++i)
      require_set_theory_theorem(topology_state,
                                 set_theory_challenge(setsNeeded[i]));
  }
  Symbol ops[] = {require_natural(topology_state),
                  require_successor(topology_state),
                  require_uniform_coordinate(topology_state),
                  require_uniform_axis(topology_state),
                  require_finite(topology_state),
                  require_cardinality(topology_state),
                  require_real(topology_state),
                  require_real_less(topology_state),
                  require_real_le(topology_state),
                  require_real_add(topology_state),
                  require_real_mul(topology_state),
                  require_to_real(topology_state),
                  require_next_coordinate(topology_state),
                  require_natural_successor(topology_state),
                  require_graph_apply(topology_state),
                  require_real_inv(topology_state),
                  require_real_sub(topology_state),
                  require_real_abs(topology_state),
                  require_uniform_axis_size(topology_state)};
  FolFold folds[19];
  for (unsigned i = 0; i < 19; ++i) {
    proof_recipes_add_constructor(ops[i]);
    fol_fold_begin(folds + i, ops[i]);
  }
  Theorem t = body();
  for (int i = 18; i >= 0; --i)
    fol_fold_end(folds + i);
  return t;
}
static Theorem uniform_coordinate_successor(void) {
  return ug_run(ug_successor);
}
static Theorem uniform_coordinate_order(void) { return ug_run(ug_order); }
static Theorem uniform_axis_finite(void) { return ug_run(ug_finite); }
static Theorem uniform_axis_member(void) { return ug_run(ug_member); }
static Theorem uniform_axis_next(void) { return ug_run(ug_next); }
static Theorem uniform_axis_bracket(void) { return ug_run(ug_bracket); }
static Theorem uniform_axis_size_bound(void) { return ug_run(ug_size_bound); }
static Theorem uniform_bracket_close(void) { return ug_run(ug_close); }
static Theorem uniform_grid_padding(void) { return ug_run(ug_padding); }
static Theorem uniform_grid_cover(void) { return ug_run(ug_cover); }
static Theorem uniform_coordinate_four_steps(void) {
  return ug_run(ug_four_steps);
}
static Theorem uniform_grid_interior_indices(void) {
  return ug_run(ug_interior_indices);
}
TopologyDerivation topology_uniform_grid_derivation(const char *name) {
  if (!strcmp(name, "uniform-coordinate-successor"))
    return uniform_coordinate_successor;
  if (!strcmp(name, "uniform-coordinate-order"))
    return uniform_coordinate_order;
  if (!strcmp(name, "uniform-axis-finite"))
    return uniform_axis_finite;
  if (!strcmp(name, "uniform-axis-member"))
    return uniform_axis_member;
  if (!strcmp(name, "uniform-axis-next"))
    return uniform_axis_next;
  if (!strcmp(name, "uniform-axis-bracket"))
    return uniform_axis_bracket;
  if (!strcmp(name, "uniform-axis-size-bound"))
    return uniform_axis_size_bound;
  if (!strcmp(name, "uniform-bracket-close"))
    return uniform_bracket_close;
  if (!strcmp(name, "uniform-grid-padding"))
    return uniform_grid_padding;
  if (!strcmp(name, "uniform-grid-cover"))
    return uniform_grid_cover;
  if (!strcmp(name, "uniform-coordinate-four-steps"))
    return uniform_coordinate_four_steps;
  if (!strcmp(name, "uniform-grid-interior-indices"))
    return uniform_grid_interior_indices;

  return NULL;
}
