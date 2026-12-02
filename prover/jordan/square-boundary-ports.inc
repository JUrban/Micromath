#include "definitions/numerals.h"
#include "prover/rationals/calculation.h"
#include "prover/rationals/theorems.h"
/* Only closed rational expressions are evaluated here. Every calculation is
 * transported through the real/rational embedding and replayed by the kernel.
 */
static Theorem sb_number_real(RationalCalculator *c, RationalNumber n) {
  Symbol v = rational_number_value(c, n);
  return topology_chain(
      real_truth(topology_state, "real-rational", v, v),
      proof_diagonal_congruence(require_real(topology_state),
                                rational_number_normalized(c, n)));
}
typedef struct {
  RationalCalculator *calculator;
  struct {
    Symbol expression;
    RationalNumber value;
    Theorem proof;
  } entries[128];
  size_t count;
} SquareNumbers;
static Theorem sb_number_eval(SquareNumbers *, Symbol, RationalNumber *);
static Theorem sb_number_eval_build(SquareNumbers *numbers, Symbol expression,
                                    RationalNumber *out) {
  RationalCalculator *c = numbers->calculator;
  if (rational_number_read(c, expression, out))
    return proof_refl(expression);
  ThmBody d;
  theory_require(definition_body(topology_state, expression, &d),
                 "square port closed arithmetic expression");
  if (d.f == require_unit_reverse(topology_state)) {
    Theorem body = topology_opened(d.f, d.x, d.y);
    return topology_chain(body, sb_number_eval(numbers, get_thm(body)->f, out));
  }
  if (d.f == require_complex_real_part(topology_state) ||
      d.f == require_complex_imag_part(topology_state)) {
    RationalNumber a;
    Theorem first = sb_number_eval(numbers, d.x, &a);
    Symbol av = rational_number_value(c, a);
    Theorem fixed = topology_exact_truth(logic_close(
        sb_fixed(av, logic_from_truth(boolean.True, sb_number_real(c, a)))));
    Theorem result =
        topology_chain(proof_diagonal_congruence(d.f, first),
                       proof_diagonal_congruence(d.f, proof_symm(fixed)));
    bool imaginary = d.f == require_complex_imag_part(topology_state);
    result = topology_chain(result,
                            complex_equation(topology_state,
                                             imaginary ? "cpx-real-imag-zero"
                                                       : "cpx-real-projection",
                                             av, av));
    *out = imaginary ? (RationalNumber){boolean.False, boolean.True} : a;
    return imaginary ? result : topology_chain(result, fixed);
  }
  RationalNumber a, b;
  Theorem first = sb_number_eval(numbers, d.x, &a);
  Symbol av = rational_number_value(c, a);
  if (d.f == require_to_real(topology_state)) {
    Theorem fixed =
        sb_fixed(av, logic_from_truth(boolean.True, sb_number_real(c, a)));
    *out = a;
    return topology_chain(proof_diagonal_congruence(d.f, first),
                          topology_exact_truth(logic_close(fixed)));
  }
  Symbol add = require_real_add(topology_state),
         sub = require_real_sub(topology_state),
         mul = require_real_mul(topology_state),
         neg = require_real_neg(topology_state),
         inv = require_real_inv(topology_state);
  bool unaryOp = d.f == neg || d.f == inv;
  Theorem second = unaryOp ? first : sb_number_eval(numbers, d.y, &b);
  if (unaryOp)
    b = a;
  Symbol bv = rational_number_value(c, b);
  const char *name = NULL;
  Theorem calculation = 0;
  if (d.f == add) {
    name = "real-add-rational";
    calculation = rational_calculate_add(c, a, b, out);
  } else if (d.f == sub) {
    name = "real-sub-rational";
    RationalNumber minus;
    Theorem n = rational_calculate_negate(c, b, &minus);
    calculation = topology_chain(
        rational_open(topology_state, require_rational_sub(topology_state), av,
                      bv),
        proof_congruence(require_rational_add(topology_state), proof_refl(av),
                         n));
    calculation =
        topology_chain(calculation, rational_calculate_add(c, a, minus, out));
  } else if (d.f == mul) {
    name = "real-mul-rational";
    calculation = rational_calculate_mul(c, a, b, out);
  } else if (d.f == neg) {
    name = "real-neg-rational";
    calculation = rational_calculate_negate(c, a, out);
  } else if (d.f == inv) {
    name = "real-inv-rational";
    calculation = rational_calculate_inverse(c, a, out);
  }
  theory_require(name != NULL, "square port supported closed arithmetic");
  Theorem result = unaryOp ? proof_diagonal_congruence(d.f, first)
                           : proof_congruence(d.f, first, second);
  Theorem na = proof_symm(rational_number_normalized(c, a)),
          nb = unaryOp ? na : proof_symm(rational_number_normalized(c, b));
  result = topology_chain(result, unaryOp ? proof_diagonal_congruence(d.f, na)
                                          : proof_congruence(d.f, na, nb));
  result = topology_chain(result, real_equation(topology_state, name, av, bv));
  return topology_chain(result, calculation);
}
/* The cache lives only for this port theorem; no temporary application is
 * retained in the saved library. */
static Theorem sb_number_eval(SquareNumbers *numbers, Symbol expression,
                              RationalNumber *out) {
  for (size_t i = 0; i < numbers->count; ++i)
    if (numbers->entries[i].expression == expression) {
      *out = numbers->entries[i].value;
      return numbers->entries[i].proof;
    }
  Theorem proof = sb_number_eval_build(numbers, expression, out);
  if (numbers->count < 128) {
    size_t i = numbers->count++;
    numbers->entries[i].expression = expression;
    numbers->entries[i].value = *out;
    numbers->entries[i].proof = proof;
  }
  return proof;
}
/* Strict comparisons needed by the quarter-interval decisions. */
static Theorem sb_number_less(SquareNumbers *numbers, Symbol a, Symbol b) {
  RationalCalculator *c = numbers->calculator;
  Symbol sub = require_real_sub(topology_state),
         lt = require_real_less(topology_state),
         add = require_real_add(topology_state), difference = term(sub, b, a);
  RationalNumber n, z = {boolean.False, boolean.True}, unused;
  Theorem delta = sb_number_eval(numbers, difference, &n);
  Symbol value = rational_number_value(c, n);
  Theorem pos = rational_number_not_le_zero(c, n);
  theory_require(pos != 0, "positive square port difference");
  pos = topology_chain(
      pos, proof_symm(rational_open(topology_state,
                                    require_rational_less(topology_state),
                                    boolean.False, value)));
  Theorem embedding =
      proof_congruence(lt, proof_symm(rational_number_normalized(c, z)),
                       proof_symm(rational_number_normalized(c, n)));
  embedding = topology_chain(embedding,
                             real_equation(topology_state, "real-less-rational",
                                           boolean.False, value));
  pos = topology_chain(pos, proof_symm(embedding));
  pos = topology_chain(
      pos, proof_congruence(lt, proof_refl(boolean.False), proof_symm(delta)));
  Theorem shifted = topology_strict_add(boolean.False, difference, a,
                                        logic_from_truth(boolean.True, pos));
  Theorem left = sb_number_eval(numbers, term(add, boolean.False, a), &unused),
          right = sb_number_eval(numbers, term(add, difference, a), &unused);
  shifted = fol_rewrite(shifted, proof_congruence(lt, left, right));
  RationalNumber an, bn;
  Theorem ae = sb_number_eval(numbers, a, &an),
          be = sb_number_eval(numbers, b, &bn);
  return logic_close(
      fol_rewrite_reverse(shifted, proof_congruence(lt, ae, be)));
}
static Theorem sb_port_curve_value(SquareNumbers *numbers, Symbol curve,
                                   Symbol t, unsigned side, unsigned depth) {
  RationalCalculator *c = numbers->calculator;
  Symbol at = require_graph_apply(topology_state),
         concat = require_concat_curve(topology_state),
         clamp = require_clamped_curve(topology_state),
         reverse = require_reversed_curve(topology_state),
         h = require_horizontal_segment(topology_state),
         v = require_vertical_segment(topology_state),
         cp = require_complex_pair(topology_state);
  ThmBody d;
  theory_require(definition_body(topology_state, curve, &d),
                 "square port curve body");
  RationalNumber tn, unused;
  Theorem te = sb_number_eval(numbers, t, &tn);
  Symbol tv = rational_number_value(c, tn);
  if (tv != t)
    return topology_chain(proof_congruence(at, proof_refl(curve), te),
                          sb_port_curve_value(numbers, curve, tv, side, depth));
  Theorem real = logic_from_truth(boolean.True, sb_number_real(c, tn));
  if (d.f == clamp) {
    Theorem low = topology_strict_to_weak(
                boolean.False, t,
                logic_from_truth(boolean.True,
                                 sb_number_less(numbers, boolean.False, t))),
            high = topology_strict_to_weak(
                t, boolean.True,
                logic_from_truth(boolean.True,
                                 sb_number_less(numbers, t, boolean.True)));
    Theorem eq = topology_exact_truth(
        logic_close(sb_value(d.x, t, subarc_unit_intro(t, real, low, high))));
    return topology_chain(eq,
                          sb_port_curve_value(numbers, d.x, t, side, depth));
  }
  if (d.f == concat) {
    Theorem eq = topology_exact_truth(logic_close(topology_implication(
        "concat-value", term(boolean.Pair, d.x, d.y), t, real)));
    ThmBody it = topology_application(get_thm(eq)->f, conditional.Ite),
            branches = topology_application(it.y, boolean.Pair),
            test = topology_application(it.x, require_real_le(topology_state));
    bool left = side < (1u << (depth - 1));
    Theorem condition;
    if (left)
      condition = topology_strict_to_weak(
          test.x, test.y,
          logic_from_truth(boolean.True,
                           sb_number_less(numbers, test.x, test.y)));
    else
      condition = fol_rewrite(
          logic_from_truth(boolean.True,
                           sb_number_less(numbers, test.y, test.x)),
          topology_opened(require_real_less(topology_state), test.y, test.x));
    Theorem selected = bool_implication_transitive(
        condition,
        topology_paste_selection(it.x, branches.x, branches.y, left));
    eq = topology_chain(eq, topology_exact_truth(logic_close(selected)));
    ThmBody next = topology_application(get_thm(eq)->f, at);
    return topology_chain(
        eq, sb_port_curve_value(numbers, next.x, next.y,
                                left ? side : side - (1u << (depth - 1)),
                                depth - 1));
  }
  if (d.f == reverse) {
    Theorem eq = topology_exact_truth(
        logic_close(topology_implication("reversed-value", d.x, t, real)));
    ThmBody next = topology_application(get_thm(eq)->f, at);
    return topology_chain(
        eq, sb_port_curve_value(numbers, next.x, next.y, side, depth));
  }
  theory_require(d.f == h || d.f == v, "square port affine side");
  Theorem eq = topology_exact_truth(logic_close(topology_implication(
      d.f == h ? "horizontal-segment-value" : "vertical-segment-value",
      term(boolean.Pair, d.x, d.y), t, real)));
  ThmBody pair = topology_application(get_thm(eq)->f, cp),
          application = topology_application(d.f == h ? pair.x : pair.y, at),
          segment = topology_application(
              application.x, require_segment_parameter(topology_state));
  Theorem value = topology_exact_truth(logic_close(
      topology_implication("segment-parameter-value",
                           term(boolean.Pair, segment.x, segment.y), t, real)));
  value = topology_chain(value,
                         sb_number_eval(numbers, get_thm(value)->f, &unused));
  Theorem fixed = sb_number_eval(numbers, d.y, &unused);
  return topology_chain(eq, d.f == h ? proof_congruence(cp, value, fixed)
                                     : proof_congruence(cp, fixed, value));
}
static Theorem square_boundary_ports(void) {
  const char *deps[] = {"concat-value",           "clamped-value",
                        "reversed-value",         "horizontal-segment-value",
                        "vertical-segment-value", "segment-parameter-value"};
  sb_prepare(deps, 6);
  SubarcScopes scope;
  subarc_begin(&scope);
  RationalCalculator *c = rational_calculator_begin(topology_state);
  SquareNumbers cache = {.calculator = c}, *numbers = &cache;
  Symbol loop = require_square_boundary_loop(topology_state),
         at = require_graph_apply(topology_state),
         f = term(loop, boolean.False, boolean.True);
  Theorem form = topology_opened(loop, boolean.False, boolean.True);
  ThmBody rect = topology_application(
      get_thm(form)->f, require_rectangle_boundary_loop(topology_state));
  form = topology_chain(
      form, topology_opened(require_rectangle_boundary_loop(topology_state),
                            rect.x, rect.y));
  Theorem values[3];
  for (unsigned i = 0; i < 3; ++i) {
    RationalNumber t = {definition_numeral_u64(topology_state, 2 * i + 1),
                        definition_numeral_u64(topology_state, 8)};
    Symbol parameter = rational_number_value(c, t);
    Theorem eq = proof_congruence(at, form, proof_refl(parameter));
    eq = topology_chain(
        eq, sb_port_curve_value(numbers, get_thm(form)->f, parameter, i, 2));
    values[i] =
        logic_from_truth(boolean.True, proof_equation(eq_introduce(eq)));
  }
  Theorem result = bool_implications_conjoin(
      values[0], bool_implications_conjoin(values[1], values[2]));
  rational_calculator_end(c);
  subarc_end(&scope);
  (void)f;
  return logic_close(result);
}
static Theorem square_port_frame(void) {
  const char *deps[]={"square-boundary-ports"};sb_prepare(deps,1);
  SubarcScopes scope;subarc_begin(&scope);RationalCalculator *c=rational_calculator_begin(topology_state);SquareNumbers numbers={.calculator=c};Theorem halves[3],ordered[2];Symbol ps=require_square_port_parameters(topology_state);
  (void)unary(boolean.P0,ps);
  Symbol tail=unary(boolean.P1,ps);
  (void)unary(boolean.P0,tail);
  (void)unary(boolean.P1,tail);
  Theorem def=topology_opened(ps,X,Y),aliases[3];Symbol rest=get_thm(def)->f;
  aliases[0]=proof_diagonal_congruence(boolean.P0,def);aliases[1]=proof_diagonal_congruence(boolean.P0,proof_diagonal_congruence(boolean.P1,def));aliases[2]=proof_diagonal_congruence(boolean.P1,proof_diagonal_congruence(boolean.P1,def));
  Symbol v[3];for(unsigned i=0;i<3;++i){RationalNumber n={definition_numeral_u64(topology_state,2*i+1),definition_numeral_u64(topology_state,8)};v[i]=rational_number_value(c,n);aliases[i]=topology_chain(aliases[i],fol_equal(get_thm(aliases[i])->f,v[i]));
    Theorem real=logic_from_truth(boolean.True,sb_number_real(c,n)),low=logic_from_truth(boolean.True,sb_number_less(&numbers,boolean.False,v[i])),high=logic_from_truth(boolean.True,sb_number_less(&numbers,v[i],boolean.True));
    halves[i]=subarc_half_intro(v[i],real,topology_strict_to_weak(boolean.False,v[i],low),high);halves[i]=fol_rewrite(halves[i],proof_congruence(sets.In,proof_symm(aliases[i]),proof_refl(require_real_half_unit_interval(topology_state))));
  }
  for(unsigned i=0;i<2;++i)ordered[i]=logic_from_truth(boolean.True,topology_chain(sb_number_less(&numbers,v[i],v[i+1]),proof_congruence(require_real_less(topology_state),proof_symm(aliases[i]),proof_symm(aliases[i+1]))));
  Theorem old=logic_from_truth(boolean.True,topology_truth("square-boundary-ports",X,Y)),values[]={logic_and_left(old),logic_and_left(logic_and_right(old)),logic_and_right(logic_and_right(old))};
  RationalNumber negative;Theorem minus=sb_number_eval(&numbers,unary(require_real_neg(topology_state),boolean.True),&negative);Symbol base=term(require_square_boundary_loop(topology_state),boolean.False,boolean.True),at=require_graph_apply(topology_state);
  values[0]=fol_rewrite(values[0],proof_congruence(equality_axioms.Eq,proof_refl(term(at,base,v[0])),proof_congruence(require_complex_pair(topology_state),proof_refl(boolean.False),proof_symm(minus))));
  for(unsigned i=0;i<3;++i){ThmBody eq=topology_application(get_thm(values[i])->y,equality_axioms.Eq);values[i]=fol_rewrite(values[i],proof_congruence(equality_axioms.Eq,proof_congruence(at,proof_refl(base),proof_symm(aliases[i])),proof_refl(eq.y)));}
  Theorem result=logic_close(bool_implications_conjoin(bool_implications_conjoin(halves[0],bool_implications_conjoin(halves[1],halves[2])),bool_implications_conjoin(bool_implications_conjoin(ordered[0],ordered[1]),bool_implications_conjoin(values[0],bool_implications_conjoin(values[1],values[2])))));
  (void)rest;rational_calculator_end(c);subarc_end(&scope);return result;
}
