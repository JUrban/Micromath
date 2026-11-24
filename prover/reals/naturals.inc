/* The discrete real line, through the existing integer/rational embeddings.
 * Uniform grids use these interfaces without opening cuts or integer codes. */
static Theorem natural_less_rational(void) {
  Symbol to = require_to_rat(state), lt = require_real_less(state),
         old = require_rational_less(state);
  Theorem order = real_order_cuts(unary(to, Y), unary(to, X));
  order = real_chain(order, proof_congruence(sets.Subset, decode_rational(Y),
                                             decode_rational(X)));
  order = real_chain(order, cut_order(Y, X));
  Theorem t = real_chain(opened(lt, unary(to, X), unary(to, Y)),
                         proof_diagonal_congruence(boolean.Not, order));
  return eq_introduce(real_chain(t, proof_symm(opened(old, X, Y))));
}
static Theorem natural_real_body(void) {
  Symbol g = unary(require_natural(state), X);
  Theorem rational = rational_natural_embedding(state, logic_assume(g));
  Theorem same = rat_use("to-rat-identity", X, X, rational);
  Theorem real = logic_from_truth(g, real_fact("real-rational", X, X));
  return logic_eq_rewrite(real, unary_equality(require_real(state), same));
}
static Theorem natural_real_successor_body(void) {
  Symbol g = unary(require_natural(state), X), one = boolean.True,
         add = require_real_add(state);
  Theorem rational = rational_natural_embedding(state, logic_assume(g));
  Theorem fixed = rat_use("to-rat-identity", X, X, rational);
  RationalCalculator *c = rational_calculator_begin(state);
  Theorem oneFixed =
      exact_under(g, rational_number_normalized(c, (RationalNumber){one, one}));
  Theorem inputs = real_binary_equality(add, fixed, oneFixed);
  /* Compatibility is an equation with normalized rational inputs. */
  Theorem compatible =
      equal_chain(logic_eq_symmetry(inputs),
                  exact_under(g, real_exact("real-add-rational", X, one)));
  Theorem result =
      equal_chain(rat_use("rat-natural-successor", X, X, logic_assume(g)),
                  logic_eq_symmetry(compatible));
  rational_calculator_end(c);
  return result;
}
static Theorem natural_arithmetic_use(const char *name, Symbol a, Symbol b,
                                      Theorem given) {
  const DefinitionChallenge *c = arithmetic_challenge(name);
  Symbol op = definition_require(state, &c->recipe);
  Theorem t = real_chain(proof_equation(require_arithmetic_theorem(state, c)),
                         opened(op, X, Y));
  t = proof_equation(proof_template_instantiate(t, a, b));
  ThmBody d = real_application(get_thm(t)->f, boolean.Impl);
  return logic_apply(logic_from_truth(get_thm(given)->x, t),
                     matched(given, d.x));
}
static Theorem natural_real_less_body(void) {
  Symbol nat = require_natural(state), g = and(unary(nat, X), unary(nat, Y));
  Symbol lt = require_real_less(state), rl = require_rational_less(state);
  Theorem inputs[2], ints[2];
  Symbol v[] = {X, Y};
  Theorem ns[] = {logic_and_left(logic_assume(g)),
                  logic_and_right(logic_assume(g))};
  for (unsigned i = 0; i < 2; ++i) {
    inputs[i] = rat_use("to-rat-identity", v[i], v[i],
                        rational_natural_embedding(state, ns[i]));
    Theorem integer = natural_arithmetic_use("int-natural", v[i], v[i], ns[i]);
    ints[i] = natural_arithmetic_use("to-int-identity", v[i], v[i], integer);
  }
  Theorem t = logic_eq_symmetry(real_binary_equality(lt, inputs[0], inputs[1]));
  t = equal_chain(t, exact_under(g, real_exact("real-less-rational", X, Y)));
  t = equal_chain(
      t, logic_eq_symmetry(real_binary_equality(rl, ints[0], ints[1])));
  t = equal_chain(
      t, exact_under(g, rational_equation(state, "rat-less-integer", X, Y)));
  return equal_chain(
      t, natural_arithmetic_use("int-less-natural", X, Y, logic_assume(g)));
}

static Theorem natural_bridge(Theorem (*body)(void)) {
  fol_prove_constant(require_rational_set(state));
  /* Prepare foreign proofs before installing representation boundaries. */
  require_arithmetic_theorem(state, arithmetic_challenge("int-natural"));
  require_rational_theorem(state, rational_challenge("rational-integer"));
  require_rational_theorem(state, rational_challenge("to-rat-identity"));
  if (body == natural_real_body)
    require_real_theorem(state, real_challenge("real-rational"));
  if (body == natural_real_successor_body) {
    require_rational_theorem(state,
                             rational_challenge("rat-natural-successor"));
    require_real_theorem(state, real_challenge("real-add-rational"));
    RationalCalculator *c = rational_calculator_begin(state);
    rational_number_normalized(c, (RationalNumber){boolean.True, boolean.True});
    rational_calculator_end(c);
  }
  if (body == natural_real_less_body) {
    require_arithmetic_theorem(state, arithmetic_challenge("to-int-identity"));
    require_arithmetic_theorem(state, arithmetic_challenge("int-less-natural"));
    require_rational_theorem(state, rational_challenge("rat-less-integer"));
    require_real_theorem(state, real_challenge("real-less-rational"));
  }
  Symbol ops[] = {require_natural(state),     require_real(state),
                  require_rational(state),    require_to_rat(state),
                  require_to_real(state),     require_integer(state),
                  require_to_int(state),      require_successor(state),
                  require_real_add(state),    require_rational_add(state),
                  require_real_less(state),   require_rational_less(state),
                  require_integer_less(state)};
  FolFold folds[13];
  for (unsigned i = 0; i < 13; ++i) {
    proof_recipes_add_constructor(ops[i]);
    fol_fold_begin(folds + i, ops[i]);
  }
  Theorem t = body();
  for (int i = 12; i >= 0; --i)
    fol_fold_end(folds + i);
  return t;
}
static Theorem natural_real(void) { return natural_bridge(natural_real_body); }
static Theorem natural_real_successor(void) {
  return natural_bridge(natural_real_successor_body);
}
static Theorem natural_real_less(void) {
  return natural_bridge(natural_real_less_body);
}
