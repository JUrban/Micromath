/* Shared bounded induction for predicate bodies. Graph sequences and lists
 * specialize this theorem; they do not each repeat natural induction. */
static Theorem sequence_set_use(const char *name, Symbol a, Symbol b,
                                Theorem premise) {
  return use_truth(set_law(name, a, b), premise);
}
static Symbol bounded_property(Symbol k, Symbol n, Symbol f) {
  return term(boolean.Impl, set_in(k, unary(require_successor(state), n)),
              ite_round(ctx_let(k, f)));
}
static Theorem bounded_induction(void) {
  const char *deps[] = {"nat-weak-induction", "successor-membership",
                        "ordinal-successor-comparison"};
  for (unsigned i = 0; i < 3; ++i)
    require_set_theory_theorem(state, set_theory_challenge(deps[i]));
  Symbol nat = require_natural(state), succ = require_successor(state),
         ops[] = {nat, succ};
  FolFold folds[2];
  for (unsigned i = 0; i < 2; ++i) {
    proof_recipes_add_constructor(ops[i]);
    fol_fold_begin(folds + i, ops[i]);
  }
  Symbol challenge = definition_require(
             state, &list_challenge("bounded-induction")->recipe),
         outer = app(get_thm(opened(challenge, X, Y))->f, boolean.Impl).x;
  Theorem given = logic_assume(outer), natural = logic_and_left(given),
          rest = logic_and_right(given), initial = logic_and_left(rest),
          edges = logic_and_right(rest);
  Symbol predicate = bounded_property(context.Bvar0, ctx_lift(X),
                                      quant_rebase(Y, context.Tail));
  Theorem law = set_law("nat-weak-induction", predicate, predicate);
  ThmBody statement = app(get_thm(law)->f, boolean.Impl),
          premise = app(statement.x, boolean.And);
  Symbol zero = boolean.False, base = bounded_property(zero, X, Y),
         baseGuard = term(boolean.And, outer, app(base, boolean.Impl).x);
  initial = logic_rewrite(initial, ite_round_definition(ctx_let(zero, Y)));
  Theorem baseProof = logic_curry(logic_weaken(baseGuard, initial));
  Theorem evaluate = chain(ite_round_definition(ctx_let(zero, predicate)),
                           fol_evaluate(zero, predicate));
  baseProof =
      logic_rewrite_reverse(match(baseProof, get_thm(evaluate)->f), evaluate);
  Symbol all = premise.y, k = fol_witness(all, false);
  ThmBody step = app(get_thm(fol_evaluate(k, fol_body(all, false)))->f,
                     boolean.Impl),
          body = app(step.y, boolean.Impl), target = app(body.y, boolean.Impl);
  Symbol h = term(boolean.And, outer, step.x),
         ihguard = term(boolean.And, h, body.x),
         g = term(boolean.And, ihguard, target.x), sk = unary(succ, k),
         sn = unary(succ, X);
  Theorem nk = logic_extract(g, step.x),
          ok = logic_and_left(
              logic_rewrite(match(nk, unary(nat, k)), opened(nat, k, k))),
          on = logic_and_left(
              logic_rewrite(match(logic_weaken(g, natural), unary(nat, X)),
                            opened(nat, X, X)));
  Theorem comparison = sequence_set_use("ordinal-successor-comparison", k, X,
                                        bool_implications_conjoin(ok, on));
  Theorem bound = logic_eq_rewrite(
      match(logic_and_right(logic_assume(g)), set_in(sk, sn)), comparison);
  Theorem oldBound =
      logic_rewrite_reverse(logic_or_intro(bound, eq_value(k, X), false),
                            exact(set_law("successor-membership", X, k)));
  Theorem previous = logic_apply(
      logic_weaken(g, logic_and_right(logic_assume(ihguard))), oldBound);
  Theorem adjacent =
      logic_apply(fol_all_eliminate(logic_weaken(g, edges), k), bound);
  Theorem result = logic_apply(
      adjacent, match(previous, app(get_thm(adjacent)->y, boolean.Impl).x));
  Theorem steps = fol_all_intro(
      all, logic_curry(logic_curry(logic_curry(match(result, target.y)))));
  Theorem induction = logic_apply(
      logic_from_truth(outer, law),
      match(bool_implications_conjoin(baseProof, steps), statement.x));
  Theorem at = fol_all_eliminate(induction, X);
  at = logic_apply(at, match(natural, app(get_thm(at)->y, boolean.Impl).x));
  Theorem self = logic_from_truth(outer, proof_equation(eq_reflexive(X)));
  Theorem lastBound =
      logic_rewrite_reverse(logic_or_intro(self, set_in(X, X), true),
                            exact(set_law("successor-membership", X, X)));
  result = logic_apply(at, lastBound);
  result = logic_rewrite_reverse(result, ite_round_definition(ctx_let(X, Y)));
  for (int i = 1; i >= 0; --i)
    fol_fold_end(folds + i);
  return result;
}

/* Turn the totalized natural successor into ordinal successor at a natural
 * index, using the existing normalization theorem. */
static Theorem sequence_next(Symbol k, Theorem nk) {
  Theorem fixed = use_truth(arithmetic("to-nat-identity", k, k), nk);
  return equal_chain(
      under(get_thm(nk)->x, opened(require_natural_successor(state), k, k)),
      map(require_successor(state), fixed));
}
static Theorem sequence_chain(bool equality) {
  require_list_theorem(state, list_challenge("bounded-induction"));
  require_set_theory_theorem(state, set_theory_challenge("nat-member"));
  require_arithmetic_theorem(state, arithmetic_challenge("to-nat-identity"));
  FolFold successor;
  fol_fold_begin(&successor, require_successor(state));
  const char *name =
      equality ? "finite-sequence-constant" : "finite-predicate-chain";
  Symbol c = definition_require(state, &list_challenge(name)->recipe),
         g = app(get_thm(opened(c, X, Y))->f, boolean.Impl).x;
  Theorem given = logic_assume(g), nn = logic_and_left(given),
          rest = logic_and_right(given),
          edges = equality ? rest : logic_and_right(rest);
  Symbol value = at(ctx_lift(Y), context.Bvar0),
         body =
             equality ? eq_value(at(ctx_lift(Y), boolean.False), value) : value;
  Theorem law = truth("bounded-induction", X, body);
  ThmBody arrow = app(get_thm(law)->f, boolean.Impl),
          prem = app(arrow.x, boolean.And), tail = app(prem.y, boolean.And);
  Theorem base =
      equality ? logic_from_truth(
                     g, proof_equation(eq_reflexive(at(Y, boolean.False))))
               : logic_and_left(rest);
  if (equality) {
    Theorem baseValue =
        chain(ite_round_definition(ctx_let(boolean.False, body)),
              fol_evaluate(boolean.False, body));
    base = logic_rewrite_reverse(match(base, get_thm(baseValue)->f), baseValue);
  }
  base = match(base, tail.x);
  Symbol all = tail.y, k = fol_witness(all, false);
  ThmBody atStep = app(get_thm(fol_evaluate(k, fol_body(all, false)))->f,
                       boolean.Impl),
          step = app(atStep.y, boolean.Impl);
  Symbol h = both(g, atStep.x), ih = both(h, step.x);
  Theorem bound = match(logic_extract(ih, atStep.x), set_in(k, X));
  Theorem nk =
      sequence_set_use("nat-member", X, k,
                       bool_implications_conjoin(logic_weaken(ih, nn), bound));
  Theorem adjacent = fol_apply_bounded(
              fol_all_eliminate(logic_weaken(ih, edges), k), bound, NULL),
          result;
  Theorem convert =
      arg(require_graph_apply(state), sequence_next(k, nk), Y, true);
  if (equality) {
    adjacent = equal_chain(adjacent, convert);
    result = equal_chain(match(logic_extract(ih, step.x),
                               eq_value(at(Y, boolean.False), at(Y, k))),
                         adjacent);
  } else {
    result = fol_apply_bounded(adjacent, logic_extract(ih, step.x), NULL);
    result = fol_eq_rewrite_bounded(
        result, fol_object_congruence(convert, ite_round(context.Bvar0)), NULL);
  }
  Theorem every =
      fol_all_intro(all, logic_curry(logic_curry(match(result, step.y))));
  Theorem input =
      bool_implications_conjoin(nn, bool_implications_conjoin(base, every));
  result = use_truth(law, input);
  if (equality)
    result = logic_rewrite(result, chain(ite_round_definition(ctx_let(X, body)),
                                         fol_evaluate(X, body)));
  result = match(result, app(get_thm(opened(c, X, Y))->f, boolean.Impl).y);
  fol_fold_end(&successor);
  return result;
}
static Theorem finite_predicate_chain(void) { return sequence_chain(false); }
static Theorem finite_sequence_constant(void) { return sequence_chain(true); }

static Theorem list_index_induction(void) {
  Symbol c = definition_require(
      state, &list_challenge("list-index-induction")->recipe);
  ThmBody rule = app(get_thm(opened(c, X, Y))->f, boolean.Impl);
  Theorem premise =
      bool_implications_conjoin(length_nat(X, rule.x), logic_assume(rule.x));
  return use("bounded-induction", len(X), Y, premise);
}
