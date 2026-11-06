#include "prover/core/library.h"
#include "prover/core/profile.h"
#include "prover/logic/ite.h"
#include "prover/logic/ctx.h"
#include "prover/core/recipes.h"

Symbol ite(Symbol c, Symbol a, Symbol b) {
  return term(conditional.Ite, c, term(boolean.Pair, a, b));
}

Symbol ite_round(Symbol c) { return ite(c, boolean.True, boolean.False); }

PROFILE_PROOF(ite_round_definition, (Symbol c), (c)) {
  return proof_expand(conditional.RoundBool, c, c);
}

PROFILE_PROOF(ite_rewrite, (Theorem c, Theorem a, Theorem b), (c, a, b)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem branches = proof_congruence(boolean.Pair, a, b);
  return theory_scratch_return(mark, proof_congruence(conditional.Ite, c, branches));
}

PROFILE_PROOF(ite_true, (Symbol a, Symbol b), (a, b)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem law = proof_instantiate(conditional.true_branch, term(boolean.Pair, a, b), Y);
  return theory_scratch_return(mark, proof_equation_symm(law));
}

PROFILE_PROOF(ite_diagonal, (Symbol c, Symbol a), (c, a)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem law = proof_instantiate(conditional.diagonal, c, a);
  return theory_scratch_return(mark, proof_equation_symm(law));
}

PROFILE_PROOF(ite_swap, (Symbol c, Symbol a, Symbol b), (c, a, b)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem law = proof_instantiate(conditional.swap, c, term(boolean.Pair, a, b));
  return theory_scratch_return(mark, proof_equation(law));
}

static Theorem not_true(void) {
  ScratchMark mark = theory_scratch_mark();
  /* True = not(False), so involution at False says not(True) = False. */
  Theorem law = proof_instantiate(boolean.involution, boolean.False, Y);
  return theory_scratch_return(mark, proof_equation_symm(law));
}

PROFILE_PROOF(ite_false, (Symbol a, Symbol b), (a, b)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem guard = ite_rewrite(not_true(), proof_refl(a), proof_refl(b));
  Theorem swapped = proof_trans(proof_symm(guard), ite_swap(boolean.True, a, b));
  return theory_scratch_return(mark, proof_trans(swapped, ite_true(b, a)));
}

PROFILE_PROOF(ite_and_condition, (Symbol c, Symbol d, Symbol a, Symbol b), (c, d, a, b)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem law = proof_instantiate(conditional.and_condition,
                                term(boolean.Pair, c, d), term(boolean.Pair, a, b));
  return theory_scratch_return(mark, proof_equation(law));
}

/* Normalize both sides of the let axiom using only composition and its
 * pointwise laws. No ite congruence is used in this derivation. */
static Theorem let_selected(Symbol c, Symbol a, Symbol b, Symbol body) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_symm(ctx_assign(ite(c, a, b), body));
  result = proof_trans(result, ctx_let_ite(c, a, b, body));
  Theorem branches = ite_rewrite(proof_refl(c), ctx_assign(a, body), ctx_assign(b, body));
  return theory_scratch_return(mark, proof_trans(result, branches));
}

static Theorem pointwise_ite_congruence(Symbol f, Symbol c, Symbol a, Symbol b,
                                         Symbol d, Symbol e) {
  ScratchMark mark = theory_scratch_mark();
  if (theory_node(f).unary || (a == d && b == e))
    return theory_scratch_return(mark, let_selected(c, a, b, unary(f, context.Bvar0)));

  /* Select an entire pair, and derive each projection's congruence by the
   * unary construction above. Pair eta and Pair's ite law are not assumed. */
  Symbol ad = term(boolean.Pair, a, d), be = term(boolean.Pair, b, e);
  Symbol first = unary(boolean.P0, context.Bvar0);
  Symbol second = unary(boolean.P1, context.Bvar0);
  Theorem p0 = let_selected(c, ad, be, first);
  Theorem p1 = let_selected(c, ad, be, second);
  Theorem unpack = proof_symm(proof_congruence(f, p0, p1));
  Theorem apply = let_selected(c, ad, be, term(f, first, second));
  return theory_scratch_return(mark, proof_trans(unpack, apply));
}

static Theorem ite_congruence_derive(Symbol f, Symbol c, Symbol a, Symbol b, Symbol d, Symbol e) {
  ScratchMark mark = theory_scratch_mark();
  Symbol first = ite(c, a, b), second = ite(c, d, e);
  if (f == X || f == Y)
    return theory_scratch_return(mark, proof_refl(f == X ? first : second));
  if (theory_node(f).constant)
    return theory_scratch_return(mark, proof_symm(ite_diagonal(c, f)));

  if (ctx_is_pointwise(f))
    return theory_scratch_return(mark, pointwise_ite_congruence(f, c, a, b, d, e));

  Theorem definition = theory_node(f).definition;
  theory_require(definition != 0, "ite propagation needs a pointwise operation or a supported definition");
  ThmBody body = *get_thm(definition);
  /* f = g(u,v): propagate through u and v, then through g. Unfold only
   * the outer definition so both sides retain the same named functions. */
  Theorem left = proof_expand_once(f, first, second);
  Theorem u = ite_congruence(body.x, c, a, b, d, e);
  Theorem v = body.x == body.y ? u : ite_congruence(body.y, c, a, b, d, e);
  left = proof_trans(left, proof_congruence(body.f, u, v));
  Symbol ua = term(body.x, a, d), ub = term(body.x, b, e);
  Symbol va = term(body.y, a, d), vb = term(body.y, b, e);
  left = proof_trans(left, ite_congruence(body.f, c, ua, ub, va, vb));
  Theorem right = ite_rewrite(proof_refl(c), proof_expand_once(f, a, d),
                             proof_expand_once(f, b, e));
  return theory_scratch_return(mark, proof_trans(left, proof_symm(right)));
}

static Theorem unary_congruence_recipe(Symbol f, Symbol c, Symbol a, Symbol b) {
  return ite_congruence_derive(f,c,a,b,a,b);
}

static Theorem binary_congruence_recipe(Symbol f, Symbol c, Symbol ab, Symbol de) {
  return ite_congruence_derive(f,c,unary(boolean.P0,ab),unary(boolean.P1,ab),
    unary(boolean.P0,de),unary(boolean.P1,de));
}

PROFILE_PROOF(ite_congruence, (Symbol f, Symbol c, Symbol a, Symbol b, Symbol d, Symbol e), (f, c, a, b, d, e)) {
  /* Keep the condition as a parameter. Only the operator is specialized;
   * its law is proved from let, never admitted as an extra congruence axiom. */
  if (f==X || f==Y || theory_node(f).constant)
    return ite_congruence_derive(f,c,a,b,d,e);
  bool diagonal=theory_node(f).unary || (a==d && b==e);
  const ProofRecipe recipe={.name=diagonal ? "schema unary ite congruence" : "schema binary ite congruence",
    .arity=3,.equation=true,.parameter=f,
    .derive_for=diagonal ? unary_congruence_recipe : binary_congruence_recipe};
  return proof_recipe_apply(&recipe,c,diagonal ? a : term(boolean.Pair,a,b),
    diagonal ? b : term(boolean.Pair,d,e));
}

PROFILE_PROOF(ite_congruence_unary, (Symbol f, Symbol c, Symbol a, Symbol b), (f, c, a, b)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, ite_congruence(f, c, a, b, a, b));
}

PROFILE_PROOF(ite_or_condition, (Symbol c, Symbol d, Symbol a, Symbol b), (c, d, a, b)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol nc = unary(boolean.Not, c), nd = unary(boolean.Not, d);
  Symbol both_not = term(boolean.And, nc, nd);
  /* Expand c or d = not(not(c) and not(d)), swap, then use the and law. */
  Theorem result = ite_rewrite(proof_expand(boolean.Or, c, d), proof_refl(a), proof_refl(b));
  result = proof_trans(result, ite_swap(both_not, a, b));
  result = proof_trans(result, ite_and_condition(nc, nd, b, a));
  result = proof_trans(result, ite_swap(c, ite(nd, b, a), a));
  Theorem inner = ite_rewrite(proof_refl(c), proof_refl(a), ite_swap(d, b, a));
  return theory_scratch_return(mark, proof_trans(result, inner));
}

PROFILE_PROOF(ite_interchange, (Symbol c, Symbol d, Symbol a, Symbol b, Symbol u, Symbol v), (c, d, a, b, u, v)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol ab = term(boolean.Pair, a, b), uv = term(boolean.Pair, u, v);
  /* Start with the right side. Propagate Pair through the two branches,
   * duplicate the fixed condition d, then use binary Ite propagation. */
  Theorem pairs = ite_congruence(boolean.Pair, c, a, u, b, v);
  Theorem right = proof_congruence(conditional.Ite, proof_symm(ite_diagonal(c, d)), pairs);
  right = proof_trans(right, ite_congruence(conditional.Ite, c, d, d, ab, uv));
  return theory_scratch_return(mark, proof_symm(right));
}

PROFILE_PROOF(ite_round_condition, (Symbol c, Symbol a, Symbol b), (c, a, b)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol branches = term(boolean.Pair, a, b);
  /* I(round(c),a,b) = I(c,I(True,a,b),I(False,a,b)), using only
   * binary Ite propagation and a duplicated branch payload. */
  Theorem left = proof_congruence(conditional.Ite, proof_refl(ite_round(c)),
                                 proof_symm(ite_diagonal(c, branches)));
  left = proof_trans(left, ite_congruence(conditional.Ite, c, boolean.True, boolean.False,
                                       branches, branches));
  Theorem simplify = ite_rewrite(proof_refl(c), ite_true(a, b), ite_false(a, b));
  return theory_scratch_return(mark, proof_trans(left, simplify));
}

PROFILE_PROOF(ite_round_idempotent, (Symbol c), (c)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, ite_round_condition(c, boolean.True, boolean.False));
}

static Theorem round_not_derive(Symbol c) {
  ScratchMark mark = theory_scratch_mark();
  Theorem propagate = ite_congruence_unary(boolean.Not, c, boolean.True, boolean.False);
  /* not(False) is the definition of True. */
  Theorem simplify = ite_rewrite(proof_refl(c), not_true(), proof_refl(boolean.True));
  Theorem right = proof_trans(propagate, simplify);
  Theorem left = ite_swap(c, boolean.True, boolean.False);
  return theory_scratch_return(mark, proof_trans(left, proof_symm(right)));
}

static Theorem and_rounded(Symbol flag, Symbol c) {
  ScratchMark mark = theory_scratch_mark();
  /* For flag=True/False, evaluate and(flag,round(c)) by propagation.
   * The four leaf computations are existing kernel-checked Boolean proofs. */
  Theorem left = proof_congruence(boolean.And, proof_symm(ite_diagonal(c, flag)),
                                 proof_refl(ite_round(c)));
  left = proof_trans(left, ite_congruence(boolean.And, c, flag, flag, boolean.True, boolean.False));
  Theorem first = bool_evaluate(term(boolean.And, flag, boolean.True));
  Theorem second = bool_evaluate(term(boolean.And, flag, boolean.False));
  left = proof_trans(left, ite_rewrite(proof_refl(c), first, second));
  if (flag == boolean.False) left = proof_trans(left, ite_diagonal(c, flag));
  return theory_scratch_return(mark, left);
}

static Theorem round_and_derive(Symbol c, Symbol d) {
  ScratchMark mark = theory_scratch_mark();
  Symbol rd = ite_round(d);
  Theorem left = ite_and_condition(c, d, boolean.True, boolean.False);
  /* and(round(c),round(d)) = I(c,and(True,round(d)),and(False,round(d))). */
  Theorem right = proof_congruence(boolean.And, proof_refl(ite_round(c)),
                                  proof_symm(ite_diagonal(c, rd)));
  right = proof_trans(right, ite_congruence(boolean.And, c, boolean.True, boolean.False, rd, rd));
  Theorem simplify = ite_rewrite(proof_refl(c), and_rounded(boolean.True, d),
                                and_rounded(boolean.False, d));
  right = proof_trans(right, simplify);
  return theory_scratch_return(mark, proof_trans(left, proof_symm(right)));
}

static Theorem round_boolean_derive(Symbol f, Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  if (f == X || f == Y)
    return theory_scratch_return(mark, proof_refl(ite_round(f == X ? a : b)));
  if (f == boolean.True)
    return theory_scratch_return(mark, ite_true(boolean.True, boolean.False));
  if (f == boolean.False)
    return theory_scratch_return(mark, ite_false(boolean.True, boolean.False));
  if (f == boolean.Not) return theory_scratch_return(mark, round_not_derive(a));
  if (f == boolean.And) return theory_scratch_return(mark, round_and_derive(a, b));
  Theorem definition = theory_node(f).definition;
  theory_require(definition != 0, "rounding homomorphism requires a Boolean connective");
  ThmBody d = *get_thm(definition);
  Theorem result = ite_rewrite(proof_expand_once(f, a, b), proof_refl(boolean.True), proof_refl(boolean.False));
  result = proof_trans(result, ite_round_boolean(d.f, term(d.x, a, b), term(d.y, a, b)));
  Theorem first = ite_round_boolean(d.x, a, b);
  Theorem second = d.x == d.y ? first : ite_round_boolean(d.y, a, b);
  result = proof_trans(result, proof_congruence(d.f, first, second));
  return theory_scratch_return(mark,
    proof_trans(result, proof_symm(proof_expand_once(f, ite_round(a), ite_round(b)))));
}

static Theorem round_boolean_recipe(Symbol f, Symbol a, Symbol b, Symbol ignored) {
  (void)ignored;
  return round_boolean_derive(f,a,b);
}

PROFILE_PROOF(ite_round_boolean, (Symbol f, Symbol a, Symbol b), (f, a, b)) {
  if (f==X || f==Y || f==boolean.True || f==boolean.False)
    return round_boolean_derive(f,a,b);
  /* Use p0(X),p1(X) as formal arguments: round(X) alone aliases the named
   * RoundBool constructor, while this API returns the expanded ite form.
   * The third parameter is unused; pairing keeps both sides in that form. */
  const ProofRecipe recipe={.name="schema Boolean rounding",.arity=3,
    .equation=true,.derive_for=round_boolean_recipe,.parameter=f};
  return proof_recipe_apply(&recipe,a,b,Y);
}

PROFILE_PROOF(ite_round_not, (Symbol c), (c)) {
  return ite_round_boolean(boolean.Not,c,c);
}

PROFILE_PROOF(ite_round_and, (Symbol c, Symbol d), (c, d)) {
  return ite_round_boolean(boolean.And,c,d);
}

PROFILE_PROOF(ite_boolean_or, (Symbol c, Symbol a), (c, a)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem right = proof_congruence(boolean.Or, proof_refl(ite_round(c)),
                                  proof_symm(ite_diagonal(c, a)));
  right = proof_trans(right, ite_congruence(boolean.Or, c, boolean.True, boolean.False, a, a));
  Theorem first = proof_trans(bool_or_commutative(boolean.True, a), bool_or_true(a));
  Theorem second = proof_trans(bool_or_commutative(boolean.False, a), bool_or_false(a));
  right = proof_trans(right, ite_rewrite(proof_refl(c), first, second));
  return theory_scratch_return(mark, proof_symm(right));
}

PROFILE_PROOF(ite_boolean_implies, (Symbol c, Symbol a), (c, a)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_symm(ite_swap(c, boolean.True, a));
  result = proof_trans(result, ite_boolean_or(unary(boolean.Not, c), a));
  result = proof_trans(result, proof_congruence(boolean.Or, ite_round_not(c), proof_refl(a)));
  result = proof_trans(result, proof_symm(proof_expand(boolean.Impl, ite_round(c), a)));
  return theory_scratch_return(mark, result);
}

static Theorem true_and(Symbol a) {
  ScratchMark mark = theory_scratch_mark();
  Theorem commute = proof_equation(proof_instantiate(boolean.commutative, boolean.True, a));
  Theorem identity = proof_equation_symm(proof_instantiate(boolean.identity, a, Y));
  return theory_scratch_return(mark, proof_trans(commute, identity));
}

static Theorem false_and(Symbol a) {
  ScratchMark mark = theory_scratch_mark();
  Theorem commute = proof_equation(proof_instantiate(boolean.commutative, boolean.False, a));
  return theory_scratch_return(mark, proof_trans(commute, bool_and_false(a)));
}

PROFILE_PROOF(ite_boolean_and, (Symbol c, Symbol a), (c, a)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem right = proof_congruence(boolean.And, proof_refl(ite_round(c)),
                                  proof_symm(ite_diagonal(c, a)));
  right = proof_trans(right, ite_congruence(boolean.And, c, boolean.True, boolean.False, a, a));
  right = proof_trans(right, ite_rewrite(proof_refl(c), true_and(a), false_and(a)));
  return theory_scratch_return(mark, proof_symm(right));
}

PROFILE_PROOF(ite_mask, (Symbol c, Symbol a, Symbol b), (c, a, b)) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = ite_congruence(boolean.And, c, boolean.True, boolean.False, a, b);
  result = proof_trans(result, ite_rewrite(proof_refl(c), true_and(a), false_and(b)));
  return theory_scratch_return(mark, proof_trans(result, ite_boolean_and(c, a)));
}

Theorem ite_boolean_selection(Symbol c,Symbol a,Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  Symbol zero=boolean.False;
  Theorem branches=proof_trans(proof_symm(ite_swap(c,b,zero)),ite_boolean_and(unary(boolean.Not,c),b));
  branches=proof_trans(branches,proof_congruence(boolean.And,ite_round_not(c),proof_refl(b)));
  Theorem split=ite_congruence(boolean.Or,c,a,zero,zero,b);
  Theorem right=proof_trans(bool_or_commutative(zero,b),bool_or_false(b));
  split=proof_trans(split,ite_rewrite(proof_refl(c),bool_or_false(a),right));
  Theorem folded=proof_congruence(boolean.Or,ite_boolean_and(c,a),branches);
  return theory_scratch_return(mark,proof_trans(proof_symm(split),folded));
}

typedef struct { Theorem equality; Symbol yes, no; } BoolSplit;

static BoolSplit split_boolean(Symbol formula, Theorem proposition) {
  ScratchMark mark = theory_scratch_mark();
  Symbol atom = get_thm(proposition)->out;
  BoolSplit result;
  if (formula == atom) {
    result = (BoolSplit){ proposition, boolean.True, boolean.False };
  } else {
    Theorem definition = theory_node(formula).definition;
    ThmBody d = definition ? *get_thm(definition) : (ThmBody){0};
    bool connective = formula != boolean.True && formula != boolean.False && definition &&
      (d.f == boolean.Not || d.f == boolean.And || d.f == boolean.Or ||
       d.f == boolean.Impl || prover_library_matches(d.f, LIB_IFF) || prover_library_matches(d.f, LIB_XOR));
    if (connective) {
      BoolSplit first = split_boolean(d.x, proposition);
      BoolSplit second = d.x == d.y ? first : split_boolean(d.y, proposition);
      Theorem eq = proof_congruence(d.f, first.equality, second.equality);
      eq = proof_trans(eq, ite_congruence(d.f, atom, first.yes, first.no, second.yes, second.no));
      result = (BoolSplit){ eq, term(d.f, first.yes, second.yes), term(d.f, first.no, second.no) };
    } else {
      result = (BoolSplit){ proof_symm(ite_diagonal(atom, formula)), formula, formula };
    }
  }
  result.equality = theory_scratch_return(mark, result.equality);
  return result;
}

static Theorem tautology(Symbol formula, size_t count, const Theorem *propositions) {
  ScratchMark mark = theory_scratch_mark();
  if (!count) {
    Theorem value = bool_evaluate(formula);
    theory_require(get_thm(value)->f == boolean.True, "formula is not a tautology");
    return theory_scratch_return(mark, value);
  }
  BoolSplit split = split_boolean(formula, *propositions);
  Theorem yes = tautology(split.yes, count - 1, propositions + 1);
  Theorem no = split.yes == split.no ? yes : tautology(split.no, count - 1, propositions + 1);
  Symbol atom = get_thm(*propositions)->out;
  Theorem result = proof_trans(split.equality, ite_rewrite(proof_refl(atom), yes, no));
  return theory_scratch_return(mark, proof_trans(result, ite_diagonal(atom, boolean.True)));
}

PROFILE_PROOF(ite_tautology, (Symbol formula, size_t atom_count, const Theorem *propositions), (formula, atom_count, propositions)) {
  ScratchMark mark = theory_scratch_mark();
  for (size_t i = 0; i < atom_count; ++i) {
    ThmBody h = *get_thm(propositions[i]);
    theory_require(h.x == X && h.y == Y && h.f == ite_round(h.out),
                   "tautology atom needs a proved rounding equality");
  }
  return theory_scratch_return(mark, proof_symm(tautology(formula, atom_count, propositions)));
}
