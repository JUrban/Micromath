#include "prover/core/library.h"
#include "prover/core/profile.h"
#include "prover/logic/eq.h"
#include "prover/logic/ctx.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/core/recipes.h"

Symbol eq_value(Symbol a, Symbol b) { return term(equality_axioms.Eq, a, b); }

static void exact_body(Theorem t, Symbol a, Symbol b) {
  ThmBody h = *get_thm(t);
  theory_require(h.out == a && h.f == b && h.x == X && h.y == Y, "exact equality mismatch");
}

static void eq_arguments(Symbol value, Symbol *a, Symbol *b) {
  if (value == equality_axioms.Eq) { *a = X; *b = Y; return; }
  Theorem definition = theory_node(value).definition;
  theory_require(definition != 0, "expected an eq expression");
  ThmBody body = *get_thm(definition);
  theory_require(body.f == equality_axioms.Eq, "expected an eq application");
  *a = body.x;
  *b = body.y;
}

/* Convert True = term(f,x,y)(X,Y) to the direct application form. */
static Theorem truth_application(Theorem truth, Symbol f, Symbol x, Symbol y) {
  ScratchMark mark = theory_scratch_mark();
  Theorem application = proof_app(f, x, y);
  exact_body(truth, boolean.True, get_thm(application)->out);
  Theorem t = theory_scratch_reserve(3);
  eq_unfold(truth, application, t, t + 1);
  return theory_scratch_return(mark, t);
}

Theorem eq_reflexive(Symbol a) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_instantiate(equality_axioms.reflexive, a, Y));
}

Theorem eq_proposition(Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  Theorem law = proof_equation(proof_instantiate(equality_axioms.proposition, a, b));
  return theory_scratch_return(mark, proof_trans(law, ite_round_definition(eq_value(a, b))));
}

Theorem eq_select(Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  Theorem law = proof_instantiate(equality_axioms.eliminate, a, b);
  return theory_scratch_return(mark, proof_equation_symm(law));
}

Theorem eq_introduce(Theorem exact) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(exact);
  theory_require(h.x == X && h.y == Y, "equality introduction needs an exact equality");
  Theorem reflexive = eq_reflexive(h.f), same = proof_refl(h.f), truth = proof_refl(boolean.True);
  Theorem result = theory_scratch_reserve(1);
  theory_require(rule_substitute1(reflexive, exact, same, truth, result), "equality introduction");
  return theory_scratch_return(mark, result);
}

Theorem eq_eliminate(Theorem truth) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(truth);
  theory_require(h.out == boolean.True && h.f == equality_axioms.Eq, "expected True=Eq(a,b)");
  Theorem guard = ite_rewrite(proof_equation(truth), proof_refl(h.x), proof_refl(h.y));
  Theorem result = proof_trans(proof_symm(ite_true(h.x, h.y)), guard);
  return theory_scratch_return(mark, proof_trans(result, eq_select(h.x, h.y)));
}

Theorem eq_symmetry_rule(Theorem truth) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, eq_introduce(proof_symm(eq_eliminate(truth))));
}

Theorem eq_transitivity_rule(Theorem ab, Theorem bc) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_trans(eq_eliminate(ab), eq_eliminate(bc));
  return theory_scratch_return(mark, eq_introduce(result));
}

static Theorem gate_implication(Symbol c, Symbol q, Theorem truth) {
  ScratchMark mark = theory_scratch_mark();
  exact_body(truth, boolean.True, ite(c, q, boolean.True));
  Theorem result = proof_trans(truth, ite_boolean_implies(c, q));
  return theory_scratch_return(mark, truth_application(result, boolean.Impl, ite_round(c), q));
}

static Theorem replace_guard(Theorem implication, Theorem guard) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(implication), g = *get_thm(guard);
  theory_require(h.out == boolean.True && h.f == boolean.Impl, "expected an implication");
  exact_body(guard, h.x, g.f);
  Theorem result = proof_trans(proof_equation(implication),
                              proof_congruence(boolean.Impl, guard, proof_refl(h.y)));
  return theory_scratch_return(mark, truth_application(result, boolean.Impl, g.f, h.y));
}

RECIPE2_AS(eq_symmetry, false) {
  ScratchMark mark = theory_scratch_mark();
  Symbol e = eq_value(a, b), q = eq_value(b, a);
  /* Under e, both I(e,b,b) and I(e,a,b) equal b. Propagating Eq therefore
   * yields True = I(e,eq(b,a),True), the rounded implication. */
  Theorem gate = proof_equation(eq_reflexive(b));
  gate = proof_trans(gate, proof_congruence(equality_axioms.Eq,
    proof_symm(ite_diagonal(e, b)), proof_symm(eq_select(a, b))));
  gate = proof_trans(gate, ite_congruence(equality_axioms.Eq, e, b, b, a, b));
  gate = proof_trans(gate, ite_rewrite(proof_refl(e), proof_refl(q),
                                     proof_equation_symm(eq_reflexive(b))));
  Theorem result = gate_implication(e, q, gate);
  return theory_scratch_return(mark, replace_guard(result, proof_symm(eq_proposition(a, b))));
}

RECIPE2(eq_symmetric_values) {
  ScratchMark mark = theory_scratch_mark();
  Symbol ab = eq_value(a, b), ba = eq_value(b, a);
  Theorem first = bool_implies_meet(eq_symmetry(a, b));
  Theorem second = bool_implies_meet(eq_symmetry(b, a));
  Theorem commute = proof_equation(proof_instantiate(boolean.commutative, ab, ba));
  return theory_scratch_return(mark, proof_trans(proof_symm(first), proof_trans(commute, second)));
}

RECIPE3_AS(eq_transitivity, false) {
  ScratchMark mark = theory_scratch_mark();
  Symbol e = eq_value(a, b), d = eq_value(b, c), q = eq_value(a, c);
  Symbol both = term(boolean.And, e, d);
  /* Rewriting the first argument of Eq(-,c) under e gives
   * d = I(e,q,d). */
  Theorem rewrite = proof_congruence(equality_axioms.Eq, proof_symm(eq_select(a, b)),
                                    proof_symm(ite_diagonal(e, c)));
  rewrite = proof_trans(rewrite, ite_congruence(equality_axioms.Eq, e, a, b, c, c));

  /* Since d is rounded, I(d,d,True)=True. Substitute d=I(e,q,d),
   * exchange the two tests, and combine them with the and-condition law. */
  Theorem self = ite_boolean_implies(d, d);
  self = proof_trans(self, proof_congruence(boolean.Impl,
                     proof_symm(eq_proposition(b, c)), proof_refl(d)));
  self = proof_trans(self, bool_implies_refl(d));
  Theorem gate = proof_trans(proof_symm(self),
                            ite_rewrite(proof_refl(d), rewrite, proof_refl(boolean.True)));
  gate = proof_trans(gate, ite_rewrite(proof_refl(d), proof_refl(ite(e, q, d)),
                                     proof_symm(ite_diagonal(e, boolean.True))));
  gate = proof_trans(gate, ite_interchange(d, e, q, d, boolean.True, boolean.True));
  gate = proof_trans(gate, ite_rewrite(proof_refl(e), proof_refl(ite(d, q, boolean.True)), self));
  gate = proof_trans(gate, proof_symm(ite_and_condition(e, d, q, boolean.True)));
  Theorem result = gate_implication(both, q, gate);
  Theorem rounded = proof_trans(ite_round_and(e, d),
    proof_congruence(boolean.And, proof_symm(eq_proposition(a, b)), proof_symm(eq_proposition(b, c))));
  return theory_scratch_return(mark, replace_guard(result, rounded));
}

Theorem eq_rewrite_left(Theorem equality, Symbol f, Symbol fixed) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, proof_congruence(f, eq_eliminate(equality), proof_refl(fixed)));
}

Theorem eq_rewrite_statement(Theorem equality, Theorem statement) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(equality), s = *get_thm(statement);
  theory_require(h.out == boolean.True && h.f == equality_axioms.Eq && s.out == boolean.True,
                 "expected equality and statement hypotheses");
  theory_require(s.x == h.x || s.y == h.x, "statement has no matching immediate argument");
  Theorem reversed = proof_symm(eq_eliminate(equality));
  Theorem first = s.x == h.x ? reversed : proof_refl(s.x);
  Theorem second = s.y == h.x ? reversed : proof_refl(s.y);
  Theorem truth = proof_refl(boolean.True), result = theory_scratch_reserve(1);
  theory_require(rule_substitute1(statement, first, second, truth, result), "rewrite statement");
  return theory_scratch_return(mark, result);
}

/* Under an equality test, both branches select the same value. */
RECIPE3_AS(eq_masked_selection, false) {
  ScratchMark mark=theory_scratch_mark();
  Symbol e=eq_value(b,c);
  Theorem t=ite_and_condition(a,e,b,c);
  t=proof_trans(t,ite_rewrite(proof_refl(a),eq_select(b,c),proof_refl(c)));
  t=proof_trans(t,ite_diagonal(a,c));
  return theory_scratch_return(mark,proof_as_application(proof_symm(t),conditional.Ite,
    term(boolean.And,a,e),term(boolean.Pair,b,c)));
}
PROFILE_PROOF(eq_conditional_select, (Theorem implication), (implication)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(implication);
  theory_require(h.out == boolean.True && h.f == boolean.Impl, "expected conditional equality");
  Symbol a, b;
  eq_arguments(h.y, &a, &b);
  Theorem law=eq_masked_selection(h.x,a,b);
  Theorem guard=proof_symm(bool_implies_meet(implication));
  Symbol branches=term(boolean.Pair,a,b);
  Theorem pair=proof_refl(branches),selected=proof_app(conditional.Ite,h.x,branches);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(law,guard,pair,selected,result),"import equality into ite");
  return theory_scratch_return(mark,result);
}

/* Import an order proof directly, without constructing an implication. */
Theorem eq_conditional_select_meet(Theorem premise) {
  ScratchMark mark=theory_scratch_mark(); ThmBody h=*get_thm(premise);
  theory_require(h.f==boolean.And && h.out==h.x,"expected C=And(C,eq(a,b))");
  Symbol a,b; eq_arguments(h.y,&a,&b);
  Theorem law=eq_masked_selection(h.x,a,b),guard=proof_equation(premise);
  Symbol branches=term(boolean.Pair,a,b);
  Theorem pair=proof_refl(branches),selected=proof_app(conditional.Ite,h.x,branches),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(law,guard,pair,selected,result),"import order proof into ite");
  return theory_scratch_return(mark,result);
}

/* A reusable bridge for the final Boolean use of a selection equation:
 * eq(ite(c,a,b),b) = (round(c) -> eq(a,b)). */
RECIPE3_AS(eq_selection_test, false) {
  ScratchMark mark=theory_scratch_mark();
  Theorem t=proof_congruence(equality_axioms.Eq,proof_refl(ite(a,b,c)),proof_symm(ite_diagonal(a,c)));
  t=proof_trans(t,ite_congruence(equality_axioms.Eq,a,b,c,c,c));
  t=proof_trans(t,ite_rewrite(proof_refl(a),proof_refl(eq_value(b,c)),proof_equation_symm(eq_reflexive(c))));
  t=proof_trans(t,ite_boolean_implies(a,eq_value(b,c)));
  return theory_scratch_return(mark,proof_as_application(proof_symm(t),equality_axioms.Eq,ite(a,b,c),c));
}
PROFILE_PROOF(eq_conditional_intro, (Symbol c, Symbol a, Symbol b, Theorem selection), (c, a, b, selection)) {
  ScratchMark mark=theory_scratch_mark();
  exact_body(selection,ite(c,a,b),b);
  Theorem law=eq_selection_test(c,a,b),left=proof_symm(selection),right=proof_refl(b),truth=eq_reflexive(b);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(law,left,right,truth,result),"finish ite equality predicate");
  return theory_scratch_return(mark,truth_application(result,boolean.Impl,ite_round(c),eq_value(a,b)));
}

/* round(c)&eq(a,b) = round(c)&eq(ite(c,a,b),b), in raw And form. */
RECIPE3_AS(eq_selection_meet, false) {
  ScratchMark mark=theory_scratch_mark(); Symbol rounded=ite_round(a),e=eq_value(b,c);
  Theorem test=proof_equation_symm(eq_selection_test(a,b,c));
  Theorem t=proof_congruence(boolean.And,proof_refl(rounded),test);
  t=proof_trans(t,bool_implies_absorption(rounded,e));
  return theory_scratch_return(mark,proof_as_application(proof_symm(t),boolean.And,
    rounded,eq_value(ite(a,b,c),c)));
}
Theorem eq_conditional_intro_meet(Symbol c,Symbol a,Symbol b,Theorem selection) {
  ScratchMark mark=theory_scratch_mark(); exact_body(selection,ite(c,a,b),b);
  Theorem law=eq_selection_meet(c,a,b),value=proof_refl(b);
  Theorem truth=proof_rewrite_arguments(eq_reflexive(b),proof_symm(selection),value);
  truth=proof_equation(truth);
  Symbol rounded=ite_round(c);
  Theorem guard=proof_refl(rounded),identity=proof_instantiate(boolean.identity,rounded,Y),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(law,guard,truth,identity,result),"finish ite order predicate");
  return theory_scratch_return(mark,proof_as_application(result,boolean.And,rounded,eq_value(a,b)));
}

RECIPE3_AS(eq_let_substitution, false) {
  Symbol body = c;
  ScratchMark mark = theory_scratch_mark();
  Symbol e = eq_value(a, b), left = ctx_let(a, body), right = ctx_let(b, body);
  /* I(e,left,right) = let(I(e,a,b),body) = let(b,body).
   * No inspection of body or propagation through ctxComp is required. */
  Theorem selection = proof_trans(proof_symm(ctx_let_ite(e, a, b, body)),
    proof_congruence(context.Let, eq_select(a, b), proof_refl(body)));
  Theorem implication = eq_conditional_intro(e, left, right, selection);
  /* Introduction rounds the guard; eq's proposition law removes that
   * rounding, giving the requested implication with eq(a,b) itself. */
  return theory_scratch_return(mark,
    replace_guard(implication, proof_symm(eq_proposition(a, b))));
}

static Theorem pointwise_congruence_derive(Symbol f, Symbol a, Symbol b, Symbol fixed) {
  ScratchMark mark = theory_scratch_mark();
  Symbol e = eq_value(a, b), left = term(f, a, fixed), right = term(f, b, fixed);
  Theorem propagation = ite_congruence(f, e, a, b, fixed, fixed);
  Theorem rewrite = proof_congruence(f, eq_select(a, b), ite_diagonal(e, fixed));
  Theorem selected = proof_trans(proof_symm(propagation), rewrite);
  Theorem implication = eq_conditional_intro(e, left, right, selected);
  return theory_scratch_return(mark,
    replace_guard(implication, proof_symm(eq_proposition(a, b))));
}

Theorem eq_pointwise_congruence(Symbol f, Symbol a, Symbol b, Symbol fixed) {
  const ProofRecipe recipe={.name="eq_pointwise_congruence",.arity=3,
    .derive_for=pointwise_congruence_derive,.parameter=f};
  return proof_recipe_apply(&recipe,a,b,fixed);
}

/* Fixed first argument: mirror the one-argument law without introducing
 * a flipped operator and unfolding its applications at each use. */
static Theorem right_congruence_derive(Symbol f, Symbol a, Symbol b, Symbol fixed) {
  ScratchMark mark=theory_scratch_mark();
  Symbol e=eq_value(a,b), left=term(f,fixed,a), right=term(f,fixed,b);
  Theorem propagation=ite_congruence(f,e,fixed,fixed,a,b);
  Theorem rewrite=proof_congruence(f,ite_diagonal(e,fixed),eq_select(a,b));
  Theorem selected=proof_trans(proof_symm(propagation),rewrite);
  Theorem implication=eq_conditional_intro(e,left,right,selected);
  return theory_scratch_return(mark,replace_guard(implication,proof_symm(eq_proposition(a,b))));
}
Theorem eq_right_congruence(Symbol f, Symbol a, Symbol b, Symbol fixed) {
  const ProofRecipe recipe={.name="eq_right_congruence",.arity=3,
    .derive_for=right_congruence_derive,.parameter=f};
  return proof_recipe_apply(&recipe,a,b,fixed);
}

/* Both argument equalities are propagated under one explicit guard. */
static Theorem binary_congruence_derive(Symbol f, Symbol source, Symbol target, Symbol unused) {
  (void)unused;
  ScratchMark mark=theory_scratch_mark();
  Symbol a=unary(boolean.P0,source), c=unary(boolean.P1,source);
  Symbol b=unary(boolean.P0,target), d=unary(boolean.P1,target);
  Symbol first=eq_value(a,b), second=eq_value(c,d), guard=term(boolean.And,first,second);
  Theorem x=eq_conditional_select(bool_and_projection(first,second,false));
  Theorem y=eq_conditional_select(bool_and_projection(first,second,true));
  Theorem selection=proof_trans(proof_symm(ite_congruence(f,guard,a,b,c,d)),
    proof_congruence(f,x,y));
  Theorem result=eq_conditional_intro(guard,term(f,a,c),term(f,b,d),selection);
  Theorem rounded=proof_trans(ite_round_and(first,second),proof_congruence(boolean.And,
    proof_symm(eq_proposition(a,b)),proof_symm(eq_proposition(c,d))));
  return theory_scratch_return(mark,replace_guard(result,rounded));
}

Theorem eq_binary_congruence(Symbol f, Symbol a, Symbol b, Symbol c, Symbol d) {
  const ProofRecipe recipe={.name="eq_binary_congruence",.arity=2,
    .derive_for=binary_congruence_derive,.parameter=f};
  return proof_recipe_apply(&recipe,term(boolean.Pair,a,c),term(boolean.Pair,b,d),Y);
}

Theorem eq_pair_injective(Symbol a, Symbol b, Symbol c, Symbol d) {
  ScratchMark mark = theory_scratch_mark();
  Symbol first = term(boolean.Pair, a, b), second = term(boolean.Pair, c, d);
  Theorem x = eq_pointwise_congruence(boolean.P0, first, second, X);
  Theorem y = eq_pointwise_congruence(boolean.P1, first, second, X);
  return theory_scratch_return(mark, bool_implications_conjoin(x, y));
}

PROFILE_PROOF(eq_conditional_rewrite, (Theorem implication, Symbol f, Symbol fixed), (implication, f, fixed)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(implication);
  theory_require(h.out == boolean.True && h.f == boolean.Impl, "expected conditional equality");
  Symbol a, b;
  eq_arguments(h.y, &a, &b);
  Theorem propagation = ite_congruence(f, h.x, a, b, fixed, fixed);
  Theorem rewrite = proof_congruence(f, eq_conditional_select(implication), ite_diagonal(h.x, fixed));
  return theory_scratch_return(mark, proof_trans(proof_symm(propagation), rewrite));
}

Theorem eq_assuming_condition(Theorem implication, Theorem condition) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(implication);
  theory_require(h.out == boolean.True && h.f == boolean.Impl, "expected conditional equality");
  Symbol a, b;
  eq_arguments(h.y, &a, &b);
  Theorem truth = bool_apply_implication(implication, condition);
  return theory_scratch_return(mark, truth_application(truth, equality_axioms.Eq, a, b));
}

Theorem eq_conditional_statement(Theorem implication, Theorem condition, Theorem statement) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark, eq_rewrite_statement(eq_assuming_condition(implication, condition), statement));
}

PROFILE_PROOF(eq_conditional_mask, (Theorem implication, Symbol f, Symbol fixed), (implication, f, fixed)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(implication);
  theory_require(h.out == boolean.True && h.f == boolean.Impl, "expected conditional equality");
  Symbol a, b;
  eq_arguments(h.y, &a, &b);
  Symbol c = h.x, e = h.y, fa = term(f, a, fixed), fb = term(f, b, fixed);

  /* Propagate the exact-equality guard e through f, then mask with e.
   * Propositionhood is essential here: round(e)=e. */
  Theorem selection = proof_trans(proof_symm(ite_congruence(f, e, a, b, fixed, fixed)),
    proof_congruence(f, eq_select(a, b), ite_diagonal(e, fixed)));
  Theorem rounded = proof_symm(eq_proposition(a, b));
  Theorem left_mask = proof_trans(ite_mask(e, fa, fb),
                                  proof_congruence(boolean.And, rounded, proof_refl(fa)));
  Theorem right_mask = proof_congruence(boolean.And, rounded, selection);
  Theorem masked = proof_trans(proof_symm(left_mask), right_mask);

  /* c implies e means c and e = c. Multiply the e-masked equality by c
   * and reassociate; this keeps the full, unrounded c in the result. */
  Theorem meet = bool_implies_meet(implication);
  Theorem result = proof_congruence(boolean.And, proof_symm(meet), proof_refl(fa));
  result = proof_trans(result, proof_equation(proof_instantiate3(boolean.associative, c, e, fa)));
  result = proof_trans(result, proof_congruence(boolean.And, proof_refl(c), masked));
  result = proof_trans(result, proof_equation_symm(proof_instantiate3(boolean.associative, c, e, fb)));
  result = proof_trans(result, proof_congruence(boolean.And, meet, proof_refl(fb)));
  return theory_scratch_return(mark, result);
}

PROFILE_PROOF(eq_conditional_implication, (Theorem implication, Symbol f, Symbol fixed, Theorem statement), (implication, f, fixed, statement)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(implication), s = *get_thm(statement);
  theory_require(h.out == boolean.True && h.f == boolean.Impl, "expected conditional equality");
  Symbol a, b;
  eq_arguments(h.y, &a, &b);
  Symbol fa = term(f, a, fixed), fb = term(f, b, fixed);
  theory_require(s.out == boolean.True && s.f == boolean.Impl && s.x == h.x && s.y == fa,
                 "conditional statement mismatch");
  Theorem result = proof_trans(proof_symm(eq_conditional_mask(implication, f, fixed)),
                              bool_implies_meet(statement));
  return theory_scratch_return(mark, bool_implies_intro(h.x, fb, result));
}

/* Equality implies the Boolean implication even for unrounded operands.
 * Derive the bridge once, then guarded rewriting can use modus ponens. */
RECIPE2_AS(eq_implies, false) {
  ScratchMark mark=theory_scratch_mark();
  Symbol e=eq_value(a,b);
  Theorem result=eq_conditional_implication(bool_and_projection(e,a,false),X,X,
    bool_and_projection(e,a,true));
  result=proof_trans(proof_equation(result),bool_implies_curry(e,a,b));
  return theory_scratch_return(mark,proof_as_application(result,boolean.Impl,e,term(boolean.Impl,a,b)));
}

Theorem eq_ite_branches(Symbol c, Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  Symbol s = ite(c, a, b), sa = eq_value(s, a), sb = eq_value(s, b);
  Symbol ab = eq_value(a, b), ba = eq_value(b, a);
  Theorem first = proof_congruence(equality_axioms.Eq, proof_refl(s), proof_symm(ite_diagonal(c, a)));
  first = proof_trans(first, ite_congruence(equality_axioms.Eq, c, a, b, a, a));
  first = proof_trans(first, ite_rewrite(proof_refl(c), proof_equation_symm(eq_reflexive(a)), proof_refl(ba)));
  Theorem second = proof_congruence(equality_axioms.Eq, proof_refl(s), proof_symm(ite_diagonal(c, b)));
  second = proof_trans(second, ite_congruence(equality_axioms.Eq, c, a, b, b, b));
  second = proof_trans(second, ite_rewrite(proof_refl(c), proof_refl(ab), proof_equation_symm(eq_reflexive(b))));
  Theorem result = proof_congruence(boolean.Or, first, second);
  result = proof_trans(result, ite_congruence(boolean.Or, c, boolean.True, ba, ab, boolean.True));
  Theorem left_leaf = proof_trans(bool_or_commutative(boolean.True, ab), bool_or_true(ab));
  result = proof_trans(result, ite_rewrite(proof_refl(c), left_leaf, bool_or_true(ba)));
  result = proof_trans(result, ite_diagonal(c, boolean.True));
  return theory_scratch_return(mark, truth_application(proof_symm(result), boolean.Or, sa, sb));
}

/* Split two rounded inputs, retaining the four closed leaves as explicit
 * kernel equalities. This works for Eq as well as Boolean connectives. */
static Theorem rounded_table(Symbol op, Symbol a, Symbol b, const Theorem leaves[4]) {
  ScratchMark mark = theory_scratch_mark();
  Symbol rb = ite_round(b), t = boolean.True, f = boolean.False;
  Theorem result = proof_congruence(op, proof_refl(ite_round(a)),
                                    proof_symm(ite_diagonal(a, rb)));
  result = proof_trans(result, ite_congruence(op, a, t, f, rb, rb));
  Theorem rows[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol v = i ? f : t;
    rows[i] = proof_congruence(op, proof_symm(ite_diagonal(b, v)), proof_refl(rb));
    rows[i] = proof_trans(rows[i], ite_congruence(op, b, v, v, t, f));
    rows[i] = proof_trans(rows[i], ite_rewrite(proof_refl(b), leaves[2*i], leaves[2*i+1]));
  }
  return theory_scratch_return(mark,
    proof_trans(result, ite_rewrite(proof_refl(a), rows[0], rows[1])));
}

static Theorem round_iff_derive(Symbol a, Symbol b, Symbol unused);
Theorem eq_round_iff(Symbol a, Symbol b) {
  /* Keep round(p0(X)), round(p1(X)) expanded rather than substituting
   * the named RoundBool constructor, just as ite_round_boolean does. */
  static const ProofRecipe recipe = {.library=true,.name="eq_round_iff", .arity=3,
    .equation=true, .derive=round_iff_derive};
  return proof_recipe_apply(&recipe, a, b, Y);
}
static Theorem round_iff_derive(Symbol a, Symbol b, Symbol unused) {
  (void)unused;
  ScratchMark mark = theory_scratch_mark();
  Symbol t = boolean.True, f = boolean.False;
  /* Elimination at True,False says round(eq(True,False))=False. */
  Theorem different = proof_trans(eq_proposition(t, f), eq_select(t, f));
  Theorem equals[4] = {
    proof_equation_symm(eq_reflexive(t)), different,
    proof_trans(eq_symmetric_values(f, t), different),
    proof_equation_symm(eq_reflexive(f))
  };
  Theorem booleans[4];
  for (unsigned i = 0; i < 4; ++i)
    booleans[i] = bool_evaluate(term(prover_iff(), i < 2 ? t : f, i % 2 ? f : t));
  Theorem result = rounded_table(equality_axioms.Eq, a, b, equals);
  result = proof_trans(result, proof_symm(rounded_table(prover_iff(), a, b, booleans)));
  result = proof_trans(result, proof_symm(ite_round_boolean(prover_iff(), a, b)));
  return theory_scratch_return(mark, result);
}

/* This theorem treats P as an opaque context body. In particular, quantifiers
 * and choices inside it incur no work when transporting the parameter. */
static Theorem let_round_true_derive(Symbol e, Symbol p, Symbol unused) {
  (void)unused;
  Symbol r = ite_round(e), t = boolean.True;
  Theorem selected =
      proof_trans(ite_same_then(e, t, boolean.False, t), ite_diagonal(e, t));
  Theorem let = proof_congruence(context.Let, selected, proof_refl(p));
  let = proof_trans(proof_symm(ctx_let_ite(e, r, t, p)), let);
  return eq_conditional_intro(e, ctx_let(r, p), ctx_let(t, p), let);
}

Theorem eq_let_round_true(Symbol condition, Symbol body) {
  static const ProofRecipe recipe = {.library=true,.name = "let rounded true parameter.v1",
                                     .arity = 2,
                                     .derive = let_round_true_derive};
  return proof_recipe_apply(&recipe, condition, body, Y);
}

/* Testing a rounded Boolean for True returns that Boolean. Unlike a rule for
 * eq(c,True), this identity does not require c itself to be rounded. */
static Theorem round_true_derive(Symbol c,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;ScratchMark mark=theory_scratch_mark();
  Symbol t=boolean.True,f=boolean.False,rt=ite_round(c);
  Theorem diagonal=proof_symm(ite_diagonal(c,t));
  Theorem out=proof_congruence(equality_axioms.Eq,proof_refl(rt),diagonal);
  out=proof_trans(out,ite_congruence(equality_axioms.Eq,c,t,f,t,t));
  Theorem yes=proof_equation_symm(eq_reflexive(t));
  Theorem no=proof_trans(eq_symmetric_values(f,t),proof_trans(eq_proposition(t,f),eq_select(t,f)));
  out=proof_trans(out,ite_rewrite(proof_refl(c),yes,no));
  return theory_scratch_return(mark,out);
}
Theorem eq_round_true(Symbol c) {
  /* As in eq_round_iff, derive on a projection so round remains an
   * application rather than collapsing to the named unary constructor. */
  static const ProofRecipe recipe={.library=true,.name="eq rounded true.v1",.arity=3,.equation=true,.derive=round_true_derive};
  return proof_recipe_apply(&recipe,c,Y,Y);
}
