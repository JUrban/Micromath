#include "prover/core/library.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/core/recipes.h"
#include "prover/core/profile.h"
#include "prover/core/cache.h"
#include "prover/logic/meet.h"
#define PROFILE_CONDITIONAL(name, args, call) \
  static ConditionalEquation name##_body args; \
  ConditionalEquation name args { \
    proof_profile_enter(#name); ConditionalEquation value=name##_body call; \
    proof_profile_leave(); return value; \
  } \
  static ConditionalEquation name##_body args

static bool use_ite=true;
void conditional_equations_use_ite(bool enabled) { use_ite=enabled; }
bool conditional_equations_are_ite(void) { return use_ite; }
static void check(ConditionalEquation a) {
  ThmBody h=*get_thm(a.proof);
  if (a.selection)
    theory_require(h.out==ite(a.gate,a.left,a.right) && h.f==a.right && h.x==X && h.y==Y,
      "conditional ite equation mismatch");
  if (a.selection && (a.support || a.gate!=a.condition)) {
    theory_require(a.support!=0,"selection needs a supporting implication");
    ThmBody s=*get_thm(a.support);
    theory_require(s.out==boolean.True && s.f==boolean.Impl && s.x==a.condition && s.y==a.gate,
      "selection support mismatch");
  }
  if (!a.selection)
    theory_require(h.out==boolean.True && h.f==boolean.Impl && h.x==a.condition &&
      h.y==eq_value(a.left,a.right),"conditional predicate equation mismatch");
}
ConditionalEquation conditional_return(ScratchMark mark, ConditionalEquation a) {
  Theorem keep[]={a.proof,a.support};
  theory_scratch_return_many(mark,a.support ? 2 : 1,keep);
  check(a); return a;
}
static ConditionalEquation result(ScratchMark mark, Symbol c, Symbol a, Symbol b, Theorem t, bool selection) {
  ConditionalEquation r={.condition=c,.left=a,.right=b,.proof=t,.selection=selection,.gate=c};
  return conditional_return(mark,r);
}
static ConditionalEquation inherit(ScratchMark mark, ConditionalEquation a, Symbol left, Symbol right, Theorem proof) {
  a.left=left; a.right=right; a.proof=proof;
  return conditional_return(mark,a);
}
ConditionalEquation conditional_selection(Symbol c, Symbol a, Symbol b, Theorem selection) {
  ConditionalEquation r={.condition=c,.left=a,.right=b,.proof=selection,.selection=true,.gate=c}; check(r); return r;
}
PROFILE_CONDITIONAL(conditional_equation, (Theorem guarded), (guarded)) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(guarded), e;
  theory_require(h.out==boolean.True && h.f==boolean.Impl,"conditional equation needs an implication");
  if (h.y==equality_axioms.Eq) e=(ThmBody){h.y,h.y,X,Y};
  else {
    Theorem definition=theory_node(h.y).definition;
    theory_require(definition!=0,"conditional equation needs equality");
    e=*get_thm(definition);
  }
  theory_require(e.f==equality_axioms.Eq,"conditional equation needs equality");
  if (!use_ite) return result(mark,h.x,e.x,e.y,guarded,false);
  /* Keep the original equality as the gate. The ambient assumption is
   * only used when the rewritten Boolean statement is consumed. */
  ConditionalEquation r={.condition=h.x,.left=e.x,.right=e.y,.proof=eq_select(e.x,e.y),
    .selection=true,.gate=h.y,.support=guarded};
  return conditional_return(mark,r);
}
PROFILE_CONDITIONAL(conditional_refl, (Symbol c, Symbol a), (c, a)) {
  ScratchMark mark=theory_scratch_mark();
  Theorem t=use_ite ? ite_diagonal(c,a) : logic_from_truth(c,proof_equation(eq_reflexive(a)));
  return result(mark,c,a,a,t,use_ite);
}
static Theorem same_then_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol c=v[0], a=v[1], b=v[2], d=v[3], inner=ite(c,a,b);
  Theorem t=proof_symm(ite_round_condition(c,inner,d));
  t=proof_trans(t,ite_rewrite(proof_refl(ite_round(c)),proof_refl(inner),proof_symm(ite_diagonal(c,d))));
  t=proof_trans(t,proof_congruence(conditional.Ite,proof_refl(ite_round(c)),
    ite_congruence(boolean.Pair,c,a,b,d,d)));
  t=proof_trans(t,ite_congruence(conditional.Ite,c,boolean.True,boolean.False,
    term(boolean.Pair,a,d),term(boolean.Pair,b,d)));
  return theory_scratch_return(mark,proof_trans(t,ite_rewrite(proof_refl(c),ite_true(a,d),ite_false(b,d))));
}
Theorem ite_same_then(Symbol c, Symbol a, Symbol b, Symbol d) {
  static const ProofRecipe recipe={.library=true,.name="schema ite same then",.arity=4,.equation=true,.derive_many=same_then_derive};
  Symbol v[]={c,a,b,d}; return proof_recipe_apply_many(&recipe,v);
}
PROFILE_CONDITIONAL(conditional_symmetry, (ConditionalEquation a), (a)) {
  check(a); ScratchMark mark=theory_scratch_mark();
  Theorem t;
  if (!a.selection) t=logic_eq_symmetry(a.proof);
  else {
    t=ite_rewrite(proof_refl(a.gate),proof_symm(a.proof),proof_refl(a.left));
    t=proof_trans(t,ite_same_then(a.gate,a.left,a.right,a.left));
    t=proof_trans(t,ite_diagonal(a.gate,a.left));
  }
  return inherit(mark,a,a.right,a.left,t);
}
static Theorem support(ConditionalEquation a) {
  return a.support ? a.support : logic_assume(a.condition);
}
static Theorem restrict_selection(ConditionalEquation a, Symbol extra, bool second) {
  ScratchMark mark=theory_scratch_mark();
  Symbol c=second ? extra : a.gate, d=second ? a.gate : extra;
  Theorem t=ite_and_condition(extra,a.gate,a.left,a.right);
  t=proof_trans(t,ite_rewrite(proof_refl(extra),a.proof,proof_refl(a.right)));
  t=proof_trans(t,ite_diagonal(extra,a.right));
  if (!second) t=proof_trans(ite_rewrite(proof_equation(proof_instantiate(boolean.commutative,c,d)),proof_refl(a.left),proof_refl(a.right)),t);
  return theory_scratch_return(mark,t);
}
Theorem conditional_selection_proof(ConditionalEquation a) {
  check(a);
  if (!a.selection) return proof_equation(eq_conditional_select(a.proof));
  if (a.condition==a.gate) return a.proof;
  ScratchMark mark=theory_scratch_mark();
  Theorem meet=bool_implies_meet(support(a));
  Theorem t=ite_rewrite(proof_symm(meet),proof_refl(a.left),proof_refl(a.right));
  t=proof_trans(t,restrict_selection(a,a.condition,true));
  return theory_scratch_return(mark,t);
}
static void align_gates(ConditionalEquation *a, ConditionalEquation *b) {
  if (!a->selection || a->gate==b->gate) return;
  if (a->left==a->right) {
    a->gate=b->gate; a->support=b->support; a->proof=ite_diagonal(a->gate,a->left); return;
  }
  if (b->left==b->right) {
    b->gate=a->gate; b->support=a->support; b->proof=ite_diagonal(b->gate,b->left); return;
  }
  Symbol gate=term(boolean.And,a->gate,b->gate);
  Theorem evidence=bool_implications_conjoin(support(*a),support(*b));
  Theorem first=restrict_selection(*a,b->gate,false), second=restrict_selection(*b,a->gate,true);
  a->gate=b->gate=gate; a->support=b->support=evidence;
  a->proof=first; b->proof=second;
}
PROFILE_CONDITIONAL(conditional_transitive, (ConditionalEquation a, ConditionalEquation b), (a, b)) {
  check(a); check(b); theory_require(a.condition==b.condition && a.right==b.left && a.selection==b.selection,
    "conditional chain mismatch");
  ScratchMark mark=theory_scratch_mark(); Theorem t;
  align_gates(&a,&b);
  if (!a.selection) t=bool_implication_transitive(bool_implications_conjoin(a.proof,b.proof),
    eq_transitivity(a.left,a.right,b.right));
  else {
    t=proof_symm(ite_same_then(a.gate,a.left,a.right,b.right));
    t=proof_trans(t,ite_rewrite(proof_refl(a.gate),a.proof,proof_refl(b.right)));
    t=proof_trans(t,b.proof);
  }
  return inherit(mark,a,a.left,b.right,t);
}
PROFILE_CONDITIONAL(conditional_congruence, (Symbol op, ConditionalEquation a, ConditionalEquation b), (op, a, b)) {
  check(a); check(b); theory_require(a.condition==b.condition && a.selection==b.selection,"conditional congruence mismatch");
  ScratchMark mark=theory_scratch_mark(); Theorem t;
  align_gates(&a,&b);
  if (!a.selection) t=logic_eq_congruence(op,a.proof,b.proof);
  else {
    t=proof_symm(ite_congruence(op,a.gate,a.left,a.right,b.left,b.right));
    t=proof_trans(t,proof_congruence(op,a.proof,b.proof));
  }
  return inherit(mark,a,term(op,a.left,b.left),term(op,a.right,b.right),t);
}
PROFILE_CONDITIONAL(conditional_argument, (Symbol op, ConditionalEquation a, Symbol fixed, bool second), (op, a, fixed, second)) {
  check(a); ScratchMark mark=theory_scratch_mark();
  if (!a.selection)
    return result(mark,a.condition,second ? term(op,fixed,a.left) : term(op,a.left,fixed),
      second ? term(op,fixed,a.right) : term(op,a.right,fixed),
      logic_eq_argument(op,a.proof,fixed,second),false);
  ConditionalEquation b=a; b.left=b.right=fixed; b.proof=ite_diagonal(a.gate,fixed);
  ConditionalEquation r=second ? conditional_congruence(op,b,a) : conditional_congruence(op,a,b);
  return conditional_return(mark,r);
}
PROFILE_CONDITIONAL(conditional_endpoints, (ConditionalEquation a, Theorem left, Theorem right), (a, left, right)) {
  check(a); ScratchMark mark=theory_scratch_mark();
  ThmBody l=*get_thm(left), r=*get_thm(right);
  theory_require(l.out==a.left && r.out==a.right && l.x==X && l.y==Y && r.x==X && r.y==Y,
    "conditional endpoint mismatch");
  Theorem t;
  if (!a.selection) t=logic_rewrite(a.proof,proof_congruence(equality_axioms.Eq,left,right));
  else {
    t=proof_trans(proof_symm(ite_rewrite(proof_refl(a.gate),left,right)),a.proof);
    t=proof_trans(t,right);
  }
  return inherit(mark,a,l.f,r.f,t);
}
PROFILE_CONDITIONAL(conditional_let, (ConditionalEquation a, Symbol body), (a, body)) {
  check(a); ScratchMark mark=theory_scratch_mark();
  Theorem t;
  if (!a.selection)
    t=bool_implication_transitive(a.proof,eq_let_substitution(a.left,a.right,body));
  else
    t=proof_trans(proof_symm(ctx_let_ite(a.gate,a.left,a.right,body)),
      proof_congruence(context.Let,a.proof,proof_refl(body)));
  return inherit(mark,a,ctx_let(a.left,body),ctx_let(a.right,body),t);
}
/* Internally use the named roundBool constructor. This keeps connective
 * schemas binary and avoids expanding ite/Pair at every node of the guard.
 * Atoms stop the traversal; their arguments need not be propositions. */
static Theorem guard_atom(Symbol op, Symbol a, Symbol b);
static Theorem guard_atom_derive(Symbol op, Symbol a, Symbol b, Symbol unused) {
  (void)unused;
  ScratchMark mark=theory_scratch_mark();
  Symbol c=term(op,a,b);
  Theorem t;
  if (op==quantifiers.AllImpl || op==quantifiers.ExistsAnd) {
    bool all=op==quantifiers.AllImpl;
    Symbol body=term(all ? boolean.Impl : boolean.And,a,b);
    Theorem definition=all ? quant_all_implies_definition(a,b) : quant_exists_and_definition(a,b);
    t=proof_trans(definition,guard_atom(all ? quantifiers.All : quantifiers.Exists,body,body));
    Theorem back=proof_symm(definition);
    t=proof_trans(t,proof_congruence(conditional.RoundBool,back,back));
  } else t=proof_trans(logic_proposition(c),proof_symm(ite_round_definition(c)));
  return theory_scratch_return(mark,proof_as_application(t,conditional.RoundBool,c,c));
}
static bool guard_atom_operator(Symbol op) {
  return op==quantifiers.All || op==quantifiers.Exists || op==quantifiers.AllImpl ||
    op==quantifiers.ExistsAnd || op==sets.Subset;
}
static Theorem guard_atom(Symbol op, Symbol a, Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  const ProofRecipe recipe={.name="schema ite guard atom",.arity=2,.equation=false,
    .derive_for=guard_atom_derive,.parameter=op};
  return theory_scratch_return(mark,proof_equation(proof_recipe_apply(&recipe,a,b,Y)));
}
static Theorem guard_boolean_derive(Symbol op, Symbol a, Symbol b, Symbol unused) {
  (void)unused;
  ScratchMark mark=theory_scratch_mark();
  Theorem t=proof_trans(ite_round_definition(term(op,a,b)),ite_round_boolean(op,a,b));
  Theorem first=proof_symm(ite_round_definition(a));
  Theorem second=a==b ? first : proof_symm(ite_round_definition(b));
  t=proof_trans(t,proof_congruence(op,first,second));
  return theory_scratch_return(mark,proof_as_application(t,op,unary(conditional.RoundBool,a),unary(conditional.RoundBool,b)));
}
PROFILE_STATIC_PROOF(guard_named_proposition, (Symbol c), (c)) {
  ScratchMark mark=theory_scratch_mark();
  ProofCacheKey key={PROOF_CACHE_ITE_GUARD,c,0,0};
  uint64_t started=proof_cache_stats().requests;
  Theorem t=proof_cache_get(key);
  if (t) return theory_scratch_return(mark,t);
  Theorem definition=theory_node(c).definition;
  ThmBody h=definition ? *get_thm(definition) : (ThmBody){0};
  if (guard_atom_operator(c)) t=guard_atom(c,X,Y);
  else if (c!=boolean.True && c!=boolean.False && (h.f==boolean.Not || h.f==boolean.And || h.f==boolean.Or || h.f==boolean.Impl || prover_library_matches(h.f, LIB_IFF) || prover_library_matches(h.f, LIB_XOR))) {
    Theorem a=guard_named_proposition(h.x), b=h.x==h.y ? a : guard_named_proposition(h.y);
    const ProofRecipe recipe={.name="schema guard Boolean rounding",.arity=2,.equation=false,
      .derive_for=guard_boolean_derive,.parameter=h.f};
    /* law: round(f(a,b)) = f(round(a),round(b)); child evidence:
     * a=round(a), b=round(b). SUB2 directly gives f(a,b)=round(f(a,b)). */
    Theorem law=proof_recipe_apply(&recipe,h.x,h.y,Y), applied=proof_app(h.f,h.x,h.y);
    t=theory_scratch_reserve(1);
    theory_require(rule_substitute2(law,a,b,applied,t),"rounded Boolean constructor");
  } else if (c==equality_axioms.Eq || c==sets.In || h.f==equality_axioms.Eq || h.f==sets.In) {
    bool raw=c==equality_axioms.Eq || c==sets.In;
    Symbol op=raw ? c : h.f;
    t=proof_equation(proof_instantiate(op==equality_axioms.Eq ? equality_axioms.proposition : sets.in_proposition,
      raw ? X : h.x,raw ? Y : h.y));
  } else if (guard_atom_operator(h.f)) t=guard_atom(h.f,h.x,h.y);
  else t=proof_trans(logic_proposition(c),proof_symm(ite_round_definition(c)));
  proof_cache_put(key,t,started);
  return theory_scratch_return(mark,t);
}
PROFILE_STATIC_PROOF(guard_proposition, (Symbol c), (c)) {
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,proof_trans(guard_named_proposition(c),ite_round_definition(c)));
}
static void check_round(Symbol c, Theorem round) {
  ThmBody h=*get_thm(round);
  theory_require(h.out==c && h.f==ite_round(c) && h.x==X && h.y==Y,"conditional guard proposition mismatch");
}
PROFILE_PROOF(conditional_predicate_with_round, (ConditionalEquation a, Theorem round), (a, round)) {
  check(a); check_round(a.gate,round);
  if (!a.selection) return a.proof;
  ScratchMark mark=theory_scratch_mark();
  /* Consume a selection only when an equality predicate is requested.
   * A shared Eq/ite bridge avoids symmetry and a separate truth-mask proof. */
  Theorem t=eq_conditional_intro(a.gate,a.left,a.right,a.proof);
  t=proof_rewrite_arguments(t,proof_symm(round),proof_refl(eq_value(a.left,a.right)));
  if (a.gate!=a.condition) t=bool_implication_transitive(support(a),t);
  return theory_scratch_return(mark,t);
}
PROFILE_PROOF(conditional_predicate, (ConditionalEquation a), (a)) {
  check(a); if (!a.selection) return a.proof;
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,conditional_predicate_with_round(a,guard_proposition(a.gate)));
}
Theorem conditional_predicate_meet_with_round(ConditionalEquation a,Theorem round) {
  check(a); check_round(a.gate,round); ScratchMark mark=theory_scratch_mark();
  if(!a.selection) return theory_scratch_return(mark,meet_from_implication(a.proof));
  Theorem selected=eq_conditional_intro_meet(a.gate,a.left,a.right,a.proof);
  Theorem claim=proof_refl(eq_value(a.left,a.right)),result=theory_scratch_reserve(1);
  /* Use gate=round(gate) in both the output and first argument. */
  theory_require(rule_substitute1(selected,round,claim,round,result),"remove rounded order guard");
  if(a.gate!=a.condition) result=meet_chain(meet_from_implication(support(a)),result);
  return theory_scratch_return(mark,result);
}
Theorem conditional_predicate_meet(ConditionalEquation a) {
  check(a); ScratchMark mark=theory_scratch_mark();
  if(!a.selection) return theory_scratch_return(mark,meet_from_implication(a.proof));
  return theory_scratch_return(mark,conditional_predicate_meet_with_round(a,guard_proposition(a.gate)));
}
static Theorem truth_mask_derive(Symbol c, Symbol a, Symbol b) { return ite_mask(c,a,b); }
static Theorem truth_mask(Symbol c, Symbol a, Symbol b) {
  static const ProofRecipe recipe={.library=true,.name="schema ite truth mask",.arity=3,.equation=true,.derive=truth_mask_derive};
  return proof_recipe_apply(&recipe,c,a,b);
}
PROFILE_PROOF(conditional_truth_with_round, (Theorem statement, ConditionalEquation a, Theorem proposition), (statement, a, proposition)) {
  check(a); ThmBody h=*get_thm(statement);
  theory_require(h.out==boolean.True && h.f==boolean.Impl && h.x==a.condition && h.y==a.left,
    "conditional truth mismatch");
  check_round(a.gate,proposition);
  if (!a.selection) return logic_eq_rewrite(statement,a.proof);
  ScratchMark mark=theory_scratch_mark();
  Theorem round=proof_symm(proposition);
  Theorem masked=proof_trans(proof_symm(truth_mask(a.gate,a.left,a.right)),
    proof_congruence(boolean.And,proof_refl(ite_round(a.gate)),a.proof));
  Theorem left=proof_congruence(boolean.And,round,proof_refl(a.left));
  Theorem right=proof_congruence(boolean.And,round,proof_refl(a.right));
  masked=proof_trans(proof_trans(proof_symm(left),masked),right);
  if (a.gate!=a.condition) {
    Theorem both=bool_implications_conjoin(support(a),statement);
    return theory_scratch_return(mark,logic_and_right(logic_rewrite(both,masked)));
  }
  Theorem meet=proof_trans(proof_symm(masked),bool_implies_meet(statement));
  return theory_scratch_return(mark,bool_implies_intro(a.condition,a.right,meet));
}

PROFILE_PROOF(conditional_truth, (Theorem statement, ConditionalEquation a), (statement, a)) {
  check(a);
  if (!a.selection) return logic_eq_rewrite(statement,a.proof);
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,conditional_truth_with_round(statement,a,guard_proposition(a.gate)));
}
