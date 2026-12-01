#include "boolean-prover.h"
#include "prover/core/library.h"
#include "prover/core/profile.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/logic/guarded.h"

static ThmBody guarded_body(Theorem t) {
  ThmBody h = *get_thm(t);
  theory_require(h.out == boolean.True && h.f == boolean.Impl, "expected a guarded proof");
  return h;
}

static ThmBody application(Symbol s, Symbol f) {
  if (s == f) return (ThmBody){ s, f, X, theory_node(f).unary ? X : Y };
  Theorem definition = theory_node(s).definition;
  theory_require(definition != 0, "expected a formula application");
  ThmBody h = *get_thm(definition);
  if (h.f != f) theory_diagnose_terms("guarded formula connective",f,s);
  theory_require(h.f == f, "unexpected formula connective");
  return h;
}

PROFILE_PROOF(logic_assume, (Symbol formula), (formula)) {
  ScratchMark mark = theory_scratch_mark();
  return theory_scratch_return(mark,
    proof_as_application(proof_symm(bool_implies_refl(formula)), boolean.Impl, formula, formula));
}

PROFILE_PROOF(logic_from_truth, (Symbol guard, Theorem truth), (guard, truth)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = *get_thm(truth);
  if(!(h.out == boolean.True && h.x == X && h.y == Y))
    theory_diagnose_theorem("logic_from_truth expects {true,formula,X,Y}; use proof_equation for application-shaped facts",truth);
  theory_require(h.out == boolean.True && h.x == X && h.y == Y, "expected True=formula(X,Y)");
  Theorem value = proof_trans(proof_expand(boolean.Impl, guard, boolean.True),
                              bool_or_true(unary(boolean.Not, guard)));
  Theorem result = proof_trans(proof_symm(value),
    proof_congruence(boolean.Impl, proof_refl(guard), truth));
  return theory_scratch_return(mark, proof_as_application(result, boolean.Impl, guard, h.f));
}

PROFILE_PROOF(logic_close, (Theorem guarded), (guarded)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = guarded_body(guarded);
  theory_require(h.x == boolean.True, "only a True guard can be closed");
  return theory_scratch_return(mark, proof_trans(proof_equation(guarded), bool_implies_true(h.y)));
}

PROFILE_PROOF(logic_rewrite, (Theorem guarded, Theorem equality), (guarded, equality)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = guarded_body(guarded), e = *get_thm(equality);
  if(e.out!=h.y)theory_diagnose_terms("logic_rewrite: equality left endpoint",h.y,e.out);
  if(e.x!=X || e.y!=Y)theory_diagnose_theorem("logic_rewrite expects an equation in X,Y",equality);
  theory_require(e.out == h.y && e.x == X && e.y == Y, "guarded rewrite mismatch");
  return theory_scratch_return(mark, proof_rewrite_arguments(guarded, proof_refl(h.x), equality));
}

/* Consume an equality already oriented for SUB1, without reversing it
 * before the argument-rewrite helper reverses it again. */
PROFILE_PROOF(logic_rewrite_reverse, (Theorem guarded, Theorem equality), (guarded,equality)) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=guarded_body(guarded), e=*get_thm(equality);
  if(e.f!=h.y)theory_diagnose_terms("logic_rewrite_reverse: equality right endpoint",h.y,e.f);
  if(e.x!=X || e.y!=Y)theory_diagnose_theorem("logic_rewrite_reverse expects an equation in X,Y",equality);
  theory_require(e.f==h.y && e.x==X && e.y==Y,"reverse guarded rewrite mismatch");
  if (e.out==e.f) return guarded;
  Theorem guard=proof_refl(h.x), out=proof_refl(h.out), result=theory_scratch_reserve(1);
  theory_require(rule_substitute1(guarded,guard,equality,out,result),"reverse guarded rewrite");
  return theory_scratch_return(mark,result);
}

PROFILE_PROOF(logic_change_guard, (Theorem guarded, Theorem equality), (guarded, equality)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = guarded_body(guarded), e = *get_thm(equality);
  theory_require(e.out == h.x && e.x == X && e.y == Y, "guard substitution mismatch");
  return theory_scratch_return(mark, proof_rewrite_arguments(guarded, equality, proof_refl(h.y)));
}

static Theorem and_part(Theorem guarded, bool second) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = guarded_body(guarded), conjunction = application(h.y, boolean.And);
  Symbol left=term(boolean.Impl,h.x,conjunction.x), right=term(boolean.Impl,h.x,conjunction.y);
  Theorem together=proof_trans(proof_equation(guarded),
    bool_implies_distributive(h.x,conjunction.x,conjunction.y));
  Theorem selected=bool_apply_implication(bool_and_projection(left,right,second),together);
  return theory_scratch_return(mark,proof_as_application(selected,boolean.Impl,h.x,
    second ? conjunction.y : conjunction.x));
}
PROFILE_PROOF(logic_and_left, (Theorem guarded), (guarded)) { return and_part(guarded, false); }
PROFILE_PROOF(logic_and_right, (Theorem guarded), (guarded)) { return and_part(guarded, true); }

PROFILE_PROOF(logic_curry, (Theorem guarded), (guarded)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = guarded_body(guarded), guard = application(h.x, boolean.And);
  Theorem result = proof_trans(proof_equation(guarded), bool_implies_curry(guard.x, guard.y, h.y));
  return theory_scratch_return(mark,
    proof_as_application(result, boolean.Impl, guard.x, term(boolean.Impl, guard.y, h.y)));
}

PROFILE_PROOF(logic_uncurry, (Theorem guarded), (guarded)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = guarded_body(guarded), inner = application(h.y, boolean.Impl);
  Theorem result = proof_trans(proof_equation(guarded), proof_symm(bool_implies_curry(h.x, inner.x, inner.y)));
  return theory_scratch_return(mark,
    proof_as_application(result, boolean.Impl, term(boolean.And, h.x, inner.x), inner.y));
}

static Theorem logic_apply_direct(Theorem implication,Theorem argument) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody p = guarded_body(implication), a = guarded_body(argument), inner = application(p.y, boolean.Impl);
  if(p.x!=a.x)theory_diagnose_terms("logic_apply: common guard",p.x,a.x);
  if(inner.x!=a.y)theory_diagnose_terms("logic_apply: antecedent",inner.x,a.y);
  theory_require(p.x == a.x && inner.x == a.y, "guarded application mismatch");
  /* C -> A gives the exact equality C && A = C. Uncurry the other
   * premise and rewrite that antecedent directly, without composing arrows. */
  Theorem meet=bool_implies_meet(argument);
  return theory_scratch_return(mark,logic_change_guard(logic_uncurry(implication),meet));
}

static Theorem guarded_application_schema(Symbol c,Symbol a,Symbol b) {
  Symbol p=term(boolean.Impl,c,term(boolean.Impl,a,b)),q=term(boolean.Impl,c,a);
  Symbol h=term(boolean.And,p,q),hc=term(boolean.And,h,c);
  Theorem condition=logic_extract(hc,c);
  Theorem function=logic_apply_direct(logic_extract(hc,p),condition);
  Theorem argument=logic_apply_direct(logic_extract(hc,q),condition);
  Theorem result=logic_curry(logic_apply_direct(function,argument));
  Symbol goal=term(boolean.Impl,c,b);
  result=bool_implies_meet(result);
  return proof_as_application(proof_trans(proof_symm(result),
    proof_equation(proof_instantiate(boolean.commutative,h,goal))),boolean.And,goal,h);
}
PROFILE_PROOF(logic_apply, (Theorem implication, Theorem argument), (implication, argument)) {
  static const ProofRecipe r={.library=true,.name="guarded implication application.v1",.arity=3,.derive=guarded_application_schema};
  if (!proof_recipe_shared(&r)) return logic_apply_direct(implication,argument);
  ScratchMark mark=theory_scratch_mark();
  ThmBody p=guarded_body(implication),a=guarded_body(argument),inner=application(p.y,boolean.Impl);
  if(p.x!=a.x)theory_diagnose_terms("logic_apply: common guard",p.x,a.x);
  if(inner.x!=a.y)theory_diagnose_terms("logic_apply: antecedent",inner.x,a.y);
  theory_require(p.x==a.x && inner.x==a.y,"guarded application mismatch");
  if (inner.x==inner.y) return argument;
  Symbol goal=term(boolean.Impl,p.x,inner.y);
  Theorem facts[]={implication,argument,proof_instantiate(boolean.identity,boolean.True,Y)};
  Symbol args[]={p.x,inner.x,inner.y};
  Theorem law=proof_recipe_apply_facts(&r,args,3,facts);
  Theorem identity=proof_instantiate(boolean.identity,goal,Y),value=proof_refl(goal),truth=proof_refl(boolean.True);
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(identity,value,truth,law,result),"apply guarded implication");
  return theory_scratch_return(mark,proof_as_application(result,boolean.Impl,p.x,inner.y));
}

PROFILE_PROOF(logic_under, (Symbol extra, Theorem guarded), (extra, guarded)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = guarded_body(guarded);
  return theory_scratch_return(mark,
    bool_implication_transitive(bool_and_projection(h.x, extra, false), guarded));
}

PROFILE_PROOF(logic_compose_under, (Theorem first, Theorem second), (first, second)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody p = guarded_body(first), q = guarded_body(second);
  ThmBody ab = application(p.y, boolean.Impl), bc = application(q.y, boolean.Impl);
  theory_require(p.x == q.x && ab.y == bc.x, "guarded composition mismatch");
  Theorem a = bool_and_projection(p.x, ab.x, true);
  Theorem b = logic_apply(logic_under(ab.x, first), a);
  Theorem c = logic_apply(logic_under(ab.x, second), b);
  return theory_scratch_return(mark, logic_curry(c));
}

static Theorem proposition_by_equality(Theorem equality, Theorem proposition) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result = proof_trans(equality, proposition);
  result = proof_trans(result, ite_rewrite(proof_symm(equality), proof_refl(boolean.True), proof_refl(boolean.False)));
  return theory_scratch_return(mark, result);
}

bool logic_proposition_available(Symbol formula) {
  if(formula<=Y) return false;
  if (formula==boolean.True || formula==boolean.False || formula==equality_axioms.Eq ||
      (sets.In && formula==sets.In) || formula==quantifiers.All || formula==quantifiers.Exists) return true;
  Theorem d=theory_node(formula).definition;
  if (!d) return false;
  ThmBody h=*get_thm(d);
  if(h.f==X || h.f==Y) return logic_proposition_available(h.f==X?h.x:h.y);
  if(h.f==conditional.RoundBool) return true;
  if (h.f==equality_axioms.Eq || (sets.In && h.f==sets.In) || h.f==quantifiers.All || h.f==quantifiers.Exists ||
      h.f==quantifiers.AllImpl || h.f==quantifiers.ExistsAnd || (sets.Subset && h.f==sets.Subset)) return true;
  if (h.f==conditional.Ite && h.y==term(boolean.Pair,boolean.True,boolean.False)) return true;
  if(h.f==conditional.Ite && theory_node(h.y).definition) {
    ThmBody branches=*get_thm(theory_node(h.y).definition);
    if(branches.f==boolean.Pair)
      return logic_proposition_available(branches.x) && logic_proposition_available(branches.y);
  }
  if (h.f!=boolean.Not && h.f!=boolean.And && h.f!=boolean.Or && h.f!=boolean.Impl &&
      !prover_library_matches(h.f,LIB_IFF) && !prover_library_matches(h.f,LIB_XOR))
    return logic_proposition_available(h.f);
  return logic_proposition_available(h.x) && (h.x==h.y || logic_proposition_available(h.y));
}

static Theorem proposition_derive(Symbol formula) {
  ScratchMark mark = theory_scratch_mark();
  if (formula == boolean.True || formula == boolean.False) {
    Theorem value = formula == boolean.True ? ite_true(boolean.True, boolean.False) : ite_false(boolean.True, boolean.False);
    return theory_scratch_return(mark, proof_symm(value));
  }
  if (formula == equality_axioms.Eq) return theory_scratch_return(mark, eq_proposition(X, Y));
  if (sets.In && formula==sets.In) return theory_scratch_return(mark, set_in_proposition(X, Y));
  if (formula == quantifiers.All) return theory_scratch_return(mark, quant_all_proposition(X));
  if (formula == quantifiers.Exists) return theory_scratch_return(mark, quant_exists_proposition(X));
  Theorem definition = theory_node(formula).definition;
  theory_require(definition != 0, "rounding an opaque formula requires an explicit theorem");
  ThmBody d = *get_thm(definition);
  Symbol rhs=term(d.f,d.x,d.y);
  if(rhs!=formula)
    return theory_scratch_return(mark,proposition_by_equality(proof_equation(definition),logic_proposition(rhs)));
  if(d.f==conditional.RoundBool)
    return theory_scratch_return(mark,proposition_by_equality(ite_round_definition(d.x),
      proof_symm(ite_round_idempotent(d.x))));
  if (d.f == equality_axioms.Eq) return theory_scratch_return(mark, eq_proposition(d.x, d.y));
  if (sets.In && d.f==sets.In) return theory_scratch_return(mark, set_in_proposition(d.x, d.y));
  if (d.f == quantifiers.All) return theory_scratch_return(mark, quant_all_proposition(d.x));
  if (d.f == quantifiers.Exists) return theory_scratch_return(mark, quant_exists_proposition(d.x));
  if (d.f == quantifiers.AllImpl || d.f == quantifiers.ExistsAnd) {
    Theorem unfolded = d.f == quantifiers.AllImpl ? quant_all_implies_definition(d.x, d.y)
                                                 : quant_exists_and_definition(d.x, d.y);
    Symbol next = get_thm(unfolded)->f;
    return theory_scratch_return(mark, proposition_by_equality(unfolded, logic_proposition(next)));
  }
  if (sets.Subset && d.f==sets.Subset) {
    Theorem unfolded = set_powerset_membership(d.x, d.y);
    return theory_scratch_return(mark,
      proposition_by_equality(unfolded, set_in_proposition(d.x, set_powerset(d.y))));
  }
  if (d.f == conditional.Ite && d.y == term(boolean.Pair, boolean.True, boolean.False))
    return theory_scratch_return(mark, proof_symm(ite_round_idempotent(d.x)));
  if(d.f==conditional.Ite && theory_node(d.y).definition) {
    ThmBody branches=*get_thm(theory_node(d.y).definition);
    if(branches.f==boolean.Pair) {
      Symbol values=term(boolean.Pair,boolean.True,boolean.False);
      Theorem round=proof_congruence(conditional.Ite,proof_refl(formula),proof_symm(ite_diagonal(d.x,values)));
      round=proof_trans(round,ite_congruence(conditional.Ite,d.x,branches.x,branches.y,values,values));
      Theorem result=ite_rewrite(proof_refl(d.x),logic_proposition(branches.x),logic_proposition(branches.y));
      return theory_scratch_return(mark,proof_trans(result,proof_symm(round)));
    }
  }
  if (!(d.f == boolean.Not || d.f == boolean.And || d.f == boolean.Or ||
        d.f == boolean.Impl || prover_library_matches(d.f, LIB_IFF) || prover_library_matches(d.f, LIB_XOR))) {
    theory_require(logic_proposition_available(d.f),"unrecognized proposition shape");
    Symbol branches=term(boolean.Pair,boolean.True,boolean.False);
    Theorem law=proof_as_application(logic_proposition(d.f),conditional.Ite,d.f,branches);
    Theorem app=proof_app(d.f,d.x,d.y),values=proof_substitute(branches,d.x,d.y),t=theory_scratch_reserve(1);
    theory_require(rule_substitute1(law,app,values,app,t),"defined predicate roundedness");
    return theory_scratch_return(mark,proof_equation(t));
  }
  Theorem first = logic_proposition(d.x), second = d.x == d.y ? first : logic_proposition(d.y);
  Theorem result = proof_congruence(d.f, first, second);
  return theory_scratch_return(mark, proof_trans(result, proof_symm(ite_round_boolean(d.f, d.x, d.y))));
}
PROFILE_PROOF(logic_proposition, (Symbol formula), (formula)) {
  ProofCacheKey key={PROOF_CACHE_PROPOSITION,formula,0,0};
  uint64_t started=proof_cache_stats().requests;
  Theorem t=proof_cache_get(key);
  if(!t) {t=proposition_derive(formula);proof_cache_put(key,t,started);}
  return t;
}

PROFILE_PROOF(logic_round_result, (Theorem equality), (equality)) {
  ScratchMark mark = theory_scratch_mark();
  Symbol result = get_thm(equality)->f;
  Theorem rounded = ite_rewrite(equality, proof_refl(boolean.True), proof_refl(boolean.False));
  return theory_scratch_return(mark, proof_trans(rounded, proof_symm(logic_proposition(result))));
}

static Theorem rounded_equivalence_derive(const Symbol *v) {
  ScratchMark mark=theory_scratch_mark();
  Symbol a=v[0],b=v[1],ra=ite_round(a),rb=ite_round(b);
  Symbol premise=term(boolean.And,term(boolean.Impl,ra,rb),term(boolean.Impl,rb,ra));
  Symbol iff=term(prover_iff(),ra,rb);
  Symbol atoms[]={ra,rb};
  Theorem truth=boolean_tautology(term(boolean.Impl,premise,iff),2,atoms);
  truth=proof_as_application(truth,boolean.Impl,premise,iff);
  Theorem eq=proof_trans(eq_round_iff(a,b),ite_round_boolean(prover_iff(),a,b));
  truth=proof_rewrite_arguments(truth,proof_refl(premise),proof_symm(eq));
  return theory_scratch_return(mark,truth);
}
Theorem logic_equivalence(Theorem forward, Theorem backward) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody f=guarded_body(forward),b=guarded_body(backward);
  ThmBody p=application(f.y,boolean.Impl),q=application(b.y,boolean.Impl);
  if(f.x!=b.x)theory_diagnose_terms("equivalence guards",f.x,b.x);
  if(p.x!=q.y)theory_diagnose_terms("equivalence left endpoints",p.x,q.y);
  if(p.y!=q.x)theory_diagnose_terms("equivalence right endpoints",p.y,q.x);
  theory_require(f.x==b.x && p.x==q.y && p.y==q.x,"guarded equivalence directions");
  Symbol a=p.x,c=p.y;
  const Symbol args[]={a,c};
  Theorem law=rounded_equivalence_derive(args);
  Theorem ar=proof_symm(logic_proposition(a)),cr=proof_symm(logic_proposition(c));
  Theorem premise=proof_congruence(boolean.And,proof_congruence(boolean.Impl,ar,cr),proof_congruence(boolean.Impl,cr,ar));
  law=proof_rewrite_arguments(law,premise,proof_congruence(equality_axioms.Eq,ar,cr));
  return theory_scratch_return(mark,bool_implication_transitive(bool_implications_conjoin(forward,backward),law));
}

static bool contains_conjunct(Symbol guard, Symbol wanted) {
  if (guard == wanted) return true;
  if (guard == boolean.And) return contains_conjunct(X, wanted) || contains_conjunct(Y, wanted);
  Theorem d = theory_node(guard).definition;
  if (!d) return false;
  ThmBody h = *get_thm(d);
  return h.f == boolean.And && (contains_conjunct(h.x, wanted) || contains_conjunct(h.y, wanted));
}

/* Keep the whole extraction path as guard && claim = guard. Only the
 * public boundary converts it back to an implication. */
static Theorem extract_meet(Symbol guard, Symbol wanted);
static Theorem extract_meet_uncached(Symbol guard, Symbol wanted) {
  ScratchMark mark=theory_scratch_mark();
  if (guard==wanted) return bool_and_idempotent(guard);
  ThmBody h=application(guard,boolean.And);
  bool right=!contains_conjunct(h.x,wanted);
  Symbol first=right ? h.x : h.y, second=right ? h.y : h.x;
  Theorem result=proof_equation(proof_instantiate3(boolean.associative,first,second,wanted));
  if (!right) result=proof_trans(proof_congruence(boolean.And,
    proof_equation(proof_instantiate(boolean.commutative,h.x,h.y)),proof_refl(wanted)),result);
  result=proof_trans(result,proof_congruence(boolean.And,proof_refl(first),extract_meet(second,wanted)));
  if (!right) result=proof_trans(result,proof_equation(proof_instantiate(boolean.commutative,h.y,h.x)));
  return theory_scratch_return(mark,result);
}

static Theorem extract_meet(Symbol guard, Symbol wanted) {
  if (guard==wanted) return bool_and_idempotent(guard);
  ProofCacheKey key={PROOF_CACHE_EXTRACT_MEET,guard,wanted,0};
  uint64_t started=proof_cache_stats().requests;
  Theorem result=proof_cache_get(key);
  if (result) return result;
  result=extract_meet_uncached(guard,wanted);
  proof_cache_put(key,result,started);
  return result;
}

PROFILE_PROOF(logic_extract, (Symbol guard, Symbol conjunct), (guard, conjunct)) {
  ScratchMark mark=theory_scratch_mark();
  if(!contains_conjunct(guard,conjunct)) {
    theory_diagnose_terms("logic_extract: requested conjunct and actual guard",conjunct,guard);
    theory_require(false,"requested assumption is not in the explicit guard");
  }
  if (guard==conjunct) return logic_assume(guard);
  ThmBody h=application(guard,boolean.And);
  if (conjunct==h.x || conjunct==h.y)
    return theory_scratch_return(mark,bool_and_projection(h.x,h.y,conjunct!=h.x));
  return theory_scratch_return(mark,bool_implies_intro(guard,conjunct,extract_meet(guard,conjunct)));
}

static Theorem conjunction_child(Symbol pair,Symbol g,bool right,bool implication) {
  Symbol a=unary(boolean.P0,pair),b=unary(boolean.P1,pair);
  Symbol parent=term(boolean.And,g,term(boolean.And,a,b)),child=right?b:a;
  Theorem projected=logic_extract(parent,child);
  if (implication) return projected;
  return proof_as_application(proof_symm(bool_implies_meet(projected)),boolean.And,parent,child);
}
static Theorem conjunction_left_meet(Symbol p,Symbol g,Symbol unused) { (void)unused;return conjunction_child(p,g,false,false); }
static Theorem conjunction_right_meet(Symbol p,Symbol g,Symbol unused) { (void)unused;return conjunction_child(p,g,true,false); }
static Theorem conjunction_left_implication(Symbol p,Symbol g,Symbol unused) { (void)unused;return conjunction_child(p,g,false,true); }
static Theorem conjunction_right_implication(Symbol p,Symbol g,Symbol unused) { (void)unused;return conjunction_child(p,g,true,true); }
LogicConjunctionSplit logic_prepare_conjunction_split(Symbol guard) {
  static const ProofRecipe recipes[]={
    {.name="guarded conjunction left containment.v2",.arity=2,.derive=conjunction_left_meet},
    {.name="guarded conjunction right containment.v2",.arity=2,.derive=conjunction_right_meet},
    {.name="guarded conjunction left implication.v2",.arity=2,.derive=conjunction_left_implication},
    {.name="guarded conjunction right implication.v2",.arity=2,.derive=conjunction_right_implication}};
  LogicConjunctionSplit rules={.guard=guard,.truth=proof_app(boolean.True,guard,guard)};
  for (unsigned side=0;side<2;++side) {
    rules.containment[side]=proof_recipe_template(recipes+side);
    rules.implication[side]=proof_recipe_template(recipes+side+2);
  }
  rules.outer=theory_node(get_thm(rules.containment[0])->out).definition;
  rules.inner=theory_node(get_thm(rules.outer)->y).definition;
  return rules;
}
static Theorem conjunction_substitute(Theorem law,Theorem a,Theorem b,Theorem out) {
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(law,a,b,out,result),"guarded conjunction substitution");return result;
}
void logic_conjunction_split(const LogicConjunctionSplit *rules,Theorem containment,
                             unsigned selected,unsigned implications,Theorem children[2]) {
  theory_require(selected && !(selected&~3u) && !(implications&~selected),"conjunction split selection");
  ScratchMark mark=theory_scratch_mark();ThmBody h=*get_thm(containment);
  theory_require(h.f==boolean.And && h.out==h.x && h.x==rules->guard,"conjunction containment");
  ThmBody node=application(h.y,boolean.And);
  Theorem definition=h.y==boolean.And?proof_refl(boolean.And):theory_node(h.y).definition;
  /* Keep the guard in Y: True=True(G,G) is prepared once per traversal.
   * The changing pair contains only the two children. */
  Symbol pair=term(boolean.Pair,node.x,node.y);
  Theorem x=proof_app(X,pair,h.x),g=proof_app(Y,pair,h.x);
  Theorem first=pair==boolean.Pair?boolean.pair1:proof_app(boolean.P0,pair,pair);
  Theorem second=pair==boolean.Pair?boolean.pair2:proof_app(boolean.P1,pair,pair);
  Theorem a=conjunction_substitute(boolean.p0_unary,x,x,first);
  Theorem b=conjunction_substitute(boolean.p1_unary,x,x,second);
  Theorem inner=conjunction_substitute(rules->inner,a,b,definition);
  Theorem outer=conjunction_substitute(rules->outer,g,inner,containment);
  Theorem truth=implications?conjunction_substitute(boolean.true_constant+1,g,g,rules->truth):0,results[2];size_t count=0;
  for (unsigned side=0;side<2;++side) if (selected&(1u<<side)) {
    bool implication=(implications&(1u<<side))!=0;
    Theorem law=implication?rules->implication[side]:rules->containment[side];
    Theorem result=theory_scratch_reserve(1);
    theory_require(rule_substitute1(law,outer,side?b:a,implication?truth:outer,result),"guarded conjunction child");
    results[count++]=result;
  }
  theory_scratch_return_many(mark,count,results);count=0;
  for (unsigned side=0;side<2;++side) children[side]=(selected&(1u<<side))?results[count++]:0;
}

PROFILE_PROOF(logic_weaken, (Symbol guard, Theorem guarded), (guard, guarded)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = guarded_body(guarded);
  theory_require(contains_conjunct(guard,h.x),"weakened guard must contain the original guard");
  if (guard==h.x) return guarded;
  Theorem left=extract_meet(guard,h.x), right=bool_implies_meet(guarded);
  Theorem meet=proof_congruence(boolean.And,proof_symm(left),proof_refl(h.y));
  meet=proof_trans(meet,proof_equation(proof_instantiate3(boolean.associative,guard,h.x,h.y)));
  meet=proof_trans(meet,proof_congruence(boolean.And,proof_refl(guard),right));
  meet=proof_trans(meet,left);
  return theory_scratch_return(mark,bool_implies_intro(guard,h.y,meet));
}

PROFILE_PROOF(logic_or_intro, (Theorem guarded, Symbol other, bool right), (guarded, other, right)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = guarded_body(guarded);
  Theorem law = right ? bool_or_intro(other,h.y,true) : bool_or_intro(h.y,other,false);
  return theory_scratch_return(mark, bool_implication_transitive(guarded, law));
}

PROFILE_PROOF(logic_or_cases, (Theorem disjunction, Theorem first_case, Theorem second_case), (disjunction, first_case, second_case)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = guarded_body(disjunction), a = guarded_body(first_case), b = guarded_body(second_case);
  ThmBody alternatives = application(h.y, boolean.Or);
  Symbol first_guard=term(boolean.And,h.x,alternatives.x);
  Symbol second_guard=term(boolean.And,h.x,alternatives.y);
  if(a.x!=first_guard)theory_diagnose_terms("disjunction cases: first guard",first_guard,a.x);
  if(b.x!=second_guard)theory_diagnose_terms("disjunction cases: second guard",second_guard,b.x);
  if(a.y!=b.y)theory_diagnose_terms("disjunction cases: common conclusion",a.y,b.y);
  theory_require(a.x == first_guard && b.x == second_guard && a.y == b.y,
                 "disjunction cases must preserve their exact guards and common conclusion");
  Theorem together = bool_implications_conjoin(disjunction,
    bool_implications_conjoin(logic_curry(first_case), logic_curry(second_case)));
  Theorem law = bool_or_eliminate(alternatives.x, alternatives.y, a.y);
  return theory_scratch_return(mark, bool_implication_transitive(together, law));
}

PROFILE_PROOF(logic_eq_symmetry, (Theorem guarded), (guarded)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h = guarded_body(guarded), eq = application(h.y, equality_axioms.Eq);
  return theory_scratch_return(mark, logic_rewrite(guarded, eq_symmetric_values(eq.x, eq.y)));
}

PROFILE_PROOF(logic_eq_argument, (Symbol op, Theorem equality, Symbol fixed, bool second), (op,equality,fixed,second)) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=guarded_body(equality), e=application(h.y,equality_axioms.Eq);
  Theorem law=second ? eq_right_congruence(op,e.x,e.y,fixed) : eq_pointwise_congruence(op,e.x,e.y,fixed);
  return theory_scratch_return(mark,bool_implication_transitive(equality,law));
}

PROFILE_PROOF(logic_eq_congruence, (Symbol op, Theorem first, Theorem second), (op, first, second)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody p = guarded_body(first), q = guarded_body(second);
  ThmBody a = application(p.y, equality_axioms.Eq), b = application(q.y, equality_axioms.Eq);
  theory_require(p.x == q.x, "conditional congruence guards must agree");
  if (op == X || op == Y) return theory_scratch_return(mark, op == X ? first : second);
  if (theory_node(op).constant)
    return theory_scratch_return(mark, logic_from_truth(p.x, proof_equation(eq_reflexive(op))));
  /* A reflexive argument does not need the two-argument congruence law. */
  if (theory_node(op).unary || b.x==b.y)
    return theory_scratch_return(mark,logic_eq_argument(op,first,b.x,false));
  if (a.x==a.y)
    return theory_scratch_return(mark,logic_eq_argument(op,second,a.x,true));
  return theory_scratch_return(mark,bool_implication_transitive(
    bool_implications_conjoin(first,second),eq_binary_congruence(op,a.x,a.y,b.x,b.y)));
}

PROFILE_PROOF(logic_eq_rewrite, (Theorem statement, Theorem equality), (statement, equality)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody h=guarded_body(equality), e=application(h.y,equality_axioms.Eq);
  return theory_scratch_return(mark,logic_apply(
    bool_implication_transitive(equality,eq_implies(e.x,e.y)),statement));
}

PROFILE_PROOF(logic_contradiction, (Theorem positive, Theorem negative, Symbol conclusion), (positive, negative, conclusion)) {
  ScratchMark mark = theory_scratch_mark();
  ThmBody p = guarded_body(positive), n = guarded_body(negative);
  Symbol opposite = unary(boolean.Not, p.y);
  if (p.x != n.x)
    theory_diagnose_terms("logic_contradiction: common guard", p.x, n.x);
  if (n.y != opposite)
    theory_diagnose_terms("logic_contradiction: complementary claim", opposite, n.y);
  theory_require(p.x == n.x && n.y == opposite, "contradiction must have complementary claims");
  Theorem both = bool_implications_conjoin(positive, negative);
  return theory_scratch_return(mark,
    bool_implication_transitive(both,bool_contradiction(p.y,conclusion)));
}

/* (c -> p) && (c -> !p) = !c. Close a refutation directly, rather than
 * constructing c -> false by a general implication-composition rule. */
RECIPE2_AS(logic_refutation_equation, false) {
  ScratchMark mark=theory_scratch_mark();
  Symbol na=unary(boolean.Not,a),nb=unary(boolean.Not,b);
  Theorem t=proof_congruence(boolean.And,proof_expand(boolean.Impl,a,b),proof_expand(boolean.Impl,a,nb));
  t=proof_trans(t,proof_symm(bool_or_distributive(na,b,nb)));
  Theorem complement=proof_equation_symm(proof_instantiate(boolean.complement,b,Y));
  t=proof_trans(t,proof_congruence(boolean.Or,proof_refl(na),complement));
  t=proof_trans(t,bool_or_false(na));
  return theory_scratch_return(mark,proof_as_application(proof_symm(t),boolean.And,
    term(boolean.Impl,a,b),term(boolean.Impl,a,nb)));
}
PROFILE_PROOF(logic_refute, (Theorem positive, Theorem negative), (positive,negative)) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody p=guarded_body(positive),n=guarded_body(negative);
  theory_require(p.x==n.x && n.y==unary(boolean.Not,p.y),"refutation must have complementary claims");
  Theorem law=logic_refutation_equation(p.x,p.y);
  Theorem first=proof_equation(positive),second=proof_equation(negative);
  Theorem truth=proof_instantiate(boolean.identity,boolean.True,Y),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(law,first,second,truth,result),"close complementary implications");
  return theory_scratch_return(mark,result);
}

/* H = (C -> eq(A,B)) && (C -> eq(B,D)), Q = C -> eq(A,D).
 * Store H = Q && H. Instantiation consumes the two proved implications
 * directly: H becomes True and Q && True becomes Q. This avoids building
 * an intermediate conjunction of equalities and chaining implications at
 * every use. C need not be rounded. */
static Theorem equality_chain_schema(const Symbol *args) {
  Symbol c=args[0],a=args[1],b=args[2],d=args[3];
  Symbol ab=term(boolean.Impl,c,eq_value(a,b)),bd=term(boolean.Impl,c,eq_value(b,d));
  Symbol premises=term(boolean.And,ab,bd),guard=term(boolean.And,premises,c);
  Theorem condition=logic_extract(guard,c);
  Theorem first=logic_apply(logic_extract(guard,ab),condition);
  Theorem second=logic_apply(logic_extract(guard,bd),condition);
  Theorem result=bool_implication_transitive(bool_implications_conjoin(first,second),eq_transitivity(a,b,d));
  result=proof_trans(proof_equation(result),bool_implies_curry(premises,c,eq_value(a,d)));
  Symbol goal=term(boolean.Impl,c,eq_value(a,d));
  result=bool_implies_meet(proof_as_application(result,boolean.Impl,premises,goal));
  result=proof_trans(proof_symm(result),proof_equation(proof_instantiate(boolean.commutative,premises,goal)));
  return result;
}
static Theorem or_bound_split_derive(Symbol a,Symbol b,Symbol p){
  Symbol ab=term(boolean.Or,a,b),total=term(boolean.Or,ab,p);
  Symbol whole=eq_value(total,p),parts=term(boolean.And,eq_value(term(boolean.Or,a,p),p),eq_value(term(boolean.Or,b,p),p));
  Symbol atoms[]={a,b,p},items[]={a,b};Theorem children[2],given=logic_assume(whole);
  for(unsigned i=0;i<2;++i){
    Theorem expanded=logic_eq_argument(boolean.Or,logic_eq_symmetry(given),items[i],true);
    Theorem absorb=boolean_equation(term(boolean.Or,items[i],total),total,3,atoms);
    expanded=logic_eq_transitive(expanded,logic_from_truth(whole,proof_equation(eq_introduce(absorb))));
    children[i]=logic_eq_transitive(expanded,given);
  }
  Theorem forward=bool_implications_conjoin(children[0],children[1]);
  Theorem regroup=boolean_equation(total,term(boolean.Or,b,term(boolean.Or,a,p)),3,atoms);
  Theorem backward=logic_from_truth(parts,proof_equation(eq_introduce(regroup)));
  backward=logic_eq_transitive(backward,logic_eq_argument(boolean.Or,logic_and_left(logic_assume(parts)),b,true));
  backward=logic_eq_transitive(backward,logic_and_right(logic_assume(parts)));
  Theorem equality=logic_equivalence(logic_from_truth(boolean.True,proof_equation(forward)),logic_from_truth(boolean.True,proof_equation(backward)));
  return eq_eliminate(proof_as_application(proof_equation(logic_close(equality)),equality_axioms.Eq,whole,parts));
}
Theorem logic_or_bound_split(Symbol a,Symbol b,Symbol p){
  static const ProofRecipe recipe={.library=true,.name="Boolean join upper bound.v1",.arity=3,.equation=true,.derive=or_bound_split_derive};
  return proof_recipe_apply(&recipe,a,b,p);
}
Theorem logic_eq_transitive(Theorem first, Theorem second) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody f=guarded_body(first),s=guarded_body(second);
  ThmBody a=application(f.y,equality_axioms.Eq),b=application(s.y,equality_axioms.Eq);
  if(f.x!=s.x)theory_diagnose_terms("equality chain: common guard",f.x,s.x);
  if(a.y!=b.x)theory_diagnose_terms("equality chain: joining endpoints",a.y,b.x);
  theory_require(f.x==s.x && a.y==b.x,"guarded equality transitivity");
  if (a.x==a.y) return second;
  if (b.x==b.y) return first;
  static const ProofRecipe recipe={.library=true,.name="guarded equality chain.v1",.arity=4,.equation=true,.derive_many=equality_chain_schema};
  if (!proof_recipe_shared(&recipe))
    return theory_scratch_return(mark,bool_implication_transitive(
      bool_implications_conjoin(first,second),eq_transitivity(a.x,a.y,b.y)));
  Symbol goal=term(boolean.Impl,f.x,eq_value(a.x,b.y));
  Theorem facts[]={first,second,proof_instantiate(boolean.identity,boolean.True,Y),proof_instantiate(boolean.identity,goal,Y)};
  Symbol args[]={f.x,a.x,a.y,b.y};
  Theorem result=proof_recipe_apply_facts(&recipe,args,4,facts);
  return theory_scratch_return(mark,proof_as_application(result,boolean.Impl,f.x,eq_value(a.x,b.y)));
}
