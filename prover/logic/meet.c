#include "prover/logic/meet.h"
#include "prover/core/recipes.h"
#include "prover/logic/boolean-prover.h"

static ThmBody order(Theorem t) {
  ThmBody h=*get_thm(t);
  theory_require(h.f==boolean.And && h.out==h.x,"expected A=And(A,B)");
  return h;
}
Theorem meet_from_implication(Theorem implication) {
  ScratchMark mark=theory_scratch_mark(); ThmBody h=*get_thm(implication);
  theory_require(h.out==boolean.True && h.f==boolean.Impl,"expected an implication");
  Theorem t=proof_symm(bool_implies_meet(implication));
  return theory_scratch_return(mark,proof_as_application(t,boolean.And,h.x,h.y));
}
Theorem meet_from_truth(Symbol guard,Theorem truth) {
  ScratchMark mark=theory_scratch_mark(); ThmBody h=*get_thm(truth);
  theory_require(h.out==boolean.True && h.x==X && h.y==Y,"expected True=B(X,Y)");
  Theorem identity=proof_instantiate(boolean.identity,guard,Y);
  return theory_scratch_return(mark,proof_rewrite_arguments(identity,proof_refl(guard),truth));
}
static Theorem projection_left(Symbol a,Symbol b,Symbol unused) {
  (void)unused; return meet_from_implication(bool_and_projection(a,b,false));
}
static Theorem projection_right(Symbol a,Symbol b,Symbol unused) {
  (void)unused; return meet_from_implication(bool_and_projection(a,b,true));
}
Theorem meet_projection(Symbol a,Symbol b,bool second) {
  static const ProofRecipe left={.name="meet projection left",.arity=2,.derive=projection_left};
  static const ProofRecipe right={.name="meet projection right",.arity=2,.derive=projection_right};
  return proof_recipe_apply(second ? &right : &left,a,b,Y);
}
static Theorem chain_law(Symbol a,Symbol b,Symbol c) {
  ScratchMark mark=theory_scratch_mark();
  Theorem law=proof_equation_symm(proof_instantiate3(boolean.associative,a,b,c));
  return theory_scratch_return(mark,proof_as_application(law,boolean.And,term(boolean.And,a,b),c));
}
static Theorem conjoin_law(Symbol a,Symbol b,Symbol c) {
  return proof_instantiate3(boolean.associative,a,b,c);
}
Theorem meet_chain(Theorem ab,Theorem bc) {
  ThmBody p=order(ab),q=order(bc);
  theory_require(p.y==q.x,"order chain needs matching middle value");
  static const ProofRecipe recipe={.name="meet chain with premises",.arity=3,.derive=chain_law};
  Symbol args[]={p.x,p.y,q.y}; Theorem facts[]={ab,bc};
  return proof_recipe_apply_facts(&recipe,args,2,facts);
}
Theorem meet_conjoin(Theorem ab,Theorem ac) {
  ThmBody p=order(ab),q=order(ac);
  theory_require(p.x==q.x,"conjoined order proofs need the same guard");
  /* When B is the guard itself, the supplied A=And(A,C) premise would
   * normalize the requested target B&C to A inside the recipe. Preserve
   * that target explicitly instead of returning A<=A. */
  if(p.y==p.x)return meet_rewrite(ab,proof_equation(ac));
  static const ProofRecipe recipe={.name="meet conjunction with premises",.arity=3,.derive=conjoin_law};
  Symbol args[]={p.x,p.y,q.y}; Theorem facts[]={ab,ac};
  return proof_recipe_apply_facts(&recipe,args,2,facts);
}
Theorem meet_rewrite(Theorem ab,Theorem equality) {
  ScratchMark mark=theory_scratch_mark(); ThmBody p=order(ab),e=*get_thm(equality);
  theory_require(e.out==p.y && e.x==X && e.y==Y,"order rewrite mismatch");
  return theory_scratch_return(mark,proof_rewrite_arguments(ab,proof_refl(p.x),equality));
}
static Theorem negate_false(Theorem equality) {
  ScratchMark mark=theory_scratch_mark();
  return theory_scratch_return(mark,proof_symm(proof_congruence(boolean.Not,equality,equality)));
}
/* True=!((a&b)&!b). Its argument reduces directly to the guard when
 * instantiated with the two complementary order premises. */
static Theorem refute_law(Symbol a,Symbol b,Symbol unused) {
  (void)unused; ScratchMark mark=theory_scratch_mark(); Symbol nb=unary(boolean.Not,b);
  Theorem t=proof_equation(proof_instantiate3(boolean.associative,a,b,nb));
  Theorem complement=proof_equation_symm(proof_instantiate(boolean.complement,b,Y));
  t=proof_trans(t,proof_congruence(boolean.And,proof_refl(a),complement));
  t=proof_trans(t,bool_and_false(a));
  Symbol impossible=get_thm(t)->out;
  return theory_scratch_return(mark,proof_as_application(negate_false(t),boolean.Not,impossible,impossible));
}
Theorem meet_refute(Theorem positive,Theorem negative) {
  ScratchMark mark=theory_scratch_mark(); ThmBody p=order(positive),q=order(negative);
  theory_require(p.x==q.x && q.y==unary(boolean.Not,p.y),"order refutation needs complementary claims");
  static const ProofRecipe recipe={.name="meet refutation",.arity=2,.derive=refute_law};
  Symbol args[]={p.x,p.y}; Theorem facts[]={positive,negative};
  Theorem result=proof_recipe_apply_facts(&recipe,args,2,facts);
  return theory_scratch_return(mark,proof_equation(result));
}
Theorem meet_refute_false(Theorem afalse) {
  ScratchMark mark=theory_scratch_mark(); ThmBody p=order(afalse);
  theory_require(p.y==boolean.False,"expected order proof of False");
  return theory_scratch_return(mark,negate_false(proof_trans(proof_equation(afalse),bool_and_false(p.x))));
}

static Theorem associative(Symbol a, Symbol b, Symbol c) {
  return proof_equation(proof_instantiate3(boolean.associative, a, b, c));
}

/* (a & b) & b = a & b, and (a & b) & a = a & b. */
static Theorem absorb(Symbol a, Symbol b, bool right) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result;
  if (right) {
    result = associative(a, b, b);
    result = proof_trans(result, proof_congruence(boolean.And, proof_refl(a), bool_and_idempotent(b)));
  } else {
    result = associative(a, b, a);
    Theorem commute = proof_equation(proof_instantiate(boolean.commutative, b, a));
    result = proof_trans(result, proof_congruence(boolean.And, proof_refl(a), commute));
    result = proof_trans(result, proof_symm(associative(a, a, b)));
    result = proof_trans(result, proof_congruence(boolean.And, bool_and_idempotent(a), proof_refl(b)));
  }
  return theory_scratch_return(mark, result);
}

/* Package the entire descent equality, independent of the CNF or clauses:
 * d = c & (a & b) implies the unconditional identity d = d & a (or d & b).
 * No implication is represented in the proof; d is just an abbreviation. */
static Theorem descend_derive(Symbol c, Symbol a, Symbol b, bool right) {
  ScratchMark mark = theory_scratch_mark();
  Symbol ab = term(boolean.And, a, b), d = term(boolean.And, c, ab), child = right ? b : a;
  Theorem result = associative(c, ab, child);
  result = proof_trans(result, proof_congruence(boolean.And, proof_refl(c), absorb(a, b, right)));
  result = proof_as_application(proof_symm(result), boolean.And, d, child);
  return theory_scratch_return(mark, result);
}
static Theorem descend_left(Symbol pair, Symbol b, Symbol unused) {
  (void)unused;
  Symbol c=unary(boolean.P0,pair),a=unary(boolean.P1,pair);
  return descend_derive(c,a,b,false);
}
static Theorem descend_right(Symbol pair, Symbol b, Symbol unused) {
  (void)unused;
  Symbol c=unary(boolean.P0,pair),a=unary(boolean.P1,pair);
  return descend_derive(c,a,b,true);
}
MeetDescent meet_prepare_descent(void) {
  static const ProofRecipe left={"SAT conjunction descent left",.arity=2,.derive=descend_left};
  static const ProofRecipe right={"SAT conjunction descent right",.arity=2,.derive=descend_right};
  MeetDescent d;
  d.left=proof_recipe_template(&left);
  d.right=proof_recipe_template(&right);
  ThmBody l=*get_thm(d.left),r=*get_thm(d.right);
  theory_require(l.out==r.out && l.x==l.out && r.x==r.out &&
    l.f==boolean.And && r.f==boolean.And && l.y==boolean.P1 && r.y==Y,
    "paired conjunction descent schemas");
  d.outer=theory_node(l.out).definition;
  d.inner=theory_node(get_thm(d.outer)->y).definition;
  return d;
}
static Theorem substitute(Theorem definition,Theorem a,Theorem b,Theorem out) {
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition,a,b,out,result),"conjunction descent substitution");
  return result;
}
/* Instantiate both schemas at (pair(cnf,A),B), sharing all their premises.
 * Only the last SUB1 differs: cnf=And(cnf,A) versus cnf=And(cnf,B). */
static Theorem descend(const MeetDescent *d,Theorem parent,Theorem definition,unsigned children) {
  Theorem results=theory_scratch_reserve(children==3 ? 2 : 1);
  ScratchMark mark=theory_scratch_mark();
  ThmBody node=*get_thm(definition);
  Symbol cnf=get_thm(parent)->out,pair=term(boolean.Pair,cnf,node.x);
  Theorem x=proof_app(X,pair,node.y),y=proof_app(Y,pair,node.y);
  Theorem first=pair==boolean.Pair ? boolean.pair1 : proof_app(boolean.P0,pair,pair);
  Theorem second=pair==boolean.Pair ? boolean.pair2 : proof_app(boolean.P1,pair,pair);
  Theorem c=substitute(boolean.p0_unary,x,x,first);
  Theorem a=substitute(boolean.p1_unary,x,x,second),b=y;
  Theorem inner=substitute(d->inner,a,b,definition);
  Theorem outer=substitute(d->outer,c,inner,parent);
  if (children&1) theory_require(rule_substitute1(d->left,outer,a,outer,results),"left conjunction child");
  if (children&2) theory_require(rule_substitute1(d->right,outer,b,outer,results+(children==3)),"right conjunction child");
  theory_scratch_reset(mark);
  return results;
}
Theorem meet_descend_both(const MeetDescent *d,Theorem parent,Theorem definition) { return descend(d,parent,definition,3); }
Theorem meet_descend_one(const MeetDescent *d,Theorem parent,Theorem definition,bool second) { return descend(d,parent,definition,second ? 2 : 1); }

/* Boolean proof abstraction/application, for formula-valued proof arguments.
 * Clause refutations use the cheaper signed-tree rules instead. These
 * templates consume meet premises directly without converting judgments. */
static Theorem apply_derive(Symbol m,Symbol a,Symbol b) {
  Symbol implication=term(boolean.Impl,a,b);
  Symbol selected=term(boolean.And,term(boolean.And,m,implication),a);
  Symbol atoms[]={m,a,b};
  Theorem eq=boolean_equation(selected,term(boolean.And,selected,b),3,atoms);
  return proof_as_application(eq,boolean.And,selected,b);
}
Theorem meet_apply(Theorem implication,Theorem argument) {
  ThmBody p=order(implication),q=order(argument);
  Theorem d=theory_node(p.y).definition;
  theory_require(d && get_thm(d)->f==boolean.Impl,"meet implication application");
  ThmBody h=*get_thm(d);theory_require(p.x==q.x && h.x==q.y,"meet application premise");
  static const ProofRecipe recipe={.name="meet implication apply.v1",.arity=3,.derive=apply_derive};
  Symbol args[]={p.x,h.x,h.y};Theorem facts[]={implication,argument};
  return proof_recipe_apply_facts(&recipe,args,2,facts);
}
static Theorem curry_derive(Symbol m,Symbol a,Symbol b) {
  Symbol ma=term(boolean.And,m,a);
  Symbol left=term(boolean.And,m,term(boolean.Impl,a,b));
  Symbol right=term(boolean.Or,term(boolean.And,m,unary(boolean.Not,a)),term(boolean.And,ma,b));
  Symbol atoms[]={m,a,b};return boolean_equation(left,right,3,atoms);
}
static Theorem partition_derive(Symbol m,Symbol a,Symbol unused) {
  (void)unused;Symbol atoms[]={m,a};
  return boolean_equation(term(boolean.Or,term(boolean.And,m,unary(boolean.Not,a)),term(boolean.And,m,a)),m,2,atoms);
}
Theorem meet_curry(Symbol m,Symbol a,Theorem body) {
  ThmBody h=order(body);theory_require(h.x==term(boolean.And,m,a),"meet abstraction guard");
  static const ProofRecipe recipe={.name="meet implication curry.v1",.arity=3,.equation=true,.derive=curry_derive};
  /* Use the same formal m/a packing as curry: the two-variable expression
   * And(X,Not(Y)) can itself be a registered signed constructor. */
  static const ProofRecipe partition={.name="meet partition.v1",.arity=3,.equation=true,.derive=partition_derive};
  Symbol args[]={m,a,h.y};Theorem left=proof_recipe_apply_facts(&recipe,args,1,&body);
  Theorem right=proof_recipe_apply(&partition,m,a,Y);
  return proof_as_application(proof_symm(proof_trans(left,right)),boolean.And,m,term(boolean.Impl,a,h.y));
}
