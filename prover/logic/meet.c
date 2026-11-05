#include "prover/logic/meet.h"
#include "prover/core/recipes.h"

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
