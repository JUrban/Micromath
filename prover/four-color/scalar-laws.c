#include <string.h>
#include "structural-laws.h"
#include "internal.h"
#include "definitions/four-color/structure.h"
#include "definitions/four-color/replacements.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/basic.h"
#include "prover/sets/theorems.h"
#include "prover/core/lemma-store.h"

/* Scalar replay keeps its original exact equations. These proofs only
 * specialize ordinal/Boolean facts; they never inspect a concrete numeral. */
bool four_color_scalar_law_available(const char *name) {
 return !strcmp(name,"eq-zero-successor")||!strcmp(name,"eq-successor-zero")||
  !strcmp(name,"eq-successors")||!strcmp(name,"eq-true-false")||!strcmp(name,"eq-false-true")||
  !strcmp(name,"lt-zero-successor")||!strcmp(name,"lt-successor-zero")||!strcmp(name,"lt-successors");
}
/* Intermediate views may differ by an already proved unary alias. Accept
 * only bounded lazy matching, without fallback definition normalization. */
static Theorem chain(Theorem a,Theorem b) {
 ThmBody left=*get_thm(a),right=*get_thm(b);
 if(left.f!=right.out){
  Theorem same=fol_match(left.f,right.out);
  if(!same)theory_diagnose_terms("scalar intermediate view",left.f,right.out);
  theory_require(same!=0,"scalar intermediate view");a=proof_trans(a,same);
 }
 return proof_trans(a,b);
}
static Theorem exact(Theorem truth) {
 truth=proof_equation(truth);ThmBody e=view(get_thm(truth)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,e.x,e.y));
}
static Theorem law(DefinitionState*s,const char*name,bool arithmetic,Symbol a,Symbol b) {
 const DefinitionChallenge*c=arithmetic?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=arithmetic?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 Symbol f=definition_require(s,&c->recipe);
 t=chain(proof_equation(t),opened(f,X,Y));
 return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem apply(Theorem rule,Theorem premise) {
 ThmBody h=view(get_thm(rule)->f,boolean.Impl);
 premise=proof_equation(premise);
 premise=chain(premise,fol_equal(get_thm(premise)->f,h.x));
 return bool_apply_implication(proof_as_application(rule,boolean.Impl,h.x,h.y),premise);
}
static Theorem negative_value(Theorem negative) {
 negative=proof_equation(negative);ThmBody n=view(get_thm(negative)->f,boolean.Not);
 Theorem t=proof_equation(proof_instantiate(boolean.involution,n.x,Y));
 t=chain(t,proof_diagonal_congruence(boolean.Not,proof_symm(negative)));
 return chain(t,bool_evaluate(unary(boolean.Not,boolean.True)));
}

static Theorem literal_successor(DefinitionState *s,unsigned i){
 if(i==0)return arithmetic_successor_zero(s);
 if(i==1)return arithmetic_successor_one(s);
 return proof_refl(four_color_replacement_ordinal(s,i+1));
}

Theorem four_color_ordinal_member_case(DefinitionState *s,Symbol x,unsigned size){
 ScratchMark mark=theory_scratch_mark();
 theory_require(size>0,"nonempty literal ordinal");
 Symbol n=four_color_replacement_ordinal(s,size-1);
 Theorem definition=proof_congruence(sets.In,proof_refl(x),proof_symm(literal_successor(s,size-1)));
 return theory_scratch_return(mark,chain(definition,exact(law(s,"successor-membership",false,n,x))));
}

Theorem four_color_ordinal_literal_natural(DefinitionState *s,unsigned n){
 ScratchMark mark=theory_scratch_mark();
 Theorem result=law(s,"nat-zero",false,X,Y);
 for(unsigned i=0;i<n;++i){
  Symbol value=four_color_replacement_ordinal(s,i);
  Theorem next=apply(law(s,"nat-successor",false,value,Y),result);
  result=chain(next,proof_diagonal_congruence(require_natural(s),literal_successor(s,i)));
 }
 return theory_scratch_return(mark,result);
}

Theorem four_color_ordinal_literal_next(DefinitionState *s,unsigned n){
 ScratchMark mark=theory_scratch_mark();
 Symbol i=four_color_replacement_ordinal(s,n);
 Theorem normal=exact(apply(law(s,"to-nat-identity",true,i,Y),four_color_ordinal_literal_natural(s,n)));
 Theorem next=opened(require_natural_successor(s),i,i);
 Theorem exposed=chain(next,proof_diagonal_congruence(require_successor(s),normal));
 return theory_scratch_return(mark,chain(exposed,literal_successor(s,n)));
}

Theorem four_color_ordinal_literal_member(DefinitionState *s,unsigned index,unsigned size){
 ScratchMark mark=theory_scratch_mark();
 theory_require(index<size,"literal index bound");
 Symbol g=boolean.True,x=four_color_replacement_ordinal(s,index),n=four_color_replacement_ordinal(s,index);
 Theorem same=logic_from_truth(g,proof_equation(eq_reflexive(x)));
 Theorem row=logic_or_intro(same,set_in(x,n),true);
 Theorem in=fol_rewrite_reverse(row,four_color_ordinal_member_case(s,x,index+1));
 for(unsigned i=index+1;i<size;++i){
  Symbol next=four_color_replacement_ordinal(s,i);
  row=logic_or_intro(in,eq_value(x,next),false);
  in=fol_rewrite_reverse(row,four_color_ordinal_member_case(s,x,i+1));
 }
 return theory_scratch_return(mark,logic_close(in));
}

Theorem four_color_ordinal_literal_equal(DefinitionState *s,unsigned i,unsigned j){
 ScratchMark mark=theory_scratch_mark();
 Symbol a=four_color_replacement_ordinal(s,i),b=four_color_replacement_ordinal(s,j);
 if(i==j)return theory_scratch_return(mark,proof_symm(proof_equation(eq_reflexive(a))));
 Symbol g=eq_value(a,b),large=i<j?b:a;
 Theorem equal=logic_assume(g);
 if(i>j)equal=logic_eq_symmetry(equal);
 Theorem lower=four_color_ordinal_literal_member(s,i<j?i:j,i<j?j:i);
 Theorem in=logic_eq_rewrite(logic_from_truth(g,proof_equation(lower)),logic_eq_argument(sets.In,equal,large,false));
 Theorem no=logic_from_truth(g,law(s,"membership-irreflexive",false,large,Y));
 Theorem out=logic_contradiction(in,no,boolean.False);
 Theorem statement=boolean_equation(term(boolean.Impl,g,boolean.False),unary(boolean.Not,g),1,&g);
 Theorem negative=logic_close(fol_rewrite(logic_curry(logic_weaken(both(boolean.True,g),out)),statement));
 return theory_scratch_return(mark,negative_value(negative));
}

Theorem four_color_ordinal_cases(DefinitionState *s,Symbol x,unsigned size,Theorem member,Symbol goal,
                                FourColorOrdinalCase leaf,void *data){
 Symbol g=get_thm(member)->x;
 if(size==0){
  Theorem impossible=fol_rewrite(member,set_empty(x));
  Theorem no=logic_from_truth(g,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False))));
  return logic_contradiction(impossible,no,goal);
 }
 Theorem alternatives=fol_rewrite(member,four_color_ordinal_member_case(s,x,size));
 ThmBody row=view(get_thm(alternatives)->y,boolean.Or);
 Symbol left=both(g,row.x),right=both(g,row.y);
 Theorem first=four_color_ordinal_cases(s,x,size-1,logic_and_right(logic_assume(left)),goal,leaf,data);
 Theorem second=fol_align_conclusion(leaf(size-1,logic_and_right(logic_assume(right)),data),goal);
 return logic_or_cases(alternatives,first,second);
}
static Theorem normalized_successor_at(DefinitionState*s,Symbol x) {
 Symbol norm=require_to_nat(s),succ=require_natural_successor(s),v=unary(succ,X);
 Theorem t=four_color_structural_law(s,"nat-normal-successor",unary(norm,v),v);
 return proof_equation(proof_template_instantiate(t,x,Y));
}
static Theorem ordinal_normal(DefinitionState*s,Symbol x) {
 Symbol nat=require_natural(s),n=unary(require_to_nat(s),x);
 Theorem t=law(s,"to-nat-closed",true,x,Y);
 ThmBody p=view(get_thm(t)->f,nat);
 t=chain(t,proof_diagonal_congruence(nat,fol_equal(p.x,n)));
 t=logic_rewrite(logic_from_truth(boolean.True,t),opened(nat,n,n));
 return proof_equation(logic_close(logic_and_left(t)));
}
static Theorem zero_successor_build(void *data) {
 DefinitionState*s=data;Symbol norm=require_to_nat(s),succ=require_natural_successor(s),n=unary(norm,X);
 Theorem ordinal=ordinal_normal(s,X);
 Theorem order=exact(apply(law(s,"ordinal-zero-order",false,n,Y),ordinal));
 Theorem member=exact(law(s,"successor-membership",false,n,boolean.False));
 member=chain(member,proof_congruence(boolean.Or,order,eq_symmetric_values(boolean.False,n)));
 Symbol same=eq_value(n,boolean.False);
 member=chain(member,bool_or_commutative(unary(boolean.Not,same),same));
 member=chain(member,bool_or_complement(same));
 Theorem next=opened(succ,X,X);
 return chain(proof_congruence(sets.In,proof_refl(boolean.False),next),member);
}
Theorem four_color_zero_successor_member(DefinitionState*s,Symbol x) {
 ScratchMark mark=theory_scratch_mark();Symbol succ=require_natural_successor(s);
 /* Fix the unary view before forming the retained statement; otherwise a
  * later fold can replace natSucc(X,X) by the bare unary operation. */
 fol_prove_unary(succ);
 Symbol formula=set_in(boolean.False,unary(succ,X));
 Theorem t=lemma_require("lemma.fourcolor.order.zero-in-successor.v1",(ThmBody){formula,boolean.True,X,Y},zero_successor_build,s);
 return theory_scratch_return(mark,proof_equation(proof_template_instantiate(t,x,Y)));
}
static Theorem unequal_booleans(void) {
 Symbol p=eq_value(boolean.True,boolean.False);
 Theorem t=proof_equation(eq_implies(boolean.True,boolean.False));
 t=chain(t,proof_congruence(boolean.Impl,proof_refl(p),bool_implies_true(boolean.False)));
 t=chain(t,opened(boolean.Impl,p,boolean.False));
 t=chain(t,bool_or_false(unary(boolean.Not,p)));
 return negative_value(t);
}
static Theorem equal_successors(DefinitionState*s) {
 Symbol norm=require_to_nat(s),succ=require_natural_successor(s),ord=require_successor(s),
  a=unary(norm,X),b=unary(norm,Y),guard=eq_value(a,b);
 Theorem forward=law(s,"successor-injective",false,a,b);
 FolOperator op={ord,0,1};FolFold fold;fol_operators_begin(&fold,1,&op);
 Theorem backward=fol_object_congruence(logic_assume(guard),unary(ord,context.Bvar0));
 Theorem equality=bool_implies_antisymm(proof_as_application(forward,boolean.Impl,eq_value(unary(ord,a),unary(ord,b)),guard),backward);
 fol_operators_end(&fold,1);
 Theorem def=proof_congruence(equality_axioms.Eq,opened(succ,X,X),opened(succ,Y,Y));
 return chain(def,equality);
}
static Theorem ordered_successors(DefinitionState*s) {
 Symbol lt=four_color_structure_require(s,SC_LT),norm=require_to_nat(s),succ=require_natural_successor(s),
  a=unary(norm,X),b=unary(norm,Y),sa=unary(succ,X),sb=unary(succ,Y);
 Theorem oa=ordinal_normal(s,X),ob=ordinal_normal(s,Y);
 Theorem hypotheses=logic_close(bool_implications_conjoin(logic_from_truth(boolean.True,oa),logic_from_truth(boolean.True,ob)));
 Theorem compare=exact(apply(law(s,"ordinal-successor-comparison",false,a,b),hypotheses));
 Theorem out=opened(lt,sa,sb);
 out=chain(out,proof_congruence(sets.In,proof_refl(sa),normalized_successor_at(s,Y)));
 out=chain(out,proof_congruence(sets.In,opened(succ,X,X),opened(succ,Y,Y)));
 out=chain(out,compare);
 Theorem target=opened(lt,a,b);
 target=chain(target,proof_congruence(sets.In,proof_refl(a),exact(law(s,"to-nat-idempotent",true,Y,Y))));
 return chain(out,proof_symm(target));
}
Theorem four_color_scalar_law(DefinitionState*s,const char*name,Symbol lhs,Symbol rhs) {
 ScratchMark mark=theory_scratch_mark();Theorem out;
 Symbol succ=require_natural_successor(s),norm=require_to_nat(s);
 if(!strcmp(name,"eq-true-false"))out=unequal_booleans();
 else if(!strcmp(name,"eq-false-true"))out=chain(eq_symmetric_values(boolean.False,boolean.True),unequal_booleans());
 else if(!strcmp(name,"eq-successors"))out=equal_successors(s);
 else if(!strcmp(name,"eq-zero-successor")||!strcmp(name,"eq-successor-zero")){
  Theorem negative=law(s,"successor-nonzero",false,unary(norm,X),Y);
  out=chain(proof_congruence(equality_axioms.Eq,opened(succ,X,X),proof_refl(boolean.False)),negative_value(negative));
  if(!strcmp(name,"eq-zero-successor"))out=chain(eq_symmetric_values(boolean.False,unary(succ,X)),out);
 }else if(!strcmp(name,"lt-successors"))out=ordered_successors(s);
 else {
  ThmBody call=view(lhs,four_color_structure_require(s,SC_LT));out=opened(call.f,call.x,call.y);
  if(!strcmp(name,"lt-zero-successor")){
   out=chain(out,proof_congruence(sets.In,proof_refl(boolean.False),normalized_successor_at(s,X)));
   Theorem member=four_color_zero_successor_member(s,X);
   ThmBody from=view(get_thm(out)->f,sets.In),to=view(get_thm(member)->out,sets.In);
   out=chain(out,proof_congruence(sets.In,proof_refl(boolean.False),fol_equal(from.y,to.y)));
   out=chain(out,member);
  }else{
   theory_require(!strcmp(name,"lt-successor-zero"),"scalar zero-order law");
   Theorem zero=four_color_structural_law(s,"nat-normal-zero",unary(norm,boolean.False),boolean.False);
   out=chain(out,proof_congruence(sets.In,proof_refl(call.x),zero));
   out=chain(out,set_empty(call.x));
  }
 }
 /* The input inventory predates some unary registrations. Only convert the
  * resulting application aliases; never unfold the scalar operations here. */
 FolOperator ops[]={{four_color_structure_require(s,SC_LT),0,2},{norm,0,1},{succ,0,1},{require_successor(s),0,1}};
 FolFold folds[4];fol_operators_begin(folds,4,ops);
 out=chain(fol_equal(lhs,get_thm(out)->out),out);
 out=chain(out,fol_equal(get_thm(out)->f,rhs));fol_operators_end(folds,4);
 ThmBody h=*get_thm(out);theory_require(h.out==lhs&&h.f==rhs&&h.x==X&&h.y==Y,"scalar law exact endpoints");
 return theory_scratch_return(mark,out);
}
