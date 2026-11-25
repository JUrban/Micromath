#include "internal.h"
#include "color-bits.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/graphs.h"
#include "prover/sets/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/lemma-store.h"
#include <string.h>

static Theorem formula(Theorem t,Symbol a,Symbol b) {
  Symbol head=get_thm(t)->f;
  t=proof_trans(proof_equation(t),opened(head,X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem set_fact(DefinitionState*s,const char*name,Symbol a,Symbol b) {
  return formula(require_set_theory_theorem(s,set_theory_challenge(name)),a,b);
}
static Theorem color_fact(DefinitionState*s,const char*name) {
  return formula(require_four_color_finitary_theorem(s,four_color_finitary_challenge(name)),X,Y);
}
static Theorem truths(Theorem a,Theorem b) {
  return proof_trans(proof_symm(bool_and_idempotent(boolean.True)),proof_congruence(boolean.And,a,b));
}
static Symbol digits(DefinitionState*s,Symbol value,Symbol *d,Symbol *atoms) {
  for(unsigned k=0;k<4;++k){d[k]=four_color_digit(s,k);atoms[k]=eq_value(value,d[k]);}
  Symbol a=term(boolean.Or,atoms[0],atoms[1]),b=term(boolean.Or,atoms[2],atoms[3]);
  return term(boolean.Or,a,b);
}
/* Only four fixed ordinal constants are evaluated. This is library
 * preparation, not a graph- or assignment-dependent enumeration. */
static Theorem membership(DefinitionState*s,Symbol x,unsigned n) {
  if(!n)return set_empty(x);
  if(n==1){
    Theorem t=proof_congruence(sets.In,proof_refl(x),set_truth());
    return proof_trans(t,set_singleton_membership(x,boolean.False));
  }
  if(n==2){
    Symbol two=four_color_digit(s,2);
    Theorem t=proof_congruence(sets.In,proof_refl(x),opened(two,X,Y));
    return proof_trans(t,set_upair_membership(x,boolean.False,boolean.True));
  }
  theory_require(n<=4,"four-color membership range");
  Symbol previous=four_color_digit(s,n-1),next=n==4?require_four_colors(s):four_color_digit(s,n);
  Theorem fact=set_fact(s,"successor-membership",previous,x);
  ThmBody equality=view(get_thm(fact)->f,equality_axioms.Eq);
  Theorem t=eq_eliminate(proof_as_application(fact,equality_axioms.Eq,equality.x,equality.y));
  t=proof_trans(fol_equal(set_in(x,next),get_thm(t)->out),t);
  Theorem left=membership(s,x,n-1);
  return proof_trans(t,proof_congruence(boolean.Or,left,proof_refl(eq_value(x,previous))));
}
static Theorem member_digit(DefinitionState*s,unsigned i,unsigned n) {
  Symbol d[4],atoms[4],x=four_color_digit(s,i);digits(s,x,d,atoms);
  Theorem m=membership(s,x,n);Symbol expression=get_thm(m)->f;
  Symbol implication=term(boolean.Impl,atoms[i],expression);
  Theorem rule=proof_as_application(boolean_tautology(implication,4,atoms),boolean.Impl,atoms[i],expression);
  Theorem truth=bool_apply_implication(rule,proof_equation(eq_reflexive(x)));
  return proof_trans(proof_equation(truth),proof_symm(m));
}
static Theorem cases(DefinitionState*s) {
  Symbol normal=require_to_four_color(s),four=require_four_colors(s),c=unary(normal,X),p=set_in(X,four);
  Theorem t=proof_congruence(sets.In,opened(normal,X,X),proof_refl(four));
  t=proof_trans(t,fol_ite_argument(sets.In,p,X,boolean.False,four,false));
  Theorem z=proof_symm(member_digit(s,0,4));
  t=proof_trans(t,ite_rewrite(proof_refl(p),proof_refl(p),z));
  t=proof_trans(t,ite_boolean_implies(p,p));
  t=proof_trans(t,proof_congruence(boolean.Impl,proof_symm(set_in_proposition(X,four)),proof_refl(p)));
  t=proof_trans(t,bool_implies_refl(p));
  Theorem result=proof_trans(proof_symm(t),membership(s,c,4));
  Symbol d[4],atoms[4],target=digits(s,c,d,atoms);
  return proof_trans(result,boolean_equation(get_thm(result)->f,target,4,atoms));
}
static Theorem distinct(DefinitionState*s) {
  Symbol d[4];for(unsigned k=0;k<4;++k)d[k]=four_color_digit(s,k);
  Theorem result=proof_refl(boolean.True);
  for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j){
    Symbol g=eq_value(d[i],d[j]);
    Theorem member=logic_from_truth(g,member_digit(s,i,j));
    Theorem rewrite=logic_eq_argument(sets.In,logic_assume(g),d[j],false);
    Theorem self=logic_eq_rewrite(member,rewrite);
    Theorem notself=logic_from_truth(g,set_fact(s,"membership-irreflexive",d[j],Y));
    result=truths(result,proof_equation(logic_refute(self,notself)));
  }
  return result;
}
static Symbol onehot_formula(DefinitionState*s) {
  Symbol d[4],atoms[4],result=digits(s,unary(require_to_four_color(s),X),d,atoms);
  for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j)
    result=both(result,unary(boolean.Not,both(atoms[i],atoms[j])));
  return result;
}
static Theorem onehot_build(void*data) {
  DefinitionState*s=data;Symbol expected=onehot_formula(s),d[4],atoms[4];digits(s,unary(require_to_four_color(s),X),d,atoms);
  Theorem result=color_fact(s,"color-cases"),different=color_fact(s,"color-distinct");
  Symbol neq=get_thm(different)->f;
  for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j){
    Symbol guard=both(atoms[i],atoms[j]);Theorem h=logic_assume(guard);
    Theorem equal=logic_eq_transitive(logic_eq_symmetry(logic_and_left(h)),logic_and_right(h));
    Symbol neg=unary(boolean.Not,eq_value(d[i],d[j]));
    Theorem impossible=bool_apply_implication(logic_extract(neq,neg),different);
    result=truths(result,proof_equation(logic_refute(equal,logic_from_truth(guard,impossible))));
  }
  return proof_trans(result,fol_equal(get_thm(result)->f,expected));
}
static Theorem rounded_bit(Symbol op) {
  Theorem d=opened(op,X,X);Symbol body=get_thm(d)->f;
  Theorem t=proof_diagonal_congruence(conditional.RoundBool,d);
  t=proof_trans(t,ite_round_definition(body));
  return proof_trans(t,proof_symm(logic_proposition(body)));
}
static Theorem codec(DefinitionState*s,unsigned k) {
  Symbol valid=onehot_formula(s);
  Theorem truth=lemma_require("lemma.fourcolor.color-onehot.v1",(ThmBody){boolean.True,valid,X,Y},onehot_build,s);
  Theorem a=rounded_bit(require_color_low(s)),b=rounded_bit(require_color_high(s));
  if(!(k&1))a=proof_diagonal_congruence(boolean.Not,a);
  if(!(k&2))b=proof_diagonal_congruence(boolean.Not,b);
  Theorem t=proof_congruence(boolean.And,a,b);Symbol mask=get_thm(t)->f;
  Symbol d[4],atoms[4];digits(s,unary(require_to_four_color(s),X),d,atoms);
  Theorem identity=boolean_equation(both(valid,mask),both(valid,atoms[k]),4,atoms);
  Theorem l=proof_congruence(boolean.And,proof_symm(truth),proof_refl(mask));
  l=proof_trans(l,boolean_equation(get_thm(l)->f,mask,1,&mask));
  Theorem r=proof_congruence(boolean.And,proof_symm(truth),proof_refl(atoms[k]));
  r=proof_trans(r,boolean_equation(get_thm(r)->f,atoms[k],1,&atoms[k]));
  t=proof_trans(t,proof_trans(proof_symm(l),proof_trans(identity,r)));
  return eq_introduce(t);
}
/* Fixed three-value equality reasoning. Consumers use native implication
 * templates, without reopening equality or the four-color representation. */
static Theorem restate(Theorem proof,Symbol guard,Symbol claim,const Symbol*atoms) {
  proof=proof_equation(proof);Symbol source=get_thm(proof)->f;
  Symbol target=term(boolean.Impl,guard,claim);
  Theorem rule=boolean_tautology(term(boolean.Impl,source,target),3,atoms);
  rule=proof_as_application(rule,boolean.Impl,source,target);
  return proof_as_application(bool_apply_implication(rule,proof),boolean.Impl,guard,claim);
}
static Theorem edge_rule(Symbol a,Symbol b,Symbol c) {
  Symbol atoms[3]={eq_value(a,b),eq_value(a,c),eq_value(b,c)};
  Theorem h=logic_assume(both(atoms[1],atoms[2]));
  Theorem same=logic_eq_transitive(logic_and_left(h),logic_eq_symmetry(logic_and_right(h)));
  Symbol clause=term(boolean.Or,unary(boolean.Not,atoms[1]),unary(boolean.Not,atoms[2]));
  return restate(same,unary(boolean.Not,atoms[0]),clause,atoms);
}
static Theorem contract_rule(Symbol a,Symbol b,Symbol c) {
  Symbol atoms[3]={eq_value(a,b),eq_value(a,c),eq_value(b,c)};
  Theorem h=logic_assume(both(atoms[0],atoms[1]));
  Theorem same=logic_eq_transitive(logic_eq_symmetry(logic_and_left(h)),logic_and_right(h));
  return restate(same,atoms[0],term(boolean.Or,unary(boolean.Not,atoms[1]),atoms[2]),atoms);
}
static Theorem codec_equation(DefinitionState*s,unsigned k) {
  char name[]="color-codec-0";name[12]=(char)('0'+k);
  Theorem t=color_fact(s,name);ThmBody e=view(get_thm(t)->f,equality_axioms.Eq);
  t=eq_eliminate(proof_as_application(t,equality_axioms.Eq,e.x,e.y));
  Symbol a=four_color_atom(s,X,k),b=eq_value(unary(require_to_four_color(s),X),four_color_digit(s,k));
  t=proof_trans(fol_equal(a,get_thm(t)->out),t);
  return proof_trans(t,fol_equal(get_thm(t)->f,b));
}
static Theorem clauses(DefinitionState*s,bool contract) {
  static const ProofRecipe edge={.name="fourcolor.different-color-clause.v1",.arity=3,.library=true,.derive=edge_rule};
  static const ProofRecipe equal={.name="fourcolor.equal-color-clause.v1",.arity=3,.library=true,.derive=contract_rule};
  Symbol ops[3]={require_to_four_color(s),require_color_low(s),require_color_high(s)};
  for(unsigned i=0;i<3;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  proof_recipes_add_constructor(conditional.RoundBool);
  Symbol a=unary(ops[0],X),b=unary(ops[0],Y);Theorem rows[4];
  for(unsigned k=0;k<4;++k){
    Symbol c=four_color_digit(s,k);
    Theorem x=codec_equation(s,k),y=proof_template_instantiate(x,Y,Y);
    Theorem nx=proof_diagonal_congruence(boolean.Not,x),ny=proof_diagonal_congruence(boolean.Not,y);
    Theorem t=proof_recipe_apply(contract?&equal:&edge,a,b,c);
    rows[k]=logic_rewrite_reverse(t,proof_congruence(boolean.Or,nx,contract?y:ny));
    if(contract){
      Theorem reverse=proof_recipe_apply(&equal,b,a,c);
      Symbol guard=eq_value(a,b);
      reverse=logic_apply(logic_from_truth(guard,proof_equation(reverse)),logic_eq_symmetry(logic_assume(guard)));
      Theorem alias=proof_congruence(boolean.Or,x,ny);
      alias=proof_trans(alias,bool_or_commutative(eq_value(a,c),unary(boolean.Not,eq_value(b,c))));
      reverse=logic_rewrite_reverse(reverse,alias);
      rows[k]=bool_implications_conjoin(rows[k],reverse);
    }
  }
  Theorem left=bool_implications_conjoin(rows[0],rows[1]);
  Theorem right=bool_implications_conjoin(rows[2],rows[3]);
  return bool_implications_conjoin(left,right);
}
Theorem four_color_bits_theorem(DefinitionState*s,const char*name) {
  if(!strcmp(name,"color-cases"))return cases(s);
  if(!strcmp(name,"color-distinct"))return distinct(s);
  if(!strcmp(name,"color-edge-clauses"))return clauses(s,false);
  if(!strcmp(name,"color-contract-clauses"))return clauses(s,true);
  theory_require(!strncmp(name,"color-codec-",12)&&strlen(name)==13&&name[12]>='0'&&name[12]<='3',"known color codec");
  return codec(s,(unsigned)(name[12]-'0'));
}
FourColorClauseLemmas four_color_clauses_prepare(DefinitionState*s) {
  FourColorClauseLemmas result;
  const char *names[2]={"color-edge-clauses","color-contract-clauses"};
  for(unsigned i=0;i<2;++i){
    Theorem t=color_fact(s,names[i]);ThmBody h=view(get_thm(t)->f,boolean.Impl);
    t=proof_as_application(t,boolean.Impl,h.x,h.y);
    Theorem halves[2]={logic_and_left(t),logic_and_right(t)};
    for(unsigned j=0;j<2;++j){
      Theorem rows[2]={logic_and_left(halves[j]),logic_and_right(halves[j])};
      for(unsigned k=0;k<2;++k){unsigned color=2*j+k;
        if(!i)result.edge[color]=rows[k];
        else {result.contract[color][0]=logic_and_left(rows[k]);result.contract[color][1]=logic_and_right(rows[k]);}
      }
    }
  }
  return result;
}
Theorem four_color_clauses_instance(Theorem schema,Symbol a,Symbol b) {
  return proof_application_instantiate_facts(schema,a,b,0,NULL);
}
void four_color_onehot_prepare(DefinitionState*s,Theorem rows[7]) {
  proof_recipes_add_constructor(require_color_low(s));
  proof_recipes_add_constructor(require_color_high(s));
  proof_recipes_add_constructor(conditional.RoundBool);
  Symbol bits[2]={definition_unary(s,require_color_low(s),X),definition_unary(s,require_color_high(s),X)};
  for(unsigned i=0;i<2;++i)bits[i]=definition_unary(s,conditional.RoundBool,bits[i]);
  Symbol atoms[4];for(unsigned k=0;k<4;++k)atoms[k]=four_color_atom(s,X,k);
  Symbol clause=term(boolean.Or,atoms[2],atoms[3]);
  clause=term(boolean.Or,atoms[1],clause);clause=term(boolean.Or,atoms[0],clause);
  ThmBody h=view(clause,boolean.Or);
  rows[0]=proof_as_application(boolean_tautology(clause,2,bits),boolean.Or,h.x,h.y);
  unsigned row=1;
  for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j){
    clause=term(boolean.Or,unary(boolean.Not,atoms[i]),unary(boolean.Not,atoms[j]));
    h=view(clause,boolean.Or);
    rows[row++]=proof_as_application(boolean_tautology(clause,2,bits),boolean.Or,h.x,h.y);
  }
}
void four_color_codec_prepare(DefinitionState*s,Theorem rows[4]) {
  for(unsigned k=0;k<4;++k)rows[k]=codec_equation(s,k);
}
void four_color_clamp_prepare(DefinitionState*s,Theorem rows[4]) {
  Symbol color=require_to_four_color(s);
  for(unsigned k=0;k<4;++k){
    Symbol d=four_color_digit(s,k);Theorem t=opened(color,d,d);
    Theorem p=proof_symm(member_digit(s,k,4));
    t=proof_trans(t,ite_rewrite(p,proof_refl(d),proof_refl(boolean.False)));
    t=proof_trans(t,ite_true(d,boolean.False));
    rows[k]=proof_as_application(proof_symm(t),color,d,d);
  }
}
