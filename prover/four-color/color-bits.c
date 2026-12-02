#include "internal.h"
#include "color-bits.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/graphs.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/interpreters.h"
#include "definitions/four-color/decoded.h"
#include <stdio.h>
#include "prover/sets/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/lemma-store.h"
#include "prover/sets/boolean-support.h"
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
  fol_prove_constant(require_four_colors(s));
  fol_prove_unary(require_to_four_color(s));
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
  fol_prove_unary(require_to_four_color(s));
  fol_prove_constant(require_four_colors(s));
  Symbol valid=onehot_formula(s);
  Theorem truth=lemma_require("lemma.fourcolor.color-onehot.v1",(ThmBody){boolean.True,valid,X,Y},onehot_build,s);
  Theorem a=rounded_bit(require_color_low(s)),b=rounded_bit(require_color_high(s));
  if(!(k&1))a=proof_diagonal_congruence(boolean.Not,a);
  if(!(k&2))b=proof_diagonal_congruence(boolean.Not,b);
  Theorem t=proof_congruence(boolean.And,a,b);Symbol mask=get_thm(t)->f;
  Symbol d[4],atoms[4];digits(s,unary(require_to_four_color(s),X),d,atoms);
  Symbol lo=term(boolean.Or,atoms[1],atoms[3]),hi=term(boolean.Or,atoms[2],atoms[3]);
  Symbol canonical=both(k&1?lo:unary(boolean.Not,lo),k&2?hi:unary(boolean.Not,hi));
  FolFold raw;fol_unfold_begin(&raw,require_to_four_color(s));
  t=proof_trans(t,fol_equal(mask,canonical));fol_fold_end(&raw);mask=canonical;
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

/* Decoder/Boolean-polynomial bridge. The raw color masks are deliberately
 * not propositions; rounding is explicit and is not erased by this law. */
typedef struct {DefinitionState*s;unsigned i,j;} DigitRequest;
static Theorem digit_equality_build(void*data){
 DigitRequest*r=data;DefinitionState*s=r->s;Symbol a=four_color_digit(s,r->i),b=four_color_digit(s,r->j),g=eq_value(a,b);
 if(r->i==r->j)return proof_symm(proof_equation(eq_reflexive(a)));
 unsigned i=r->i<r->j?r->i:r->j,j=r->i<r->j?r->j:r->i;
 Theorem distinct=color_fact(s,"color-distinct");Symbol all=get_thm(distinct)->f,atom=eq_value(four_color_digit(s,i),four_color_digit(s,j));
 Theorem negative=proof_equation(bool_apply_implication(logic_extract(all,unary(boolean.Not,atom)),distinct));
 if(r->i>r->j)negative=proof_trans(negative,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(b,a)));
 Theorem t=boolean_equation(g,unary(boolean.Not,unary(boolean.Not,g)),1,&g);
 t=proof_trans(t,proof_diagonal_congruence(boolean.Not,proof_symm(negative)));return proof_trans(t,bool_evaluate(unary(boolean.Not,boolean.True)));
}
static Theorem digit_equality(DefinitionState*s,unsigned i,unsigned j){DigitRequest r={s,i,j};char key[80];snprintf(key,sizeof(key),"four-color.semantic-digit-equality.%u.%u.v1",i,j);return lemma_require(key,(ThmBody){eq_value(four_color_digit(s,i),four_color_digit(s,j)),i==j?boolean.True:boolean.False,X,Y},digit_equality_build,&r);}
static Theorem decoded_branch(DefinitionState*s,Symbol low,unsigned base,unsigned c){
 Symbol a=four_color_digit(s,base+1),b=four_color_digit(s,base),d=four_color_digit(s,c);
 Theorem t=fol_ite_argument(equality_axioms.Eq,low,a,b,d,false);
 t=proof_trans(t,ite_rewrite(proof_refl(low),digit_equality(s,base+1,c),digit_equality(s,base,c)));
 t=proof_trans(t,ite_boolean_selection(low,base+1==c?boolean.True:boolean.False,base==c?boolean.True:boolean.False));return t;
}
static Theorem decoded_codec_build(void*data){
 DigitRequest*r=data;DefinitionState*s=r->s;unsigned c=r->i;Symbol at=require_diagram_bit_at(s),decoded=require_diagram_code_color(s),mask=require_diagram_color_test(s,c),lo=term(at,boolean.P0,Y),hi=term(at,boolean.P1,Y),digits[4];
 for(unsigned i=0;i<4;++i){digits[i]=four_color_digit(s,i);(void)digit_equality(s,i,c);}
 FolFold fold;fol_fold_begin(&fold,at);
 Symbol top=ite(lo,digits[3],digits[2]),bottom=ite(lo,digits[1],digits[0]);
 Theorem t=proof_congruence(equality_axioms.Eq,opened(decoded,X,Y),proof_refl(digits[c]));
 t=proof_trans(t,fol_equal(get_thm(t)->f,eq_value(ite(hi,top,bottom),digits[c])));
 t=proof_trans(t,fol_ite_argument(equality_axioms.Eq,hi,top,bottom,digits[c],false));
 Theorem upper=decoded_branch(s,lo,2,c),lower=decoded_branch(s,lo,0,c);
 t=proof_trans(t,ite_rewrite(proof_refl(hi),upper,lower));
 t=proof_trans(t,ite_boolean_selection(hi,get_thm(upper)->f,get_thm(lower)->f));
 Symbol atoms[]={ite_round(lo),ite_round(hi)},a=c&1?atoms[0]:unary(boolean.Not,atoms[0]),b=c&2?atoms[1]:unary(boolean.Not,atoms[1]);
 t=proof_trans(t,boolean_equation(get_thm(t)->f,both(a,b),2,atoms));
 Theorem m=proof_diagonal_congruence(conditional.RoundBool,opened(mask,X,Y));
 Symbol x=c&1?lo:unary(boolean.Not,lo),y=c&2?hi:unary(boolean.Not,hi);
 m=proof_trans(m,fol_equal(get_thm(m)->f,unary(conditional.RoundBool,both(x,y))));
 m=proof_trans(m,ite_round_definition(both(x,y)));m=proof_trans(m,ite_round_and(x,y));
 m=proof_trans(m,proof_congruence(boolean.And,c&1?proof_refl(atoms[0]):ite_round_not(lo),c&2?proof_refl(atoms[1]):ite_round_not(hi)));
 t=proof_trans(m,proof_symm(t));fol_fold_end(&fold);return t;
}
Theorem four_color_decoded_codec(DefinitionState*s,unsigned c){
 theory_require(c<4,"decoded color codec");DigitRequest r={s,c,0};char key[80];snprintf(key,sizeof(key),"four-color.decoded-color-codec.%u.v1",c);
 return lemma_require(key,(ThmBody){unary(conditional.RoundBool,term(require_diagram_color_test(s,c),X,Y)),eq_value(term(require_diagram_code_color(s),X,Y),four_color_digit(s,c)),X,Y},decoded_codec_build,&r);
}
Theorem four_color_decoded_codecs(DefinitionState*s){Theorem t=proof_refl(boolean.True);for(unsigned c=0;c<4;++c)t=truths(t,proof_equation(eq_introduce(four_color_decoded_codec(s,c))));return t;}

static Symbol support_truth(Symbol m,Symbol v){return eq_value(both(m,v),m);}
static Symbol support_decides(Symbol m,Symbol v){return term(boolean.Or,eq_value(both(m,v),boolean.False),support_truth(m,v));}
static Symbol support_guard(DefinitionState*s,Symbol paths,Symbol input){
 Symbol m=unary(boolean.P0,input),bits=unary(boolean.P1,input),at=require_diagram_bit_at(s);
 return both(unary(boolean.Not,eq_value(m,boolean.False)),both(support_decides(m,term(at,unary(boolean.P0,paths),bits)),support_decides(m,term(at,unary(boolean.P1,paths),bits))));
}
static Theorem support_use(Theorem rule,Theorem fact){
 rule=proof_equation(rule);ThmBody r=view(get_thm(rule)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(fact)->x,rule),fol_align_conclusion(fact,r.x));
}
static Theorem support_exact(Theorem fact){fact=proof_equation(fact);ThmBody e=view(get_thm(fact)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(fact,equality_axioms.Eq,e.x,e.y));}
static Theorem support_guarded(Symbol g,Theorem eq){return logic_from_truth(g,proof_equation(eq_introduce(eq)));}
static Symbol rounded_bits(DefinitionState*s){
 Symbol bit=require_diagram_bit_at(s),lo=term(bit,boolean.P0,Y),hi=term(bit,boolean.P1,Y);
 return both(eq_value(lo,unary(conditional.RoundBool,lo)),eq_value(hi,unary(conditional.RoundBool,hi)));
}
static Theorem rounded_codec_build(void*data){
 DigitRequest*r=data;DefinitionState*s=r->s;unsigned c=r->i;Symbol g=rounded_bits(s),op=require_diagram_color_test(s,c),bit=require_diagram_bit_at(s),lo=term(bit,boolean.P0,Y),hi=term(bit,boolean.P1,Y);
 Symbol a=c&1?lo:unary(boolean.Not,lo),b=c&2?hi:unary(boolean.Not,hi);
 Theorem l=logic_and_left(logic_assume(g)),h=logic_and_right(logic_assume(g));
 if(!(c&1))l=logic_eq_congruence(boolean.Not,l,l);
 if(!(c&2))h=logic_eq_congruence(boolean.Not,h,h);
 Theorem raw=opened(op,X,Y);raw=proof_trans(raw,fol_equal(get_thm(raw)->f,both(a,b)));
 Theorem mapped=logic_eq_transitive(support_guarded(g,raw),logic_eq_congruence(boolean.And,l,h));
 Theorem rounded=proof_diagonal_congruence(conditional.RoundBool,raw);
 rounded=proof_trans(rounded,ite_round_definition(both(a,b)));rounded=proof_trans(rounded,ite_round_and(a,b));
 Theorem left=proof_symm(ite_round_definition(lo)),right=proof_symm(ite_round_definition(hi));
 if(!(c&1))left=proof_trans(ite_round_not(lo),proof_diagonal_congruence(boolean.Not,left));
 if(!(c&2))right=proof_trans(ite_round_not(hi),proof_diagonal_congruence(boolean.Not,right));
 rounded=proof_trans(rounded,proof_congruence(boolean.And,left,right));
 /* ite_round and the named roundBool are connected by their native law. */
 ThmBody target=view(get_thm(mapped)->y,equality_axioms.Eq);
 rounded=proof_trans(rounded,fol_equal(get_thm(rounded)->f,target.y));
 mapped=logic_eq_transitive(mapped,support_guarded(g,proof_symm(rounded)));
 return proof_equation(logic_eq_transitive(mapped,support_guarded(g,four_color_decoded_codec(s,c))));
}
Theorem four_color_rounded_codec(DefinitionState*s,unsigned c){
 theory_require(c<4,"rounded color codec");DigitRequest r={s,c,0};(void)four_color_decoded_codec(s,c);
 Symbol test=term(require_diagram_color_test(s,c),X,Y),decoded=term(require_diagram_code_color(s),X,Y),statement=term(boolean.Impl,rounded_bits(s),eq_value(test,eq_value(decoded,four_color_digit(s,c))));
 FolOperator ops[]={{require_diagram_bit_at(s),0,2},{require_diagram_code_color(s),0,2},{require_diagram_color_test(s,c),0,2}};FolFold folds[3];fol_operators_begin(folds,3,ops);
 char key[96];snprintf(key,sizeof(key),"four-color.rounded-color-codec.%u.v1",c);
 Theorem t=lemma_require(key,(ThmBody){boolean.True,statement,X,Y},rounded_codec_build,&r);fol_operators_end(folds,3);return t;
}
Theorem four_color_rounded_codecs(DefinitionState*s){Theorem t=proof_refl(boolean.True);for(unsigned c=0;c<4;++c)t=truths(t,four_color_rounded_codec(s,c));return t;}
static Theorem support_literal(Symbol m,Symbol v,bool positive,Symbol g){
 if(positive)return support_guarded(g,proof_refl(support_truth(m,v)));
 Theorem law=proof_equation(proof_template_instantiate(boolean_support_not(),m,v));
 Theorem facts=bool_implications_conjoin(logic_extract(g,unary(boolean.Not,eq_value(m,boolean.False))),logic_extract(g,support_decides(m,v)));
 return logic_and_right(support_use(law,facts));
}
static Theorem support_codec_build(void*data){
 DigitRequest*r=data;DefinitionState*s=r->s;unsigned c=r->i;
 Symbol at=require_diagram_bit_at(s),decoded=require_diagram_support_color(s),maskop=require_diagram_color_test(s,c),m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),lo=term(at,boolean.P0,bits),hi=term(at,boolean.P1,bits),g=support_guard(s,X,Y),digit[4];
 for(unsigned i=0;i<4;++i){digit[i]=four_color_digit(s,i);(void)digit_equality(s,i,c);}
 (void)boolean_support_and();(void)boolean_support_not();FolFold fold;fol_fold_begin(&fold,at);
 Symbol a=c&1?lo:unary(boolean.Not,lo),b=c&2?hi:unary(boolean.Not,hi),bl=support_truth(m,lo),bh=support_truth(m,hi),
   av=c&1?bl:unary(boolean.Not,bl),bv=c&2?bh:unary(boolean.Not,bh);
 Theorem opening=proof_congruence(equality_axioms.Eq,proof_congruence(boolean.And,proof_refl(m),opened(maskop,X,bits)),proof_refl(m));
 opening=proof_trans(opening,fol_equal(get_thm(opening)->f,support_truth(m,both(a,b))));
 Theorem distribute=proof_equation(proof_template_instantiate(support_exact(boolean_support_and()),term(boolean.Pair,m,a),b));
 Theorem result=support_guarded(g,proof_trans(opening,distribute));
 Theorem l=support_literal(m,lo,c&1,g),h=support_literal(m,hi,c&2,g);
 Theorem first=logic_eq_argument(boolean.And,l,support_truth(m,b),false),second=logic_eq_argument(boolean.And,h,av,true);
 result=logic_eq_transitive(result,logic_eq_transitive(first,second));
 Symbol top=ite(bl,digit[3],digit[2]),bottom=ite(bl,digit[1],digit[0]);
 Theorem t=proof_congruence(equality_axioms.Eq,opened(decoded,X,Y),proof_refl(digit[c]));
 t=proof_trans(t,fol_equal(get_thm(t)->f,eq_value(ite(bh,top,bottom),digit[c])));
 t=proof_trans(t,fol_ite_argument(equality_axioms.Eq,bh,top,bottom,digit[c],false));
 Theorem upper=decoded_branch(s,bl,2,c),lower=decoded_branch(s,bl,0,c);
 t=proof_trans(t,ite_rewrite(proof_refl(bh),upper,lower));t=proof_trans(t,ite_boolean_selection(bh,get_thm(upper)->f,get_thm(lower)->f));
 Theorem rounded[2];Symbol raw[2]={bl,bh},rb[2]={ite_round(bl),ite_round(bh)};
 for(unsigned i=0;i<2;++i)rounded[i]=proof_symm(logic_proposition(raw[i]));
 Symbol ra=c&1?rb[0]:unary(boolean.Not,rb[0]),rbv=c&2?rb[1]:unary(boolean.Not,rb[1]);
 t=proof_trans(t,boolean_equation(get_thm(t)->f,both(ra,rbv),2,rb));
 t=proof_trans(t,proof_congruence(boolean.And,c&1?rounded[0]:proof_diagonal_congruence(boolean.Not,rounded[0]),c&2?rounded[1]:proof_diagonal_congruence(boolean.Not,rounded[1])));
 (void)bv;result=logic_eq_transitive(result,support_guarded(g,proof_symm(t)));fol_fold_end(&fold);return proof_equation(result);
}
Theorem four_color_support_codec(DefinitionState*s,unsigned c){
 theory_require(c<4,"support color codec");DigitRequest r={s,c,0};char key[80];snprintf(key,sizeof(key),"four-color.support-color-codec.%u.v1",c);
 fol_prove_constant(four_color_digit(s,c));
 Symbol m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),claim=eq_value(support_truth(m,term(require_diagram_color_test(s,c),X,bits)),eq_value(term(require_diagram_support_color(s),X,Y),four_color_digit(s,c))),p=term(boolean.Impl,support_guard(s,X,Y),claim);
 return lemma_require(key,(ThmBody){boolean.True,p,X,Y},support_codec_build,&r);
}
Theorem four_color_support_codecs(DefinitionState*s){Theorem t=proof_refl(boolean.True);for(unsigned c=0;c<4;++c)t=truths(t,four_color_support_codec(s,c));return t;}

/* The decoded support color is one of the four ordinal colors. This is an
 * ite range proof, independent of the support hypotheses. */
static Theorem decoder_range(DefinitionState*s,Symbol op,Symbol lo,Symbol hi){
 Symbol four=require_four_colors(s),at=require_diagram_bit_at(s),d[4];
 Theorem members[4];for(unsigned c=0;c<4;++c){d[c]=four_color_digit(s,c);members[c]=proof_symm(member_digit(s,c,4));}
 FolFold fold;fol_fold_begin(&fold,at);Theorem halves[2];Symbol nodes[2];
 for(unsigned k=0;k<2;++k){nodes[k]=ite(lo,d[2*k+1],d[2*k]);halves[k]=fol_ite_argument(sets.In,lo,d[2*k+1],d[2*k],four,false);halves[k]=proof_trans(halves[k],ite_rewrite(proof_refl(lo),members[2*k+1],members[2*k]));halves[k]=proof_trans(halves[k],ite_diagonal(lo,boolean.True));}
 Theorem t=proof_congruence(sets.In,opened(op,X,Y),proof_refl(four));t=proof_trans(t,fol_equal(get_thm(t)->f,set_in(ite(hi,nodes[1],nodes[0]),four)));
 t=proof_trans(t,fol_ite_argument(sets.In,hi,nodes[1],nodes[0],four,false));t=proof_trans(t,ite_rewrite(proof_refl(hi),halves[1],halves[0]));t=proof_trans(t,ite_diagonal(hi,boolean.True));fol_fold_end(&fold);return proof_symm(t);
}
static Theorem support_cases_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_support_color(s),at=require_diagram_bit_at(s),m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),lo=support_truth(m,term(at,boolean.P0,bits)),hi=support_truth(m,term(at,boolean.P1,bits));
 Theorem t=decoder_range(s,op,lo,hi);t=proof_trans(t,membership(s,term(op,X,Y),4));Symbol ds[4],atoms[4],target=digits(s,term(op,X,Y),ds,atoms);return proof_trans(t,boolean_equation(get_thm(t)->f,target,4,atoms));
}
static Theorem support_cases(DefinitionState*s,Symbol paths,Symbol input){
 Symbol ds[4],atoms[4],target=digits(s,term(require_diagram_support_color(s),X,Y),ds,atoms);
 Theorem t=lemma_require("four-color.support-color-cases.v1",(ThmBody){boolean.True,target,X,Y},support_cases_build,s);proof_recipes_add_constructor(require_diagram_support_color(s));FolFold fold;fol_fold_begin(&fold,require_diagram_support_color(s));t=proof_equation(proof_template_instantiate(t,paths,input));
 Symbol wanted=digits(s,term(require_diagram_support_color(s),paths,input),ds,atoms);
 if(get_thm(t)->f!=wanted){
  Theorem expansion=opened(require_diagram_support_color(s),paths,input),e[4];
  for(unsigned c=0;c<4;++c)e[c]=proof_congruence(equality_axioms.Eq,expansion,proof_refl(ds[c]));
  Theorem alias=proof_congruence(boolean.Or,proof_congruence(boolean.Or,e[0],e[1]),proof_congruence(boolean.Or,e[2],e[3]));
  alias=proof_trans(alias,fol_equal(get_thm(alias)->f,get_thm(t)->f));t=proof_trans(t,proof_symm(alias));
 }
 fol_fold_end(&fold);return t;
}
static Symbol support_edge_guard(DefinitionState*s){
 Symbol m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y);
 return both(support_guard(s,boolean.P0,Y),both(support_guard(s,boolean.P1,Y),support_truth(m,term(require_diagram_edge_check(s),X,bits))));
}
static Theorem support_meet(Theorem left,Theorem right,Symbol m,Symbol a,Symbol b){
 Theorem eq=proof_equation(proof_template_instantiate(support_exact(boolean_support_and()),term(boolean.Pair,m,a),b));
 return fol_rewrite_reverse(bool_implications_conjoin(left,right),eq);
}
static Theorem support_edge_case(DefinitionState*s,unsigned c,Symbol g,Symbol a,Symbol b,Theorem color){
 Symbol m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),check=term(require_diagram_edge_check(s),X,bits),op=require_diagram_color_test(s,c),ca=term(op,boolean.P0,bits),cb=term(op,boolean.P1,bits);
 Theorem eqab=logic_extract(g,eq_value(a,b));Theorem other=logic_eq_transitive(logic_eq_symmetry(eqab),color),truths[2];
 for(unsigned k=0;k<2;++k){Symbol path=k?boolean.P1:boolean.P0;Theorem codec=proof_equation(proof_template_instantiate(four_color_support_codec(s,c),path,Y));
  Theorem identity=support_use(codec,logic_extract(g,support_guard(s,path,Y)));
  Symbol wanted=eq_value(k?b:a,four_color_digit(s,c));ThmBody sides=view(get_thm(identity)->y,equality_axioms.Eq);
  if(sides.y!=wanted){
   Theorem alias=proof_congruence(equality_axioms.Eq,opened(require_diagram_support_color(s),path,Y),proof_refl(four_color_digit(s,c)));
   alias=proof_trans(alias,fol_equal(get_thm(alias)->f,sides.y));identity=logic_eq_transitive(identity,support_guarded(g,proof_symm(alias)));
  }
  truths[k]=logic_eq_rewrite(k?other:color,logic_eq_symmetry(identity));}
 Theorem bothcolors=support_meet(truths[0],truths[1],m,ca,cb);
 Theorem bad=support_meet(logic_extract(g,support_truth(m,check)),bothcolors,m,check,both(ca,cb));
 Symbol at=require_diagram_bit_at(s),atoms[]={term(at,unary(boolean.P0,boolean.P0),bits),term(at,unary(boolean.P1,boolean.P0),bits),term(at,unary(boolean.P0,boolean.P1),bits),term(at,unary(boolean.P1,boolean.P1),bits)};
 Theorem identity=proof_congruence(boolean.And,opened(require_diagram_edge_check(s),X,bits),proof_congruence(boolean.And,opened(op,boolean.P0,bits),opened(op,boolean.P1,bits)));
 Symbol ea=term(boolean.Or,both(atoms[0],atoms[2]),both(unary(boolean.Not,atoms[0]),unary(boolean.Not,atoms[2]))),eb=term(boolean.Or,both(atoms[1],atoms[3]),both(unary(boolean.Not,atoms[1]),unary(boolean.Not,atoms[3]))),ma=both(c&1?atoms[0]:unary(boolean.Not,atoms[0]),c&2?atoms[1]:unary(boolean.Not,atoms[1])),mb=both(c&1?atoms[2]:unary(boolean.Not,atoms[2]),c&2?atoms[3]:unary(boolean.Not,atoms[3])),expanded=both(unary(boolean.Not,both(ea,eb)),both(ma,mb));
 identity=proof_trans(identity,fol_equal(get_thm(identity)->f,expanded));identity=proof_trans(identity,boolean_equation(expanded,boolean.False,4,atoms));
 Theorem change=proof_congruence(equality_axioms.Eq,proof_congruence(boolean.And,proof_refl(m),identity),proof_refl(m));
 bad=fol_rewrite(bad,change);bad=fol_rewrite(bad,proof_congruence(equality_axioms.Eq,bool_and_false(m),proof_refl(m)));bad=fol_rewrite(bad,eq_symmetric_values(boolean.False,m));
 return logic_contradiction(bad,logic_extract(g,unary(boolean.Not,eq_value(m,boolean.False))),boolean.False);
}
static Theorem support_edge_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_support_color(s),at=require_diagram_bit_at(s),a=term(op,boolean.P0,Y),b=term(op,boolean.P1,Y),g=support_edge_guard(s),h=both(g,eq_value(a,b));
 for(unsigned c=0;c<4;++c)(void)four_color_support_codec(s,c);
 Theorem cases=support_cases(s,boolean.P0,Y);
 FolOperator ops[]={{at,0,2},{op,0,2}};FolFold folds[2];fol_operators_begin(folds,2,ops);Symbol ds[4],atoms[4];digits(s,a,ds,atoms);Theorem halves[2];
 for(unsigned k=0;k<2;++k){Symbol part=term(boolean.Or,atoms[2*k],atoms[2*k+1]),hg=both(h,part);Theorem branches[2];
  for(unsigned j=0;j<2;++j){Symbol guard=both(hg,atoms[2*k+j]);branches[j]=support_edge_case(s,2*k+j,guard,a,b,logic_and_right(logic_assume(guard)));}
  halves[k]=logic_or_cases(logic_and_right(logic_assume(hg)),branches[0],branches[1]);}
 Theorem impossible=logic_or_cases(logic_from_truth(h,cases),halves[0],halves[1]);Theorem result=logic_curry(impossible);Symbol atom=eq_value(a,b);result=fol_rewrite(result,boolean_equation(term(boolean.Impl,atom,boolean.False),unary(boolean.Not,atom),1,&atom));fol_operators_end(folds,2);return proof_equation(result);
}
Theorem four_color_support_edge(DefinitionState*s){
 Symbol op=require_diagram_support_color(s),p=term(boolean.Impl,support_edge_guard(s),unary(boolean.Not,eq_value(term(op,boolean.P0,Y),term(op,boolean.P1,Y))));
 return lemma_require("four-color.support-edge.v1",(ThmBody){boolean.True,p,X,Y},support_edge_build,s);
}

static Symbol support_boundary_guard(DefinitionState*s){
 Symbol at=require_diagram_bit_at(s),m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),lo=term(at,boolean.P0,bits),hi=term(at,boolean.P1,bits);
 return both(unary(boolean.Not,eq_value(m,boolean.False)),both(eq_value(lo,unary(conditional.RoundBool,lo)),eq_value(hi,unary(conditional.RoundBool,hi))));
}
static Theorem support_boundary_build(void*data){
 DefinitionState*s=data;Symbol at=require_diagram_bit_at(s),op=require_diagram_support_color(s),decoded=require_diagram_code_color(s),m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),lo=term(at,boolean.P0,bits),hi=term(at,boolean.P1,bits),g=support_boundary_guard(s),d[4];
 for(unsigned c=0;c<4;++c)d[c]=four_color_digit(s,c);
 Theorem law=boolean_support_rounded();
 FolOperator ops[]={{at,0,2}};FolFold folds[1];fol_operators_begin(folds,1,ops);Theorem mapped[2];Symbol raw[2]={lo,hi};
 for(unsigned i=0;i<2;++i){Theorem t=proof_equation(proof_template_instantiate(law,m,raw[i]));mapped[i]=support_use(t,bool_implications_conjoin(logic_extract(g,unary(boolean.Not,eq_value(m,boolean.False))),logic_extract(g,eq_value(raw[i],unary(conditional.RoundBool,raw[i])))));}
 Symbol bh=support_truth(m,hi),bl=support_truth(m,lo),expanded=ite(bh,ite(bl,d[3],d[2]),ite(bl,d[1],d[0]));
 Theorem open=opened(op,X,Y);open=proof_trans(open,fol_equal(get_thm(open)->f,expanded));Theorem result=support_guarded(g,open);
 Theorem lower=fol_object_congruence(mapped[0],ite(ctx_lift(bh),ite(context.Bvar0,ctx_lift(d[3]),ctx_lift(d[2])),ite(context.Bvar0,ctx_lift(d[1]),ctx_lift(d[0]))));
 result=logic_eq_transitive(result,lower);
 Theorem upper=fol_object_congruence(mapped[1],ite(context.Bvar0,ite(ctx_lift(lo),ctx_lift(d[3]),ctx_lift(d[2])),ite(ctx_lift(lo),ctx_lift(d[1]),ctx_lift(d[0]))));
 result=logic_eq_transitive(result,upper);
 Theorem close=opened(decoded,X,bits);close=proof_trans(close,fol_equal(get_thm(close)->f,ite(hi,ite(lo,d[3],d[2]),ite(lo,d[1],d[0]))));result=logic_eq_transitive(result,support_guarded(g,proof_symm(close)));
 fol_operators_end(folds,1);return proof_equation(result);
}
Theorem four_color_support_boundary(DefinitionState*s){
 Symbol bits=unary(boolean.P1,Y),p=term(boolean.Impl,support_boundary_guard(s),eq_value(term(require_diagram_support_color(s),X,Y),term(require_diagram_code_color(s),X,bits)));
 return lemma_require("four-color.support-boundary-color.v1",(ThmBody){boolean.True,p,X,Y},support_boundary_build,s);
}

static Theorem support_member_build(void*data){
 DefinitionState*s=data;Theorem cases=support_cases(s,X,Y),member=membership(s,term(require_diagram_support_color(s),X,Y),4);
 Symbol ds[4],atoms[4],target=digits(s,term(require_diagram_support_color(s),X,Y),ds,atoms);
 member=proof_trans(member,boolean_equation(get_thm(member)->f,target,4,atoms));return proof_trans(cases,proof_symm(member));
}
Theorem four_color_support_member(DefinitionState*s,Symbol paths,Symbol input){
 Symbol op=require_diagram_support_color(s),four=require_four_colors(s),target=set_in(term(op,X,Y),four);
 Theorem t=lemma_require("four-color.support-color-member.v1",(ThmBody){boolean.True,target,X,Y},support_member_build,s);
 proof_recipes_add_constructor(op);FolFold fold;fol_fold_begin(&fold,op);t=proof_equation(proof_template_instantiate(t,paths,input));Symbol wanted=set_in(term(op,paths,input),four);
 if(get_thm(t)->f!=wanted){FolFold raw[2];fol_unfold_begin(&raw[0],op);fol_unfold_begin(&raw[1],four);t=proof_trans(t,fol_equal(get_thm(t)->f,wanted));fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);}
 fol_fold_end(&fold);return t;
}

/* Different data objects may supply the two endpoint colors. The shared
 * support, rather than equality of those objects, is the only requirement. */
static Symbol support_disjoint_guard(DefinitionState*s){
 Symbol m=unary(boolean.P0,Y),data=unary(boolean.P1,Y),a=term(boolean.Pair,m,unary(boolean.P0,data)),b=term(boolean.Pair,m,unary(boolean.P1,data)),zero=boolean.True;
 for(unsigned c=0;c<4;++c){Symbol mask=require_diagram_color_test(s,c),left=term(mask,boolean.P0,unary(boolean.P0,data)),right=term(mask,boolean.P1,unary(boolean.P1,data));zero=both(zero,eq_value(both(m,both(left,right)),boolean.False));}
 return both(support_guard(s,boolean.P0,a),both(support_guard(s,boolean.P1,b),zero));
}
static Theorem support_disjoint_case(DefinitionState*s,unsigned c,Symbol g,Symbol a,Symbol b,Theorem color){
 Symbol m=unary(boolean.P0,Y),data=unary(boolean.P1,Y),paths[]={boolean.P0,boolean.P1},inputs[]={term(boolean.Pair,m,unary(boolean.P0,data)),term(boolean.Pair,m,unary(boolean.P1,data))},bits[]={unary(boolean.P0,data),unary(boolean.P1,data)},op=require_diagram_color_test(s,c);
 Theorem other=logic_eq_transitive(logic_eq_symmetry(logic_extract(g,eq_value(a,b))),color),truths[2];
 for(unsigned k=0;k<2;++k){Theorem codec=proof_equation(proof_template_instantiate(four_color_support_codec(s,c),paths[k],inputs[k]));
  Theorem identity=support_use(codec,logic_extract(g,support_guard(s,paths[k],inputs[k])));
  Symbol wanted=eq_value(k?b:a,four_color_digit(s,c));ThmBody sides=view(get_thm(identity)->y,equality_axioms.Eq);
  if(sides.y!=wanted){Theorem alias=proof_congruence(equality_axioms.Eq,opened(require_diagram_support_color(s),paths[k],inputs[k]),proof_refl(four_color_digit(s,c)));alias=proof_trans(alias,fol_equal(get_thm(alias)->f,sides.y));identity=logic_eq_transitive(identity,support_guarded(g,proof_symm(alias)));}
  truths[k]=logic_eq_rewrite(k?other:color,logic_eq_symmetry(identity));
 }
 Symbol ca=term(op,paths[0],bits[0]),cb=term(op,paths[1],bits[1]);Theorem yes=support_meet(truths[0],truths[1],m,ca,cb),no=logic_extract(g,eq_value(both(m,both(ca,cb)),boolean.False));
 Theorem zero=logic_eq_transitive(logic_eq_symmetry(yes),no);
 return logic_contradiction(zero,logic_extract(g,unary(boolean.Not,eq_value(m,boolean.False))),boolean.False);
}
static Theorem support_disjoint_build(void*data){
 DefinitionState*s=data;Symbol op=require_diagram_support_color(s),at=require_diagram_bit_at(s),m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),input=term(boolean.Pair,m,unary(boolean.P0,bits)),a=term(op,boolean.P0,input),b=term(op,boolean.P1,term(boolean.Pair,m,unary(boolean.P1,bits))),g=support_disjoint_guard(s),h=both(g,eq_value(a,b));
 for(unsigned c=0;c<4;++c)(void)four_color_support_codec(s,c);
 Theorem cases=support_cases(s,boolean.P0,input);
 FolOperator ops[]={{at,0,2},{op,0,2}};FolFold folds[2];fol_operators_begin(folds,2,ops);Symbol ds[4],atoms[4];digits(s,a,ds,atoms);Theorem halves[2];
 for(unsigned k=0;k<2;++k){Symbol part=term(boolean.Or,atoms[2*k],atoms[2*k+1]),hg=both(h,part);Theorem branches[2];
  for(unsigned j=0;j<2;++j){Symbol guard=both(hg,atoms[2*k+j]);branches[j]=support_disjoint_case(s,2*k+j,guard,a,b,logic_and_right(logic_assume(guard)));}
  halves[k]=logic_or_cases(logic_and_right(logic_assume(hg)),branches[0],branches[1]);}
 Theorem impossible=logic_or_cases(logic_from_truth(h,cases),halves[0],halves[1]),result=logic_curry(impossible);Symbol atom=eq_value(a,b);result=fol_rewrite(result,boolean_equation(term(boolean.Impl,atom,boolean.False),unary(boolean.Not,atom),1,&atom));fol_operators_end(folds,2);return proof_equation(result);
}
Theorem four_color_support_disjoint(DefinitionState*s){
 Symbol op=require_diagram_support_color(s),m=unary(boolean.P0,Y),bits=unary(boolean.P1,Y),p=term(boolean.Impl,support_disjoint_guard(s),unary(boolean.Not,eq_value(term(op,boolean.P0,term(boolean.Pair,m,unary(boolean.P0,bits))),term(op,boolean.P1,term(boolean.Pair,m,unary(boolean.P1,bits))))));
 return lemma_require("four-color.support-disjoint-colors.v1",(ThmBody){boolean.True,p,X,Y},support_disjoint_build,s);
}

static Theorem decoded_member_build(void*data){
 DefinitionState*s=data;Symbol at=require_diagram_bit_at(s);return decoder_range(s,require_diagram_code_color(s),term(at,boolean.P0,Y),term(at,boolean.P1,Y));
}
Theorem four_color_decoded_member(DefinitionState*s,Symbol paths,Symbol bits){
 fol_prove_constant(require_four_colors(s));
 Symbol op=require_diagram_code_color(s),four=require_four_colors(s),target=set_in(term(op,X,Y),four);
 Theorem t=lemma_require("four-color.decoded-color-member.v1",(ThmBody){boolean.True,target,X,Y},decoded_member_build,s);
 proof_recipes_add_constructor(op);FolFold fold;fol_fold_begin(&fold,op);t=proof_equation(proof_template_instantiate(t,paths,bits));Symbol wanted=set_in(term(op,paths,bits),four);
 if(get_thm(t)->f!=wanted){Theorem alias=proof_congruence(sets.In,opened(op,paths,bits),proof_refl(four));alias=proof_trans(alias,fol_equal(get_thm(alias)->f,get_thm(t)->f));t=proof_trans(t,proof_symm(alias));}
 fol_fold_end(&fold);return t;
}
static Theorem xor_diagonal_build(void*data){
 DefinitionState*s=data;Symbol op=require_four_color_xor(s),bx=require_xor(s),color=unary(require_to_four_color(s),X),d[4];for(unsigned c=0;c<4;++c)d[c]=four_color_digit(s,c);
 Symbol low=term(boolean.Or,eq_value(color,d[1]),eq_value(color,d[3])),high=term(boolean.Or,eq_value(color,d[2]),eq_value(color,d[3])),lo=term(bx,low,low),hi=term(bx,high,high),top=ite(lo,d[3],d[2]),bottom=ite(lo,d[1],d[0]);
 Theorem l=opened(bx,low,low);l=proof_trans(l,boolean_equation(get_thm(l)->f,boolean.False,1,&low));Theorem h=opened(bx,high,high);h=proof_trans(h,boolean_equation(get_thm(h)->f,boolean.False,1,&high));
 Theorem t=opened(op,X,X);t=proof_trans(t,fol_equal(get_thm(t)->f,ite(hi,top,bottom)));t=proof_trans(t,ite_rewrite(h,proof_refl(top),proof_refl(bottom)));t=proof_trans(t,ite_false(top,bottom));t=proof_trans(t,ite_rewrite(l,proof_refl(d[1]),proof_refl(d[0])));return proof_trans(t,ite_false(d[1],d[0]));
}
Theorem four_color_xor_diagonal(DefinitionState*s,Symbol value){
 Symbol op=require_four_color_xor(s);Theorem t=lemma_require("four-color.xor-diagonal.v1",(ThmBody){term(op,X,X),boolean.False,X,Y},xor_diagonal_build,s);return proof_equation(proof_template_instantiate(t,value,value));
}

/* Two-bit algebra for trace reconstruction. The four digit equalities are
 * shared preparation; no graph-dependent coloring cases are generated. */
static Symbol bit_decode_mask(unsigned c,Symbol lo,Symbol hi){
 Symbol a=unary(conditional.RoundBool,lo),b=unary(conditional.RoundBool,hi);
 return both(c&1?a:unary(boolean.Not,a),c&2?b:unary(boolean.Not,b));
}
static Theorem bits_codec_build(void*data){
 DigitRequest*r=data;DefinitionState*s=r->s;unsigned c=r->i;
 Symbol op=require_color_from_bits(s),ds[4];for(unsigned i=0;i<4;++i){ds[i]=four_color_digit(s,i);fol_prove_constant(ds[i]);(void)digit_equality(s,i,c);}
 Symbol top=ite(X,ds[3],ds[2]),bottom=ite(X,ds[1],ds[0]);
 Theorem t=proof_congruence(equality_axioms.Eq,opened(op,X,Y),proof_refl(ds[c]));
 t=proof_trans(t,fol_ite_argument(equality_axioms.Eq,Y,top,bottom,ds[c],false));
 Theorem upper=decoded_branch(s,X,2,c),lower=decoded_branch(s,X,0,c);
 t=proof_trans(t,ite_rewrite(proof_refl(Y),upper,lower));
 t=proof_trans(t,ite_boolean_selection(Y,get_thm(upper)->f,get_thm(lower)->f));
 Symbol atoms[]={ite_round(X),ite_round(Y)};
 t=proof_trans(t,boolean_equation(get_thm(t)->f,both(c&1?atoms[0]:unary(boolean.Not,atoms[0]),c&2?atoms[1]:unary(boolean.Not,atoms[1])),2,atoms));
 Theorem a=proof_symm(ite_round_definition(X)),b=proof_symm(ite_round_definition(Y));
 if(!(c&1))a=proof_diagonal_congruence(boolean.Not,a);
 if(!(c&2))b=proof_diagonal_congruence(boolean.Not,b);
 return proof_trans(t,proof_congruence(boolean.And,a,b));
}
static Theorem bits_codec(DefinitionState*s,unsigned c,Symbol lo,Symbol hi){
 DigitRequest r={s,c,0};char key[80];snprintf(key,sizeof(key),"four-color.bits-codec.%u.v1",c);
 Symbol op=require_color_from_bits(s);Theorem t=lemma_require(key,(ThmBody){eq_value(term(op,X,Y),four_color_digit(s,c)),bit_decode_mask(c,X,Y),X,Y},bits_codec_build,&r);
 return proof_equation(proof_template_instantiate(t,lo,hi));
}
static Theorem bits_clamp_build(void*data){
 DefinitionState*s=data;Symbol op=require_color_from_bits(s),value=term(op,X,Y);
 Theorem range=decoder_range(s,op,X,Y),law=proof_equation(proof_template_instantiate(color_fact(s,"to-color-identity"),value,Y));
 Theorem result=support_use(law,logic_from_truth(boolean.True,range));return support_exact(logic_close(result));
}
static Theorem bits_clamp(DefinitionState*s){
 Symbol op=require_color_from_bits(s),value=term(op,X,Y);return lemma_require("four-color.bits-clamp.v1",(ThmBody){unary(require_to_four_color(s),value),value,X,Y},bits_clamp_build,s);
}
static Theorem bits_bit_build(void*data){
 DigitRequest*r=data;DefinitionState*s=r->s;unsigned high=r->i;Symbol op=high?require_color_high(s):require_color_low(s),value=term(require_color_from_bits(s),X,Y);
 Theorem fixed=bits_clamp(s);Theorem a=bits_codec(s,high?2:1,X,Y),b=bits_codec(s,3,X,Y);
 Theorem t=opened(op,value,value);Symbol ds[2]={four_color_digit(s,high?2:1),four_color_digit(s,3)};
 t=proof_trans(t,proof_congruence(boolean.Or,proof_congruence(equality_axioms.Eq,fixed,proof_refl(ds[0])),proof_congruence(equality_axioms.Eq,fixed,proof_refl(ds[1]))));
 t=proof_trans(t,proof_congruence(boolean.Or,a,b));Symbol atoms[]={unary(conditional.RoundBool,X),unary(conditional.RoundBool,Y)};
 return proof_trans(t,boolean_equation(get_thm(t)->f,atoms[high],2,atoms));
}
static Theorem bits_bit(DefinitionState*s,unsigned high,Symbol lo,Symbol hi){
 DigitRequest r={s,high,0};Symbol op=high?require_color_high(s):require_color_low(s),decode=require_color_from_bits(s);
 Theorem t=lemma_require(high?"four-color.bits-high.v1":"four-color.bits-low.v1",(ThmBody){unary(op,term(decode,X,Y)),unary(conditional.RoundBool,high?Y:X),X,Y},bits_bit_build,&r);
 return proof_equation(proof_template_instantiate(t,lo,hi));
}
static Theorem reconstruction_build(void*data){
 DefinitionState*s=data;Symbol low=require_color_low(s),high=require_color_high(s),normal=require_to_four_color(s),decode=require_color_from_bits(s),lo=unary(low,X),hi=unary(high,X),value=term(decode,lo,hi),color=unary(normal,X),ds[4],atoms[4];
 Theorem cases=color_fact(s,"color-cases"),codecs[4];Symbol cases_shape=digits(s,color,ds,atoms);
 FolFold rawlow,rawhigh,rawnormal;fol_unfold_begin(&rawlow,low);fol_unfold_begin(&rawhigh,high);fol_unfold_begin(&rawnormal,normal);
 cases=proof_trans(cases,fol_equal(get_thm(cases)->f,cases_shape));
 fol_fold_end(&rawnormal);fol_fold_end(&rawhigh);fol_fold_end(&rawlow);
 for(unsigned c=0;c<4;++c)codecs[c]=proof_trans(bits_codec(s,c,lo,hi),codec_equation(s,c));
 Theorem halves[2];for(unsigned k=0;k<2;++k){Symbol part=term(boolean.Or,atoms[2*k],atoms[2*k+1]),h=both(boolean.True,part);Theorem branches[2];
  for(unsigned j=0;j<2;++j){unsigned c=2*k+j;Symbol g=both(h,atoms[c]);Theorem known=logic_extract(g,atoms[c]);
   Theorem decoded=fol_rewrite_reverse(known,codecs[c]);branches[j]=logic_eq_transitive(decoded,logic_eq_symmetry(known));}
  halves[k]=logic_or_cases(logic_and_right(logic_assume(h)),branches[0],branches[1]);}
 Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,cases),halves[0],halves[1]));
 result=support_exact(result);return proof_trans(fol_equal(value,get_thm(result)->out),result);
}
Theorem four_color_bit_reconstruction(DefinitionState*s){
 Symbol ops[]={require_color_low(s),require_color_high(s),require_to_four_color(s)};for(unsigned i=0;i<3;++i)fol_prove_unary(ops[i]);
 Symbol decode=require_color_from_bits(s),value=term(decode,unary(ops[0],X),unary(ops[1],X));
 FolOperator syntax[]={{decode,0,2},{ops[0],0,1},{ops[1],0,1},{ops[2],0,1}};FolFold folds[4];fol_operators_begin(folds,4,syntax);
 Theorem t=lemma_require("four-color.bit-reconstruction.v1",(ThmBody){value,unary(ops[2],X),X,Y},reconstruction_build,s);fol_operators_end(folds,4);return t;
}
static Theorem xor_bits_form(DefinitionState*s,Symbol a,Symbol b){
 Symbol low=require_color_low(s),high=require_color_high(s),bx=require_xor(s),decode=require_color_from_bits(s),op=require_four_color_xor(s);
 Theorem l=proof_congruence(bx,opened(low,a,a),opened(low,b,b)),h=proof_congruence(bx,opened(high,a,a),opened(high,b,b));
 Theorem form=proof_congruence(decode,l,h);form=proof_trans(form,opened(decode,get_thm(l)->f,get_thm(h)->f));
 Theorem t=opened(op,a,b);FolFold raw[5];Symbol expose[]={op,low,high,require_to_four_color(s),conditional.RoundBool};
 for(unsigned i=0;i<5;++i)fol_unfold_begin(raw+i,expose[i]);
 ThmBody left=view(get_thm(t)->f,conditional.Ite),right=view(get_thm(form)->f,conditional.Ite);
 Theorem condition=fol_equal(left.x,right.x);ThmBody lp=view(left.y,boolean.Pair),rp=view(right.y,boolean.Pair);
 Theorem top=fol_equal(lp.x,rp.x),bottom;
 Theorem rd=theory_node(rp.y).definition;ThmBody rb=rd?*get_thm(rd):(ThmBody){0};
 /* The canonical term builder may name ite(c,1,0) as roundBool(c).
  * Its conversion is a proved interface, not definitional unfolding. */
 if(rd && rb.f==conditional.RoundBool){bottom=fol_equal(lp.y,ite_round(rb.x));bottom=proof_trans(bottom,proof_symm(ite_round_definition(rb.x)));}
 else bottom=fol_equal(lp.y,rp.y);
 Theorem branches=proof_congruence(boolean.Pair,top,bottom);
 t=proof_trans(t,proof_congruence(conditional.Ite,condition,branches));
 for(unsigned i=5;i-->0;)fol_fold_end(raw+i);
 return proof_trans(t,proof_symm(form));
}
static Theorem xor_bit_build(void*data){
 DigitRequest*r=data;DefinitionState*s=r->s;unsigned high=r->i;Symbol op=high?require_color_high(s):require_color_low(s),bx=require_xor(s),
  lo=term(bx,unary(require_color_low(s),X),unary(require_color_low(s),Y)),hi=term(bx,unary(require_color_high(s),X),unary(require_color_high(s),Y)),a=unary(op,X),b=unary(op,Y);
 Theorem t=proof_diagonal_congruence(op,xor_bits_form(s,X,Y));t=proof_trans(t,bits_bit(s,high,lo,hi));
 t=proof_trans(t,ite_round_definition(term(bx,a,b)));t=proof_trans(t,ite_round_boolean(bx,a,b));
 Theorem round=proof_trans(rounded_bit(op),proof_symm(opened(op,X,X)));
 Theorem ra=proof_trans(proof_symm(ite_round_definition(a)),round),rb=proof_trans(proof_symm(ite_round_definition(b)),proof_equation(proof_template_instantiate(round,Y,Y)));
 return proof_trans(t,proof_congruence(bx,ra,rb));
}
static Theorem xor_clamp_build(void*data){
 DefinitionState*s=data;Theorem form=xor_bits_form(s,X,Y);ThmBody args=view(get_thm(form)->f,require_color_from_bits(s));
 Theorem t=proof_diagonal_congruence(require_to_four_color(s),form);
 t=proof_trans(t,proof_equation(proof_template_instantiate(bits_clamp(s),args.x,args.y)));
 return proof_trans(t,proof_symm(form));
}
Theorem four_color_xor_clamp(DefinitionState*s){
 Symbol value=term(require_four_color_xor(s),X,Y);
 FolOperator ops[]={{require_color_low(s),0,1},{require_color_high(s),0,1},{require_color_from_bits(s),0,2},{require_to_four_color(s),0,1},{require_four_color_xor(s),0,2}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem t=lemma_require("four-color.xor-clamp.v1",(ThmBody){unary(require_to_four_color(s),value),value,X,Y},xor_clamp_build,s);fol_operators_end(folds,5);return t;
}
static Theorem xor_bit(DefinitionState*s,unsigned high){
 Symbol op=high?require_color_high(s):require_color_low(s);DigitRequest r={s,high,0};
 return lemma_require(high?"four-color.xor-high.v1":"four-color.xor-low.v1",(ThmBody){unary(op,term(require_four_color_xor(s),X,Y)),term(require_xor(s),unary(op,X),unary(op,Y)),X,Y},xor_bit_build,&r);
}
Theorem four_color_xor_bits(DefinitionState*s){
 Symbol low=require_color_low(s),high=require_color_high(s),decode=require_color_from_bits(s),normal=require_to_four_color(s);
 FolOperator ops[]={{low,0,1},{high,0,1},{decode,0,2},{normal,0,1},{require_four_color_xor(s),0,2}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem result=truths(proof_equation(eq_introduce(xor_bit(s,0))),proof_equation(eq_introduce(xor_bit(s,1))));fol_operators_end(folds,5);return result;
}
static Theorem xor_cancel_build(void*data){
 DefinitionState*s=data;Symbol op=require_four_color_xor(s),bx=require_xor(s),decode=require_color_from_bits(s),inner=term(op,X,Y);Theorem bits[2]={xor_bit(s,0),xor_bit(s,1)},simplified[2];
 for(unsigned k=0;k<2;++k){Symbol bit=k?require_color_high(s):require_color_low(s),a=unary(bit,X),b=unary(bit,Y),atoms[]={a,b};
  simplified[k]=proof_congruence(bx,proof_refl(a),bits[k]);simplified[k]=proof_trans(simplified[k],boolean_equation(get_thm(simplified[k])->f,b,2,atoms));}
 Theorem t=xor_bits_form(s,X,inner);t=proof_trans(t,proof_congruence(decode,simplified[0],simplified[1]));
 return proof_trans(t,proof_equation(proof_template_instantiate(four_color_bit_reconstruction(s),Y,Y)));
}
Theorem four_color_xor_cancel(DefinitionState*s){
 Symbol op=require_four_color_xor(s),normal=require_to_four_color(s);
 (void)four_color_bit_reconstruction(s);(void)four_color_xor_bits(s);
 FolOperator ops[]={{require_color_low(s),0,1},{require_color_high(s),0,1},{require_color_from_bits(s),0,2},{normal,0,1},{op,0,2}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 Theorem t=lemma_require("four-color.xor-cancel.v1",(ThmBody){term(op,X,term(op,X,Y)),unary(normal,Y),X,Y},xor_cancel_build,s);fol_operators_end(folds,5);return t;
}

Theorem four_color_digit_equal(DefinitionState*s,unsigned i,unsigned j){
 theory_require(i<4&&j<4,"fixed color equality range");return digit_equality(s,i,j);
}
static Theorem clamp_digit_build(void*data){
 DigitRequest*r=data;Symbol d=four_color_digit(r->s,r->i);Theorem t=opened(require_to_four_color(r->s),d,d);
 t=proof_trans(t,ite_rewrite(proof_symm(member_digit(r->s,r->i,4)),proof_refl(d),proof_refl(boolean.False)));
 return proof_trans(t,ite_true(d,boolean.False));
}
Theorem four_color_clamp_digit(DefinitionState*s,unsigned c){
 theory_require(c<4,"fixed color clamp range");DigitRequest r={s,c,0};char key[80];snprintf(key,sizeof(key),"four-color.clamp-digit.%u.v1",c);
 fol_prove_constant(require_four_colors(s));
 Symbol d=four_color_digit(s,c);fol_prove_constant(d);fol_prove_unary(require_to_four_color(s));
 return lemma_require(key,(ThmBody){unary(require_to_four_color(s),d),d,X,Y},clamp_digit_build,&r);
}
static Theorem digit_bit_build(void*data){
 DigitRequest*r=data;DefinitionState*s=r->s;Symbol op=r->j?require_color_high(s):require_color_low(s),d=four_color_digit(s,r->i);
 unsigned a=r->j?2:1;Theorem fixed=four_color_clamp_digit(s,r->i),t=opened(op,d,d);
 t=proof_trans(t,proof_congruence(boolean.Or,proof_congruence(equality_axioms.Eq,fixed,proof_refl(four_color_digit(s,a))),proof_congruence(equality_axioms.Eq,fixed,proof_refl(four_color_digit(s,3)))));
 t=proof_trans(t,proof_congruence(boolean.Or,digit_equality(s,r->i,a),digit_equality(s,r->i,3)));
 return proof_trans(t,bool_evaluate(get_thm(t)->f));
}
static Theorem digit_bit(DefinitionState*s,unsigned c,unsigned high){
 DigitRequest r={s,c,high};char key[80];snprintf(key,sizeof(key),"four-color.digit-bit.%u.%u.v1",c,high);
 Symbol op=high?require_color_high(s):require_color_low(s);fol_prove_unary(op);
 return lemma_require(key,(ThmBody){unary(op,four_color_digit(s,c)),(c&(1u<<high))?boolean.True:boolean.False,X,Y},digit_bit_build,&r);
}
static Theorem xor_digit_build(void*data){
 DigitRequest*r=data;DefinitionState*s=r->s;Symbol bx=require_xor(s),decode=require_color_from_bits(s),ds[4];Theorem b[2];
 for(unsigned c=0;c<4;++c)ds[c]=four_color_digit(s,c);
 for(unsigned k=0;k<2;++k){b[k]=proof_congruence(bx,digit_bit(s,r->i,k),digit_bit(s,r->j,k));b[k]=proof_trans(b[k],bool_evaluate(get_thm(b[k])->f));}
 Theorem t=xor_bits_form(s,ds[r->i],ds[r->j]);t=proof_trans(t,proof_congruence(decode,b[0],b[1]));
 Symbol lo=get_thm(b[0])->f,hi=get_thm(b[1])->f,top=ite(lo,ds[3],ds[2]),bottom=ite(lo,ds[1],ds[0]);
 t=proof_trans(t,opened(decode,lo,hi));
 if(get_thm(t)->f!=ite(hi,top,bottom)){
  Theorem shape=ite_rewrite(proof_refl(hi),proof_refl(top),proof_symm(ite_round_definition(lo)));
  t=proof_trans(t,proof_symm(shape));
 }
 t=proof_trans(t,hi==boolean.True?ite_true(top,bottom):ite_false(top,bottom));
 unsigned base=hi==boolean.True?2:0;
 return proof_trans(t,lo==boolean.True?ite_true(ds[base+1],ds[base]):ite_false(ds[base+1],ds[base]));
}
Theorem four_color_xor_digit(DefinitionState*s,unsigned i,unsigned j){
 theory_require(i<4&&j<4,"fixed color xor range");DigitRequest r={s,i,j};char key[80];snprintf(key,sizeof(key),"four-color.xor-digit.%u.%u.v1",i,j);
 for(unsigned c=0;c<4;++c)fol_prove_constant(four_color_digit(s,c));
 return lemma_require(key,(ThmBody){term(require_four_color_xor(s),four_color_digit(s,i),four_color_digit(s,j)),four_color_digit(s,i^j),X,Y},xor_digit_build,&r);
}
Theorem four_color_cases(DefinitionState*s,Symbol value){
 Theorem t=color_fact(s,"color-cases");t=proof_equation(proof_template_instantiate(t,value,value));
 Symbol v=unary(require_to_four_color(s),value),a[4];for(unsigned c=0;c<4;++c)a[c]=eq_value(v,four_color_digit(s,c));
 Symbol cases=term(boolean.Or,term(boolean.Or,a[0],a[1]),term(boolean.Or,a[2],a[3]));
 return proof_trans(t,fol_equal(get_thm(t)->f,cases));
}
static Theorem color_member_build(void*data){
 DefinitionState*s=data;Symbol value=unary(require_to_four_color(s),X),d[4],atoms[4];digits(s,value,d,atoms);
 Theorem cases=four_color_cases(s,X),m=membership(s,value,4);
 Theorem equal=boolean_equation(get_thm(m)->f,get_thm(cases)->f,4,atoms);
 return proof_trans(cases,proof_symm(proof_trans(m,equal)));
}
Theorem four_color_member(DefinitionState*s,Symbol value){
 fol_prove_unary(require_to_four_color(s));fol_prove_constant(require_four_colors(s));
 Theorem t=lemma_require("four-color.clamp-member.v1",(ThmBody){boolean.True,set_in(unary(require_to_four_color(s),X),require_four_colors(s)),X,Y},color_member_build,s);
 return proof_equation(proof_template_instantiate(t,value,value));
}

static Theorem nonzero_membership_build(void*data){
 DefinitionState*s=data;Symbol nz=require_nonzero_colors(s),d[4],a[4];digits(s,X,d,a);
 Theorem definition=opened(nz,X,Y);ThmBody selection=view(get_thm(definition)->f,require_select(s));
 Theorem t=proof_congruence(sets.In,proof_refl(X),definition);
 t=proof_trans(t,set_select_membership(X,selection.x,selection.y));
 Theorem predicate=fol_evaluate(X,selection.y);
 t=proof_trans(t,proof_congruence(boolean.And,membership(s,X,4),predicate));
 Symbol no=unary(boolean.Not,a[0]),joined=term(boolean.Or,both(a[1],no),term(boolean.Or,both(a[2],no),both(a[3],no)));
 t=proof_trans(t,boolean_equation(get_thm(t)->f,joined,4,a));
 Theorem parts[3];
 for(unsigned i=1;i<4;++i){
  Symbol g=both(a[i],a[0]);Theorem equal=logic_eq_transitive(logic_eq_symmetry(logic_and_left(logic_assume(g))),logic_and_right(logic_assume(g)));
  Theorem negative=proof_diagonal_congruence(boolean.Not,digit_equality(s,i,0));
  negative=proof_trans(negative,bool_evaluate(unary(boolean.Not,boolean.False)));
  Theorem impossible=proof_equation(logic_refute(equal,logic_from_truth(g,proof_symm(negative))));
  Symbol implication=term(boolean.Impl,a[i],no),atoms[]={a[i],a[0]};
  impossible=proof_trans(impossible,boolean_equation(unary(boolean.Not,g),implication,2,atoms));
  parts[i-1]=bool_implies_meet(proof_as_application(impossible,boolean.Impl,a[i],no));
 }
 return proof_trans(t,proof_congruence(boolean.Or,parts[0],proof_congruence(boolean.Or,parts[1],parts[2])));
}
Theorem four_color_nonzero_membership(DefinitionState*s,Symbol x){
 Symbol nz=require_nonzero_colors(s),a[3];fol_prove_constant(nz);
 for(unsigned i=0;i<3;++i)a[i]=eq_value(X,four_color_digit(s,i+1));
 Symbol rhs=term(boolean.Or,a[0],term(boolean.Or,a[1],a[2]));
 Theorem t=lemma_require("four-color.nonzero-membership.v1",(ThmBody){set_in(X,nz),rhs,X,Y},nonzero_membership_build,s);
 return proof_equation(proof_template_instantiate(t,x,Y));
}
static Theorem exclusive_tests_build(void*data){
 DigitRequest*r=data;Symbol a=eq_value(X,four_color_digit(r->s,r->i)),b=eq_value(X,four_color_digit(r->s,r->j)),g=both(a,b);
 Theorem same=logic_eq_transitive(logic_eq_symmetry(logic_and_left(logic_assume(g))),logic_and_right(logic_assume(g)));
 Theorem no=proof_diagonal_congruence(boolean.Not,digit_equality(r->s,r->i,r->j));
 no=proof_trans(no,bool_evaluate(unary(boolean.Not,boolean.False)));
 return proof_symm(proof_equation(logic_refute(same,logic_from_truth(g,proof_symm(no)))));
}
Theorem four_color_tests_exclusive(DefinitionState*s,Symbol x,unsigned i,unsigned j){
 theory_require(i<4&&j<4&&i!=j,"exclusive color tests");DigitRequest r={s,i,j};
 char key[96];snprintf(key,sizeof(key),"four-color.exclusive-tests.%u.%u.v1",i,j);
 Symbol g=both(eq_value(X,four_color_digit(s,i)),eq_value(X,four_color_digit(s,j)));
 Theorem t=lemma_require(key,(ThmBody){unary(boolean.Not,g),boolean.True,X,Y},exclusive_tests_build,&r);
 return proof_equation(proof_template_instantiate(t,x,Y));
}

/* Lift the Boolean group algebra through the two-bit representation. These
 * are unconditional equations; no 4^3 color enumeration is needed. */
static Theorem xor_commutative_build(void*data){
 DefinitionState*s=data;Symbol bx=require_xor(s),decode=require_color_from_bits(s);Theorem bits[2];
 for(unsigned k=0;k<2;++k){Symbol op=k?require_color_high(s):require_color_low(s),a=unary(op,X),b=unary(op,Y),atoms[]={a,b};
  bits[k]=boolean_equation(term(bx,a,b),term(bx,b,a),2,atoms);}
 Theorem t=proof_trans(xor_bits_form(s,X,Y),proof_congruence(decode,bits[0],bits[1]));
 return proof_trans(t,proof_symm(xor_bits_form(s,Y,X)));
}
static Theorem xor_associative_build(void*data){
 DefinitionState*s=data;Symbol op=require_four_color_xor(s),bx=require_xor(s),decode=require_color_from_bits(s),a=boolean.P0,b=boolean.P1,c=Y;
 Theorem bits[2];
 for(unsigned k=0;k<2;++k){Symbol bit=k?require_color_high(s):require_color_low(s),u=unary(bit,a),v=unary(bit,b),w=unary(bit,c),atoms[]={u,v,w};
  Theorem ab=proof_equation(proof_template_instantiate(xor_bit(s,k),a,b)),bc=proof_equation(proof_template_instantiate(xor_bit(s,k),b,c));
  bits[k]=proof_congruence(bx,ab,proof_refl(w));
  bits[k]=proof_trans(bits[k],boolean_equation(get_thm(bits[k])->f,term(bx,u,term(bx,v,w)),3,atoms));
  bits[k]=proof_trans(bits[k],proof_congruence(bx,proof_refl(u),proof_symm(bc)));
 }
 Theorem t=proof_trans(xor_bits_form(s,term(op,a,b),c),proof_congruence(decode,bits[0],bits[1]));
 return proof_trans(t,proof_symm(xor_bits_form(s,a,term(op,b,c))));
}
static Theorem xor_zero_build(void*data){
 DefinitionState*s=data;Symbol bx=require_xor(s),decode=require_color_from_bits(s);Theorem bits[2];
 for(unsigned k=0;k<2;++k){Symbol bit=k?require_color_high(s):require_color_low(s),a=unary(bit,X);
  Theorem zero=digit_bit(s,0,k);
  bits[k]=proof_congruence(bx,proof_refl(a),zero);bits[k]=proof_trans(bits[k],boolean_equation(get_thm(bits[k])->f,a,1,&a));}
 Theorem t=proof_trans(xor_bits_form(s,X,boolean.False),proof_congruence(decode,bits[0],bits[1]));
 return proof_trans(t,four_color_bit_reconstruction(s));
}
static Theorem xor_algebra(DefinitionState*s,unsigned kind){
 Symbol op=require_four_color_xor(s),normal=require_to_four_color(s),a=boolean.P0,b=boolean.P1;
 (void)four_color_bit_reconstruction(s);(void)four_color_xor_bits(s);
 FolOperator ops[]={{require_color_low(s),0,1},{require_color_high(s),0,1},{require_color_from_bits(s),0,2},{normal,0,1},{op,0,2}};FolFold folds[5];fol_operators_begin(folds,5,ops);
 const char*key[]={"four-color.xor-commutative.v1","four-color.xor-associative.v1","four-color.xor-zero.v1"};
 Theorem(*build[])(void*)={xor_commutative_build,xor_associative_build,xor_zero_build};
 Symbol lhs=kind==0?op:kind==1?term(op,term(op,a,b),Y):term(op,X,boolean.False),rhs=kind==0?term(op,Y,X):kind==1?term(op,a,term(op,b,Y)):unary(normal,X);
 Theorem t=lemma_require(key[kind],(ThmBody){lhs,rhs,X,Y},build[kind],s);fol_operators_end(folds,5);return t;
}
Theorem four_color_xor_commutative(DefinitionState*s){return xor_algebra(s,0);}
Theorem four_color_xor_associative(DefinitionState*s){return xor_algebra(s,1);}
Theorem four_color_xor_zero(DefinitionState*s){return xor_algebra(s,2);}

/* Cancellation transports an equality target without enumerating triples of
 * colors. Only the two operands whose normalization is removed need guards. */
static Theorem xor_target_build(void*data){
 DefinitionState*s=data;Symbol op=require_four_color_xor(s),norm=require_to_four_color(s),a=boolean.P0,b=boolean.P1,c=Y,
  g=both(eq_value(unary(norm,b),b),eq_value(unary(norm,c),c)),
  left=eq_value(term(op,a,b),c),right=eq_value(b,term(op,a,c)),h=both(g,left),k=both(g,right);
 Theorem cancel=four_color_xor_cancel(s);
 FolOperator ops[]={{op,0,2},{norm,0,1}};FolFold f[2];fol_operators_begin(f,2,ops);
 Theorem cb=proof_equation(proof_template_instantiate(cancel,a,b)),cc=proof_equation(proof_template_instantiate(cancel,a,c));
 Theorem forward=logic_eq_argument(op,logic_and_right(logic_assume(h)),a,true);
 forward=logic_eq_transitive(support_guarded(h,proof_symm(cb)),forward);
 forward=logic_eq_transitive(logic_eq_symmetry(logic_extract(h,eq_value(unary(norm,b),b))),forward);
 Theorem backward=logic_eq_argument(op,logic_and_right(logic_assume(k)),a,true);
 backward=logic_eq_transitive(backward,support_guarded(k,cc));
 backward=logic_eq_transitive(backward,logic_extract(k,eq_value(unary(norm,c),c)));
 forward=fol_align_conclusion(forward,right);backward=fol_align_conclusion(backward,left);
 Theorem t=logic_equivalence(logic_curry(forward),logic_curry(backward));
 fol_operators_end(f,2);return proof_equation(t);
}
Theorem four_color_xor_target(DefinitionState*s){
 Symbol op=require_four_color_xor(s),norm=require_to_four_color(s),a=boolean.P0,b=boolean.P1,c=Y;
 fol_prove_unary(norm);
 Symbol guard=both(eq_value(unary(norm,b),b),eq_value(unary(norm,c),c)),
  formula=term(boolean.Impl,guard,eq_value(eq_value(term(op,a,b),c),eq_value(b,term(op,a,c))));
 return lemma_require("four-color.xor-target.v1",(ThmBody){boolean.True,formula,X,Y},xor_target_build,s);
}
