#include <string.h>
#include "theorems.h"
#include "definitions/reals.h"
#include "definitions/number-sets.h"
#include "definitions/pairs.h"
#include "prover/rationals/theorems.h"
#include "definitions/universes.h"
#include "prover/reals/theorems.h"
#include "prover/reals/polynomial.h"
#include "prover/core/setup.h"
#include "prover/core/load-axioms.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/universe-index.h"

static DefinitionState *state;
static Theorem opened(Symbol f,Symbol x,Symbol y) {
  ScratchMark mark=theory_scratch_mark();Theorem def=theory_node(f).definition;
  theory_require(def!=0,"complex definition");ThmBody d=*get_thm(def);
  Theorem a=proof_template_substitute(d.x,x,y),b=d.x==d.y?a:proof_template_substitute(d.y,x,y);
  Theorem applied=proof_app(d.f,get_thm(a)->out,get_thm(b)->out),result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(def,a,b,applied,result),"complex definition expansion");
  return theory_scratch_return(mark,proof_equation_symm(result));
}
static Theorem chain(Theorem a,Theorem b) {
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}
static ThmBody application(Symbol value,Symbol op) {
  if(value==op)return (ThmBody){value,op,X,theory_node(op).unary?X:Y};
  Theorem d=theory_node(value).definition;theory_require(d && get_thm(d)->f==op,"complex application shape");
  return *get_thm(d);
}
static Theorem matched(Theorem t,Symbol target) {
  return get_thm(t)->y==target?t:logic_rewrite(t,fol_equal(get_thm(t)->y,target));
}
static Theorem truth_match(Theorem t,Symbol target) {
  t=proof_equation(t);return chain(t,fol_equal(get_thm(t)->f,target));
}
static Theorem fact(bool real,const char *name,Symbol a,Symbol b) {
  const DefinitionChallenge *c=real?real_challenge(name):complex_challenge(name);
  Symbol statement=definition_require(state,&c->recipe);
  Theorem t=proof_equation(real?require_real_theorem(state,c):require_complex_theorem(state,c));
  t=chain(t,opened(statement,X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem real_fact(const char *name,Symbol a,Symbol b){return fact(true,name,a,b);}
static Theorem cpx_fact(const char *name,Symbol a,Symbol b){return fact(false,name,a,b);}
static Theorem exact_truth(Theorem t) {
  t=proof_equation(t);ThmBody d=application(get_thm(t)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t,equality_axioms.Eq,d.x,d.y));
}
static Theorem use(const char *name,Symbol a,Symbol b,Theorem premise) {
  Theorem t=cpx_fact(name,a,b);ThmBody d=application(get_thm(t)->f,boolean.Impl);
  return bool_implication_transitive(matched(premise,d.x),proof_as_application(t,boolean.Impl,d.x,d.y));
}
static Theorem selection(Symbol c,Symbol a,Symbol b) {
  Theorem t=chain(ite_same_then(c,a,b,a),ite_diagonal(c,a));
  return conditional_predicate_with_round(conditional_selection(c,ite(c,a,b),a,t),logic_proposition(c));
}
static Theorem real_zero_normalized(void) {
  Symbol to=require_to_real(state),real=require_real(state),z=boolean.False;
  return chain(opened(to,z,z),ite_diagonal(unary(real,z),z));
}
static Theorem real_zero(void) {
  Theorem valid=real_fact("real-normalize-valid",boolean.False,boolean.False);
  return chain(valid,proof_diagonal_congruence(require_real(state),real_zero_normalized()));
}
static Theorem real_is_complex(Symbol a,Theorem valid) {
  Symbol cpx=require_complex(state);Theorem def=opened(cpx,a,a);
  ThmBody body=application(get_thm(def)->f,boolean.Or);
  Theorem result=logic_or_intro(logic_from_truth(boolean.True,truth_match(valid,body.x)),body.y,false);
  return chain(logic_close(result),proof_symm(def));
}
static Theorem real_embedding(void) {
  return real_is_complex(unary(require_to_real(state),X),real_fact("real-normalize-valid",X,X));
}
static Theorem normalize_identity(void) {
  Symbol cpx=require_complex(state),to=require_to_cpx(state),guard=unary(cpx,X);
  Theorem t=selection(guard,X,boolean.False);
  return logic_rewrite(t,proof_congruence(equality_axioms.Eq,proof_symm(opened(to,X,X)),proof_refl(X)));
}
static Theorem normalize_valid(void) {
  Symbol cpx=require_complex(state),to=require_to_cpx(state),z=boolean.False,c=unary(cpx,X);
  Theorem zero=real_is_complex(z,real_zero());
  FolFold fold;fol_fold_begin(&fold,cpx);
  Theorem t=proof_diagonal_congruence(cpx,opened(to,X,X));
  t=chain(t,fol_ite_argument(cpx,c,X,z,X,false));
  t=chain(t,ite_rewrite(proof_refl(c),proof_refl(c),proof_symm(truth_match(zero,unary(cpx,z)))));
  t=chain(t,ite_boolean_implies(c,c));
  t=chain(t,proof_congruence(boolean.Impl,proof_symm(logic_proposition(c)),proof_refl(c)));
  t=chain(t,bool_implies_refl(c));fol_fold_end(&fold);return proof_symm(t);
}
static Theorem normalize_idempotent(void) {
  Symbol value=unary(require_to_cpx(state),X);
  return logic_close(use("cpx-normalize",value,value,logic_from_truth(boolean.True,cpx_fact("cpx-normalize-valid",X,X))));
}
static Theorem real_normalized_complex(Symbol a) {
  Symbol x=unary(require_to_real(state),a);
  return exact_truth(logic_close(use("cpx-normalize",x,x,logic_from_truth(boolean.True,cpx_fact("cpx-real",a,a)))));
}
static Theorem real_projection(bool imaginary) {
  Symbol to=require_to_real(state),x=unary(to,X),op=imaginary?require_complex_imag_part(state):require_complex_real_part(state);
  Symbol real=require_real(state),payload=require_complex_payload(state),p=imaginary?boolean.P1:boolean.P0;
  Theorem normalized=real_normalized_complex(X),def=opened(op,x,x);
  Theorem condition=proof_diagonal_congruence(real,normalized);
  condition=chain(condition,proof_symm(real_fact("real-normalize-valid",X,X)));
  Theorem branch=proof_diagonal_congruence(p,proof_diagonal_congruence(payload,normalized));
  Theorem branches=proof_congruence(boolean.Pair,imaginary?proof_refl(boolean.False):normalized,branch);
  Theorem t=chain(def,proof_congruence(conditional.Ite,condition,branches));
  return eq_introduce(chain(t,ite_true(imaginary?boolean.False:x,unary(p,unary(payload,x)))));
}
static Theorem real_projection_real(void){return real_projection(false);}
static Theorem real_projection_imag(void){return real_projection(true);}
static Theorem pair_zero(void) {
  Symbol op=require_complex_pair(state),to=require_to_real(state),real=require_real(state),a=unary(to,X),z=boolean.False;
  (void)real;
  Theorem t=opened(op,X,z);ThmBody outer=application(get_thm(t)->f,conditional.Ite),parts=application(outer.y,boolean.Pair);
  Theorem condition=proof_congruence(equality_axioms.Eq,real_zero_normalized(),proof_refl(z));
  condition=chain(condition,proof_symm(proof_equation(eq_reflexive(z))));
  t=chain(t,proof_congruence(conditional.Ite,condition,proof_refl(outer.y)));
  t=chain(t,ite_true(parts.x,parts.y));return eq_introduce(chain(t,fol_equal(get_thm(t)->f,a)));
}
/* The tagged branch is decoded once and shared by both projections. */
static Theorem payload_pair_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol payload=require_complex_payload(state),unpair=require_kuratowski_unpair(state),k=require_kuratowski_pair(state),reals=require_real_set(state);
  Symbol inner=term(k,a,b),tag=term(k,reals,inner);
  Theorem outer=rational_equation(state,"kuratowski-unpair",reals,inner);
  outer=proof_diagonal_congruence(boolean.P1,outer);
  Theorem t=chain(opened(payload,tag,tag),proof_diagonal_congruence(unpair,outer));
  return chain(t,rational_equation(state,"kuratowski-unpair",a,b));
}
static Theorem payload_pair(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="complex tagged payload.v1",.arity=3,.equation=true,.derive=payload_pair_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem tagged_valid(Symbol a,Symbol b,Theorem ra,Theorem rb,Theorem nonzero) {
  Symbol real=require_real(state),k=require_kuratowski_pair(state),reals=require_real_set(state),cpx=require_complex(state),payload=require_complex_payload(state);
  Symbol tag=term(k,reals,term(k,a,b)),guard=get_thm(ra)->x;
  Theorem decoded=payload_pair(a,b);
  Theorem first=proof_diagonal_congruence(boolean.P0,decoded);
  Theorem second=proof_diagonal_congruence(boolean.P1,decoded);
  ra=logic_rewrite_reverse(matched(ra,unary(real,a)),proof_diagonal_congruence(real,first));
  rb=logic_rewrite_reverse(matched(rb,unary(real,b)),proof_diagonal_congruence(real,second));
  Theorem nz=proof_diagonal_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,second,proof_refl(boolean.False)));
  nonzero=logic_rewrite_reverse(matched(nonzero,get_thm(nz)->f),nz);
  Theorem rebuild=proof_congruence(k,proof_refl(reals),proof_congruence(k,first,second));
  Theorem same=logic_from_truth(guard,proof_equation(eq_introduce(proof_symm(rebuild))));
  Theorem properties=bool_implications_conjoin(bool_implications_conjoin(ra,rb),bool_implications_conjoin(nonzero,same));
  Theorem def=opened(cpx,tag,tag);ThmBody disjunction=application(get_thm(def)->f,boolean.Or);
  properties=logic_or_intro(properties,disjunction.x,true);
  (void)payload;return logic_rewrite_reverse(matched(properties,get_thm(def)->f),def);
}
static Theorem boolean_selected(Symbol c,Symbol a,Symbol b,Theorem condition,Theorem value,bool yes) {
  Theorem rounding=proof_symm(logic_proposition(c));
  Theorem t=ite_boolean_selection(c,a,b);
  t=chain(t,proof_congruence(boolean.Or,
    proof_congruence(boolean.And,rounding,proof_refl(a)),
    proof_congruence(boolean.And,proof_diagonal_congruence(boolean.Not,rounding),proof_refl(b))));
  Theorem branch=bool_implications_conjoin(condition,value);
  branch=logic_or_intro(branch,yes?term(boolean.And,unary(boolean.Not,c),b):term(boolean.And,c,a),!yes);
  return logic_rewrite_reverse(branch,t);
}
static Theorem pair_valid(void) {
  require_rational_theorem(state,rational_challenge("kuratowski-unpair"));
  Symbol op=require_complex_pair(state),to=require_to_real(state),real=require_real(state),cpx=require_complex(state);
  Symbol a=unary(to,X),b=unary(to,Y),c=term(equality_axioms.Eq,b,boolean.False);
  Theorem ra=real_fact("real-normalize-valid",X,X),rb=real_fact("real-normalize-valid",Y,Y);
  Theorem def=opened(op,X,Y);ThmBody outer=application(get_thm(def)->f,conditional.Ite),parts=application(outer.y,boolean.Pair);
  Symbol ops[]={to,real,cpx,require_complex_payload(state),require_kuratowski_pair(state)};FolFold folds[5];
  for(unsigned i=0;i<5;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem typed=real_is_complex(a,ra),branches[2];Symbol pa=unary(cpx,parts.x),pb=unary(cpx,parts.y);
  for(unsigned i=0;i<2;++i) {
    Symbol side=i?unary(boolean.Not,c):c,g=term(boolean.And,boolean.True,side);
    Theorem condition=logic_extract(g,side),value;
    if(!i)value=logic_from_truth(g,truth_match(typed,pa));
    else value=tagged_valid(a,b,logic_from_truth(g,ra),logic_from_truth(g,rb),condition);
    branches[i]=boolean_selected(c,pa,pb,condition,matched(value,i?pb:pa),!i);
  }
  Theorem cases=logic_from_truth(boolean.True,proof_symm(bool_or_complement(c)));
  Theorem result=logic_close(logic_or_cases(cases,branches[0],branches[1]));
  Theorem t=chain(proof_diagonal_congruence(cpx,def),fol_ite_argument(cpx,c,parts.x,parts.y,parts.x,false));
  result=chain(truth_match(result,get_thm(t)->f),proof_symm(t));
  for(int i=4;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem exact_under(Symbol g,Theorem t) {
  return logic_from_truth(g,proof_equation(eq_introduce(t)));
}
static Theorem equal_chain(Theorem first,Theorem second) {
  ThmBody a=application(get_thm(first)->y,equality_axioms.Eq),b=application(get_thm(second)->y,equality_axioms.Eq);
  if(a.y!=b.x)first=logic_eq_transitive(first,exact_under(get_thm(first)->x,fol_equal(a.y,b.x)));
  return logic_eq_transitive(first,second);
}
static Theorem tag_nonreal(Symbol a,Symbol b) {
  Symbol reals=require_real_set(state),k=require_kuratowski_pair(state),inner=term(k,a,b),tag=term(k,reals,inner),real=require_real(state);
  Theorem outside=real_fact("set-tag-outside",reals,inner);
  Theorem member=exact_truth(real_fact("real-set-membership",tag,tag));
  outside=chain(outside,proof_diagonal_congruence(boolean.Not,member));
  Theorem t=chain(proof_symm(bool_evaluate(unary(boolean.Not,boolean.True))),proof_diagonal_congruence(boolean.Not,outside));
  t=chain(t,proof_equation_symm(proof_instantiate(boolean.involution,unary(real,tag),Y)));
  return proof_symm(t);
}
static Theorem projection_when_valid(bool imaginary,Symbol x,Theorem valid) {
  Symbol op=imaginary?require_complex_imag_part(state):require_complex_real_part(state),real=require_real(state),payload=require_complex_payload(state);
  Symbol p=imaginary?boolean.P1:boolean.P0,v=context.Bvar0;
  Theorem normalized=use("cpx-normalize",x,x,valid);
  Theorem condition=fol_object_congruence(normalized,unary(real,v));
  Theorem decoded=fol_object_congruence(normalized,unary(payload,v));
  Theorem coordinate=logic_eq_congruence(p,decoded,decoded);
  Theorem yes=imaginary?exact_under(get_thm(valid)->x,proof_refl(boolean.False)):normalized;
  Theorem branches=logic_eq_congruence(boolean.Pair,yes,coordinate);
  Theorem change=logic_eq_congruence(conditional.Ite,condition,branches);
  return equal_chain(exact_under(get_thm(valid)->x,opened(op,x,x)),change);
}
static Theorem tagged_projection(bool imaginary,Symbol a,Symbol b,Theorem ra,Theorem rb,Theorem nonzero) {
  Symbol k=require_kuratowski_pair(state),tag=term(k,require_real_set(state),term(k,a,b));
  Symbol p=imaginary?boolean.P1:boolean.P0,payload=require_complex_payload(state),g=get_thm(ra)->x;
  Theorem valid=tagged_valid(a,b,ra,rb,nonzero);
  Theorem result=projection_when_valid(imaginary,tag,valid);
  Symbol yes=imaginary?boolean.False:tag,no=unary(p,unary(payload,tag));
  Theorem reduced=chain(ite_rewrite(tag_nonreal(a,b),proof_refl(yes),proof_refl(no)),ite_false(yes,no));
  reduced=chain(reduced,proof_diagonal_congruence(p,payload_pair(a,b)));
  return equal_chain(result,exact_under(g,reduced));
}
static Theorem pair_projection_schema(Symbol op,Symbol x,Symbol y,Symbol unused) {
  (void)unused;bool imaginary=op==require_complex_imag_part(state);
  const char *deps[]={"cpx-normalize","cpx-real-projection","cpx-real-imag-zero"};
  for(unsigned i=0;i<3;++i)require_complex_theorem(state,complex_challenge(deps[i]));
  require_real_theorem(state,real_challenge("real-set-membership"));
  require_real_theorem(state,real_challenge("set-tag-outside"));
  require_rational_theorem(state,rational_challenge("kuratowski-unpair"));
  Symbol pair=require_complex_pair(state),to=require_to_real(state);
  Symbol a=unary(to,x),b=unary(to,y),c=term(equality_axioms.Eq,b,boolean.False);
  Symbol tag=term(require_kuratowski_pair(state),require_real_set(state),term(require_kuratowski_pair(state),a,b));
  fol_prove_unary(op);fol_prove_unary(require_complex_payload(state));
  Symbol ops[]={op,pair,to,require_complex(state),require_to_cpx(state),require_real(state),require_complex_payload(state),require_kuratowski_pair(state)};FolFold folds[8];
  for(unsigned i=0;i<8;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem branches[2],ra=real_fact("real-normalize-valid",x,x),rb=real_fact("real-normalize-valid",y,y);
  for(unsigned i=0;i<2;++i) {
    Symbol side=i?unary(boolean.Not,c):c,g=term(boolean.And,boolean.True,side);
    Theorem condition=logic_extract(g,side),chosen;
    if(!i)chosen=selection(c,a,tag);
    else {
      chosen=selection(side,tag,a);
      Theorem swap=proof_congruence(equality_axioms.Eq,ite_swap(c,tag,a),proof_refl(tag));
      chosen=logic_rewrite(matched(chosen,get_thm(swap)->out),swap);
    }
    chosen=bool_implication_transitive(condition,chosen);
    chosen=equal_chain(exact_under(g,opened(pair,x,y)),chosen);
    Theorem result=fol_object_congruence(chosen,unary(op,context.Bvar0));
    if(!i) {
      result=equal_chain(result,exact_under(g,exact_truth(cpx_fact(imaginary?"cpx-real-imag-zero":"cpx-real-projection",x,x))));
      if(imaginary)result=equal_chain(result,logic_eq_symmetry(condition));
    } else result=equal_chain(result,tagged_projection(imaginary,a,b,logic_from_truth(g,ra),logic_from_truth(g,rb),condition));
    branches[i]=matched(result,term(equality_axioms.Eq,unary(op,term(pair,x,y)),imaginary?b:a));
  }
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(c))),branches[0],branches[1]));
  for(int i=7;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
static Theorem pair_projection(bool imaginary) {
  Symbol op=imaginary?require_complex_imag_part(state):require_complex_real_part(state);
  const ProofRecipe r={.library=true,.name="complex pair projection.v1",.arity=3,.parameter=op,.derive_for=pair_projection_schema};
  return proof_recipe_apply(&r,X,Y,Y);
}
static Theorem pair_real(void){return pair_projection(false);}
static Theorem pair_imag(void){return pair_projection(true);}
static Theorem binary_equality(Symbol op,Theorem first,Theorem second) {
  ThmBody a=application(get_thm(first)->y,equality_axioms.Eq),b=application(get_thm(second)->y,equality_axioms.Eq);
  Theorem left=fol_object_congruence(first,term(op,context.Bvar0,ctx_lift(b.x)));
  Theorem right=fol_object_congruence(second,term(op,ctx_lift(a.y),context.Bvar0));
  return equal_chain(left,right);
}
static Theorem pair_normalized_schema(Symbol a,Symbol b,Symbol unused) {
  (void)unused;Symbol op=require_complex_pair(state),to=require_to_real(state),k=require_kuratowski_pair(state),reals=require_real_set(state);
  Theorem na=exact_truth(real_fact("real-normalize-idempotent",a,a)),nb=exact_truth(real_fact("real-normalize-idempotent",b,b));
  Theorem condition=proof_congruence(equality_axioms.Eq,nb,proof_refl(boolean.False));
  Theorem tag=proof_congruence(k,proof_refl(reals),proof_congruence(k,na,nb));
  Theorem body=proof_congruence(conditional.Ite,condition,proof_congruence(boolean.Pair,na,tag));
  Theorem t=chain(opened(op,unary(to,a),unary(to,b)),body);
  return chain(t,proof_symm(opened(op,a,b)));
}
static Theorem pair_normalized(Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name="complex pair normalizes coordinates.v1",.arity=3,.equation=true,.derive=pair_normalized_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem pair_injective(void) {
  require_complex_theorem(state,complex_challenge("cpx-pair-real"));
  require_complex_theorem(state,complex_challenge("cpx-pair-imag"));
  Symbol pair=require_complex_pair(state),to=require_to_real(state),re=require_complex_real_part(state),im=require_complex_imag_part(state);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=unary(boolean.P0,Y),d=unary(boolean.P1,Y);
  Symbol left=term(pair,a,b),right=term(pair,c,d),g=term(equality_axioms.Eq,left,right);
  Symbol ra=unary(to,a),rb=unary(to,b),rc=unary(to,c),rd=unary(to,d);
  Symbol coords=term(boolean.And,term(equality_axioms.Eq,ra,rc),term(equality_axioms.Eq,rb,rd));
  Symbol ops[]={pair,to,re,im};FolFold folds[4];for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem halves[2];
  for(unsigned i=0;i<2;++i) {
    Theorem value=fol_object_congruence(logic_assume(g),unary(i?im:re,context.Bvar0));
    Theorem first=exact_truth(cpx_fact(i?"cpx-pair-imag":"cpx-pair-real",a,b));
    Theorem second=exact_truth(cpx_fact(i?"cpx-pair-imag":"cpx-pair-real",c,d));
    Theorem coordinates=proof_congruence(equality_axioms.Eq,first,second);
    halves[i]=logic_rewrite(matched(value,get_thm(coordinates)->out),coordinates);
  }
  Theorem forward=bool_implications_conjoin(halves[0],halves[1]);
  Theorem reverse=binary_equality(pair,logic_and_left(logic_assume(coords)),logic_and_right(logic_assume(coords)));
  reverse=equal_chain(exact_under(coords,proof_symm(pair_normalized(a,b))),reverse);
  reverse=equal_chain(reverse,exact_under(coords,pair_normalized(c,d)));
  Theorem result=bool_implies_antisymm(matched(forward,coords),matched(reverse,g));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return eq_introduce(result);
}
static Theorem closure(Symbol op,Symbol outer,const char *law,bool unary_op) {
  Symbol cpx=require_complex(state);require_complex_theorem(state,complex_challenge(law));
  if(unary_op)fol_prove_unary(op);
  proof_recipes_add_constructor(outer);
  Theorem def=opened(op,X,unary_op?X:Y);ThmBody body=application(get_thm(def)->f,outer);
  Theorem valid=cpx_fact(law,body.x,body.y);
  return chain(truth_match(valid,unary(cpx,get_thm(def)->f)),proof_diagonal_congruence(cpx,proof_symm(def)));
}
static Theorem add_valid(void){return closure(require_complex_add(state),require_complex_pair(state),"cpx-pair-valid",false);}
static Theorem neg_valid(void){return closure(require_complex_neg(state),require_complex_pair(state),"cpx-pair-valid",true);}
static Theorem sub_valid(void){return closure(require_complex_sub(state),require_complex_add(state),"cpx-add-valid",false);}
static Theorem mul_valid(void){return closure(require_complex_mul(state),require_complex_pair(state),"cpx-pair-valid",false);}
static Theorem inv_valid(void){return closure(require_complex_inv(state),require_complex_pair(state),"cpx-pair-valid",true);}
static Theorem div_valid(void){return closure(require_complex_div(state),require_complex_mul(state),"cpx-mul-valid",false);}
static Theorem add_commutative(void) {
  Symbol op=require_complex_add(state),pair=require_complex_pair(state),re=require_complex_real_part(state),im=require_complex_imag_part(state);
  proof_recipes_add_constructor(pair);proof_recipes_add_constructor(re);proof_recipes_add_constructor(im);
  Theorem first=exact_truth(real_fact("real-add-comm",unary(re,X),unary(re,Y)));
  Theorem second=exact_truth(real_fact("real-add-comm",unary(im,X),unary(im,Y)));
  Theorem t=chain(opened(op,X,Y),proof_congruence(pair,first,second));
  return eq_introduce(chain(t,proof_symm(opened(op,Y,X))));
}
static Theorem projection_valid(bool imaginary) {
  Symbol op=imaginary?require_complex_imag_part(state):require_complex_real_part(state),real=require_real(state),cpx=require_complex(state),to=require_to_cpx(state);
  Symbol value=unary(to,X),c=unary(real,value);
  Theorem known=cpx_fact("cpx-normalize-valid",X,X);
  known=chain(known,opened(cpx,value,value));ThmBody disjunction=application(get_thm(known)->f,boolean.Or);
  Theorem def=opened(op,X,X);ThmBody outer=application(get_thm(def)->f,conditional.Ite),parts=application(outer.y,boolean.Pair);
  Symbol r=unary(real,parts.y),g0=term(boolean.And,boolean.True,disjunction.x),g1=term(boolean.And,boolean.True,disjunction.y);
  Theorem first=logic_or_intro(matched(logic_extract(g0,disjunction.x),c),r,false);
  Theorem second=logic_or_intro(logic_extract(g1,r),c,true);
  Theorem result=logic_close(logic_or_cases(logic_from_truth(boolean.True,known),first,second));
  FolFold fold;fol_fold_begin(&fold,real);
  Theorem t=chain(proof_diagonal_congruence(real,def),fol_ite_argument(real,c,parts.x,parts.y,parts.x,false));
  Theorem rounding=proof_symm(logic_proposition(c));
  if(imaginary) {
    t=chain(t,ite_rewrite(proof_refl(c),proof_symm(real_zero()),proof_refl(r)));
    t=chain(t,ite_boolean_or(c,r));t=chain(t,proof_congruence(boolean.Or,rounding,proof_refl(r)));
  } else {
    t=chain(t,ite_boolean_selection(c,c,r));
    t=chain(t,proof_congruence(boolean.Or,proof_congruence(boolean.And,rounding,proof_refl(c)),proof_congruence(boolean.And,proof_diagonal_congruence(boolean.Not,rounding),proof_refl(r))));
    Symbol atoms[]={c,r};t=chain(t,boolean_equation(get_thm(t)->f,term(boolean.Or,c,r),2,atoms));
  }
  result=chain(truth_match(result,get_thm(t)->f),proof_symm(t));fol_fold_end(&fold);return result;
}
static Theorem real_part_valid(void){return projection_valid(false);}
static Theorem imag_part_valid(void){return projection_valid(true);}
#include "reconstruction.inc"
#include "arithmetic.inc"
#include "ring.inc"
#include "inverse.inc"
#include "carrier.inc"
static Theorem (*derivation(const char *name))(void) {
  if(!strcmp(name,"cpx-set-in-universe"))return carrier_in_universe;
  if(!strcmp(name,"cpx-set-membership"))return carrier_membership;
  if(!strcmp(name,"cpx-inv-real"))return inverse_real;
  if(!strcmp(name,"cpx-div-real"))return div_real;
  if(!strcmp(name,"cpx-inverse-involution"))return inverse_involution;
  if(!strcmp(name,"cpx-mul-inverse"))return multiply_inverse;
  if(!strcmp(name,"cpx-norm-zero"))return norm_zero;
  if(!strcmp(name,"cpx-norm-positive"))return norm_positive;
  if(!strcmp(name,"cpx-i-square"))return imaginary_square;
  if(!strcmp(name,"cpx-inverse-zero"))return inverse_zero;
  if(!strcmp(name,"cpx-mul-real"))return mul_real;
  if(!strcmp(name,"cpx-mul-one"))return mul_one;
  if(!strcmp(name,"cpx-sub-real"))return sub_real;
  if(!strcmp(name,"cpx-add-real"))return add_real;
  if(!strcmp(name,"cpx-neg-real"))return neg_real;
  if(!strcmp(name,"cpx-mul-assoc"))return mul_associative;
  if(!strcmp(name,"cpx-distributive"))return distributive;
  if(!strcmp(name,"cpx-conjugate-mul"))return conjugate_mul;
  if(!strcmp(name,"cpx-norm-product"))return norm_product;
  if(!strcmp(name,"cpx-norm-mul"))return norm_mul;
  if(!strcmp(name,"cpx-add-assoc"))return add_associative;
  if(!strcmp(name,"cpx-add-zero"))return add_zero;
  if(!strcmp(name,"cpx-add-inverse"))return add_inverse;
  if(!strcmp(name,"cpx-mul-comm"))return mul_commutative;
  if(!strcmp(name,"cpx-mul-zero"))return mul_zero;
  if(!strcmp(name,"cpx-conjugate-involution"))return conjugate_involution;
  if(!strcmp(name,"cpx-conjugate-add"))return conjugate_add;
  if(!strcmp(name,"cpx-pair-roundtrip"))return pair_roundtrip;
  if(!strcmp(name,"cpx-real-valid"))return real_part_valid;
  if(!strcmp(name,"cpx-imag-valid"))return imag_part_valid;
  if(!strcmp(name,"cpx-pair-injective"))return pair_injective;
  if(!strcmp(name,"cpx-add-valid"))return add_valid;
  if(!strcmp(name,"cpx-sub-valid"))return sub_valid;
  if(!strcmp(name,"cpx-neg-valid"))return neg_valid;
  if(!strcmp(name,"cpx-mul-valid"))return mul_valid;
  if(!strcmp(name,"cpx-inv-valid"))return inv_valid;
  if(!strcmp(name,"cpx-div-valid"))return div_valid;
  if(!strcmp(name,"cpx-add-comm"))return add_commutative;
  if(!strcmp(name,"cpx-pair-real"))return pair_real;
  if(!strcmp(name,"cpx-pair-imag"))return pair_imag;
  if(!strcmp(name,"cpx-pair-valid"))return pair_valid;
  if(!strcmp(name,"cpx-real"))return real_embedding;
  if(!strcmp(name,"cpx-normalize"))return normalize_identity;
  if(!strcmp(name,"cpx-normalize-valid"))return normalize_valid;
  if(!strcmp(name,"cpx-normalize-idempotent"))return normalize_idempotent;
  if(!strcmp(name,"cpx-real-projection"))return real_projection_real;
  if(!strcmp(name,"cpx-real-imag-zero"))return real_projection_imag;
  if(!strcmp(name,"cpx-pair-zero"))return pair_zero;
  return NULL;
}
bool complex_proof_available(const DefinitionChallenge *c){return c && derivation(c->name)!=NULL;}
typedef struct {DefinitionState *state;const DefinitionChallenge *challenge;Symbol symbol;} Request;
static Theorem build(void *data) {
  Request *r=data;DefinitionState *prior=state;state=r->state;
  UniverseDomain d=definition_universe_domain(state);
  if(!universes.RawUniv)prover_load_universes(d.kind==UNIVERSE_FINITE?d.decimal:d.kind==UNIVERSE_OMEGA?"w":"V");
  definition_universe_domain_free(&d);axioms_prove_metadata();
  theory_unary(universes.RawUniv,universes.unary);proof_recipes_add_constructor(universes.RawUniv);
  fol_prove_unary(universes.IsUnivBase);
  fol_prove_constant(require_rational_set(state));fol_prove_constant(require_real_set(state));
  Symbol ops[]={require_real(state),require_to_real(state),require_complex(state),require_to_cpx(state)};
  for(unsigned i=0;i<4;++i){fol_prove_unary(ops[i]);proof_recipes_add_constructor(ops[i]);}
  proof_profile_enter(r->challenge->name);
  Theorem t=proof_equation(derivation(r->challenge->name)());
  Theorem target=opened(r->symbol,X,Y);t=chain(t,fol_equal(get_thm(t)->f,get_thm(target)->f));
  t=chain(t,proof_symm(target));proof_profile_leave();state=prior;return t;
}
Theorem require_complex_theorem(DefinitionState *s,const DefinitionChallenge *c) {
  theory_require(complex_proof_available(c),"complex proof not implemented");
  Request r={s,c,definition_require(s,&c->recipe)};
  char key[160];int n=snprintf(key,sizeof(key),"theorem.complex.%s%s",c->name,strrchr(c->recipe.key,'.'));
  theory_require(n>0 && (size_t)n<sizeof(key),"complex theorem identifier");
  return lemma_require(key,(ThmBody){boolean.True,r.symbol,X,Y},build,&r);
}

Theorem complex_equation(DefinitionState *s,const char *name,Symbol a,Symbol b) {
  DefinitionState *prior=state;state=s;
  Theorem t=exact_truth(cpx_fact(name,a,b));state=prior;return t;
}
Theorem complex_projection_normalized(DefinitionState *s,bool imaginary,Symbol a) {
  DefinitionState *prior=state;state=s;
  Symbol op=imaginary?require_complex_imag_part(s):require_complex_real_part(s);
  Theorem t=projection_normalized(op,a);state=prior;return t;
}
Theorem complex_coordinate_normalized(DefinitionState *s,bool imaginary,Symbol a) {
  DefinitionState *prior=state;state=s;
  Theorem t=coordinate_normalized(imaginary,a);state=prior;return t;
}
Theorem complex_operation_coordinate(DefinitionState *s,Symbol op,bool imaginary,Symbol a,Symbol b) {
  DefinitionState *prior=state;state=s;Theorem t;
  if(op==require_complex_sub(s)) {
    Symbol projection=imaginary?require_complex_imag_part(s):require_complex_real_part(s);
    Symbol neg=require_complex_neg(s),add=require_complex_add(s),radd=require_real_add(s);
    t=proof_diagonal_congruence(projection,opened(op,a,b));
    t=chain(t,operation_projection(add,imaginary,a,unary(neg,b)));
    t=chain(t,proof_congruence(radd,proof_refl(unary(projection,a)),operation_projection(neg,imaginary,b,b)));
    t=chain(t,proof_symm(opened(require_real_sub(s),unary(projection,a),unary(projection,b))));
  } else t=operation_projection(op,imaginary,a,b);
  state=prior;return t;
}

Theorem complex_truth(DefinitionState *s,const char *name,Symbol a,Symbol b) {
  DefinitionState *prior=state;state=s;Theorem t=cpx_fact(name,a,b);state=prior;return t;
}
Theorem complex_pair_input_normalized(DefinitionState *s,Symbol a,Symbol b,bool second) {
  DefinitionState *prior=state;state=s;
  Theorem result=pair_input_normalized(a,b,second);state=prior;return result;
}
