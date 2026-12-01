/* The compiler's reverse index is a cardinality of a natural interval.
 * These three global facts are shared by all mask programs, not specialized
 * by direction, palette, graph, or mask. */
#include "internal.h"
#include "mask-program.h"
#include "definitions/four-color/masks.h"
#include "definitions/cardinals.h"
#include "definitions/arithmetic.h"
#include "definitions/set-theory.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/theorems.h"
#include "prover/sets/algebra.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/core/library.h"
#include "prover/core/profile.h"
#include <string.h>
typedef struct {DefinitionState*s;Symbol op,nat,succ,next,normal,nc,card;} Index;
static Theorem chain(Theorem a,Theorem b){
 if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
 return proof_trans(a,b);
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(t)));}
static Theorem qchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem exact(Theorem t){t=proof_equation(t);ThmBody d=view(get_thm(t)->f,equality_axioms.Eq);return eq_eliminate(proof_as_application(t,equality_axioms.Eq,d.x,d.y));}
static Theorem use(Theorem law,Theorem fact){
 law=proof_equation(law);ThmBody d=view(get_thm(law)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(fact)->x,law),fol_align_conclusion(fact,d.x));
}
static Theorem named(Index*c,unsigned family,const char*name,Symbol x,Symbol y){
 const DefinitionChallenge*q=family==0?set_theory_challenge(name):family==1?cardinal_challenge(name):arithmetic_challenge(name);
 Theorem t=family==0?require_set_theory_theorem(c->s,q):family==1?require_cardinal_theorem(c->s,q):require_arithmetic_theorem(c->s,q);
 t=chain(proof_equation(t),opened(definition_require(c->s,&q->recipe),X,Y));return proof_equation(proof_template_instantiate(t,x,y));
}
static Theorem refute(Theorem a,Theorem b){
 ThmBody g=view(get_thm(a)->x,boolean.And);Symbol atoms[]={g.x,g.y},target=term(boolean.Impl,g.x,unary(boolean.Not,g.y));
 Theorem t=chain(proof_equation(logic_refute(a,b)),boolean_equation(unary(boolean.Not,both(g.x,g.y)),target,2,atoms));
 return proof_as_application(t,boolean.Impl,g.x,unary(boolean.Not,g.y));
}
static Symbol pred(Symbol limit){return unary(boolean.Not,set_in(context.Bvar0,ctx_lift(limit)));}
static Symbol tail_set(Index*c,Symbol n,Symbol k){return set_difference(n,unary(c->succ,k));}
static Theorem normalize(Index*c,Symbol n,Theorem number){return use(named(c,2,"to-nat-identity",n,Y),number);}
PROFILE_STATIC_PROOF(successor,(Index*c,Symbol n,Theorem number),(c,n,number)){
 Theorem normal=normalize(c,n,number),value=fol_object_congruence(normal,unary(c->succ,context.Bvar0));
 FolFold raw;fol_unfold_begin(&raw,c->next);
 Theorem result=qchain(under(get_thm(number)->x,opened(c->next,n,n)),value);
 fol_fold_end(&raw);return result;
}
PROFILE_STATIC_PROOF(reverse_open,(Index*c,Symbol n,Symbol k,Theorem nn,Theorem nk),(c,n,k,nn,nk)){
 Symbol g=get_thm(nn)->x;
 Theorem pair=logic_eq_congruence(boolean.Pair,normalize(c,n,nn),successor(c,k,nk));
 Symbol body=unary(c->nc,set_difference(unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0)));
 Theorem t=fol_object_congruence(pair,body);
 FolFold raw,operator;fol_unfold_begin(&raw,c->next);fol_unfold_begin(&operator,c->op);
 t=qchain(under(g,opened(c->op,n,k)),t);
 fol_fold_end(&operator);fol_fold_end(&raw);return t;
}
static Theorem zero_card(Index*c){
 Theorem number=logic_from_truth(boolean.True,named(c,0,"nat-zero",X,Y));
 Theorem t=chain(opened(c->nc,boolean.False,boolean.False),
   proof_diagonal_congruence(c->normal,exact(named(c,1,"cardinality-empty",X,Y))));
 return chain(t,exact(logic_close(normalize(c,boolean.False,number))));
}
/* Selected prefixes are finite; retain the proved natural cardinal rather
 * than re-establishing finiteness through subset induction. */
static Theorem filtered_finite(Index*c,Symbol n,Symbol p,Theorem nn){
 Symbol g=get_thm(nn)->x;
 Theorem t=logic_from_truth(g,named(c,1,"natural-filter-valid",n,p));
 Symbol body=unary(c->nat,unary(c->card,set_select(context.Bvar0,ctx_comp(p,ctx_keep(context.Tail)))));
 return fol_eq_rewrite_bounded(t,fol_object_congruence(normalize(c,n,nn),body),NULL);
}
static Theorem filtered_card(Index*c,Symbol n,Symbol p,Theorem nn){
 Symbol selected=set_select(n,p);Theorem finite=filtered_finite(c,n,p,nn);
 return qchain(under(get_thm(nn)->x,opened(c->nc,selected,selected)),normalize(c,unary(c->card,selected),finite));
}
static Theorem ordinal(Index*c,Symbol n,Theorem number){return logic_and_left(fol_rewrite(number,opened(c->nat,n,n)));}
static Theorem last(Index*c){
 Symbol g=unary(c->nat,X),n=unary(c->succ,X);Theorem nx=logic_assume(g),nn=use(named(c,0,"nat-successor",X,Y),nx);
 Theorem t=reverse_open(c,n,X,nn,nx);
 t=qchain(t,under(g,proof_diagonal_congruence(c->nc,set_difference_self(n))));
 return qchain(t,under(g,zero_card(c)));
}
static Theorem step(Index*c){
 Symbol g=both(unary(c->nat,X),set_in(Y,X)),sn=unary(c->succ,X),sy=unary(c->succ,Y),p=pred(sy),old=tail_set(c,X,Y);
 Theorem nx=logic_and_left(logic_assume(g)),member=logic_and_right(logic_assume(g)),
   ny=use(named(c,0,"nat-member",X,Y),logic_assume(g)),ns=use(named(c,0,"nat-successor",X,Y),nx);
 Theorem trans=logic_and_left(fol_rewrite(ordinal(c,X,nx),opened(require_ordinal(c->s),X,X)));
 Theorem relation=use(named(c,0,"transitive-successor-subset",Y,X),trans);
 Theorem subset=fol_eq_rewrite_bounded(member,logic_eq_symmetry(relation),NULL);
 Symbol h=both(g,set_in(X,sy));
 Theorem self=logic_apply(bool_implication_transitive(logic_weaken(h,subset),set_subset_eliminate(X,sy,X)),logic_and_right(logic_assume(h)));
 Theorem outside=refute(self,logic_from_truth(h,named(c,0,"membership-irreflexive",X,Y)));
 Theorem left=qchain(reverse_open(c,sn,Y,ns,ny),filtered_card(c,sn,p,ns));
 Theorem count=use(named(c,1,"natural-filter-successor",X,p),nx);
 Symbol cv=unary(c->card,old),v=unary(c->next,cv),condition=ctx_let(X,p);
 count=fol_align_conclusion(count,eq_value(unary(c->card,set_select(sn,p)),ite(condition,v,cv)));
 Theorem select=chain(ite_same_then(condition,v,cv,v),ite_diagonal(condition,v));
 Theorem choice=proof_equation(eq_conditional_intro(condition,ite(condition,v,cv),v,select));
 Theorem hypothesis=fol_rewrite_reverse(outside,logic_round_result(fol_value(X,p)));
 count=qchain(count,use(choice,hypothesis));
 Theorem finite=filtered_finite(c,X,p,nx);
 count=qchain(count,successor(c,cv,finite));
 Theorem right=qchain(reverse_open(c,X,Y,nx,ny),filtered_card(c,X,p,nx));
 left=qchain(left,count);
 return qchain(left,fol_object_congruence(logic_eq_symmetry(right),unary(c->succ,context.Bvar0)));
}
static Theorem natural_card(Index*c,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x;Theorem normal=normalize(c,n,number);
 Theorem t=under(g,exact(named(c,1,"natural-cardinality",n,Y)));
 t=qchain(logic_eq_symmetry(fol_object_congruence(normal,unary(c->card,context.Bvar0))),t);
 return qchain(t,normal);
}
static Theorem zero_successor(Index*c,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x;
 Theorem t=fol_object_congruence(successor(c,n,number),set_in(boolean.False,context.Bvar0));
 t=qchain(logic_eq_symmetry(t),under(g,four_color_zero_successor_member(c->s,n)));
 return fol_align_conclusion(t,eq_value(set_in(boolean.False,unary(c->succ,n)),boolean.True));
}
static Theorem bound(Index*c){
 Symbol g=both(unary(c->nat,X),set_in(Y,X)),sy=unary(c->succ,Y),p=pred(sy),a=tail_set(c,X,Y),zero=boolean.False;
 Theorem nx=logic_and_left(logic_assume(g)),member=logic_and_right(logic_assume(g)),ny=use(named(c,0,"nat-member",X,Y),logic_assume(g));
 Theorem nonempty=set_member_nonempty(X,Y,member),order=use(named(c,0,"ordinal-zero-order",X,Y),ordinal(c,X,nx));
 Theorem zero_in=fol_eq_rewrite_bounded(nonempty,logic_eq_symmetry(order),NULL);
 Theorem zero_y=zero_successor(c,Y,ny);
 Theorem test=logic_eq_congruence(boolean.Not,zero_y,zero_y);
 test=qchain(under(g,fol_value(zero,p)),test);
 test=qchain(test,under(g,bool_evaluate(unary(boolean.Not,boolean.True))));
 test=logic_eq_congruence(conditional.Ite,test,under(g,proof_refl(term(boolean.Pair,boolean.True,boolean.False))));
 test=qchain(test,under(g,ite_false(boolean.True,boolean.False)));
 Theorem absent=qchain(under(g,set_select_membership(zero,X,p)),logic_eq_congruence(boolean.And,under(g,proof_refl(set_in(zero,X))),test));
 absent=qchain(absent,under(g,bool_and_false(set_in(zero,X))));
 Symbol h=both(g,eq_value(a,X));
 Theorem equal=logic_and_right(logic_assume(h));
 Theorem in_a=fol_eq_rewrite_bounded(logic_weaken(h,zero_in),logic_eq_argument(sets.In,logic_eq_symmetry(equal),zero,true),NULL);
 Theorem false_fact=fol_eq_rewrite_bounded(in_a,logic_weaken(h,absent),NULL);
 Theorem notfalse=logic_from_truth(h,proof_symm(bool_evaluate(unary(boolean.Not,boolean.False))));
 Theorem proper=refute(false_fact,notfalse);
 Theorem cardn=natural_card(c,X,nx);
 Theorem finite=fol_eq_rewrite_bounded(nx,fol_object_congruence(logic_eq_symmetry(cardn),unary(c->nat,context.Bvar0)),NULL);
 Theorem sub=logic_from_truth(g,proof_equation(set_select_subset(X,p)));
 Theorem smaller=use(named(c,1,"finite-proper-subset-cardinality",a,X),bool_implications_conjoin(finite,bool_implications_conjoin(sub,proper)));
 smaller=fol_eq_rewrite_bounded(smaller,logic_eq_argument(sets.In,cardn,unary(c->card,a),true),NULL);
 Theorem same=qchain(reverse_open(c,X,Y,nx,ny),filtered_card(c,X,p,nx));
 smaller=fol_eq_rewrite_bounded(smaller,logic_eq_argument(sets.In,logic_eq_symmetry(same),X,false),NULL);
 Theorem natural=logic_from_truth(g,named(c,1,"nat-cardinality-natural",a,Y));
 natural=fol_eq_rewrite_bounded(natural,fol_object_congruence(logic_eq_symmetry(reverse_open(c,X,Y,nx,ny)),unary(c->nat,context.Bvar0)),NULL);
 return bool_implications_conjoin(natural,smaller);
}
/* A semantic interval bijection, using the existing finite-cardinality shift
 * theorem. No induction over a reverse-index evaluator is needed. */
static Theorem translate(Index*c){
 Symbol g=both(unary(c->nat,X),unary(c->nat,Y)),sx=unary(c->succ,X),sy=unary(c->succ,Y),
  ssy=unary(c->succ,sy),p=pred(ssy),q=pred(sy),
  shifted=ctx_let(unary(c->succ,context.Bvar0),ctx_comp(p,ctx_keep(context.Tail)));
 Theorem nx=logic_and_left(logic_assume(g)),ny=logic_and_right(logic_assume(g)),
  nsx=use(named(c,0,"nat-successor",X,Y),nx),nsy=use(named(c,0,"nat-successor",Y,Y),ny);
 Theorem left=qchain(reverse_open(c,sx,sy,nsx,nsy),filtered_card(c,sx,p,nsx));
 Theorem split=use(named(c,1,"natural-filter-shift",X,p),nx);
 Theorem zero=zero_successor(c,sy,nsy);
 zero=logic_eq_congruence(boolean.Not,zero,zero);
 zero=qchain(under(g,fol_value(boolean.False,p)),zero);
 zero=qchain(zero,under(g,bool_evaluate(unary(boolean.Not,boolean.True))));
 Symbol count=unary(c->card,set_select(X,shifted)),next=unary(c->next,count);
 split=fol_align_conclusion(split,eq_value(unary(c->card,set_select(sx,p)),ite(ctx_let(boolean.False,p),next,count)));
 split=qchain(split,logic_eq_congruence(conditional.Ite,zero,under(g,proof_refl(term(boolean.Pair,next,count)))));
 split=qchain(split,under(g,ite_false(next,count)));
 Symbol all=term(quantifiers.AllImpl,set_in(context.Bvar0,ctx_lift(X)),eq_value(shifted,q)),
  i=fol_witness(all,false),h=both(g,set_in(i,X));
 Theorem ni=use(named(c,0,"nat-member",X,i),bool_implications_conjoin(logic_weaken(h,nx),logic_and_right(logic_assume(h))));
 Theorem order=use(named(c,0,"ordinal-successor-comparison",i,sy),
   bool_implications_conjoin(ordinal(c,i,ni),ordinal(c,sy,logic_weaken(h,nsy))));
 order=logic_eq_congruence(boolean.Not,order,order);
 order=fol_align_conclusion(order,eq_value(ctx_let(i,shifted),ctx_let(i,q)));
 Theorem pointwise=fol_all_intro(all,logic_curry(order));
 Theorem same=use(proof_equation(set_select_congruence(X,shifted,q)),pointwise);
 same=fol_object_congruence(same,unary(c->card,context.Bvar0));
 left=qchain(qchain(left,split),same);
 Theorem right=qchain(reverse_open(c,X,Y,nx,ny),filtered_card(c,X,q,nx));
 return qchain(left,logic_eq_symmetry(right));
}
static Theorem partition(Index*c){
 Symbol g=both(unary(c->nat,X),set_in(Y,X)),sy=unary(c->succ,Y),p=pred(sy),remaining=term(c->op,X,Y),add=require_integer_add(c->s);
 Theorem nx=logic_and_left(logic_assume(g)),ny=use(named(c,0,"nat-member",X,Y),logic_assume(g)),
  ns=use(named(c,0,"nat-successor",Y,Y),ny);
 Theorem trans=logic_and_left(fol_rewrite(ordinal(c,X,nx),opened(require_ordinal(c->s),X,X)));
 Theorem relation=use(named(c,0,"transitive-successor-subset",Y,X),trans);
 Theorem subset=fol_eq_rewrite_bounded(logic_and_right(logic_assume(g)),logic_eq_symmetry(relation),NULL);
 Theorem cn=natural_card(c,X,nx),cs=natural_card(c,sy,ns);
 Theorem finite=fol_eq_rewrite_bounded(nx,fol_object_congruence(logic_eq_symmetry(cn),unary(c->nat,context.Bvar0)),NULL);
 Theorem split=use(named(c,1,"finite-subset-split",sy,X),bool_implications_conjoin(finite,subset));
 Theorem tail=qchain(reverse_open(c,X,Y,nx,ny),filtered_card(c,X,p,nx));
 Symbol tailcard=unary(c->card,tail_set(c,X,Y));
 Theorem first=fol_object_congruence(cs,term(add,context.Bvar0,ctx_lift(tailcard)));
 Theorem second=fol_object_congruence(logic_eq_symmetry(tail),term(add,ctx_lift(sy),context.Bvar0));
 Theorem result=qchain(qchain(qchain(logic_eq_symmetry(cn),split),first),second);
 return fol_align_conclusion(logic_eq_symmetry(result),eq_value(term(add,sy,remaining),X));
}
static Theorem index_law(Index*c,const char*name,Symbol x,Symbol y){
 const DefinitionChallenge*q=four_color_finitary_challenge(name);
 theory_require(q!=NULL,"reverse-index prerequisite");
 Theorem t=require_four_color_finitary_theorem(c->s,q);
 t=chain(proof_equation(t),opened(definition_require(c->s,&q->recipe),X,Y));
 return proof_equation(proof_template_instantiate(t,x,y));
}
static Theorem argument(Symbol f,Theorem equality,Symbol fixed,bool second){
 return fol_object_congruence(equality,term(f,second?ctx_lift(fixed):context.Bvar0,second?context.Bvar0:ctx_lift(fixed)));
}
static Theorem integer_identity(Index*c,Symbol n,Theorem number){
 return use(named(c,2,"to-int-identity",n,Y),use(named(c,2,"int-natural",n,Y),number));
}
/* Translation preserves an open interval's size. The two partition equations
 * and additive cancellation prove this directly, without offset induction. */
static Theorem offset(Index*c){
 Symbol n=boolean.P0,k=boolean.P1,m=Y,add=require_integer_add(c->s),
  g=both(both(unary(c->nat,n),unary(c->nat,m)),set_in(k,n)),
  sn=term(add,m,n),sk=term(add,m,k),successorK=unary(c->succ,k),successorShift=unary(c->succ,sk),
  r=term(c->op,n,k),shifted=term(c->op,sn,sk);
 Theorem nn=logic_extract(g,unary(c->nat,n)),nm=logic_extract(g,unary(c->nat,m)),member=logic_extract(g,set_in(k,n)),
  nk=use(named(c,0,"nat-member",n,k),bool_implications_conjoin(nn,member));
 Theorem nsn=logic_and_left(use(named(c,2,"natural-add-interval",m,n),bool_implications_conjoin(nm,nn))),
  nsk=logic_and_left(use(named(c,2,"natural-add-interval",m,k),bool_implications_conjoin(nm,nk)));
 Theorem order=use(named(c,2,"natural-add-membership",term(boolean.Pair,k,n),m),
  bool_implications_conjoin(bool_implications_conjoin(nk,nn),nm));
 Theorem translated=fol_eq_rewrite_bounded(member,logic_eq_symmetry(order),NULL);
 Theorem oldPremise=bool_implications_conjoin(nn,member),newPremise=bool_implications_conjoin(nsn,translated);
 Theorem oldPart=use(index_law(c,"color-reverse-index-partition",n,k),oldPremise),
  newPart=use(index_law(c,"color-reverse-index-partition",sn,sk),newPremise);
 Theorem nr=logic_and_left(use(index_law(c,"color-reverse-index-bound",n,k),oldPremise)),
  nshifted=logic_and_left(use(index_law(c,"color-reverse-index-bound",sn,sk),newPremise));
 Theorem succ=argument(add,logic_eq_symmetry(use(named(c,2,"int-succ-natural",k,Y),nk)),m,true);
 succ=qchain(succ,under(g,exact(named(c,2,"int-add-succ-right",m,k))));
 succ=qchain(succ,use(named(c,2,"int-succ-natural",sk,Y),nsk));
 Theorem same=argument(add,logic_eq_symmetry(succ),r,false);
 same=qchain(same,under(g,exact(named(c,2,"int-add-assoc",term(boolean.Pair,m,successorK),r))));
 same=qchain(same,argument(add,oldPart,m,true));
 Theorem bothParts=qchain(newPart,logic_eq_symmetry(same));
 Theorem equal=use(named(c,2,"int-add-cancel-left",term(boolean.Pair,shifted,r),successorShift),bothParts);
 equal=qchain(qchain(logic_eq_symmetry(integer_identity(c,shifted,nshifted)),equal),integer_identity(c,r,nr));
 return equal;
}
Theorem four_color_mask_index(DefinitionState*s,const char*name){
 Index c={s,require_color_reverse_index(s),require_natural(s),require_successor(s),require_natural_successor(s),require_to_nat(s),require_nat_cardinality(s),require_cardinality(s)};
 bool islast=!strcmp(name,"color-reverse-index-last"),isstep=!strcmp(name,"color-reverse-index-step"),istranslate=!strcmp(name,"color-reverse-index-translate"),ispartition=!strcmp(name,"color-reverse-index-partition"),isoffset=!strcmp(name,"color-reverse-index-offset");
 if(islast){
  (void)named(&c,0,"nat-zero",X,Y);(void)named(&c,0,"nat-successor",X,Y);
  (void)named(&c,1,"cardinality-empty",X,Y);
 }else{
  (void)named(&c,0,"nat-member",X,Y);(void)named(&c,1,"natural-filter-valid",X,Y);
  if(isoffset){
   (void)index_law(&c,"color-reverse-index-partition",X,Y);(void)index_law(&c,"color-reverse-index-bound",X,Y);
   const char*deps[]={"natural-add-interval","natural-add-membership","int-succ-natural","int-add-succ-right","int-add-assoc","int-add-cancel-left","int-natural","to-int-identity"};
   for(unsigned i=0;i<8;++i)(void)named(&c,2,deps[i],X,Y);
  }else if(ispartition){
   (void)named(&c,0,"nat-successor",X,Y);(void)named(&c,0,"transitive-successor-subset",X,Y);
   (void)named(&c,1,"finite-subset-split",X,Y);(void)named(&c,1,"natural-cardinality",X,Y);
  }else if(istranslate){
   (void)named(&c,0,"nat-successor",X,Y);(void)named(&c,0,"ordinal-successor-comparison",X,Y);
   (void)named(&c,1,"natural-filter-shift",X,Y);(void)four_color_zero_successor_member(s,X);
  }else if(isstep){
   (void)named(&c,0,"nat-successor",X,Y);(void)named(&c,0,"membership-irreflexive",X,Y);
   (void)named(&c,0,"transitive-successor-subset",X,Y);(void)named(&c,1,"natural-filter-successor",X,Y);
  }else{
   (void)named(&c,0,"ordinal-zero-order",X,Y);(void)named(&c,1,"natural-cardinality",X,Y);
   (void)named(&c,1,"finite-proper-subset-cardinality",X,Y);(void)named(&c,1,"nat-cardinality-natural",X,Y);
   (void)four_color_zero_successor_member(s,X);
  }
 }
 (void)named(&c,2,"to-nat-identity",X,Y);
 FolOperator ops[]={{c.op,0,2},{c.nat,0,1},{c.succ,0,1},{c.next,0,1},{c.normal,0,1},{c.nc,0,1},{c.card,0,1},{prover_select(),2,2},{require_ordinal(s),0,1}};
 FolFold folds[9],data,addition,integerNext,integerNormal;fol_operators_begin(folds,9,ops);fol_fold_function_data_begin(&data,prover_select());
 if(ispartition||isoffset)fol_fold_begin(&addition,require_integer_add(s));
 if(isoffset){fol_fold_begin(&integerNext,require_integer_successor(s));fol_fold_begin(&integerNormal,require_to_int(s));}
 Theorem result=islast?last(&c):isstep?step(&c):istranslate?translate(&c):ispartition?partition(&c):isoffset?offset(&c):bound(&c);
 if(isoffset){fol_fold_end(&integerNormal);fol_fold_end(&integerNext);}
 if(ispartition||isoffset)fol_fold_end(&addition);
 fol_fold_end(&data);fol_operators_end(folds,9);return result;
}
