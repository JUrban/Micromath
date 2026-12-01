#include "boolean-support.h"
#include "definitions/boolean-support.h"
#include "definitions/cardinals.h"
#include "prover/sets/cardinals.h"
#include "prover/core/recipes.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"
static Symbol meet(Symbol a,Symbol b){return term(boolean.And,a,b);}
static Symbol neq0(Symbol a){return unary(boolean.Not,eq_value(a,boolean.False));}
static Symbol below(Symbol a,Symbol b){return eq_value(meet(a,b),a);}
static Symbol decides(Symbol a,Symbol b){return term(boolean.Or,eq_value(meet(a,b),boolean.False),below(a,b));}
static Theorem chain(Theorem a,Theorem b){if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));return proof_trans(a,b);}
static ThmBody app(Symbol x,Symbol f){Theorem d=theory_node(x).definition;theory_require(d&&get_thm(d)->f==f,"Boolean support head");return *get_thm(d);}
static Theorem opened(Symbol f,Symbol a,Symbol b){
 ScratchMark mark=theory_scratch_mark();ThmBody d=*get_thm(theory_node(f).definition);
 Theorem x=proof_template_substitute(d.x,a,b),y=d.x==d.y?x:proof_template_substitute(d.y,a,b);
 Theorem value=proof_app(d.f,get_thm(x)->out,get_thm(y)->out),out=theory_scratch_reserve(1);
 theory_require(rule_substitute2(theory_node(f).definition,x,y,value,out),"support definition instance");return theory_scratch_return(mark,proof_equation_symm(out));
}
static Theorem eq_under(Symbol g,Theorem e){return logic_from_truth(g,proof_equation(eq_introduce(e)));}
static Theorem eqchain(Theorem a,Theorem b){return logic_eq_transitive(a,b);}
static Theorem use(Theorem t,Theorem h){ThmBody q=app(get_thm(proof_equation(t))->f,boolean.Impl);return logic_apply(logic_from_truth(get_thm(h)->x,proof_equation(t)),fol_align_conclusion(h,q.x));}
/* Support order is Boolean meet containment, not membership/subset. */
static Theorem down_decides(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem dc){
 Symbol g=get_thm(ab)->x,z=eq_value(meet(b,c),boolean.False),o=below(b,c),atoms[]={a,b,c};Theorem branches[2];
 for(unsigned k=0;k<2;++k){Symbol h=meet(g,k?o:z);Theorem sub=logic_weaken(h,ab),old=logic_and_right(logic_assume(h));
  Theorem t=logic_eq_argument(boolean.And,logic_eq_symmetry(sub),c,false);
  t=eqchain(t,eq_under(h,boolean_equation(meet(meet(a,b),c),meet(a,meet(b,c)),3,atoms)));
  t=eqchain(t,logic_eq_argument(boolean.And,old,a,true));
  if(k)t=eqchain(t,sub);else t=eqchain(t,eq_under(h,bool_and_false(a)));
  branches[k]=logic_or_intro(t,k?eq_value(meet(a,c),boolean.False):below(a,c),k!=0);
 }
 return logic_or_cases(dc,branches[0],branches[1]);
}
static Symbol refine(Symbol mask,Symbol b){Symbol part=meet(mask,b);return ite(eq_value(part,boolean.False),mask,part);}
/* Nonzero refinement, containment, and decision of the new value. */
static Theorem selected(Theorem yes,Symbol a,Symbol b){
 Symbol c=get_thm(yes)->y;Theorem t=chain(ite_same_then(c,a,b,a),ite_diagonal(c,a));
 return use(proof_equation(eq_conditional_intro(c,ite(c,a,b),a,t)),logic_rewrite(yes,logic_proposition(c)));
}
static Theorem select_no(Theorem no,Symbol c,Symbol a,Symbol b){return eqchain(eq_under(get_thm(no)->x,proof_symm(ite_swap(c,b,a))),selected(no,b,a));}
static Theorem refinement(Symbol mask,Symbol b){
 Symbol nonzero=neq0(mask),part=meet(mask,b),test=eq_value(part,boolean.False),v=refine(mask,b),atoms[]={mask,b};Theorem branches[2];
 for(unsigned k=0;k<2;++k){Symbol h=meet(nonzero,k?unary(boolean.Not,test):test),chosen=k?part:mask;Theorem branch=logic_and_right(logic_assume(h));
  Theorem selection=k?select_no(branch,test,mask,part):selected(branch,mask,part);
  Theorem nz=k?branch:logic_and_left(logic_assume(h));
  Theorem sub=eq_under(h,boolean_equation(meet(chosen,mask),chosen,2,atoms));
  Theorem dc=k?logic_or_intro(eq_under(h,boolean_equation(meet(chosen,b),chosen,2,atoms)),eq_value(meet(chosen,b),boolean.False),true):logic_or_intro(branch,below(mask,b),false);
  nz=logic_eq_rewrite(nz,logic_eq_symmetry(fol_object_congruence(selection,neq0(context.Bvar0))));
  sub=logic_eq_rewrite(sub,logic_eq_symmetry(fol_object_congruence(selection,below(context.Bvar0,ctx_lift(mask)))));
  dc=logic_eq_rewrite(dc,logic_eq_symmetry(fol_object_congruence(selection,decides(context.Bvar0,ctx_lift(b)))));
  branches[k]=bool_implications_conjoin(nz,bool_implications_conjoin(sub,dc));
 }
 (void)v;return logic_or_cases(logic_from_truth(nonzero,proof_symm(bool_or_complement(test))),branches[0],branches[1]);
}
/* A support remains a support after taking a nonzero smaller mask. */
static Theorem support_down(DefinitionState*s,Symbol set,Symbol a,Symbol b,Theorem ab,Theorem nz,Theorem old){
 Symbol op=require_boolean_support(s),g=get_thm(ab)->x;Theorem d=opened(op,set,a),previous=fol_rewrite(old,opened(op,set,b));Symbol q=app(get_thm(d)->f,boolean.And).y,x=fol_witness(q,false),member=set_in(x,set),h=meet(g,member);
 Theorem values=logic_apply(fol_all_eliminate(logic_weaken(h,logic_and_right(previous)),x),logic_and_right(logic_assume(h)));
 Theorem decided=down_decides(a,b,x,logic_weaken(h,ab),values);
 Theorem all=fol_all_intro(q,logic_curry(decided));return fol_rewrite_reverse(bool_implications_conjoin(nz,all),d);
}
/* Existential support specification; the object X is a set of values. */
static Symbol witness_predicate(DefinitionState*s,Symbol set,Symbol mask){return term(quantifiers.ExistsAnd,term(require_boolean_support(s),ctx_lift(set),context.Bvar0),below(context.Bvar0,ctx_lift(mask)));}
static Symbol set_predicate(DefinitionState*s,Symbol set){
 Symbol b=context.Bvar0,exists=witness_predicate(s,ctx_lift(set),b);
 return term(quantifiers.AllImpl,neq0(b),exists);
}
static Theorem support_base(DefinitionState*s){
 Symbol p=set_predicate(s,boolean.False),mask=fol_witness(p,false),g=neq0(mask),op=require_boolean_support(s);
 Theorem d=opened(op,boolean.False,mask);Symbol q=app(get_thm(d)->f,boolean.And).y,x=fol_witness(q,false),h=meet(g,set_in(x,boolean.False));
 Theorem no=logic_rewrite(logic_and_right(logic_assume(h)),set_empty(x));Symbol goal=decides(mask,x);
 Theorem dc=logic_apply(logic_from_truth(h,boolean_tautology(term(boolean.Impl,boolean.False,goal),1,&goal)),no);
 Theorem all=fol_all_intro(q,logic_curry(dc));
 Theorem support=fol_rewrite_reverse(bool_implications_conjoin(logic_assume(g),all),d);
 Theorem sub=eq_under(g,bool_and_idempotent(mask));
 Theorem ex=fol_exists_intro(witness_predicate(s,boolean.False,mask),mask,bool_implications_conjoin(support,sub));
 return logic_close(fol_all_intro(p,logic_from_truth(boolean.True,proof_equation(ex))));
}
static Theorem below_trans(Symbol a,Symbol b,Symbol c,Theorem ab,Theorem bc){
 Symbol g=get_thm(ab)->x,atoms[]={a,b,c};
 Theorem t=logic_eq_argument(boolean.And,logic_eq_symmetry(ab),c,false);
 t=eqchain(t,eq_under(g,boolean_equation(meet(meet(a,b),c),meet(a,meet(b,c)),3,atoms)));
 t=eqchain(t,logic_eq_argument(boolean.And,bc,a,true));return eqchain(t,ab);
}
static Theorem support_adjoin(DefinitionState*s,Symbol set,Symbol x,Symbol m,Theorem old,Theorem nz,Theorem dc){
 Symbol op=require_boolean_support(s),un=set_union2(set,set_singleton(x)),g=get_thm(old)->x;Theorem d=opened(op,un,m),od=opened(op,set,m);
 Theorem previous=logic_and_right(fol_rewrite(old,od));Symbol q=app(get_thm(d)->f,boolean.And).y,z=fol_witness(q,false),h=meet(g,set_in(z,un));
 Theorem member=fol_rewrite(logic_and_right(logic_assume(h)),set_union2_membership(z,set,set_singleton(x)));
 member=fol_rewrite(member,proof_congruence(boolean.Or,proof_refl(set_in(z,set)),set_singleton_membership(z,x)));
 Symbol left=meet(h,set_in(z,set)),right=meet(h,eq_value(z,x));
 Theorem first=logic_apply(fol_all_eliminate(logic_weaken(left,previous),z),logic_and_right(logic_assume(left)));
 Theorem change=fol_object_congruence(logic_and_right(logic_assume(right)),decides(ctx_lift(m),context.Bvar0));
 Theorem second=logic_eq_rewrite(logic_weaken(right,dc),logic_eq_symmetry(change));
 Theorem all=fol_all_intro(q,logic_curry(logic_or_cases(member,first,second)));
 return fol_rewrite_reverse(bool_implications_conjoin(nz,all),d);
}
static Theorem evaluate_predicate(Symbol value,Symbol predicate){
 Theorem t=fol_value(value,predicate);Symbol p=get_thm(t)->f;
 t=chain(proof_diagonal_congruence(conditional.RoundBool,t),ite_round_definition(p));return chain(t,proof_symm(logic_proposition(p)));
}
static Theorem finite_support_build(void*data){
 DefinitionState*s=data;Symbol op=require_boolean_support(s),finite=require_finite(s),predicate=set_predicate(s,context.Bvar0);
 Theorem induction=cardinal_truth(s,"finite-induction",predicate,Y);
 FolOperator ops[]={{op,0,2},{finite,0,1},{sets.Union2,0,2},{sets.Singleton,0,1}};FolFold folds[4];fol_operators_begin(folds,4,ops);
 ThmBody law=app(get_thm(induction)->f,boolean.Impl),premise=app(law.x,boolean.And);Symbol q=premise.y,pair=fol_witness(q,false),set=unary(boolean.P0,pair),x=unary(boolean.P1,pair),un=set_union2(set,set_singleton(x));
 Theorem ev=fol_evaluate(pair,app(q,quantifiers.AllImpl).y);ThmBody edge=app(get_thm(ev)->f,boolean.Impl);
 Symbol fresh=unary(boolean.Not,set_in(x,set)),g=meet(fresh,edge.x),p=set_predicate(s,un),mask=fol_witness(p,false),h=meet(g,neq0(mask));
 Theorem hypothesis=fol_align_conclusion(logic_extract(h,edge.x),set_predicate(s,set));
 Theorem exists=logic_apply(fol_all_eliminate(hypothesis,mask),logic_and_right(logic_assume(h)));
 Symbol chosen=fol_witness(get_thm(exists)->y,true);Theorem witness=fol_exists_eliminate(exists);
 Theorem old=logic_and_left(witness),bound=logic_and_right(witness);
 Theorem od=opened(op,set,chosen);
 Theorem nz=logic_and_left(fol_rewrite(old,od));
 Theorem refined=use(refinement(chosen,x),nz);Symbol next=refine(chosen,x);
 Theorem nextnz=logic_and_left(refined),sub=logic_and_left(logic_and_right(refined)),decided=logic_and_right(logic_and_right(refined));
 Theorem smaller=support_down(s,set,next,chosen,sub,nextnz,old);
 Theorem enlarged=support_adjoin(s,set,x,next,smaller,nextnz,decided);
 Theorem nextbound=below_trans(next,chosen,mask,sub,bound);
 Theorem out=fol_exists_intro(witness_predicate(s,un,mask),next,bool_implications_conjoin(enlarged,nextbound));
 Theorem all=fol_all_intro(p,logic_curry(out));all=fol_align_conclusion(all,edge.y);
 Theorem step=fol_all_intro(q,logic_from_truth(boolean.True,proof_equation(logic_curry(all))));
 Theorem base=logic_from_truth(boolean.True,support_base(s));base=fol_rewrite_reverse(base,evaluate_predicate(boolean.False,predicate));
 Theorem done=use(induction,bool_implications_conjoin(base,step));
 Symbol targetguard=meet(unary(finite,X),neq0(Y));
 Theorem at=fol_all_eliminate(logic_from_truth(targetguard,logic_close(done)),X);
 at=logic_apply(at,logic_and_left(logic_assume(targetguard)));at=fol_align_conclusion(at,set_predicate(s,X));
 at=logic_apply(fol_all_eliminate(at,Y),logic_and_right(logic_assume(targetguard)));
 Symbol target=witness_predicate(s,X,Y);Theorem result=chain(proof_equation(at),fol_equal(get_thm(proof_equation(at))->f,term(boolean.Impl,targetguard,target)));
 fol_operators_end(folds,4);return proof_as_application(result,boolean.Impl,targetguard,target);
}
Theorem boolean_finite_support(DefinitionState*s){
 fol_prove_unary(require_finite(s));
 Symbol g=meet(unary(require_finite(s),X),neq0(Y)),p=witness_predicate(s,X,Y);
 return lemma_require("lemma.boolean.finite-support.v1",(ThmBody){boolean.True,boolean.Impl,g,p},finite_support_build,s);
}

/* Predicate truth/falsehood converted to equality only for propositions. */
static Theorem predicate_constant(Theorem fact,bool positive){
 Symbol g=get_thm(fact)->x,p=positive?get_thm(fact)->y:app(get_thm(fact)->y,boolean.Not).x;
 Symbol c=positive?boolean.True:boolean.False;
 Symbol first=term(boolean.Impl,p,c),second=term(boolean.Impl,c,p),given=get_thm(fact)->y;
 Theorem fw=bool_implication_transitive(fact,proof_as_application(boolean_tautology(term(boolean.Impl,given,first),1,&p),boolean.Impl,given,first));
 Theorem bw=bool_implication_transitive(fact,proof_as_application(boolean_tautology(term(boolean.Impl,given,second),1,&p),boolean.Impl,given,second));
 (void)g;return logic_equivalence(fw,bw);
}
static Theorem interpreted_value(Symbol mask,Symbol value,Theorem evaluation,Theorem nonzero,bool one){
 if(one)return predicate_constant(evaluation,true);
 Symbol g=get_thm(evaluation)->x;
 Theorem t=logic_eq_argument(equality_axioms.Eq,evaluation,mask,false);
 t=eqchain(t,eq_under(g,eq_symmetric_values(boolean.False,mask)));
 t=logic_eq_argument(boolean.Not,t,X,false);
 Theorem negative=logic_eq_rewrite(nonzero,logic_eq_symmetry(t));
 (void)value;return predicate_constant(negative,false);
}
static Theorem support_and_build(void*unused){
 (void)unused;Symbol m=boolean.P0,a=boolean.P1,b=Y,combined=below(m,meet(a,b)),parts=meet(below(m,a),below(m,b)),atoms[]={m,a,b};
 Theorem hypothesis=logic_assume(combined),pieces[2];
 for(unsigned k=0;k<2;++k){Symbol v=k?b:a;Theorem t=logic_eq_argument(boolean.And,logic_eq_symmetry(hypothesis),v,false);
  t=eqchain(t,eq_under(combined,boolean_equation(meet(meet(m,meet(a,b)),v),meet(m,meet(a,b)),3,atoms)));pieces[k]=eqchain(t,hypothesis);}
 Theorem fw=bool_implications_conjoin(pieces[0],pieces[1]),assumption=logic_assume(parts);
 Theorem bw=eq_under(parts,boolean_equation(meet(m,meet(a,b)),meet(meet(m,a),b),3,atoms));
 bw=eqchain(bw,logic_eq_argument(boolean.And,logic_and_left(assumption),b,false));bw=eqchain(bw,logic_and_right(assumption));
 return proof_equation(logic_close(logic_equivalence(logic_from_truth(boolean.True,proof_equation(fw)),logic_from_truth(boolean.True,proof_equation(bw)))));
}
Theorem boolean_support_and(void){Symbol m=boolean.P0,a=boolean.P1,b=Y,p=eq_value(below(m,meet(a,b)),meet(below(m,a),below(m,b)));return lemma_require("lemma.boolean.support-and.v1",(ThmBody){boolean.True,p,X,Y},support_and_build,NULL);}
static Symbol support_not_statement(Symbol m,Symbol a){return term(boolean.Impl,meet(neq0(m),decides(m,a)),meet(decides(m,unary(boolean.Not,a)),eq_value(below(m,unary(boolean.Not,a)),unary(boolean.Not,below(m,a)))));}
static Theorem support_not_build(void*unused){
 (void)unused;Symbol m=X,a=Y,not_a=unary(boolean.Not,a),part=meet(m,a),zero=eq_value(part,boolean.False),one=below(m,a),g=meet(neq0(m),decides(m,a)),atoms[]={m,a};Theorem branches[2];
 for(unsigned k=0;k<2;++k){Symbol h=meet(g,k?one:zero);Theorem evaluation=logic_and_right(logic_assume(h)),nz=logic_extract(h,neq0(m));
  Theorem t=eq_under(h,boolean_equation(meet(m,not_a),meet(m,unary(boolean.Not,part)),2,atoms));
  t=eqchain(t,logic_eq_argument(boolean.And,logic_eq_argument(boolean.Not,evaluation,X,false),m,true));
  Symbol reduced=meet(m,unary(boolean.Not,k?m:boolean.False));
  t=eqchain(t,eq_under(h,boolean_equation(reduced,k?boolean.False:m,1,&m)));
  Theorem decided=logic_or_intro(t,k?below(m,not_a):eq_value(meet(m,not_a),boolean.False),!k);
  Theorem av=interpreted_value(m,a,evaluation,nz,k!=0),nv=interpreted_value(m,not_a,t,nz,k==0);
  Theorem neg=logic_eq_argument(boolean.Not,av,X,false);
  neg=eqchain(neg,eq_under(h,bool_evaluate(unary(boolean.Not,k?boolean.True:boolean.False))));
  Theorem identity=eqchain(nv,logic_eq_symmetry(neg));branches[k]=bool_implications_conjoin(decided,identity);
 }
 return proof_equation(logic_or_cases(logic_and_right(logic_assume(g)),branches[0],branches[1]));
}
Theorem boolean_support_not(void){Symbol p=support_not_statement(X,Y);return lemma_require("lemma.boolean.support-not.v1",(ThmBody){boolean.True,p,X,Y},support_not_build,NULL);}
/* Vanishing of a join is the conjunction of vanishing of its summands.
 * Unlike truth of a join, this does not require a deciding support. */
static Theorem support_or_zero_build(void*unused){
 (void)unused;Symbol m=boolean.P0,a=boolean.P1,b=Y,join=term(boolean.Or,a,b),
  combined=eq_value(meet(m,join),boolean.False),za=eq_value(meet(m,a),boolean.False),zb=eq_value(meet(m,b),boolean.False),parts=meet(za,zb),atoms[]={m,a,b};
 Theorem pieces[2];
 for(unsigned k=0;k<2;++k){Symbol v=k?b:a;Theorem t=eq_under(combined,boolean_equation(meet(m,v),meet(meet(m,join),v),3,atoms));
  t=eqchain(t,logic_eq_argument(boolean.And,logic_assume(combined),v,false));
  pieces[k]=eqchain(t,eq_under(combined,boolean_equation(meet(boolean.False,v),boolean.False,1,&v)));}
 Theorem fw=bool_implications_conjoin(pieces[0],pieces[1]);
 Theorem bw=eq_under(parts,boolean_equation(meet(m,join),term(boolean.Or,meet(m,a),meet(m,b)),3,atoms));
 Theorem left=logic_eq_argument(boolean.Or,logic_and_left(logic_assume(parts)),meet(m,b),false);
 Theorem right=logic_eq_argument(boolean.Or,logic_and_right(logic_assume(parts)),boolean.False,true);
 bw=eqchain(bw,eqchain(left,right));bw=eqchain(bw,eq_under(parts,bool_evaluate(term(boolean.Or,boolean.False,boolean.False))));
 return proof_equation(logic_close(logic_equivalence(logic_from_truth(boolean.True,proof_equation(fw)),logic_from_truth(boolean.True,proof_equation(bw)))));
}
Theorem boolean_support_or_zero(void){Symbol m=boolean.P0,a=boolean.P1,b=Y,p=eq_value(eq_value(meet(m,term(boolean.Or,a,b)),boolean.False),meet(eq_value(meet(m,a),boolean.False),eq_value(meet(m,b),boolean.False)));return lemma_require("lemma.boolean.support-or-zero.v1",(ThmBody){boolean.True,p,X,Y},support_or_zero_build,NULL);}
/* Rounded inputs already have the same truth value on every nonzero support.
 * This is what preserves the original boundary coloring. */
static Symbol support_rounded_statement(Symbol m,Symbol a){return term(boolean.Impl,meet(neq0(m),eq_value(a,unary(conditional.RoundBool,a))),eq_value(below(m,a),a));}
static Theorem support_rounded_build(void*unused){
 (void)unused;Symbol m=X,a=Y,round=unary(conditional.RoundBool,a),g=meet(neq0(m),eq_value(a,round));
 Theorem h=logic_assume(g),result=logic_eq_argument(boolean.And,logic_and_right(h),m,true);
 Theorem t=proof_congruence(boolean.And,proof_refl(m),ite_round_definition(a));
 t=chain(t,fol_ite_argument(boolean.And,a,boolean.True,boolean.False,m,true));
 t=chain(t,ite_rewrite(proof_refl(a),boolean_equation(meet(m,boolean.True),m,1,&m),bool_and_false(m)));
 result=eqchain(result,eq_under(g,t));result=logic_eq_argument(equality_axioms.Eq,result,m,false);
 t=fol_ite_argument(equality_axioms.Eq,a,m,boolean.False,m,false);
 t=chain(t,ite_rewrite(proof_refl(a),proof_equation_symm(eq_reflexive(m)),eq_symmetric_values(boolean.False,m)));
 result=eqchain(result,eq_under(g,t));
 Theorem no=predicate_constant(logic_and_left(h),false);
 Theorem replace=fol_object_congruence(no,ite(ctx_lift(a),boolean.True,context.Bvar0));
 result=eqchain(result,replace);t=ite_boolean_selection(a,boolean.True,boolean.False);Symbol rb=ite_round(a);t=chain(t,boolean_equation(get_thm(t)->f,rb,1,&rb));result=eqchain(result,eq_under(g,t));
 t=proof_symm(ite_round_definition(a));result=eqchain(result,eq_under(g,t));result=eqchain(result,logic_eq_symmetry(logic_and_right(h)));
 return proof_equation(result);
}
Theorem boolean_support_rounded(void){Symbol p=support_rounded_statement(X,Y);return lemma_require("lemma.boolean.support-rounded.v1",(ThmBody){boolean.True,p,X,Y},support_rounded_build,NULL);}
