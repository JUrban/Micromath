#include "internal.h"
#include "structural-laws.h"
#include "definitions/four-color/ordered-trees.h"
#include "definitions/four-color/structure.h"
#include "definitions/four-color/bulk-tables.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/sets/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol low(Symbol a){return p0(p1(a));}
static Symbol high(Symbol a){return p1(p1(a));}
static Symbol rebase(Symbol b){return ctx_comp(b,ctx_keep(context.Tail));}
static Theorem chain(Theorem a,Theorem b){
 a=proof_equation(a);b=proof_equation(b);ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
 return proof_trans(a,b);
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(proof_equation(t))));}
static Theorem eqchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem apply(Theorem rule,Theorem premise){
 ThmBody implication=view(get_thm(rule)->y,boolean.Impl);
 return logic_apply(rule,fol_align_conclusion(premise,implication.x));
}
static Theorem rewrite(Theorem fact,Theorem equality){
 ThmBody e=view(get_thm(equality)->y,equality_axioms.Eq);
 return logic_eq_rewrite(fol_align_conclusion(fact,e.x),equality);
}
static Theorem use(Theorem rule,Theorem fact){
 ThmBody r=view(get_thm(rule)->f,boolean.Impl);
 return apply(logic_from_truth(get_thm(fact)->x,proof_equation(rule)),fol_align_conclusion(fact,r.x));
}
static Theorem exact(Theorem truth){
 truth=proof_equation(truth);ThmBody e=view(get_thm(truth)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,e.x,e.y));
}
static Theorem law(DefinitionState*s,const char*name,bool arith,Symbol a,Symbol b){
 const DefinitionChallenge*c=arith?arithmetic_challenge(name):set_theory_challenge(name);
 Theorem t=arith?require_arithmetic_theorem(s,c):require_set_theory_theorem(s,c);
 t=chain(t,opened(definition_require(s,&c->recipe),X,Y));return proof_equation(proof_template_instantiate(t,a,b));
}
/* All logical observations are Eq(round(value),True). This keeps induction
 * predicates syntactically propositional without unfolding their recursors. */
static Symbol observed(Symbol a){return eq_value(ite_round(a),boolean.True);}
static Symbol comparison(Symbol model,Symbol a,Symbol b){return observed(ctx_let(pair(a,b),p1(model)));}
static Symbol weak(Symbol model,Symbol a,Symbol b){return term(boolean.Or,eq_value(a,b),comparison(model,a,b));}
static Symbol outside(Symbol model,Symbol q,Symbol a){return term(boolean.Or,comparison(model,q,low(a)),comparison(model,high(a),q));}
static Theorem observation(Theorem fact,Symbol value,bool into){
 Theorem t=eq_round_true(value);if(into)t=proof_symm(t);
 return logic_rewrite(fol_align_conclusion(fact,get_thm(t)->out),t);
}
static Theorem selected(Theorem yes,Symbol a,Symbol b){
 Symbol c=get_thm(yes)->y;
 Theorem t=chain(ite_same_then(c,a,b,a),ite_diagonal(c,a));
 return use(proof_equation(eq_conditional_intro(c,ite(c,a,b),a,t)),logic_rewrite(yes,logic_proposition(c)));
}
static Theorem select_no(Theorem no,Symbol c,Symbol a,Symbol b){
 return eqchain(under(get_thm(no)->x,proof_symm(ite_swap(c,b,a))),selected(no,b,a));
}
typedef struct {
 DefinitionState*s;Symbol rec,fold,join,valid,faithful,strict,at,count,row,nat,norm,succ,su,len,seed,body;
 Theorem count_step,count_zero;
} QueryProof;
static QueryProof *active;
static Symbol run(QueryProof*p,Symbol n){return term(p->rec,pair(p->seed,n),p->body);}
static Symbol valid(QueryProof*p,Symbol model){return unary(p->valid,model);}
static Symbol prefix_claim(QueryProof*p,Symbol n,Symbol a,Symbol data,Symbol model){
 Symbol eq=eq_value(term(p->count,unary(p->succ,n),pair(p0(data),p1(data))),boolean.False),
  bounded=term(boolean.Impl,outside(model,p1(data),a),eq);
 return term(boolean.Impl,valid(p,model),term(boolean.Impl,observed(p0(a)),both(weak(model,low(a),high(a)),bounded)));
}
/* Open only the model contract and instantiate its quantified rules. */
static Theorem model_part(QueryProof*p,Theorem contract,bool order){
 Theorem parts=logic_rewrite(fol_align_conclusion(contract,valid(p,Y)),opened(p->valid,Y,Y));
 Theorem part=order?logic_and_right(parts):logic_and_left(parts);
 Symbol op=order?p->strict:p->faithful,arg=order?p1(Y):p0(Y);
 part=logic_rewrite(fol_align_conclusion(part,unary(op,arg)),opened(op,arg,arg));
 return part;
}
static Theorem faithful(QueryProof*p,Symbol value,Theorem contract,Theorem flag){
 Theorem all=model_part(p,contract,false); Theorem at=fol_all_eliminate(all,value); Symbol leaf=ctx_let(value,p0(Y));
 flag=observation(flag,p0(leaf),false);
 ThmBody implication=view(get_thm(at)->y,boolean.Impl);
 return apply(at,fol_align_conclusion(flag,implication.x));
}
static Theorem order_trans(QueryProof*p,Symbol a,Symbol b,Symbol c,Theorem contract,Theorem ab,Theorem bc){
 Theorem all=logic_and_right(model_part(p,contract,true)),at=fol_all_eliminate(all,pair(a,pair(b,c)));
 Theorem first=observation(ab,ctx_let(pair(a,b),p1(Y)),false),second=observation(bc,ctx_let(pair(b,c),p1(Y)),false);
 Theorem premise=bool_implications_conjoin(first,second);ThmBody imp=view(get_thm(at)->y,boolean.Impl);
 at=apply(at,fol_align_conclusion(premise,imp.x));
 return observation(at,ctx_let(pair(a,c),p1(Y)),true);
}
static Theorem no_self(QueryProof*p,Symbol a,Theorem contract){
 Theorem all=logic_and_left(model_part(p,contract,true)),at=fol_all_eliminate(all,a);
 Symbol value=ctx_let(pair(a,a),p1(Y));
 Theorem change=proof_diagonal_congruence(boolean.Not,proof_symm(eq_round_true(value)));
 return logic_rewrite(fol_align_conclusion(at,get_thm(change)->out),change);
}
/* irreflexivity turns either orientation of a strict comparison into !=. */
static Theorem distinct(QueryProof*p,Symbol a,Symbol b,Theorem contract,Theorem less){
 Symbol guard=get_thm(less)->x,same=eq_value(a,b),g=both(guard,same);
 Theorem replace=fol_object_congruence(logic_extract(g,same),comparison(rebase(Y),context.Bvar0,ctx_lift(b)));
 Theorem diagonal=rewrite(logic_weaken(g,less),replace),denied=no_self(p,b,logic_weaken(g,contract));
 diagonal=fol_align_conclusion(diagonal,comparison(Y,b,b));
 denied=fol_align_conclusion(denied,unary(boolean.Not,comparison(Y,b,b)));
 Theorem contradiction=logic_contradiction(diagonal,denied,boolean.False);
 Theorem curried=logic_curry(contradiction);
 Symbol imp=term(boolean.Impl,same,boolean.False),neg=unary(boolean.Not,same);
 return logic_rewrite(curried,boolean_equation(imp,neg,1,&same));
}
static Theorem weak_then_strict(QueryProof*p,Symbol a,Symbol b,Symbol c,Theorem contract,Theorem ab,Theorem bc){
 ab=fol_align_conclusion(ab,weak(Y,a,b));
 Symbol g=get_thm(ab)->x,same=eq_value(a,b),strict=comparison(Y,a,b),g0=both(g,same),g1=both(g,strict);
 Theorem equal=fol_object_congruence(logic_eq_symmetry(logic_extract(g0,same)),comparison(rebase(Y),context.Bvar0,ctx_lift(c)));
 equal=rewrite(logic_weaken(g0,bc),equal);
 Theorem trans=order_trans(p,a,b,c,logic_weaken(g1,contract),logic_extract(g1,strict),logic_weaken(g1,bc));
 return logic_or_cases(ab,fol_align_conclusion(equal,comparison(Y,a,c)),fol_align_conclusion(trans,comparison(Y,a,c)));
}
static Theorem strict_then_weak(QueryProof*p,Symbol a,Symbol b,Symbol c,Theorem contract,Theorem ab,Theorem bc){
 bc=fol_align_conclusion(bc,weak(Y,b,c));
 Symbol g=get_thm(bc)->x,same=eq_value(b,c),strict=comparison(Y,b,c),g0=both(g,same),g1=both(g,strict);
 Theorem equal=fol_object_congruence(logic_extract(g0,same),comparison(rebase(Y),ctx_lift(a),context.Bvar0));
 equal=rewrite(logic_weaken(g0,ab),equal);
 Theorem trans=order_trans(p,a,b,c,logic_weaken(g1,contract),logic_weaken(g1,ab),logic_extract(g1,strict));
 return logic_or_cases(bc,fol_align_conclusion(equal,comparison(Y,a,c)),fol_align_conclusion(trans,comparison(Y,a,c)));
}
static Theorem normal(QueryProof*p,Symbol n,Theorem number){return use(law(p->s,"to-nat-identity",true,n,Y),number);}
static Theorem successor(QueryProof*p,Symbol n,Theorem number){
 return eqchain(under(get_thm(number)->x,opened(p->su,n,n)),fol_object_congruence(normal(p,n,number),unary(p->succ,context.Bvar0)));
}
static Theorem count_step(QueryProof*p,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x,b=context.Bvar0;
 Theorem t=logic_eq_symmetry(fol_object_congruence(successor(p,n,number),term(p->count,b,ctx_lift(pair(p0(X),p1(X))))));
 t=eqchain(t,under(g,proof_equation(proof_template_instantiate(p->count_step,n,pair(p0(X),p1(X))))));
 Symbol body=ite(term(p->row,b,ctx_lift(pair(p0(X),p1(X)))),unary(p->su,term(p->count,b,ctx_lift(pair(p0(X),p1(X))))),term(p->count,b,ctx_lift(pair(p0(X),p1(X)))));
 t=eqchain(t,fol_object_congruence(normal(p,n,number),body));
 Theorem row=opened(p->row,n,pair(p0(X),p1(X)));ThmBody e=view(get_thm(row)->f,equality_axioms.Eq);
 Symbol desired=eq_value(term(p->at,p0(X),n),p1(X));row=chain(row,fol_equal(e.out,desired));
 Theorem choose=ite_rewrite(row,proof_refl(unary(p->su,term(p->count,n,pair(p0(X),p1(X))))),proof_refl(term(p->count,n,pair(p0(X),p1(X)))));
 return eqchain(t,under(g,choose));
}
/* Exclude a query outside the two endpoints of a faithful singleton leaf. */
static Theorem leaf_outside(QueryProof*p,Symbol item,Theorem endpoints,Theorem contract,Theorem bounds){
 Symbol leaf=ctx_let(item,p0(Y)),q=p1(X);
 bounds=fol_align_conclusion(bounds,outside(Y,q,leaf));
 Symbol g=get_thm(bounds)->x,
  left=comparison(Y,q,low(leaf)),right=comparison(Y,high(leaf),q),g0=both(g,left),g1=both(g,right);
 Theorem lo=logic_and_left(endpoints),hi=logic_and_right(endpoints);
 Theorem less=fol_object_congruence(logic_weaken(g0,lo),comparison(rebase(Y),ctx_lift(q),context.Bvar0));
 less=rewrite(logic_extract(g0,left),less);
 Theorem no0=distinct(p,q,item,logic_weaken(g0,contract),less);
 no0=logic_rewrite(no0,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(q,item)));
 Theorem greater=fol_object_congruence(logic_weaken(g1,hi),comparison(rebase(Y),context.Bvar0,ctx_lift(q)));
 greater=rewrite(logic_extract(g1,right),greater);
 Theorem no1=distinct(p,item,q,logic_weaken(g1,contract),greater);
 return logic_or_cases(bounds,no0,no1);
}
static Theorem observation_binary(Symbol op,Symbol a,Symbol b){
 Theorem t=chain(eq_round_true(term(op,a,b)),ite_round_boolean(op,a,b));
 return chain(t,proof_congruence(op,proof_symm(eq_round_true(a)),proof_symm(eq_round_true(b))));
}
static Theorem summary_step(QueryProof*p,Symbol n,Theorem number){
 Symbol g=get_thm(number)->x;
 Theorem t=use(law(p->s,"nat-recursion-successor",false,pair(p->seed,n),p->body),number);
 ThmBody e=view(get_thm(t)->y,equality_axioms.Eq),call=view(e.y,context.Let);
 t=eqchain(t,under(g,fol_value(call.x,call.y)));
 Symbol old=run(p,n),item=term(p->at,p0(X),unary(p->su,n)),leaf=ctx_let(item,p0(Y)),
  joined=term(p->join,pair(old,leaf),p1(Y));
 t=fol_align_conclusion(t,eq_value(run(p,unary(p->succ,n)),joined));
 Theorem join=opened(p->join,pair(old,leaf),p1(Y));
 t=eqchain(t,under(g,join));
 Symbol b=context.Bvar0,nextleaf=ctx_let(term(p->at,ctx_lift(p0(X)),b),rebase(p0(Y))),
  value=pair(both(ctx_lift(p0(old)),both(p0(nextleaf),ctx_let(pair(ctx_lift(high(old)),low(nextleaf)),rebase(p1(Y))))),pair(ctx_lift(low(old)),high(nextleaf)));
 return eqchain(t,fol_object_congruence(successor(p,n,number),value));
}
static Theorem count_avoids_step(QueryProof*p,Symbol n,Theorem number,Theorem different,Theorem previous){
 Symbol c=eq_value(term(p->at,p0(X),n),p1(X)),old=term(p->count,n,pair(p0(X),p1(X)));
 Theorem t=count_step(p,n,number);
 t=eqchain(t,select_no(different,c,unary(p->su,old),old));return eqchain(t,previous);
}
static Theorem prefix_step(Symbol n,Theorem number,Theorem hypothesis){
 QueryProof*p=active;Symbol sn=unary(p->succ,n),old=run(p,n),next=run(p,sn),
  v=valid(p,Y),flag=observed(p0(next)),base=get_thm(number)->x,g=both(both(base,v),flag),
  item=term(p->at,p0(X),sn),leaf=ctx_let(item,p0(Y)),lo=low(old),hi=high(old),q=p1(X),
  rawcmp=ctx_let(pair(hi,low(leaf)),p1(Y)),
  flags=both(p0(old),both(p0(leaf),rawcmp)),joined=pair(flags,pair(lo,high(leaf)));
 Theorem contract=logic_extract(g,v);number=logic_weaken(g,number);
 Theorem step=summary_step(p,n,number);step=fol_align_conclusion(step,eq_value(next,joined));
 Theorem flags_eq=fol_object_congruence(step,observed(p0(context.Bvar0)));
 flags_eq=fol_align_conclusion(flags_eq,eq_value(flag,observed(flags)));
 Theorem parts=rewrite(logic_extract(g,flag),flags_eq);
 Theorem split=observation_binary(boolean.And,p0(old),both(p0(leaf),rawcmp));
 split=chain(split,proof_congruence(boolean.And,proof_refl(observed(p0(old))),observation_binary(boolean.And,p0(leaf),rawcmp)));
 parts=logic_rewrite(parts,split);
 Theorem oldflag=logic_and_left(parts),leaf_flag=logic_and_left(logic_and_right(parts)),edge=logic_and_right(logic_and_right(parts));
 hypothesis=fol_align_conclusion(hypothesis,prefix_claim(p,n,old,X,Y));
 Theorem ih=apply(apply(logic_weaken(g,hypothesis),contract),oldflag);
 Theorem oldweak=logic_and_left(ih),oldzero=logic_and_right(ih),ends=faithful(p,item,contract,leaf_flag);
 ends=fol_align_conclusion(ends,both(eq_value(low(leaf),item),eq_value(high(leaf),item)));
 Theorem same=logic_eq_transitive(logic_and_left(ends),logic_eq_symmetry(logic_and_right(ends)));
 Theorem tohigh=fol_object_congruence(same,comparison(rebase(Y),ctx_lift(hi),context.Bvar0));
 Theorem high_edge=rewrite(edge,tohigh);
 Theorem full_edge=weak_then_strict(p,lo,hi,high(leaf),contract,oldweak,high_edge);
 Theorem newweak=logic_or_intro(full_edge,eq_value(lo,high(leaf)),true);
 Theorem weak_eq=fol_object_congruence(step,weak(rebase(Y),low(context.Bvar0),high(context.Bvar0)));
 newweak=rewrite(newweak,logic_eq_symmetry(weak_eq));
 // Resolve the two exterior-query cases. Each performs one counter update.
 Symbol bound=outside(Y,q,next),h=both(g,bound),left=comparison(Y,q,lo),right=comparison(Y,high(leaf),q);
 Theorem outside_eq=fol_object_congruence(logic_weaken(h,step),outside(rebase(Y),ctx_lift(q),context.Bvar0));
 Theorem exterior=rewrite(logic_extract(h,bound),outside_eq);
 exterior=fol_align_conclusion(exterior,term(boolean.Or,left,right));Theorem results[2];
 for(unsigned side=0;side<2;++side){
  Symbol branch=both(h,side?right:left);
  Theorem cb=logic_weaken(branch,contract),eb=logic_weaken(branch,ends),previous;
  Theorem leafbound,priorbound;
  if(!side){
   Theorem qhi=strict_then_weak(p,q,lo,hi,cb,logic_extract(branch,left),logic_weaken(branch,oldweak));
   Theorem qleaf=order_trans(p,q,hi,low(leaf),cb,qhi,logic_weaken(branch,edge));
   leafbound=logic_or_intro(qleaf,right,false);
   priorbound=logic_or_intro(logic_extract(branch,left),comparison(Y,hi,q),false);
  }else{
   Theorem hiq=order_trans(p,hi,high(leaf),q,cb,logic_weaken(branch,high_edge),logic_extract(branch,right));
   priorbound=logic_or_intro(hiq,left,true);
   leafbound=logic_or_intro(logic_extract(branch,right),comparison(Y,q,low(leaf)),true);
  }
  previous=apply(logic_weaken(branch,oldzero),priorbound);
  Theorem different=leaf_outside(p,item,eb,cb,leafbound);
  Theorem ns=use(law(p->s,"nat-successor",false,n,Y),logic_weaken(branch,number));
  results[side]=count_avoids_step(p,sn,ns,different,previous);
 }
 Theorem zero=logic_curry(logic_or_cases(exterior,results[0],results[1]));
 return logic_curry(logic_curry(bool_implications_conjoin(newweak,zero)));
}
static Symbol predicate(QueryProof*p){
 Symbol b=context.Bvar0,a=term(p->rec,pair(ctx_lift(p->seed),b),rebase(p->body)),data=ctx_lift(X),model=rebase(Y),
  result=prefix_claim(p,b,a,data,model);
 // The validity assertion is an outer fact. Rebase only stored model bodies.
 ThmBody outer=view(result,boolean.Impl);
 return term(boolean.Impl,ctx_lift(valid(p,Y)),outer.y);
}
static Theorem prefix_build(void*data){
 QueryProof*p=data;Symbol z=boolean.False,a=run(p,z),v=valid(p,Y),f=observed(p0(a)),g=both(v,f),item=term(p->at,p0(X),z),leaf=ctx_let(item,p0(Y));
 Theorem zero=exact(law(p->s,"nat-recursion-zero",false,p->seed,p->body));zero=chain(zero,fol_equal(get_thm(zero)->f,leaf));
 Theorem viewed=fol_object_congruence(under(g,zero),observed(p0(context.Bvar0)));
 Theorem flag=rewrite(logic_extract(g,f),viewed),contract=logic_extract(g,v),ends=faithful(p,item,contract,flag);
 ends=fol_align_conclusion(ends,both(eq_value(low(leaf),item),eq_value(high(leaf),item)));
 Theorem equal=logic_eq_transitive(logic_and_left(ends),logic_eq_symmetry(logic_and_right(ends)));
 Theorem w=logic_or_intro(equal,comparison(Y,low(leaf),high(leaf)),false);
 Theorem wview=fol_object_congruence(under(g,zero),weak(rebase(Y),low(context.Bvar0),high(context.Bvar0)));
 w=rewrite(w,logic_eq_symmetry(wview));
 Symbol exterior=outside(Y,p1(X),a),h=both(g,exterior);
 Theorem outview=fol_object_congruence(under(h,zero),outside(rebase(Y),ctx_lift(p1(X)),context.Bvar0));
 Theorem bounds=rewrite(logic_extract(h,exterior),outview);
 Theorem different=leaf_outside(p,item,logic_weaken(h,ends),logic_weaken(h,contract),bounds);
 Theorem number=logic_from_truth(h,law(p->s,"nat-zero",false,X,Y)),previous=under(h,proof_equation(proof_template_instantiate(p->count_zero,X,pair(p0(X),p1(X)))));
 Theorem count=count_avoids_step(p,z,number,different,previous);
 Theorem base=proof_equation(logic_curry(bool_implications_conjoin(w,logic_curry(count))));
 QueryProof*saved=active;active=p;
 Theorem all=arithmetic_natural_induction(p->s,predicate(p),base,prefix_step,p->norm);active=saved;
 return proof_equation(all);
}
static Theorem prefix_theorem(QueryProof*p){
 Symbol target=quant_all_implies(unary(p->nat,context.Bvar0),predicate(p));
 return lemma_require("lemma.fourcolor.summary.exterior-count-prefix.v1",(ThmBody){boolean.True,target,X,Y},prefix_build,p);
}
/* A successful strict prefix contains any query at most once. Keep the
 * exterior-count proof separate and retrieve it once before this induction. */
static Theorem exterior_prefix;
static Symbol counted(QueryProof*p,Symbol n,Symbol data){
 return term(p->count,unary(p->succ,n),pair(p0(data),p1(data)));
}
static Symbol zero_or_one(QueryProof*p,Symbol value){
 return term(boolean.Or,eq_value(value,boolean.False),eq_value(value,unary(p->su,boolean.False)));
}
static Symbol unique_claim(QueryProof*p,Symbol n,Symbol a,Symbol data,Symbol model){
 return term(boolean.Impl,valid(p,model),term(boolean.Impl,observed(p0(a)),zero_or_one(p,counted(p,n,data))));
}
static Symbol unique_predicate(QueryProof*p){
 Symbol b=context.Bvar0,a=term(p->rec,pair(ctx_lift(p->seed),b),rebase(p->body));
 return term(boolean.Impl,ctx_lift(valid(p,Y)),term(boolean.Impl,observed(p0(a)),zero_or_one(p,counted(p,b,ctx_lift(X)))));
}
static Theorem cases(Symbol guard,Symbol condition){
 Symbol disj=term(boolean.Or,condition,unary(boolean.Not,condition));
 return logic_from_truth(guard,proof_symm(boolean_equation(disj,boolean.True,1,&condition)));
}
static Theorem unique_step(Symbol n,Theorem number,Theorem hypothesis){
 QueryProof*p=active;Symbol sn=unary(p->succ,n),old=run(p,n),next=run(p,sn),
  v=valid(p,Y),flag=observed(p0(next)),g=both(both(get_thm(number)->x,v),flag),
  item=term(p->at,p0(X),sn),leaf=ctx_let(item,p0(Y)),q=p1(X),
  rawcmp=ctx_let(pair(high(old),low(leaf)),p1(Y)),
  flags=both(p0(old),both(p0(leaf),rawcmp));
 number=logic_weaken(g,number);Theorem contract=logic_extract(g,v);
 Theorem step=summary_step(p,n,number);
 Theorem flagview=fol_object_congruence(step,observed(p0(context.Bvar0)));
 flagview=fol_align_conclusion(flagview,eq_value(flag,observed(flags)));
 Theorem parts=rewrite(logic_extract(g,flag),flagview);
 Theorem split=observation_binary(boolean.And,p0(old),both(p0(leaf),rawcmp));
 split=chain(split,proof_congruence(boolean.And,proof_refl(observed(p0(old))),observation_binary(boolean.And,p0(leaf),rawcmp)));
 parts=logic_rewrite(parts,split);
 Theorem oldflag=logic_and_left(parts),leaf_flag=logic_and_left(logic_and_right(parts)),edge=logic_and_right(logic_and_right(parts));
 hypothesis=fol_align_conclusion(hypothesis,unique_claim(p,n,old,X,Y));
 Theorem prior=apply(apply(logic_weaken(g,hypothesis),contract),oldflag);
 Theorem ends=faithful(p,item,contract,leaf_flag);
 ends=fol_align_conclusion(ends,both(eq_value(low(leaf),item),eq_value(high(leaf),item)));
 Theorem bound=rewrite(edge,fol_object_congruence(logic_and_left(ends),comparison(rebase(Y),ctx_lift(high(old)),context.Bvar0)));
 Symbol equal=eq_value(item,q),yes=both(g,equal),no=both(g,unary(boolean.Not,equal)),one=unary(p->su,boolean.False),
  previous=counted(p,n,X),current=counted(p,sn,X);
 Theorem newnumber=use(law(p->s,"nat-successor",false,n,Y),number);
 Theorem update=count_step(p,sn,newnumber);
 // Equal entry: the query was above the old prefix, so its old count was zero.
 Theorem beyond=rewrite(logic_weaken(yes,bound),fol_object_congruence(logic_extract(yes,equal),comparison(rebase(Y),ctx_lift(high(old)),context.Bvar0)));
 beyond=fol_align_conclusion(beyond,comparison(Y,high(old),q));
 beyond=logic_or_intro(beyond,comparison(Y,q,low(old)),true);
 Theorem zero=fol_all_eliminate(logic_from_truth(yes,exterior_prefix),n);
 zero=apply(zero,logic_weaken(yes,number));zero=fol_align_conclusion(zero,prefix_claim(p,n,old,X,Y));
 zero=apply(apply(zero,logic_weaken(yes,contract)),logic_weaken(yes,oldflag));
 zero=apply(logic_and_right(zero),beyond);
 Theorem y=eqchain(logic_weaken(yes,update),selected(logic_extract(yes,equal),unary(p->su,previous),previous));
 y=eqchain(y,fol_object_congruence(zero,unary(p->su,context.Bvar0)));
 y=fol_align_conclusion(y,eq_value(current,one));y=logic_or_intro(y,eq_value(current,boolean.False),true);
 // Different entry: reuse the predecessor's zero-or-one alternative directly.
 Theorem neq=eqchain(logic_weaken(no,update),select_no(logic_extract(no,unary(boolean.Not,equal)),equal,unary(p->su,previous),previous));
 neq=fol_object_congruence(neq,zero_or_one(p,context.Bvar0));
 Theorem other=rewrite(logic_weaken(no,prior),logic_eq_symmetry(neq));
 other=fol_align_conclusion(other,zero_or_one(p,current));
 return logic_curry(logic_curry(logic_or_cases(cases(g,equal),y,other)));
}
static Theorem unique_build(void*data){
 QueryProof*p=data;Symbol z=boolean.False,v=valid(p,Y),flag=observed(p0(run(p,z))),g=both(v,flag),
  current=counted(p,z,X),item=term(p->at,p0(X),z),equal=eq_value(item,p1(X)),one=unary(p->su,z);
 Theorem number=logic_from_truth(g,law(p->s,"nat-zero",false,X,Y));
 Theorem update=count_step(p,z,number),empty=proof_equation(proof_template_instantiate(p->count_zero,X,pair(p0(X),p1(X))));
 Theorem simplified=ite_rewrite(proof_refl(equal),proof_diagonal_congruence(p->su,empty),empty);
 update=eqchain(update,under(g,simplified));
 Symbol yes=both(g,equal),no=both(g,unary(boolean.Not,equal));
 Theorem y=eqchain(logic_weaken(yes,update),selected(logic_extract(yes,equal),one,z));
 y=logic_or_intro(fol_align_conclusion(y,eq_value(current,one)),eq_value(current,z),true);
 Theorem other=eqchain(logic_weaken(no,update),select_no(logic_extract(no,unary(boolean.Not,equal)),equal,one,z));
 other=logic_or_intro(fol_align_conclusion(other,eq_value(current,z)),eq_value(current,one),false);
 Theorem base=proof_equation(logic_curry(logic_or_cases(cases(g,equal),y,other)));
 QueryProof*saved=active;active=p;
 Theorem all=arithmetic_natural_induction(p->s,unique_predicate(p),base,unique_step,p->norm);active=saved;
 return proof_equation(all);
}
static Theorem unique_theorem(QueryProof*p){
 Theorem saved=exterior_prefix;exterior_prefix=prefix_theorem(p);
 Symbol target=quant_all_implies(unary(p->nat,context.Bvar0),unique_predicate(p));
 Theorem result=lemma_require("lemma.fourcolor.summary.unique-count-prefix.v1",(ThmBody){boolean.True,target,X,Y},unique_build,p);
 exterior_prefix=saved;return result;
}
static QueryProof prepare(DefinitionState*s){
 QueryProof p={.s=s};p.rec=require_natural_recursion(s);p.fold=four_color_summary_require(s,GS_FOLD);p.join=four_color_summary_require(s,GS_JOIN);
 p.valid=four_color_summary_require(s,GS_VALID);p.faithful=four_color_summary_require(s,GS_FAITHFUL);p.strict=four_color_summary_require(s,GS_STRICT_ORDER);
 p.at=four_color_structure_require(s,SC_AT);p.count=four_color_structure_require(s,SC_COUNT);p.row=four_color_structure_require(s,SC_COUNT_ROW);
 p.nat=require_natural(s);p.norm=require_to_nat(s);p.succ=require_successor(s);p.su=require_natural_successor(s);p.len=require_list_length(s);
 Symbol n=unary(p.norm,X),c=term(p.count,n,Y);
 p.count_step=four_color_structural_law(s,"4-step",term(p.count,unary(p.su,X),Y),ite(term(p.row,n,Y),unary(p.su,c),c));
 p.count_zero=four_color_structural_law(s,"4-zero",term(p.count,boolean.False,Y),boolean.False);
 const char*deps[]={"nat-recursion-zero","nat-recursion-successor","nat-weak-induction","nat-zero","nat-successor","nat-predecessor"};
 for(size_t i=0;i<sizeof deps/sizeof*deps;++i)(void)law(s,deps[i],false,X,Y);
 (void)law(s,"to-nat-identity",true,X,Y);
 return p;
}
/* Preserve the successful raw prefix behind a nonempty whole summary. */
static FourColorSummaryPrefix successful_prefix(QueryProof*p,Theorem opened_fold,Theorem sf,Theorem*raw_success){
 ThmBody sel=view(get_thm(opened_fold)->f,conditional.Ite),branches=view(sel.y,boolean.Pair);
 // A successful fold is nonempty; only this small selection is inspected.
 Symbol empty=sel.x,nonempty=unary(boolean.Not,empty),rawflag=p0(branches.y);
 Theorem flagview=proof_diagonal_congruence(boolean.P0,opened_fold);
 flagview=chain(flagview,fol_ite_argument(boolean.P0,empty,branches.x,branches.y,branches.x,false));
 flagview=chain(flagview,ite_rewrite(proof_refl(empty),fol_equal(p0(branches.x),boolean.False),proof_refl(rawflag)));
 flagview=chain(flagview,proof_symm(ite_swap(empty,rawflag,boolean.False)));
 flagview=chain(flagview,ite_boolean_and(nonempty,rawflag));
 flagview=chain(flagview,proof_congruence(boolean.And,proof_symm(logic_proposition(nonempty)),proof_refl(rawflag)));
 Theorem flagobs=proof_congruence(equality_axioms.Eq,ite_rewrite(flagview,proof_refl(boolean.True),proof_refl(boolean.False)),proof_refl(boolean.True));
 flagobs=chain(flagobs,observation_binary(boolean.And,nonempty,rawflag));
 Theorem fp=logic_rewrite(sf,flagobs),ne=observation(logic_and_left(fp),nonempty,false);
 ne=logic_rewrite(ne,proof_symm(logic_proposition(nonempty)));
 *raw_success=logic_and_right(fp);
 return four_color_summary_prefix_view(p->s,p0(X),Y,ne);
}
static Theorem count_zero_derive(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();QueryProof p=prepare(s);
 FolOperator ops[]={{p.rec,2,2},{p.fold,0,2},{p.join,2,2},{p.count,0,2},{p.row,0,2},{p.at,0,2},
  {p.nat,0,1},{p.norm,0,1},{p.succ,0,1},{p.su,0,1},{p.len,0,1},{four_color_structure_require(s,SC_SUB),0,2},
  {p.valid,0,1},{p.faithful,1,1},{p.strict,1,1}};
 FolFold folds[15];fol_operators_begin(folds,15,ops);
 Theorem opened_fold=opened(p.fold,p0(X),Y);ThmBody sel=view(get_thm(opened_fold)->f,conditional.Ite),branches=view(sel.y,boolean.Pair),
  r=view(branches.y,p.rec),args=view(r.x,boolean.Pair);p.seed=args.x;p.body=r.y;
 Theorem prefix=prefix_theorem(&p);
 ThmBody requested=view(rhs,conditional.Ite);Symbol condition=requested.x,g=observed(condition),
  summary=term(p.fold,p0(X),Y),raw0=ctx_let(pair(p1(X),low(summary)),p1(Y)),raw1=ctx_let(pair(high(summary),p1(X)),p1(Y)),
  rawbounds=term(boolean.Or,raw0,raw1),v=valid(&p,Y);
 Theorem split=observation_binary(boolean.And,v,both(p0(summary),rawbounds));
 Theorem rest=observation_binary(boolean.And,p0(summary),rawbounds);
 rest=chain(rest,proof_congruence(boolean.And,proof_refl(observed(p0(summary))),observation_binary(boolean.Or,raw0,raw1)));
 split=chain(split,proof_congruence(boolean.And,proof_refl(observed(v)),rest));
 Theorem facts=logic_rewrite(logic_assume(g),chain(fol_equal(g,get_thm(split)->out),split));
 Theorem contract=observation(logic_and_left(facts),v,false);
 contract=logic_rewrite(contract,proof_symm(logic_proposition(v)));
 Theorem sf=logic_and_left(logic_and_right(facts)),bounds=logic_and_right(logic_and_right(facts));
 Theorem raw_success;
 FourColorSummaryPrefix data=successful_prefix(&p,opened_fold,sf,&raw_success);
 Theorem at=fol_all_eliminate(logic_from_truth(g,prefix),data.count);
 at=apply(at,fol_align_conclusion(data.natural,view(get_thm(at)->y,boolean.Impl).x));
 at=fol_align_conclusion(at,prefix_claim(&p,data.count,data.raw,X,Y));
 at=apply(at,contract);at=apply(at,raw_success);at=logic_and_right(at);
 Theorem bview=fol_object_congruence(data.value,outside(rebase(Y),ctx_lift(p1(X)),context.Bvar0));
 bounds=rewrite(bounds,bview);at=apply(at,bounds);
 Symbol countbody=term(p.count,context.Bvar0,ctx_lift(pair(p0(X),p1(X))));
 Theorem size=fol_object_congruence(data.successor_length,countbody);
 at=eqchain(logic_eq_symmetry(size),at);
 Symbol full=four_color_structure_require(s,SC_LIST_COUNT);
 at=eqchain(under(g,opened(full,p0(X),p1(X))),at);
 Theorem result=proof_symm(proof_equation(eq_conditional_select(logic_eq_symmetry(at))));
 Theorem gate=ite_rewrite(eq_round_true(condition),proof_refl(boolean.False),proof_refl(lhs));
 gate=chain(gate,ite_round_condition(condition,boolean.False,lhs));
 result=chain(result,gate);result=chain(fol_equal(lhs,get_thm(result)->out),result);result=chain(result,fol_equal(get_thm(result)->f,rhs));
 fol_operators_end(folds,15);return theory_scratch_return(mark,result);
}

typedef struct {DefinitionState*s;Symbol lhs,rhs;} QueryEquation;
static Theorem count_zero_build(void*data){
 QueryEquation*p=data;return count_zero_derive(p->s,p->lhs,p->rhs);
}
Theorem four_color_summary_count_zero(DefinitionState*s,Symbol lhs,Symbol rhs){
 QueryEquation request={s,lhs,rhs};
 return lemma_require("lemma.fourcolor.summary.exterior-count.v1",(ThmBody){lhs,rhs,X,Y},count_zero_build,&request);
}

static Theorem count_one_derive(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();QueryProof p=prepare(s);
 Symbol full=four_color_structure_require(s,SC_LIST_COUNT),absent=four_color_list_absent_require(s);
 FolOperator ops[]={{p.rec,2,2},{p.fold,0,2},{p.join,2,2},{p.count,0,2},{p.row,0,2},{p.at,0,2},
  {p.nat,0,1},{p.norm,0,1},{p.succ,0,1},{p.su,0,1},{p.len,0,1},{four_color_structure_require(s,SC_SUB),0,2},
  {p.valid,0,1},{p.faithful,1,1},{p.strict,1,1},{full,0,2},{absent,0,2}};
 FolFold folds[17];fol_operators_begin(folds,17,ops);
 Theorem opened_fold=opened(p.fold,p0(X),Y);ThmBody sel=view(get_thm(opened_fold)->f,conditional.Ite),branches=view(sel.y,boolean.Pair),
  r=view(branches.y,p.rec),args=view(r.x,boolean.Pair);p.seed=args.x;p.body=r.y;
 Theorem prefix=unique_theorem(&p);
 Symbol condition=view(rhs,conditional.Ite).x,g=observed(condition),summary=term(p.fold,p0(X),Y),
  present=unary(boolean.Not,term(absent,p0(X),p1(X))),v=valid(&p,Y);
 Theorem split=observation_binary(boolean.And,v,both(p0(summary),present));
 split=chain(split,proof_congruence(boolean.And,proof_refl(observed(v)),observation_binary(boolean.And,p0(summary),present)));
 Theorem facts=logic_rewrite(logic_assume(g),chain(fol_equal(g,get_thm(split)->out),split));
 Theorem contract=observation(logic_and_left(facts),v,false);contract=logic_rewrite(contract,proof_symm(logic_proposition(v)));
 Theorem rest=logic_and_right(facts),raw_success;
 FourColorSummaryPrefix data=successful_prefix(&p,opened_fold,logic_and_left(rest),&raw_success);
 Theorem at=fol_all_eliminate(logic_from_truth(g,prefix),data.count);at=apply(at,data.natural);
 at=fol_align_conclusion(at,unique_claim(&p,data.count,data.raw,X,Y));at=apply(apply(at,contract),raw_success);
 Theorem size=fol_object_congruence(data.successor_length,term(p.count,context.Bvar0,ctx_lift(pair(p0(X),p1(X)))));
 size=eqchain(size,under(g,proof_symm(opened(full,p0(X),p1(X)))));
 at=rewrite(at,fol_object_congruence(size,zero_or_one(&p,context.Bvar0)));
 at=fol_align_conclusion(at,zero_or_one(&p,lhs));
 Theorem nonzero=observation(logic_and_right(rest),present,false);
 nonzero=logic_rewrite(nonzero,proof_symm(logic_proposition(present)));
 nonzero=logic_rewrite(nonzero,proof_diagonal_congruence(boolean.Not,opened(absent,p0(X),p1(X))));
 Symbol zero=eq_value(lhs,boolean.False),one=unary(p.su,boolean.False),wanted=eq_value(lhs,one),gz=both(g,zero),go=both(g,wanted);
 nonzero=fol_align_conclusion(nonzero,unary(boolean.Not,zero));
 Theorem impossible=logic_contradiction(logic_extract(gz,zero),logic_weaken(gz,nonzero),wanted);
 Theorem result=logic_or_cases(at,impossible,logic_extract(go,wanted));
 result=proof_symm(proof_equation(eq_conditional_select(logic_eq_symmetry(result))));
 Theorem gate=ite_rewrite(eq_round_true(condition),proof_refl(one),proof_refl(lhs));
 gate=chain(gate,ite_round_condition(condition,one,lhs));
 result=chain(result,gate);result=chain(fol_equal(lhs,get_thm(result)->out),result);result=chain(result,fol_equal(get_thm(result)->f,rhs));
 fol_operators_end(folds,17);return theory_scratch_return(mark,result);
}

static Theorem count_one_build(void*data){
 QueryEquation*p=data;return count_one_derive(p->s,p->lhs,p->rhs);
}
Theorem four_color_summary_count_one(DefinitionState*s,Symbol lhs,Symbol rhs){
 QueryEquation request={s,lhs,rhs};
 return lemma_require("lemma.fourcolor.summary.unique-count.v1",(ThmBody){lhs,rhs,X,Y},count_one_build,&request);
}

/* Intersection counts occurrences in the left word whose value occurs on
 * the right. The right summary is fixed throughout the left-prefix induction. */
typedef struct {
 QueryProof q;Symbol inter,row,full;Theorem step,zero,absent,exterior;
} SeparatedProof;
static SeparatedProof *separated_active;
static Symbol separation(Symbol model,Symbol a,Symbol b){
 return term(boolean.Or,comparison(model,high(a),low(b)),comparison(model,high(b),low(a)));
}
static Symbol inter_count(SeparatedProof*p,Symbol n,Symbol data){
 return term(p->inter,unary(p->q.succ,n),pair(p0(data),p1(data)));
}
static Symbol inter_claim(SeparatedProof*p,Symbol n,Symbol a,Symbol data,Symbol model,Symbol contract,Symbol right){
 Symbol premise=both(contract,both(observed(p0(a)),both(observed(p0(right)),separation(model,a,right))));
 return term(boolean.Impl,premise,eq_value(inter_count(p,n,data),boolean.False));
}
static Symbol inter_predicate(SeparatedProof*p){
 QueryProof*q=&p->q;Symbol b=context.Bvar0,a=term(q->rec,pair(ctx_lift(q->seed),b),rebase(q->body));
 return inter_claim(p,b,a,ctx_lift(X),rebase(Y),ctx_lift(valid(q,Y)),ctx_lift(term(q->fold,p1(X),Y)));
}
/* Convert the prepared whole-list equation once to the consumer's observed
 * contract. Its applications then use only a template and conjunction facts. */
static Theorem count_zero_observed(QueryProof*p){
 Symbol summary=term(p->fold,p0(X),Y),v=valid(p,Y),
  a=ctx_let(pair(p1(X),low(summary)),p1(Y)),b=ctx_let(pair(high(summary),p1(X)),p1(Y)),
  bounds=term(boolean.Or,a,b),condition=both(v,both(p0(summary),bounds)),
  full=term(four_color_structure_require(p->s,SC_LIST_COUNT),p0(X),p1(X));
 Theorem native=four_color_summary_count_zero(p->s,full,ite(condition,boolean.False,full));
 Theorem t=eq_conditional_intro(condition,boolean.False,full,proof_symm(native));
 t=logic_eq_symmetry(t);
 Theorem change=proof_symm(eq_round_true(condition));
 Theorem split=observation_binary(boolean.And,v,both(p0(summary),bounds));
 Theorem rest=observation_binary(boolean.And,p0(summary),bounds);
 rest=chain(rest,proof_congruence(boolean.And,proof_refl(observed(p0(summary))),observation_binary(boolean.Or,a,b)));
 split=chain(split,proof_congruence(boolean.And,proof_refl(observed(v)),rest));
 change=chain(change,split);
 Theorem valid_view=chain(eq_round_true(v),proof_symm(logic_proposition(v)));
 change=chain(change,proof_congruence(boolean.And,valid_view,proof_refl(both(observed(p0(summary)),outside(Y,p1(X),summary)))));
 return proof_equation(logic_change_guard(t,change));
}
static Theorem absent_from_right(SeparatedProof*p,Symbol value,Theorem contract,Theorem rightflag,Theorem bounds){
 Symbol data=pair(p1(X),value);
 Theorem rule=proof_equation(proof_template_instantiate(p->absent,data,Y));
 Theorem facts=bool_implications_conjoin(contract,bool_implications_conjoin(rightflag,bounds));
 Theorem zero=use(rule,facts);
 return fol_align_conclusion(zero,eq_value(term(p->full,p1(X),value),boolean.False));
}
static Theorem inter_avoids_step(SeparatedProof*p,Symbol n,Theorem number,Theorem missing,Theorem previous){
 QueryProof*q=&p->q;Symbol g=get_thm(number)->x,data=pair(p0(X),p1(X)),b=context.Bvar0,
  old=term(p->inter,n,data),item=term(q->at,p0(X),n);
 Theorem t=logic_eq_symmetry(fol_object_congruence(successor(q,n,number),term(p->inter,b,ctx_lift(data))));
 t=eqchain(t,under(g,proof_equation(proof_template_instantiate(p->step,n,data))));
 Symbol body=ite(term(p->row,b,ctx_lift(data)),unary(q->su,term(p->inter,b,ctx_lift(data))),term(p->inter,b,ctx_lift(data)));
 t=eqchain(t,fol_object_congruence(normal(q,n,number),body));
 // Open precisely the membership-test row, not either recursive counter.
 Theorem rowview=opened(p->row,n,data);
 Symbol absent=eq_value(term(p->full,p1(X),item),boolean.False);
 Theorem full=opened(p->full,p1(X),item);
 Theorem neg=proof_diagonal_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,proof_symm(full),proof_refl(boolean.False)));
 rowview=chain(rowview,neg);rowview=chain(rowview,fol_equal(get_thm(rowview)->f,unary(boolean.Not,absent)));
 Theorem absent_true=fol_object_congruence(missing,eq_value(context.Bvar0,ctx_lift(boolean.False)));
 absent_true=eqchain(absent_true,under(g,proof_equation_symm(eq_reflexive(boolean.False))));
 Theorem rowfalse=eqchain(under(g,rowview),fol_object_congruence(absent_true,unary(boolean.Not,context.Bvar0)));
 rowfalse=eqchain(rowfalse,under(g,bool_evaluate(unary(boolean.Not,boolean.True))));
 Symbol selectbody=ite(context.Bvar0,ctx_lift(unary(q->su,old)),ctx_lift(old));
 t=eqchain(t,fol_object_congruence(rowfalse,selectbody));
 t=eqchain(t,under(g,ite_false(unary(q->su,old),old)));
 return eqchain(t,previous);
}
static Theorem separated_step(Symbol n,Theorem number,Theorem hypothesis){
 SeparatedProof*p=separated_active;QueryProof*q=&p->q;
 Symbol sn=unary(q->succ,n),old=run(q,n),next=run(q,sn),right=term(q->fold,p1(X),Y),v=valid(q,Y),
  rf=observed(p0(right)),flag=observed(p0(next)),sep=separation(Y,next,right),premise=both(v,both(flag,both(rf,sep))),
  g=both(get_thm(number)->x,premise),item=term(q->at,p0(X),sn),leaf=ctx_let(item,p0(Y)),
  rawcmp=ctx_let(pair(high(old),low(leaf)),p1(Y)),flags=both(p0(old),both(p0(leaf),rawcmp)),joined=pair(flags,pair(low(old),high(leaf)));
 number=logic_weaken(g,number);Theorem contract=logic_extract(g,v),rightflag=logic_extract(g,rf);
 Theorem step=fol_align_conclusion(summary_step(q,n,number),eq_value(next,joined));
 Theorem fv=fol_object_congruence(step,observed(p0(context.Bvar0)));
 fv=fol_align_conclusion(fv,eq_value(flag,observed(flags)));
 Theorem parts=rewrite(logic_extract(g,flag),fv),split=observation_binary(boolean.And,p0(old),both(p0(leaf),rawcmp));
 split=chain(split,proof_congruence(boolean.And,proof_refl(observed(p0(old))),observation_binary(boolean.And,p0(leaf),rawcmp)));
 parts=logic_rewrite(parts,split);
 Theorem oldflag=logic_and_left(parts),leaf_flag=logic_and_left(logic_and_right(parts)),edge=logic_and_right(logic_and_right(parts));
 Theorem ends=faithful(q,item,contract,leaf_flag);
 ends=fol_align_conclusion(ends,both(eq_value(low(leaf),item),eq_value(high(leaf),item)));
 Theorem order=fol_all_eliminate(logic_from_truth(g,p->exterior),n);order=apply(order,number);
 order=fol_align_conclusion(order,prefix_claim(q,n,old,X,Y));order=apply(apply(order,contract),oldflag);order=logic_and_left(order);
 Theorem equal=logic_eq_transitive(logic_and_left(ends),logic_eq_symmetry(logic_and_right(ends)));
 Theorem high_edge=rewrite(edge,fol_object_congruence(equal,comparison(rebase(Y),ctx_lift(high(old)),context.Bvar0)));
 Theorem separated=rewrite(logic_extract(g,sep),fol_object_congruence(step,separation(rebase(Y),context.Bvar0,ctx_lift(term(q->fold,p1(X),Y)))));
 Symbol left=comparison(Y,high(leaf),low(right)),back=comparison(Y,high(right),low(old));
 separated=fol_align_conclusion(separated,term(boolean.Or,left,back));
 hypothesis=fol_align_conclusion(hypothesis,inter_claim(p,n,old,X,Y,v,right));
 Theorem ns=use(law(q->s,"nat-successor",false,n,Y),number),out[2];
 for(unsigned side=0;side<2;++side){
  Symbol h=both(g,side?back:left);Theorem cb=logic_weaken(h,contract),bound,oldsep;
  if(!side){
   Theorem less=order_trans(q,high(old),high(leaf),low(right),cb,logic_weaken(h,high_edge),logic_extract(h,left));
   oldsep=logic_or_intro(less,back,false);
   bound=rewrite(logic_extract(h,left),fol_object_congruence(logic_weaken(h,logic_and_right(ends)),comparison(rebase(Y),context.Bvar0,ctx_lift(low(right)))));
   bound=fol_align_conclusion(bound,comparison(Y,item,low(right)));
   bound=logic_or_intro(bound,comparison(Y,high(right),item),false);
  }else{
   oldsep=logic_or_intro(logic_extract(h,back),comparison(Y,high(old),low(right)),true);
   Theorem through=strict_then_weak(q,high(right),low(old),high(old),cb,logic_extract(h,back),logic_weaken(h,order));
   through=order_trans(q,high(right),high(old),low(leaf),cb,through,logic_weaken(h,edge));
   bound=rewrite(through,fol_object_congruence(logic_weaken(h,logic_and_left(ends)),comparison(rebase(Y),ctx_lift(high(right)),context.Bvar0)));
   bound=fol_align_conclusion(bound,comparison(Y,high(right),item));
   bound=logic_or_intro(bound,comparison(Y,item,low(right)),true);
  }
  Theorem prevfacts=bool_implications_conjoin(cb,bool_implications_conjoin(logic_weaken(h,oldflag),bool_implications_conjoin(logic_weaken(h,rightflag),oldsep)));
  Theorem previous=apply(logic_weaken(h,hypothesis),prevfacts);
  Theorem missing=absent_from_right(p,item,cb,logic_weaken(h,rightflag),bound);
  out[side]=inter_avoids_step(p,sn,logic_weaken(h,ns),missing,previous);
 }
 return logic_curry(logic_or_cases(separated,out[0],out[1]));
}
static Theorem separated_build(void*data){
 SeparatedProof*p=data;QueryProof*q=&p->q;Symbol z=boolean.False,a=run(q,z),right=term(q->fold,p1(X),Y),v=valid(q,Y),
  rf=observed(p0(right)),flag=observed(p0(a)),sep=separation(Y,a,right),g=both(v,both(flag,both(rf,sep))),
  item=term(q->at,p0(X),z),leaf=ctx_let(item,p0(Y));
 Theorem zero=exact(law(q->s,"nat-recursion-zero",false,q->seed,q->body));zero=chain(zero,fol_equal(get_thm(zero)->f,leaf));
 Theorem lf=rewrite(logic_extract(g,flag),fol_object_congruence(under(g,zero),observed(p0(context.Bvar0))));
 Theorem ends=faithful(q,item,logic_extract(g,v),lf);
 ends=fol_align_conclusion(ends,both(eq_value(low(leaf),item),eq_value(high(leaf),item)));
 Theorem bound=rewrite(logic_extract(g,sep),fol_object_congruence(under(g,zero),separation(rebase(Y),context.Bvar0,ctx_lift(term(q->fold,p1(X),Y)))));
 bound=fol_align_conclusion(bound,separation(Y,leaf,right));
 Symbol left=comparison(Y,high(leaf),low(right)),back=comparison(Y,high(right),low(leaf));Theorem cases_out[2];
 for(unsigned side=0;side<2;++side){
  Symbol h=both(g,side?back:left);Theorem change;
  if(!side)change=fol_object_congruence(logic_weaken(h,logic_and_right(ends)),comparison(rebase(Y),context.Bvar0,ctx_lift(low(right))));
  else change=fol_object_congruence(logic_weaken(h,logic_and_left(ends)),comparison(rebase(Y),ctx_lift(high(right)),context.Bvar0));
  Theorem t=rewrite(logic_extract(h,side?back:left),change);
  t=fol_align_conclusion(t,side?comparison(Y,high(right),item):comparison(Y,item,low(right)));
  cases_out[side]=logic_or_intro(t,side?comparison(Y,item,low(right)):comparison(Y,high(right),item),side);
 }
 bound=logic_or_cases(bound,cases_out[0],cases_out[1]);
 Theorem missing=absent_from_right(p,item,logic_extract(g,v),logic_extract(g,rf),bound),
  number=logic_from_truth(g,law(q->s,"nat-zero",false,X,Y)),
  previous=under(g,proof_equation(proof_template_instantiate(p->zero,X,pair(p0(X),p1(X)))));
 Theorem base=proof_equation(inter_avoids_step(p,z,number,missing,previous));
 SeparatedProof*saved=separated_active;separated_active=p;
 Theorem result=arithmetic_natural_induction(q->s,inter_predicate(p),base,separated_step,q->norm);separated_active=saved;
 return proof_equation(result);
}
static Theorem separated_theorem(SeparatedProof*p){
 p->exterior=prefix_theorem(&p->q);
 Symbol target=quant_all_implies(unary(p->q.nat,context.Bvar0),inter_predicate(p));
 return lemma_require("lemma.fourcolor.summary.separated-intersection-prefix.v1",(ThmBody){boolean.True,target,X,Y},separated_build,p);
}
Theorem four_color_summary_inter_zero(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();SeparatedProof p={.q=prepare(s)};QueryProof*q=&p.q;
 p.inter=four_color_structure_require(s,SC_INTER);p.row=four_color_structure_require(s,SC_INTER_ROW);p.full=four_color_structure_require(s,SC_LIST_COUNT);
 Symbol nx=unary(q->norm,X),old=term(p.inter,nx,Y),whole=four_color_ordered_require(s,OT_INTERSECTION);
 p.step=four_color_structural_law(s,"6-step",term(p.inter,unary(q->su,X),Y),ite(term(p.row,nx,Y),unary(q->su,old),old));
 p.zero=four_color_structural_law(s,"6-zero",term(p.inter,boolean.False,Y),boolean.False);
 p.absent=count_zero_observed(q);
 FolOperator ops[]={{q->rec,2,2},{q->fold,0,2},{q->join,2,2},{q->count,0,2},{q->row,0,2},{q->at,0,2},
  {q->nat,0,1},{q->norm,0,1},{q->succ,0,1},{q->su,0,1},{q->len,0,1},{four_color_structure_require(s,SC_SUB),0,2},
  {q->valid,0,1},{q->faithful,1,1},{q->strict,1,1},{p.inter,0,2},{p.row,0,2},{p.full,0,2},{whole,0,2}};
 FolFold folds[19];fol_operators_begin(folds,19,ops);
 Theorem opened_fold=opened(q->fold,p0(X),Y);ThmBody sel=view(get_thm(opened_fold)->f,conditional.Ite),branches=view(sel.y,boolean.Pair),r=view(branches.y,q->rec),args=view(r.x,boolean.Pair);
 q->seed=args.x;q->body=r.y;Theorem prefix=separated_theorem(&p);
 Symbol a=term(q->fold,p0(X),Y),b=term(q->fold,p1(X),Y),condition=view(rhs,conditional.Ite).x,g=observed(condition),v=valid(q,Y),
  left=ctx_let(pair(high(a),low(b)),p1(Y)),back=ctx_let(pair(high(b),low(a)),p1(Y)),bounds=term(boolean.Or,left,back);
 Theorem split=observation_binary(boolean.And,v,both(p0(a),both(p0(b),bounds)));
 Theorem tail=observation_binary(boolean.And,p0(b),bounds);
 tail=chain(tail,proof_congruence(boolean.And,proof_refl(observed(p0(b))),observation_binary(boolean.Or,left,back)));
 Theorem middle=observation_binary(boolean.And,p0(a),both(p0(b),bounds));
 middle=chain(middle,proof_congruence(boolean.And,proof_refl(observed(p0(a))),tail));
 split=chain(split,proof_congruence(boolean.And,proof_refl(observed(v)),middle));
 Theorem facts=logic_rewrite(logic_assume(g),chain(fol_equal(g,get_thm(split)->out),split));
 Theorem contract=observation(logic_and_left(facts),v,false);contract=logic_rewrite(contract,proof_symm(logic_proposition(v)));
 Theorem rest=logic_and_right(facts),flag=logic_and_left(rest),rightfacts=logic_and_right(rest),raw_success;
 FourColorSummaryPrefix data=successful_prefix(q,opened_fold,flag,&raw_success);
 Theorem sep=rewrite(logic_and_right(rightfacts),fol_object_congruence(data.value,separation(rebase(Y),context.Bvar0,ctx_lift(term(q->fold,p1(X),Y)))));
 Theorem premise=bool_implications_conjoin(contract,bool_implications_conjoin(raw_success,bool_implications_conjoin(logic_and_left(rightfacts),sep)));
 Theorem at=fol_all_eliminate(logic_from_truth(g,prefix),data.count);at=apply(at,data.natural);
 at=fol_align_conclusion(at,inter_claim(&p,data.count,data.raw,X,Y,v,b));at=apply(at,premise);
 Theorem size=fol_object_congruence(data.successor_length,term(p.inter,context.Bvar0,ctx_lift(pair(p0(X),p1(X)))));
 at=eqchain(logic_eq_symmetry(size),at);at=eqchain(under(g,opened(whole,p0(X),p1(X))),at);
 Theorem result=proof_symm(proof_equation(eq_conditional_select(logic_eq_symmetry(at))));
 Theorem gate=ite_rewrite(eq_round_true(condition),proof_refl(boolean.False),proof_refl(lhs));gate=chain(gate,ite_round_condition(condition,boolean.False,lhs));
 result=chain(result,gate);result=chain(fol_equal(lhs,get_thm(result)->out),result);result=chain(result,fol_equal(get_thm(result)->f,rhs));
 fol_operators_end(folds,19);return theory_scratch_return(mark,result);
}

/* Whole-summary uniqueness in the small-count form consumed by disjointness.
 * No comparator totality, nor successful summaries of the two blocks, is used. */
static Theorem whole_small_count(QueryProof*p){
 Symbol full=four_color_structure_require(p->s,SC_LIST_COUNT),absent=four_color_list_absent_require(p->s),
  value=term(full,p0(X),p1(X)),missing=term(absent,p0(X),p1(X)),present=unary(boolean.Not,missing),
  summary=term(p->fold,p0(X),Y),v=valid(p,Y),flag=p0(summary),g=both(v,observed(flag)),
  condition=both(v,both(flag,present)),one=unary(p->su,boolean.False);
 Theorem law=four_color_summary_count_one(p->s,value,ite(condition,one,value));
 Theorem rule=logic_eq_symmetry(eq_conditional_intro(condition,one,value,proof_symm(law)));
 Theorem change=proof_symm(eq_round_true(condition)),split=observation_binary(boolean.And,v,both(flag,present));
 split=chain(split,proof_congruence(boolean.And,proof_refl(observed(v)),observation_binary(boolean.And,flag,present)));
 change=chain(change,split);
 Theorem vp=chain(eq_round_true(v),proof_symm(logic_proposition(v))),pp=chain(eq_round_true(present),proof_symm(logic_proposition(present)));
 change=chain(change,proof_congruence(boolean.And,vp,proof_congruence(boolean.And,proof_refl(observed(flag)),pp)));
 rule=proof_equation(logic_change_guard(rule,change));
 Symbol z=eq_value(value,boolean.False),ga=both(g,z),gb=both(g,unary(boolean.Not,z));
 Theorem left=logic_or_intro(logic_extract(ga,z),eq_value(value,one),false);
 Theorem absentview=opened(absent,p0(X),p1(X));absentview=chain(absentview,fol_equal(get_thm(absentview)->f,z));
 Theorem pr=logic_rewrite(logic_extract(gb,unary(boolean.Not,z)),proof_diagonal_congruence(boolean.Not,proof_symm(absentview)));
 Theorem facts=bool_implications_conjoin(logic_extract(gb,v),bool_implications_conjoin(logic_extract(gb,observed(flag)),pr));
 Theorem right=use(rule,facts);right=logic_or_intro(fol_align_conclusion(right,eq_value(value,one)),z,true);
 return proof_equation(logic_or_cases(cases(g,z),left,right));
}
Theorem four_color_summary_inter_right(DefinitionState*s,Symbol lhs,Symbol rhs){
 ScratchMark mark=theory_scratch_mark();QueryProof p=prepare(s);
 Symbol cat=require_list_concat(s),full=four_color_structure_require(s,SC_LIST_COUNT),absent=four_color_list_absent_require(s),
  inter=four_color_ordered_require(s,OT_INTERSECTION),add=four_color_structure_require(s,SC_ADD);
 Theorem small=whole_small_count(&p),disjoint_rule=four_color_concat_small_disjoint(s),inter_rule=four_color_intersection_disjoint_right(s);
 FolOperator ops[]={{p.fold,0,2},{p.valid,0,1},{full,0,2},{absent,0,2},{cat,0,2},{inter,0,2},{add,0,2},{p.su,0,1}};
 FolFold folds[8];fol_operators_begin(folds,8,ops);
 Symbol a=p0(p1(X)),b=p1(p1(X)),joined=term(cat,a,b),summary=term(p.fold,joined,Y),v=valid(&p,Y),condition=view(rhs,conditional.Ite).x,g=observed(condition);
 Theorem change=observation_binary(boolean.And,v,p0(summary));
 Theorem facts=logic_rewrite(logic_assume(g),chain(fol_equal(g,get_thm(change)->out),change));
 Theorem contract=observation(logic_and_left(facts),v,false);contract=logic_rewrite(contract,proof_symm(logic_proposition(v)));
 Symbol all=quant_all(term(boolean.Or,term(absent,ctx_lift(a),context.Bvar0),term(absent,ctx_lift(b),context.Bvar0))),witness=fol_witness(all,false);
 Theorem unique=proof_equation(proof_template_instantiate(small,pair(joined,witness),Y));
 unique=use(unique,bool_implications_conjoin(contract,logic_and_right(facts)));
 Theorem no=proof_equation(proof_template_instantiate(disjoint_rule,pair(a,b),witness));no=use(no,unique);
 no=fol_all_intro(all,no);
 Theorem result=use(proof_equation(proof_template_instantiate(inter_rule,p0(X),p1(X))),no);
 result=proof_symm(proof_equation(eq_conditional_select(logic_eq_symmetry(result))));
 Symbol sum=term(add,term(inter,p0(X),a),term(inter,p0(X),b));
 Theorem gate=ite_rewrite(eq_round_true(condition),proof_refl(sum),proof_refl(lhs));gate=chain(gate,ite_round_condition(condition,sum,lhs));
 result=chain(result,gate);result=chain(fol_equal(lhs,get_thm(result)->out),result);result=chain(result,fol_equal(get_thm(result)->f,rhs));
 fol_operators_end(folds,8);return theory_scratch_return(mark,result);
}
