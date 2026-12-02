#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/walkup.h"
#include "definitions/set-theory.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol g,d,p[2],cut[2],orbit,at,closed,data,ends;
  Theorem given,finite,permutation[2],carrierClosed[2],typed[2],different,agreement,atCuts[2];
} SuccessorSwap;

typedef struct {
  const SuccessorSwap *swap;
  Symbol graph,body,root,orbit;
  Theorem subset,carrierClosed,closed,rootIn,starts;
} StoppedOrbit;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol p){return unary(boolean.P0,p);}
static Symbol p1(Symbol p){return unary(boolean.P1,p);}
static Symbol neg(Symbol p){return unary(boolean.Not,p);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}

static Theorem apply(Theorem law,Theorem premise){
  return logic_apply(law,fol_align_conclusion(premise,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem premise,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody left=view(get_thm(a)->y,equality_axioms.Eq),right=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(left.y,right.y)));
}

static Theorem rewrite(Theorem premise,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(premise,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem move_point(Theorem premise,Theorem equal,Symbol set){
  Symbol g=get_thm(premise)->x;
  return rewrite(premise,logic_eq_argument(sets.In,logic_weaken(g,equal),set,false));
}

static Theorem move_set(Theorem premise,Theorem equal,Symbol x){
  Symbol g=get_thm(premise)->x;
  return rewrite(premise,logic_eq_argument(sets.In,logic_weaken(g,equal),x,true));
}

static Theorem finish_negative(Theorem falseAtTest,Symbol test){
  return fol_rewrite(logic_curry(falseAtTest),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem in_subset(Symbol a,Symbol b,Symbol x,Theorem inclusion,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,inclusion)),member);
}

static Symbol at(const SuccessorSwap *v,Symbol graph,Symbol x){return term(v->at,graph,x);}
static Symbol orbit(const SuccessorSwap *v,Symbol graph,Symbol x){return term(v->orbit,pair(v->d,graph),x);}

static Theorem at_point(const SuccessorSwap *v,Symbol graph,Theorem eq,Symbol a,Symbol b){
  Theorem proof=fol_object_congruence(eq,at(v,ctx_lift(graph),context.Bvar0));
  return fol_align_conclusion(proof,eq_value(at(v,graph,a),at(v,graph,b)));
}

static Theorem law(const SuccessorSwap *v,const char *name,Symbol graph,Symbol arg,Symbol g){
  return truth(g,four_color_finitary_fact(v->s,name,pair(v->d,graph),arg));
}

static Theorem step_in(const SuccessorSwap *v,Symbol set,Symbol graph,Symbol x,Theorem closed,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem all=fol_rewrite(logic_weaken(g,closed),opened(v->closed,set,graph));
  return fol_align_conclusion(apply(fol_all_eliminate(all,x),in),set_in(at(v,graph,x),set));
}

static Theorem orbit_closed(const SuccessorSwap *v,Symbol graph,Symbol x,Theorem carrier){
  Symbol g=get_thm(carrier)->x;
  return apply(law(v,"orbit-closed",graph,x,g),carrier);
}

static Theorem orbit_least(const SuccessorSwap *v,Symbol graph,Symbol x,Symbol set,
                           Theorem subset,Theorem start,Theorem closed){
  Symbol g=get_thm(start)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,subset),bool_implications_conjoin(start,logic_weaken(g,closed)));
  return apply(law(v,"orbit-least",graph,pair(x,set),g),data);
}

static Theorem orbit_self(const SuccessorSwap *v,Symbol graph,Symbol x,Theorem in){
  return apply(law(v,"orbit-self",graph,x,get_thm(in)->x),in);
}

static Theorem orbit_equal(const SuccessorSwap *v,unsigned side,Symbol root,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem inputs=bool_implications_conjoin(logic_weaken(g,v->finite),
    bool_implications_conjoin(logic_weaken(g,v->permutation[side]),in));
  return apply(law(v,"orbit-equal",v->p[side],pair(root,x),g),inputs);
}

static Theorem swap_row(const SuccessorSwap *v,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x,a=v->cut[0],b=v->cut[1],p=v->p[0],q=v->p[1];
  Symbol expected=ite(eq_value(x,a),at(v,p,b),ite(eq_value(x,b),at(v,p,a),at(v,p,x)));
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,v->agreement),x),in);
  return fol_align_conclusion(row,eq_value(at(v,q,x),expected));
}

static Theorem reversed_difference(const SuccessorSwap *v,Symbol g){
  Symbol test=eq_value(v->cut[1],v->cut[0]),local=both(g,test);
  Theorem equal=logic_eq_symmetry(logic_and_right(logic_assume(local)));
  return finish_negative(logic_contradiction(equal,logic_weaken(local,v->different),boolean.False),test);
}

static Theorem swap_at_cut(const SuccessorSwap *v,unsigned side){
  Symbol g=v->g,a=v->cut[0],b=v->cut[1],p=v->p[0],x=v->cut[side];
  Symbol main=at(v,p,b),tail=ite(eq_value(x,b),at(v,p,a),at(v,p,x));
  Theorem value=swap_row(v,x,v->typed[side]);
  Theorem same=truth(g,eq_reflexive(x));
  Theorem first=side?reversed_difference(v,g):same;
  value=chain(value,four_color_walkup_choose(eq_value(x,a),main,tail,!side,first));
  if(side)value=chain(value,four_color_walkup_choose(eq_value(x,b),at(v,p,a),at(v,p,x),true,same));
  return value;
}

static Theorem swap_else(const SuccessorSwap *v,Symbol x,Theorem in,Theorem absent){
  Symbol a=v->cut[0],b=v->cut[1],p=v->p[0],value=at(v,p,x);
  Symbol aCase=eq_value(x,a),bCase=eq_value(x,b),pb=at(v,p,b),pa=at(v,p,a);
  Theorem neither=fol_rewrite(absent,bool_not_or(aCase,bCase));
  Theorem row=chain(swap_row(v,x,in),four_color_walkup_choose(aCase,pb,ite(bCase,pa,value),false,logic_and_left(neither)));
  return chain(row,four_color_walkup_choose(bCase,pa,value,false,logic_and_right(neither)));
}

static SuccessorSwap successor_swap(DefinitionState *s,Symbol ends,Theorem data){
  Symbol d=p0(X),p=p0(p1(X)),q=p1(p1(X)),g=get_thm(data)->x;
  Symbol a=p0(ends),b=p1(ends),atOp=require_graph_apply(s),closedOp=require_closed_under(s);
  Theorem typed=logic_and_left(data),perms=logic_and_right(typed);
  Theorem steps=logic_and_right(data),points=logic_and_left(steps),last=logic_and_right(points);
  SuccessorSwap v={.s=s,.g=g,.d=d,.p={p,q},.cut={a,b},.orbit=require_finite_orbit(s),.at=atOp,.closed=closedOp,
    .data=X,.ends=ends,.given=data,.finite=logic_and_left(typed),
    .permutation={logic_and_left(perms),logic_and_right(perms)},.typed={logic_and_left(points),logic_and_left(last)},
    .different=logic_and_right(last)};
  Symbol swapOp=require_permutation_successor_swap(s),record=pair(d,pair(p,q)),cut=pair(a,b);
  v.agreement=fol_rewrite(logic_and_right(steps),opened(swapOp,record,cut));
  for(unsigned i=0;i<2;++i){
    Theorem rule=four_color_finitary_fact(s,"permutation-closed-carrier",d,v.p[i]);
    v.carrierClosed[i]=apply(truth(g,rule),v.permutation[i]);
    v.atCuts[i]=swap_at_cut(&v,i);
  }
  return v;
}

static Symbol cut_test(const SuccessorSwap *v,Symbol x){
  return term(boolean.Or,eq_value(x,v->cut[0]),eq_value(x,v->cut[1]));
}

static Theorem stop_at(const StoppedOrbit *t,Symbol x,Theorem in,Theorem condition,bool stops){
  const SuccessorSwap *v=t->swap;
  Symbol old=at(v,v->p[0],x),test=cut_test(v,x);
  Theorem value=compose(in,fun_graph_value(v->s,v->d,t->body,x));
  FolFold raw;fol_unfold_begin(&raw,v->at);
  value=fol_align_conclusion(value,eq_value(at(v,t->graph,x),ite(test,x,old)));
  fol_fold_end(&raw);
  return chain(value,four_color_walkup_choose(test,x,old,stops,condition));
}

static Theorem close_under_stop(const StoppedOrbit *t,unsigned side,Symbol set,Theorem subset,Theorem oldClosed){
  const SuccessorSwap *v=t->swap;
  Symbol g=get_thm(oldClosed)->x;
  Theorem definition=opened(v->closed,set,t->graph);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),local=both(g,set_in(x,set)),test=cut_test(v,x);
  Symbol yes=both(local,test),no=both(local,neg(test));
  Theorem in=logic_and_right(logic_assume(local));
  Theorem typed=in_subset(set,v->d,x,subset,in);
  Theorem stopped=stop_at(t,x,logic_weaken(yes,typed),logic_and_right(logic_assume(yes)),true);
  Theorem first=move_point(logic_weaken(yes,in),logic_eq_symmetry(stopped),set);
  Theorem condition=logic_and_right(logic_assume(no)),inside=logic_weaken(no,typed);
  Theorem next=stop_at(t,x,inside,condition,false);
  if(side)next=chain(next,logic_eq_symmetry(swap_else(v,x,inside,condition)));
  Theorem old=step_in(v,set,v->p[side],x,oldClosed,logic_weaken(no,in));
  Theorem second=move_point(old,logic_eq_symmetry(next),set);
  Theorem result=logic_or_cases(truth(local,proof_symm(bool_or_complement(test))),first,second);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
}

static StoppedOrbit stopped_orbit(const SuccessorSwap *v){
  Symbol x=context.Bvar0,a=ctx_lift(v->cut[0]),b=ctx_lift(v->cut[1]),old=at(v,ctx_lift(v->p[0]),x);
  Symbol hit=term(boolean.Or,eq_value(x,a),eq_value(x,b)),body=ite(hit,x,old);
  Symbol graph=fun_graph(v->s,v->d,body),root=at(v,v->p[0],v->cut[0]);
  StoppedOrbit t={.swap=v,.graph=graph,.body=body,.root=root,.orbit=orbit(v,graph,root)};
  t.rootIn=step_in(v,v->d,v->p[0],v->cut[0],v->carrierClosed[0],v->typed[0]);
  t.subset=law(v,"orbit-subset",graph,root,v->g);
  t.carrierClosed=close_under_stop(&t,0,v->d,truth(v->g,set_subset_reflexive(v->d)),v->carrierClosed[0]);
  t.closed=orbit_closed(v,graph,root,t.carrierClosed);
  t.starts=orbit_self(v,graph,root,t.rootIn);
  return t;
}

static Theorem switch_at_cut(const StoppedOrbit *t,unsigned side,unsigned which,Symbol x,Theorem in,Theorem point,Theorem preserves){
  const SuccessorSwap *v=t->swap;
  Symbol g=get_thm(point)->x,cut=v->cut[which],set=t->orbit,p=v->p[side];
  Theorem atCut=move_point(logic_weaken(g,in),point,set);
  Theorem newMember=apply(logic_weaken(g,preserves),atCut);
  Theorem edge=at_point(v,p,point,x,cut);
  return move_point(newMember,logic_eq_symmetry(edge),set);
}

static Theorem close_from_stop(const StoppedOrbit *t,unsigned side,Theorem first,Theorem second){
  const SuccessorSwap *v=t->swap;
  Symbol g=get_thm(first)->x,set=t->orbit,p=v->p[side],a=v->cut[0],b=v->cut[1];
  Theorem definition=opened(v->closed,set,p);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),outer=both(g,set_in(x,set));
  Symbol eqA=eq_value(x,a),eqB=eq_value(x,b);
  Symbol yes=both(outer,eqA),no=both(outer,neg(eqA)),hitB=both(no,eqB),miss=both(no,neg(eqB));
  Theorem in=logic_and_right(logic_assume(outer));
  Theorem onA=switch_at_cut(t,side,0,x,in,logic_and_right(logic_assume(yes)),first);
  Theorem onB=switch_at_cut(t,side,1,x,in,logic_and_right(logic_assume(hitB)),second);
  Theorem typed=in_subset(set,v->d,x,t->subset,logic_weaken(miss,in));
  Theorem terms=bool_implications_conjoin(logic_extract(miss,neg(eqA)),logic_and_right(logic_assume(miss)));
  Theorem absent=fol_rewrite_reverse(terms,bool_not_or(eqA,eqB));
  Theorem stopped=stop_at(t,x,typed,absent,false);
  Theorem step=step_in(v,set,t->graph,x,t->closed,logic_weaken(miss,in));
  Theorem equal=stopped;
  if(side)equal=chain(equal,logic_eq_symmetry(swap_else(v,x,typed,absent)));
  Theorem ordinary=move_point(step,equal,set);
  Theorem other=logic_or_cases(truth(no,proof_symm(bool_or_complement(eqB))),onB,ordinary);
  Theorem rows=logic_or_cases(truth(outer,proof_symm(bool_or_complement(eqA))),onA,other);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(rows)),definition);
}

static Theorem cut_rule(const StoppedOrbit *t,unsigned side,unsigned cut,Theorem known){
  const SuccessorSwap *v=t->swap;
  Symbol local=both(get_thm(known)->x,set_in(v->cut[cut],t->orbit));
  Theorem result=logic_weaken(local,known);
  return logic_curry(fol_align_conclusion(result,set_in(at(v,v->p[side],v->cut[cut]),t->orbit)));
}

static Theorem absent_cut_rule(const StoppedOrbit *t,unsigned side,unsigned cut,Theorem absent){
  const SuccessorSwap *v=t->swap;
  Symbol g=get_thm(absent)->x,x=v->cut[cut],local=both(g,set_in(x,t->orbit));
  Theorem contrary=logic_and_right(logic_assume(local));
  Theorem result=logic_contradiction(contrary,logic_weaken(local,absent),set_in(at(v,v->p[side],x),t->orbit));
  return logic_curry(result);
}

static Theorem old_in_stopped(const StoppedOrbit *t,Theorem absent){
  const SuccessorSwap *v=t->swap;
  Symbol g=get_thm(absent)->x,p=v->p[0],a=v->cut[0],root=t->root;
  Theorem first=cut_rule(t,0,0,logic_weaken(g,t->starts));
  Theorem second=absent_cut_rule(t,0,1,absent);
  Theorem closed=close_from_stop(t,0,first,second);
  Theorem includes=orbit_least(v,p,root,t->orbit,t->subset,logic_weaken(g,t->starts),closed);
  Theorem aIn=orbit_self(v,p,a,logic_weaken(g,v->typed[0]));
  Theorem oldClosed=orbit_closed(v,p,a,logic_weaken(g,v->carrierClosed[0]));
  Theorem next=step_in(v,orbit(v,p,a),p,a,oldClosed,aIn);
  Theorem same=orbit_equal(v,0,a,root,next);
  Theorem refine=fol_object_congruence(logic_eq_symmetry(same),set_subset(context.Bvar0,ctx_lift(t->orbit)));
  return rewrite(includes,refine);
}

static Theorem stop_is_singleton(const StoppedOrbit *t,unsigned i,Symbol g){
  const SuccessorSwap *v=t->swap;
  Symbol x=v->cut[i],aTest=eq_value(x,v->cut[0]),bTest=eq_value(x,v->cut[1]);
  Theorem atCut=logic_or_intro(truth(g,eq_reflexive(x)),i?aTest:bTest,i!=0);
  Theorem typed=logic_weaken(g,v->typed[i]),value=stop_at(t,x,typed,atCut,true);
  Theorem premise=bool_implications_conjoin(logic_weaken(g,t->carrierClosed),typed);
  Theorem rule=apply(law(v,"orbit-fixed-singleton",t->graph,x,g),premise);
  return rewrite(value,logic_eq_symmetry(rule));
}

static Theorem stopped_at_most_one(const StoppedOrbit *t,Theorem endB){
  const SuccessorSwap *v=t->swap;
  Symbol g=get_thm(endB)->x,a=v->cut[0],b=v->cut[1],test=set_in(a,t->orbit),local=both(g,test);
  Theorem ends=bool_implications_conjoin(logic_and_right(logic_assume(local)),logic_weaken(local,endB));
  Theorem given=bool_implications_conjoin(logic_weaken(local,t->carrierClosed),
    bool_implications_conjoin(logic_weaken(local,t->rootIn),ends));
  Theorem cases=apply(law(v,"orbit-comparable-points",t->graph,pair(t->root,pair(a,b)),local),given);
  Theorem impossible[2];
  for(unsigned i=0;i<2;++i){
    Symbol x=v->cut[1-i],y=v->cut[i],o=orbit(v,t->graph,y),hit=both(local,set_in(x,o));
    Theorem member=logic_and_right(logic_assume(hit));
    Theorem single=move_set(member,stop_is_singleton(t,i,hit),x);
    Theorem equal=fol_rewrite(single,set_singleton_membership(x,y));
    if(i==0)equal=logic_eq_symmetry(equal);
    impossible[i]=logic_contradiction(equal,logic_weaken(hit,v->different),boolean.False);
  }
  return finish_negative(logic_or_cases(cases,impossible[0],impossible[1]),test);
}

static Theorem stopped_hits_second_cut(const StoppedOrbit *t,Theorem same){
  const SuccessorSwap *v=t->swap;
  Symbol g=get_thm(same)->x,p=v->p[0],a=v->cut[0],b=v->cut[1],ap=orbit(v,p,a);
  Symbol test=set_in(b,t->orbit),yes=both(g,test),no=both(g,neg(test));
  Theorem bIn=orbit_self(v,p,b,logic_weaken(no,v->typed[1]));
  bIn=move_set(bIn,logic_eq_symmetry(logic_weaken(no,same)),b);
  Theorem includes=old_in_stopped(t,logic_and_right(logic_assume(no)));
  Theorem fromOld=in_subset(ap,t->orbit,b,includes,bIn);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),logic_and_right(logic_assume(yes)),fromOld);
}

static Theorem new_orbit_in_stopped(const StoppedOrbit *t,Theorem endB,Theorem endA){
  const SuccessorSwap *v=t->swap;
  Symbol g=get_thm(endB)->x,q=v->p[1],b=v->cut[1];
  Theorem next=move_point(logic_weaken(g,t->starts),logic_eq_symmetry(logic_weaken(g,v->atCuts[1])),t->orbit);
  Theorem closes=close_from_stop(t,1,absent_cut_rule(t,1,0,endA),cut_rule(t,1,1,next));
  return orbit_least(v,q,b,t->orbit,t->subset,endB,closes);
}

static Theorem split_when_equal(const StoppedOrbit *t,Theorem same){
  const SuccessorSwap *v=t->swap;
  Symbol g=get_thm(same)->x,q=v->p[1],a=v->cut[0],b=v->cut[1];
  Symbol aq=orbit(v,q,a),bq=orbit(v,q,b);
  Theorem endB=stopped_hits_second_cut(t,same);
  Theorem endA=stopped_at_most_one(t,endB);
  Theorem bSubset=new_orbit_in_stopped(t,endB,endA);
  Symbol equal=eq_value(aq,bq),bad=both(g,equal);
  Theorem member=orbit_self(v,q,a,logic_weaken(bad,v->typed[0]));
  Theorem shared=move_set(member,logic_and_right(logic_assume(bad)),a);
  Theorem root=in_subset(bq,t->orbit,a,bSubset,shared);
  return finish_negative(logic_contradiction(root,logic_weaken(bad,endA),boolean.False),equal);
}

static Theorem exact_split_orbit(const SuccessorSwap *v,Theorem same){
  StoppedOrbit t=stopped_orbit(v);
  Symbol g=get_thm(same)->x,q=v->p[1],b=v->cut[1],target=orbit(v,q,b);
  Theorem endB=stopped_hits_second_cut(&t,same);
  Theorem upper=new_orbit_in_stopped(&t,endB,stopped_at_most_one(&t,endB));
  Theorem bIn=orbit_self(v,q,b,v->typed[1]);
  Theorem closed=orbit_closed(v,q,b,v->carrierClosed[1]);
  Theorem next=step_in(v,target,q,b,closed,bIn);
  Theorem starts=move_point(next,v->atCuts[1],target);
  Theorem subset=law(v,"orbit-subset",q,b,g);
  Theorem stoppedClosed=close_under_stop(&t,1,target,subset,closed);
  Theorem lower=orbit_least(v,t.graph,t.root,target,subset,starts,stoppedClosed);
  return fol_rewrite(bool_implications_conjoin(upper,lower),set_extensionality(target,t.orbit));
}

static Theorem merge_when_distinct(const StoppedOrbit *t,Theorem distinct){
  const SuccessorSwap *v=t->swap;
  Symbol g=get_thm(distinct)->x,p=v->p[0],q=v->p[1],a=v->cut[0],b=v->cut[1],aOld=orbit(v,p,a),bNew=orbit(v,q,b);
  Theorem aIn=orbit_self(v,p,a,logic_weaken(g,v->typed[0]));
  Theorem oldClosed=orbit_closed(v,p,a,logic_weaken(g,v->carrierClosed[0]));
  Theorem begins=step_in(v,aOld,p,a,oldClosed,aIn);
  Theorem aSubset=law(v,"orbit-subset",p,a,g);
  Theorem goes=close_under_stop(t,0,aOld,aSubset,oldClosed);
  Theorem inside=orbit_least(v,t->graph,t->root,aOld,aSubset,begins,goes);
  Symbol test=set_in(b,t->orbit),local=both(g,test);
  Theorem member=in_subset(t->orbit,aOld,b,inside,logic_and_right(logic_assume(local)));
  Theorem same=orbit_equal(v,0,a,b,member);
  Theorem absent=finish_negative(logic_contradiction(same,logic_weaken(local,distinct),boolean.False),test);
  Theorem old=old_in_stopped(t,absent);
  Theorem rootA=in_subset(aOld,t->orbit,a,old,aIn);
  Theorem bIn=orbit_self(v,q,b,logic_weaken(g,v->typed[1]));
  Theorem newClosed=orbit_closed(v,q,b,logic_weaken(g,v->carrierClosed[1]));
  Theorem next=step_in(v,bNew,q,b,newClosed,bIn);
  Theorem atRoot=move_point(next,v->atCuts[1],bNew);
  Theorem bSubset=law(v,"orbit-subset",q,b,g);
  Theorem continues=close_under_stop(t,1,bNew,bSubset,newClosed);
  Theorem merges=orbit_least(v,t->graph,t->root,bNew,bSubset,atRoot,continues);
  Theorem aInB=in_subset(t->orbit,bNew,a,merges,rootA);
  return logic_eq_symmetry(orbit_equal(v,1,b,a,aInB));
}

static Theorem successor_swap_orbits(const SuccessorSwap *v){
  StoppedOrbit t=stopped_orbit(v);
  Symbol p=v->p[0],a=v->cut[0],b=v->cut[1],test=eq_value(orbit(v,p,a),orbit(v,p,b));
  Symbol yes=both(v->g,test),no=both(v->g,neg(test));
  Theorem separate=split_when_equal(&t,logic_and_right(logic_assume(yes)));
  Theorem merge=merge_when_distinct(&t,logic_and_right(logic_assume(no)));
  return bool_implications_conjoin(logic_curry(separate),logic_curry(merge));
}

static Symbol hits_cut(const SuccessorSwap *v,Symbol set){
  return term(boolean.Or,set_in(v->cut[0],set),set_in(v->cut[1],set));
}

static Theorem avoids_cut_points(const SuccessorSwap *v,Symbol x,Symbol set,Theorem membership,Theorem avoids){
  Symbol g=get_thm(membership)->x,a=v->cut[0],b=v->cut[1];
  Theorem guards=fol_rewrite(logic_weaken(g,avoids),bool_not_or(set_in(a,set),set_in(b,set)));
  Theorem missing[2]={logic_and_left(guards),logic_and_right(guards)},absent[2];
  for(unsigned i=0;i<2;++i){
    Symbol test=eq_value(x,v->cut[i]),local=both(g,test);
    Theorem equal=logic_and_right(logic_assume(local));
    Theorem contrary=move_point(logic_weaken(local,membership),equal,set);
    absent[i]=finish_negative(logic_contradiction(contrary,logic_weaken(local,missing[i]),boolean.False),test);
  }
  return fol_rewrite_reverse(bool_implications_conjoin(absent[0],absent[1]),
    bool_not_or(eq_value(x,a),eq_value(x,b)));
}

static Theorem close_away_from_cuts(const SuccessorSwap *v,unsigned from,Symbol set,
                                   Theorem subset,Theorem original,Theorem avoids){
  Symbol g=get_thm(avoids)->x,p=v->p[from],q=v->p[1-from];
  Theorem definition=opened(v->closed,set,q);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),local=both(g,set_in(x,set));
  Theorem membership=logic_and_right(logic_assume(local));
  Theorem typed=in_subset(set,v->d,x,subset,membership);
  Theorem absent=avoids_cut_points(v,x,set,membership,avoids);
  Theorem same=swap_else(v,x,typed,absent);
  if(!from)same=logic_eq_symmetry(same);
  Theorem old=step_in(v,set,p,x,original,membership);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(move_point(old,same,set))),definition);
}

static Theorem subset_avoids_cuts(const SuccessorSwap *v,Symbol small,Symbol large,Theorem subset,Theorem avoids){
  Symbol g=get_thm(avoids)->x,a=v->cut[0],b=v->cut[1];
  Theorem negated=fol_rewrite(avoids,bool_not_or(set_in(a,large),set_in(b,large)));
  Theorem original[2]={logic_and_left(negated),logic_and_right(negated)},missing[2];
  for(unsigned i=0;i<2;++i){
    Symbol x=v->cut[i],test=set_in(x,small),local=both(g,test);
    Theorem positive=in_subset(small,large,x,subset,logic_and_right(logic_assume(local)));
    missing[i]=finish_negative(logic_contradiction(positive,logic_weaken(local,original[i]),boolean.False),test);
  }
  return fol_rewrite_reverse(bool_implications_conjoin(missing[0],missing[1]),
    bool_not_or(set_in(a,small),set_in(b,small)));
}

static Theorem unaffected_from(const SuccessorSwap *v,unsigned from,Symbol x,Theorem in,Theorem avoids){
  Symbol g=get_thm(avoids)->x,p=v->p[from],q=v->p[1-from],a=orbit(v,p,x),b=orbit(v,q,x);
  Theorem aIn=orbit_self(v,p,x,in),bIn=orbit_self(v,q,x,in);
  Theorem aSubset=law(v,"orbit-subset",p,x,g),bSubset=law(v,"orbit-subset",q,x,g);
  Theorem old=orbit_closed(v,p,x,logic_weaken(g,v->carrierClosed[from]));
  Theorem after=orbit_closed(v,q,x,logic_weaken(g,v->carrierClosed[1-from]));
  Theorem closed=close_away_from_cuts(v,from,a,aSubset,old,avoids);
  Theorem down=orbit_least(v,q,x,a,aSubset,aIn,closed);
  Theorem bAvoids=subset_avoids_cuts(v,b,a,down,avoids);
  Theorem oldClosed=close_away_from_cuts(v,1-from,b,bSubset,after,bAvoids);
  Theorem up=orbit_least(v,p,x,b,bSubset,bIn,oldClosed);
  Theorem eq=fol_rewrite(bool_implications_conjoin(up,down),set_extensionality(a,b));
  return from?logic_eq_symmetry(eq):eq;
}

static Theorem swap_unaffected(const SuccessorSwap *v,Symbol root,Theorem typed){
  Theorem cases[2];
  for(unsigned i=0;i<2;++i){
    Symbol test=neg(hits_cut(v,orbit(v,v->p[i],root))),local=both(v->g,test);
    Theorem equals=unaffected_from(v,i,root,logic_weaken(local,typed),logic_and_right(logic_assume(local)));
    cases[i]=logic_curry(equals);
  }
  return bool_implications_conjoin(cases[0],cases[1]);
}

#include "swap-merged-orbit.inc"

typedef struct {
  const SuccessorSwap *swap;
  Symbol family[2],ordinary[2],body;
} SwapFamilies;

static SwapFamilies swap_families(const SuccessorSwap *v){
  Symbol op=require_orbit_family(v->s),b=context.Bvar0;
  Symbol contains=term(boolean.Or,set_in(ctx_lift(v->cut[0]),b),set_in(ctx_lift(v->cut[1]),b));
  SwapFamilies f={.swap=v,.body=neg(contains)};
  for(unsigned i=0;i<2;++i){
    f.family[i]=term(op,v->d,v->p[i]);
    f.ordinary[i]=set_select(f.family[i],f.body);
  }
  return f;
}

static Theorem ordinary_member(const SwapFamilies *f,unsigned side,Symbol x){
  Symbol family=f->family[side];
  Theorem normal=proof_congruence(boolean.And,proof_refl(set_in(x,family)),fol_evaluate(x,f->body));
  return proof_trans(set_select_membership(x,family,f->body),normal);
}

static Theorem ordinary_families_equal(const SwapFamilies *f){
  const SuccessorSwap *v=f->swap;
  DefinitionState *s=v->s;
  Theorem inclusion[2];
  for(unsigned i=0;i<2;++i){
    Symbol from=f->ordinary[i],into=f->ordinary[1-i],a=set_subset_witness(from,into),root;
    Symbol local=both(v->g,set_in(a,from));
    Theorem known=fol_rewrite(logic_and_right(logic_assume(local)),ordinary_member(f,i,a));
    Theorem in=logic_and_left(known),absent=logic_and_right(known);
    Theorem witness=four_color_orbit_family_read(s,v->d,v->p[i],a,in,&root);
    Theorem typed=logic_and_left(witness),rootEq=logic_and_right(witness);
    Symbol k=context.Bvar0;
    Theorem moved=fol_object_congruence(rootEq,neg(term(boolean.Or,
      set_in(ctx_lift(v->cut[0]),k),set_in(ctx_lift(v->cut[1]),k))));
    Theorem avoids=rewrite(absent,moved);
    Theorem route=four_color_finitary_fact(s,"permutation-swap-unaffected",v->data,pair(v->ends,root));
    Theorem proof=apply(truth(local,route),bool_implications_conjoin(logic_weaken(local,v->given),typed));
    Theorem same=apply(i?logic_and_right(proof):logic_and_left(proof),avoids);
    if(i)same=logic_eq_symmetry(same);
    Theorem exact=chain(rootEq,same);
    Theorem other=four_color_orbit_family_insert(s,v->d,v->p[1-i],a,root,typed,exact);
    Theorem result=fol_rewrite_reverse(bool_implications_conjoin(other,absent),ordinary_member(f,1-i,a));
    inclusion[i]=set_subset_intro(from,into,logic_curry(result));
  }
  return fol_rewrite(bool_implications_conjoin(inclusion[0],inclusion[1]),
    set_extensionality(f->ordinary[0],f->ordinary[1]));
}

static Theorem cut_orbit_member(const SwapFamilies *f,unsigned side,unsigned cut,Symbol g){
  const SuccessorSwap *v=f->swap;
  Symbol p=v->p[side],x=v->cut[cut],o=orbit(v,p,x);
  return four_color_orbit_family_insert(v->s,v->d,p,o,x,logic_weaken(g,v->typed[cut]),truth(g,eq_reflexive(o)));
}

static Theorem append_member(Symbol x,Symbol set,Symbol insert,Theorem known,bool intoSingleton){
  Symbol single=set_singleton(insert),other=intoSingleton?set_in(x,set):set_in(x,single);
  return fol_rewrite_reverse(logic_or_intro(known,other,intoSingleton),set_union2_membership(x,set,single));
}

static Theorem partition_family(const SwapFamilies *f,unsigned side,Theorem relation,bool one){
  const SuccessorSwap *v=f->swap;
  DefinitionState *s=v->s;
  Symbol g=get_thm(relation)->x,p=v->p[side],family=f->family[side],ordinary=f->ordinary[side];
  Symbol cuts[]={orbit(v,p,v->cut[0]),orbit(v,p,v->cut[1])};
  Symbol first=set_union2(ordinary,set_singleton(cuts[0]));
  Symbol whole=one?first:set_union2(first,set_singleton(cuts[1]));
  Theorem inside=truth(g,set_select_subset(family,f->body));
  Theorem aIn=cut_orbit_member(f,side,0,g);
  Theorem forward=fol_rewrite_reverse(bool_implications_conjoin(inside,aIn),set_insert_subset(ordinary,cuts[0],family));
  if(!one){
    Theorem bIn=cut_orbit_member(f,side,1,g);
    forward=fol_rewrite_reverse(bool_implications_conjoin(forward,bIn),set_insert_subset(first,cuts[1],family));
  }

  Symbol c=set_subset_witness(family,whole),local=both(g,set_in(c,family)),root;
  Theorem input=logic_and_right(logic_assume(local));
  Theorem read=four_color_orbit_family_read(s,v->d,p,c,input,&root);
  Theorem member=logic_and_right(read);
  Symbol test=hits_cut(v,c),yes=both(local,test),no=both(local,neg(test));
  Theorem ordinaryIn=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(no,input),logic_and_right(logic_assume(no))),
    ordinary_member(f,side,c));
  Theorem outside=append_member(c,ordinary,cuts[0],ordinaryIn,false);
  if(!one)outside=append_member(c,first,cuts[1],outside,false);
  Theorem cutPoint[2];
  for(unsigned i=0;i<2;++i){
    Symbol x=v->cut[i],branch=both(yes,set_in(x,c));
    Theorem input=move_set(logic_and_right(logic_assume(branch)),logic_weaken(branch,member),x);
    Theorem equality=chain(logic_weaken(branch,member),orbit_equal(v,side,root,x,input));
    if(one&&i)equality=chain(equality,logic_eq_symmetry(logic_weaken(branch,relation)));
    unsigned selected=one?0:i;
    Theorem same=fol_rewrite_reverse(equality,set_singleton_membership(c,cuts[selected]));
    if(!selected){
      same=append_member(c,ordinary,cuts[0],same,true);
      if(!one)same=append_member(c,first,cuts[1],same,false);
    }else same=append_member(c,first,cuts[1],same,true);
    cutPoint[i]=same;
  }
  Theorem here=logic_or_cases(logic_and_right(logic_assume(yes)),cutPoint[0],cutPoint[1]);
  Theorem result=logic_or_cases(truth(local,proof_symm(bool_or_complement(test))),here,outside);
  Theorem backward=set_subset_intro(family,whole,logic_curry(result));
  return fol_rewrite(bool_implications_conjoin(backward,forward),set_extensionality(family,whole));
}

static Theorem cut_fresh(const SwapFamilies *f,unsigned side,unsigned cut,Symbol g){
  const SuccessorSwap *v=f->swap;
  Symbol p=v->p[side],x=v->cut[cut],a=orbit(v,p,x),item=set_in(a,f->ordinary[side]),local=both(g,item);
  Theorem known=fol_rewrite(logic_and_right(logic_assume(local)),ordinary_member(f,side,a));
  Theorem self=orbit_self(v,p,x,logic_weaken(local,v->typed[cut]));
  Theorem hit=logic_or_intro(self,set_in(v->cut[1-cut],a),cut!=0);
  return finish_negative(logic_contradiction(hit,logic_and_right(known),boolean.False),item);
}

static Theorem second_cut_fresh(const SwapFamilies *f,unsigned side,Theorem distinct,Theorem freshB){
  const SuccessorSwap *v=f->swap;
  Symbol g=get_thm(distinct)->x,p=v->p[side],a=orbit(v,p,v->cut[0]),b=orbit(v,p,v->cut[1]),ordinary=f->ordinary[side];
  Symbol single=set_singleton(a),joined=set_union2(ordinary,single),test=set_in(b,joined),local=both(g,test);
  Symbol left=both(local,set_in(b,ordinary)),right=both(local,set_in(b,single));
  Theorem data=fol_rewrite(logic_and_right(logic_assume(local)),set_union2_membership(b,ordinary,single));
  Theorem aFalse=logic_contradiction(logic_and_right(logic_assume(left)),logic_weaken(left,freshB),boolean.False);
  Theorem equal=fol_rewrite(logic_and_right(logic_assume(right)),set_singleton_membership(b,a));
  equal=fol_align_conclusion(logic_eq_symmetry(equal),eq_value(a,b));
  Theorem different=fol_align_conclusion(logic_weaken(right,distinct),neg(eq_value(a,b)));
  Theorem bFalse=logic_contradiction(equal,different,boolean.False);
  return finish_negative(logic_or_cases(data,aFalse,bFalse),test);
}

static Theorem family_count(const SwapFamilies *f,unsigned side,Theorem relation,bool one){
  const SuccessorSwap *v=f->swap;
  DefinitionState *s=v->s;
  Symbol g=get_thm(relation)->x,p=v->p[side],family=f->family[side],ordinary=f->ordinary[side];
  Symbol a=orbit(v,p,v->cut[0]),b=orbit(v,p,v->cut[1]),first=set_union2(ordinary,set_singleton(a));
  Symbol card=require_cardinality(s),succ=require_successor(s);
  Theorem finiteLaw=four_color_finitary_fact(s,"orbit-family-finite",v->d,p);
  Theorem finite=apply(truth(g,finiteLaw),logic_weaken(g,v->finite));
  Theorem subset=truth(g,set_select_subset(family,f->body));
  Theorem smaller=apply(truth(g,cardinal_truth(s,"finite-subset",ordinary,family)),bool_implications_conjoin(finite,subset));
  Theorem aFresh=cut_fresh(f,side,0,g);
  Theorem firstInsert=apply(truth(g,cardinal_truth(s,"finite-insert",ordinary,a)),bool_implications_conjoin(smaller,aFresh));
  Theorem shape=partition_family(f,side,relation,one);
  Theorem ncard=apply(truth(g,cardinal_truth(s,"finite-cardinality",family,Y)),finite);
  Theorem count=fol_object_congruence(shape,unary(card,context.Bvar0));
  Theorem result=chain(ncard,count),firstSize=logic_and_right(firstInsert);
  if(one)return chain(result,firstSize);
  Theorem fresh=second_cut_fresh(f,side,relation,cut_fresh(f,side,1,g));
  Theorem second=apply(truth(g,cardinal_truth(s,"finite-insert",first,b)),
    bool_implications_conjoin(logic_and_left(firstInsert),fresh));
  return chain(chain(result,logic_and_right(second)),fol_object_congruence(firstSize,unary(succ,context.Bvar0)));
}

static Theorem swap_family_count(const SuccessorSwap *v){
  DefinitionState *s=v->s;
  SwapFamilies f=swap_families(v);
  Symbol g=v->g,p=v->p[0],a=v->cut[0],b=v->cut[1],oldSame=eq_value(orbit(v,p,a),orbit(v,p,b));
  Symbol card=require_cardinality(s),succ=require_successor(s),k=context.Bvar0;
  Theorem ordinary=ordinary_families_equal(&f);
  Theorem ordinaryCount=fol_object_congruence(ordinary,unary(card,k));
  Theorem swap=apply(truth(g,four_color_finitary_fact(s,"permutation-swap-orbits",v->data,v->ends)),v->given);
  Theorem cases[2];
  for(unsigned i=0;i<2;++i){
    Symbol test=i?neg(oldSame):oldSame,local=both(g,test);
    Theorem assumption=logic_and_right(logic_assume(local));
    Theorem newState=apply(logic_weaken(local,i?logic_and_right(swap):logic_and_left(swap)),assumption);
    Theorem one=family_count(&f,i,i?newState:assumption,true);
    Theorem two=family_count(&f,1-i,i?assumption:newState,false);
    Theorem twoOrdinary=logic_weaken(local,i?logic_eq_symmetry(ordinaryCount):ordinaryCount);
    twoOrdinary=fol_object_congruence(twoOrdinary,unary(succ,unary(succ,k)));
    Theorem extra=fol_object_congruence(one,unary(succ,k));
    cases[i]=logic_curry(chain(chain(extra,twoOrdinary),logic_eq_symmetry(two)));
  }
  return bool_implications_conjoin(cases[0],cases[1]);
}

Theorem four_color_swap_orbits(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool unchanged=!strcmp(name,"permutation-swap-unaffected");
  bool merged=!strcmp(name,"permutation-swap-merged-orbit");
  bool relation=!strcmp(name,"permutation-swap-merge-relation");
  bool exactSplit=!strcmp(name,"permutation-swap-split-orbit");
  bool count=!strcmp(name,"permutation-swap-count"),split=!strcmp(name,"permutation-swap-orbits");
  theory_require(unchanged||merged||relation||split||exactSplit||count,"unknown successor swap theorem");
  const char *laws[]={"permutation-closed-carrier","orbit-subset","orbit-closed","orbit-least","orbit-self"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  if(split||exactSplit){
    const char *deps[]={"orbit-fixed-singleton","orbit-comparable-points","orbit-equal"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    (void)fun_graph_value(s,X,Y,X);
  }
  if(merged){
    (void)four_color_finitary_fact(s,"permutation-swap-orbits",X,Y);
    (void)four_color_finitary_fact(s,"orbit-equal",X,Y);
  }
  if(relation){
    const char *deps[]={"permutation-swap-merged-orbit","permutation-swap-unaffected","orbit-equal"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  }
  if(count){
    const char *deps[]={"orbit-equal","orbit-family-finite","permutation-swap-orbits","permutation-swap-unaffected"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    (void)cardinal_truth(s,"finite-cardinality",X,Y);
    (void)cardinal_truth(s,"finite-subset",X,Y);
    (void)cardinal_truth(s,"finite-insert",X,Y);
  }
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_finite_orbit(s),0,2},{require_function_graph(s),2,2},
    {require_finite(s),0,1},{require_closed_under(s),0,2},{require_permutation_on(s),0,2},
    {require_orbit_family(s),0,2},{require_select(s),2,2},{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  size_t foldCount=count?sizeof(ops)/sizeof(*ops):6;
  fol_operators_begin(folds,foldCount,ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x);
  Theorem entries=relation?logic_and_left(input):input;
  SuccessorSwap v=successor_swap(s,unchanged||relation?p0(Y):Y,
    (unchanged||merged||relation||exactSplit)?logic_and_left(entries):entries);
  Theorem proof;
  if(unchanged)proof=swap_unaffected(&v,p1(Y),logic_and_right(input));
  else if(merged)proof=swap_merged_orbit(&v,logic_and_right(input));
  else if(relation)proof=swap_merge_relation(&v,p0(p1(Y)),p1(p1(Y)),logic_and_right(entries),logic_and_right(input));
  else if(exactSplit)proof=exact_split_orbit(&v,logic_and_right(input));
  else if(count)proof=swap_family_count(&v);
  else proof=successor_swap_orbits(&v);
  Theorem result=fol_align_conclusion(proof,law.y);
  fol_operators_end(folds,foldCount);
  return theory_scratch_return(mark,result);
}
