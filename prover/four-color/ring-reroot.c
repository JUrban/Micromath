#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/snip.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol iterate,rotate,len,norm,list,range,at,nat,natSucc,succ,perimeter,quasi;
  bool rlink;
} Reroot;

static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem eq){return truth(g,eq_introduce(eq));}

static Theorem apply(Theorem law,Theorem premise){
  return logic_apply(law,fol_align_conclusion(premise,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem rewrite(Theorem proof,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}

static Theorem reject(Symbol test,Theorem failure){
  return fol_rewrite(logic_curry(failure),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem list_fact(const Reroot *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,list_truth(v->s,name,a,b));
}

static Theorem ring_fact(const Reroot *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(v->s,name,a,b));
}

static Theorem set_fact(const Reroot *v,const char *name,Symbol a,Symbol b,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  DefinitionState *s=v->s;
  Theorem rule=require_set_theory_theorem(s,c);
  rule=proof_trans(proof_equation(rule),opened(require_set_theory_challenge(s,c),X,Y));
  return truth(g,proof_template_instantiate(rule,a,b));
}

static Theorem to_nat_identity(const Reroot *v,Symbol n,Theorem natural){
  DefinitionState *s=v->s;
  const DefinitionChallenge *c=arithmetic_challenge("to-nat-identity");
  Theorem rule=require_arithmetic_theorem(s,c);
  rule=proof_trans(proof_equation(rule),opened(definition_require(s,&c->recipe),X,Y));
  rule=proof_template_instantiate(rule,n,Y);
  return apply(truth(get_thm(natural)->x,rule),natural);
}

static Reroot reroot_context(DefinitionState *s){
  return (Reroot){.s=s,.iterate=require_list_rotate_by(s),.rotate=require_list_rotate_once(s),
    .len=require_list_length(s),.norm=require_to_list(s),.list=require_is_list(s),
    .range=require_function_image(s),.at=require_graph_apply(s),.nat=require_natural(s),
    .natSucc=require_natural_successor(s),.succ=require_successor(s),
    .perimeter=require_map_node_perimeter(s),.quasi=require_map_quasicubic(s)};
}

static Symbol rotation(const Reroot *v,Symbol r,Symbol i){return term(v->iterate,r,i);}
static Symbol at(const Reroot *v,Symbol r,Symbol i){return term(v->at,r,i);}
static Symbol len(const Reroot *v,Symbol r){return unary(v->len,r);}
static Symbol norm(const Reroot *v,Symbol r){return unary(v->norm,r);}
static Symbol range(const Reroot *v,Symbol r){return unary(v->range,norm(v,r));}

static Theorem index_natural(const Reroot *v,Symbol r,Symbol i,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem length=list_fact(v,"list-length-natural",r,Y,g);
  return apply(set_fact(v,"nat-member",len(v,r),i,g),bool_implications_conjoin(length,member));
}

static Theorem nat_successor_view(const Reroot *v,Symbol n,Theorem natural){
  Symbol g=get_thm(natural)->x;
  Theorem expanded=exact(g,opened(v->natSucc,n,n));
  Theorem fixed=fol_object_congruence(to_nat_identity(v,n,natural),unary(v->succ,context.Bvar0));
  return chain(expanded,fixed);
}

static Theorem change_set(Theorem member,Symbol x,Theorem equation){
  Theorem move=fol_object_congruence(equation,set_in(ctx_lift(x),context.Bvar0));
  return rewrite(member,move);
}

static Theorem inside_successor(const Reroot *v,Symbol n,Symbol g){
  Symbol old=set_in(n,n),right=term(boolean.Or,old,eq_value(n,n));
  Theorem law=set_fact(v,"successor-membership",n,n,g);
  Theorem statement=fol_align_conclusion(law,eq_value(set_in(n,unary(v->succ,n)),right));
  Theorem either=logic_or_intro(truth(g,eq_reflexive(n)),old,true);
  return rewrite(either,logic_eq_symmetry(statement));
}

static Theorem transitive_length(const Reroot *v,Symbol r,Symbol g){
  Symbol n=len(v,r),ord=require_ordinal(v->s);
  Theorem natural=list_fact(v,"list-length-natural",r,Y,g);
  Theorem ordinal=logic_and_left(fol_rewrite(natural,opened(v->nat,n,n)));
  Theorem transitive=logic_and_left(fol_rewrite(ordinal,opened(ord,n,n)));
  return fol_rewrite(transitive,opened(sets.IsTransitiveSet,n,n));
}

static Theorem distinct_from_self_member(const Reroot *v,Symbol n,Symbol carrier,Theorem member){
  Symbol g=get_thm(member)->x,test=eq_value(n,carrier),local=both(g,test);
  Theorem same=logic_and_right(logic_assume(local));
  Theorem self=change_set(logic_weaken(local,member),n,logic_eq_symmetry(same));
  Theorem no=set_fact(v,"membership-irreflexive",n,Y,local);
  no=fol_align_conclusion(no,neg(get_thm(self)->y));
  return reject(test,logic_contradiction(self,no,boolean.False));
}

static Symbol root_head(const Reroot *v,Symbol rotated){
  return at(v,norm(v,rotated),boolean.False);
}

static Symbol head_claim(const Reroot *v,Symbol index){
  Symbol r=context.Bvar0,i=ctx_lift(index);
  Symbol head=root_head(v,rotation(v,r,i)),old=at(v,norm(v,r),i);
  return quant_all(term(boolean.Impl,set_in(i,len(v,r)),eq_value(head,old)));
}

static Theorem head_at_zero(const Reroot *v){
  Symbol z=boolean.False,all=head_claim(v,z),r=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(r,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(boolean.True,row.x);
  Theorem base=exact(g,list_equation(v->s,"list-rotate-by-zero",r,Y));
  Theorem same=fol_object_congruence(base,root_head(v,context.Bvar0));
  return logic_close(fol_all_intro(all,logic_curry(fol_align_conclusion(same,row.y))));
}

static const Reroot *active_reroot;

static Theorem head_at_successor(Symbol i,Theorem natural,Theorem previous){
  const Reroot *v=active_reroot;
  Symbol z=boolean.False,next=unary(v->succ,i),all=head_claim(v,next),r=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(r,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(get_thm(natural)->x,row.x),oldSize=len(v,r),rotated=unary(v->rotate,r);
  Theorem bound=fol_align_conclusion(logic_and_right(logic_assume(g)),set_in(next,oldSize));
  Theorem smaller=inside_successor(v,i,g),transitive=transitive_length(v,r,g);
  Theorem oldBound=set_theory_transitive_member(oldSize,next,i,transitive,bound,smaller);
  Theorem shape=ring_fact(v,"ring-rotate-shape",r,Y,g);
  Theorem newBound=change_set(oldBound,i,logic_eq_symmetry(logic_and_right(shape)));
  Theorem ih=fol_align_conclusion(logic_weaken(g,previous),head_claim(v,i));
  Theorem read=apply(fol_all_eliminate(ih,rotated),newBound);
  Theorem nat=logic_weaken(g,natural);
  Theorem head=apply(list_fact(v,"list-rotate-by-head",r,i,g),nat);
  Theorem result=chain(fol_object_congruence(head,root_head(v,context.Bvar0)),read);
  Theorem list=apply(list_fact(v,"to-list-identity",rotated,Y,g),logic_and_left(shape));
  result=chain(result,fol_object_congruence(list,at(v,context.Bvar0,ctx_lift(i))));

  Theorem value=apply(ring_fact(v,"ring-rotate-at",r,i,g),oldBound);
  Symbol normalSucc=unary(v->natSucc,i),test=eq_value(normalSucc,oldSize);
  Theorem succ=nat_successor_view(v,i,nat);
  Theorem rewritePoint=fol_object_congruence(logic_eq_symmetry(succ),set_in(context.Bvar0,ctx_lift(oldSize)));
  Theorem inside=rewrite(bound,rewritePoint);
  Theorem different=distinct_from_self_member(v,normalSucc,oldSize,inside);
  Theorem exactIndex=four_color_walkup_choose(test,z,normalSucc,false,different);
  Theorem step=chain(exactIndex,succ);
  step=fol_object_congruence(step,at(v,ctx_lift(norm(v,r)),context.Bvar0));
  result=chain(chain(result,value),step);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem rotation_head(const Reroot *v,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem zero=head_at_zero(v);
  const Reroot *saved=active_reroot;
  active_reroot=v;
  Theorem all=arithmetic_natural_induction(v->s,head_claim(v,context.Bvar0),zero,head_at_successor,require_to_nat(v->s));
  active_reroot=saved;
  Theorem i=apply(fol_all_eliminate(truth(g,all),Y),index_natural(v,X,Y,member));
  i=fol_align_conclusion(i,head_claim(v,Y));
  return apply(fol_all_eliminate(i,X),member);
}

static Symbol result_properties(const Reroot *v,Symbol m,Symbol before,Symbol after){
  Symbol length=eq_value(len(v,after),len(v,before)),values=eq_value(range(v,after),range(v,before));
  Symbol per=eq_value(term(v->perimeter,m,after),term(v->perimeter,m,before));
  Symbol quasi=eq_value(term(v->quasi,m,after),term(v->quasi,m,before));
  Symbol list=term(boolean.Impl,unary(v->list,before),unary(v->list,after));
  return both(values,both(length,both(per,v->rlink?list:both(quasi,list))));
}

static Theorem keep_properties(const Reroot *v,Symbol g,Theorem shape,Theorem moved,
    const Theorem *previous){
  Symbol m=p0(X),r=p1(X),b=context.Bvar0;
  Symbol expressions[]={range(v,b),len(v,b),term(v->perimeter,ctx_lift(m),b),term(v->quasi,ctx_lift(m),b)};
  Theorem results[4];
  for(unsigned i=0;i<(v->rlink?3:4);++i){
    Theorem current=fol_object_congruence(moved,expressions[i]);
    results[i]=previous?chain(current,previous[i]):current;
  }
  Symbol typed=unary(v->list,r),local=both(g,typed);
  Theorem present;
  if(previous)present=logic_weaken(local,logic_and_left(shape));
  else present=logic_and_right(logic_assume(local));
  Theorem listMove=fol_object_congruence(logic_eq_symmetry(logic_weaken(local,moved)),unary(v->list,b));
  present=rewrite(present,listMove);
  Theorem listRule=logic_curry(present);
  Theorem test=v->rlink?listRule:bool_implications_conjoin(results[3],listRule);
  return bool_implications_conjoin(results[0],bool_implications_conjoin(results[1],bool_implications_conjoin(results[2],test)));
}

static Theorem properties_at_zero(const Reroot *v){
  Symbol r=p1(X),z=boolean.False;
  Theorem equals=exact(boolean.True,list_equation(v->s,"list-rotate-by-zero",r,Y));
  Theorem result=keep_properties(v,boolean.True,0,equals,NULL);
  return logic_close(fol_align_conclusion(result,result_properties(v,p0(X),r,rotation(v,r,z))));
}

static Theorem properties_step(Symbol n,Theorem natural,Theorem ih){
  const Reroot *v=active_reroot;
  Symbol m=p0(X),r=p1(X),g=get_thm(natural)->x,c=rotation(v,r,n),next=rotation(v,r,unary(v->succ,n));
  Theorem condition=apply(list_fact(v,"list-rotate-by-step",r,n,g),natural);
  Theorem shape=ring_fact(v,"ring-rotate-shape",c,Y,g);
  Theorem local[]={ring_fact(v,"ring-rotate-range",c,Y,g),logic_and_right(shape),
    ring_fact(v,v->rlink?"ring-rotate-rlink":"ring-rotate-perimeter",m,c,g),0};
  Theorem previous=fol_align_conclusion(ih,result_properties(v,m,r,c));
  Theorem rest=logic_and_right(previous),tail=logic_and_right(rest);
  Theorem base[]={logic_and_left(previous),logic_and_left(rest),logic_and_left(tail),0};
  if(!v->rlink){
    local[3]=ring_fact(v,"ring-rotate-quasicubic",m,c,g);
    base[3]=logic_and_left(logic_and_right(tail));
  }
  for(unsigned i=0;i<(v->rlink?3:4);++i)local[i]=chain(local[i],base[i]);
  Theorem result=keep_properties(v,g,shape,condition,local);
  return fol_align_conclusion(result,result_properties(v,m,r,next));
}

static Theorem rotation_properties(const Reroot *v,Theorem natural){
  Symbol g=get_thm(natural)->x,r=p1(X),m=p0(X),n=context.Bvar0,l=ctx_lift(r);
  Symbol body=result_properties(v,ctx_lift(m),l,rotation(v,l,n));
  Theorem zero=properties_at_zero(v);
  const Reroot *saved=active_reroot;
  active_reroot=v;
  Theorem all=arithmetic_natural_induction(v->s,body,zero,properties_step,require_to_nat(v->s));
  active_reroot=saved;
  return apply(fol_all_eliminate(truth(g,all),Y),natural);
}

static Theorem length_ordinal(const Reroot *v,Symbol r,Symbol g){
  Symbol n=len(v,r);
  Theorem natural=list_fact(v,"list-length-natural",r,Y,g);
  return logic_and_left(fol_rewrite(natural,opened(v->nat,n,n)));
}

static Theorem zero_in_nonempty_length(const Reroot *v,Symbol r,Theorem nonempty){
  Symbol g=get_thm(nonempty)->x,n=len(v,r),z=boolean.False;
  Theorem order=apply(set_fact(v,"ordinal-zero-order",n,Y,g),length_ordinal(v,r,g));
  order=fol_align_conclusion(order,eq_value(set_in(z,n),neg(eq_value(n,z))));
  return rewrite(nonempty,logic_eq_symmetry(order));
}

static Theorem node_head_and_bound(const Reroot *v,Symbol m,Symbol w,Symbol z,Theorem perim,
    Theorem atZero,Theorem head,Theorem notFixed){
  Symbol g=get_thm(perim)->x,zero=boolean.False,n=unary(require_map_node(v->s),m);
  Symbol word=norm(v,w),length=len(v,word),next=unary(v->natSucc,zero),test=eq_value(next,length);
  Theorem exactLength=exact(g,list_equation(v->s,"list-length-normalized",w,Y));
  Theorem bound=change_set(atZero,zero,logic_eq_symmetry(exactLength));
  Theorem parts=fol_rewrite(perim,opened(v->perimeter,m,w));
  Theorem cycle=logic_and_right(logic_and_right(parts));
  Theorem row=apply(fol_all_eliminate(cycle,zero),bound);
  Theorem move=fol_object_congruence(head,at(v,ctx_lift(n),context.Bvar0));
  Theorem fromZ=chain(logic_eq_symmetry(move),row);

  Symbol falseCase=both(g,test);
  Theorem selects=logic_and_right(logic_assume(falseCase));
  Theorem first=four_color_walkup_choose(test,zero,next,true,selects);
  Theorem atFirst=fol_object_congruence(first,at(v,ctx_lift(word),context.Bvar0));
  Theorem impossible=chain(chain(logic_weaken(falseCase,fromZ),atFirst),logic_weaken(falseCase,head));
  impossible=fol_align_conclusion(impossible,eq_value(at(v,n,z),z));
  Theorem no=fol_align_conclusion(logic_weaken(falseCase,notFixed),neg(get_thm(impossible)->y));
  Theorem live=reject(test,logic_contradiction(impossible,no,boolean.False));
  Theorem choose=four_color_walkup_choose(test,zero,next,false,live);
  Theorem atNext=fol_object_congruence(choose,at(v,ctx_lift(word),context.Bvar0));
  Theorem cyclic=apply(list_fact(v,"list-cyclic-index",word,zero,g),bound);
  Theorem zeroNat=set_fact(v,"nat-zero",X,Y,g);
  Theorem successor=nat_successor_view(v,zero,zeroNat);
  Theorem index=chain(choose,successor);
  Theorem larger=rewrite(cyclic,fol_object_congruence(index,set_in(context.Bvar0,ctx_lift(length))));
  Symbol one=unary(v->succ,zero);
  larger=change_set(larger,one,exactLength);
  Theorem nextValue=fol_object_congruence(successor,at(v,ctx_lift(word),context.Bvar0));
  return bool_implications_conjoin(larger,chain(chain(fromZ,atNext),nextValue));
}

static Theorem list_two_heads(const Reroot *v,Symbol word,Symbol a,Symbol b,Theorem valid,
    Theorem atHead,Theorem atSecond,Theorem nonempty,Theorem oneBound,Symbol *tailOut){
  DefinitionState *s=v->s;
  Symbol g=get_thm(valid)->x,z=boolean.False,one=unary(v->succ,z);
  Symbol tailOp=require_list_tail(s),cons=require_list_cons(s),tail=unary(tailOp,word);
  Theorem normal=apply(list_fact(v,"to-list-identity",word,Y,g),valid);
  Theorem decomp=apply(list_fact(v,"list-nonempty-decomposition",word,Y,g),nonempty);
  Theorem constructor=logic_and_right(decomp);
  Symbol headBody=term(cons,context.Bvar0,ctx_lift(tail));
  Theorem first=chain(chain(logic_eq_symmetry(normal),constructor),fol_object_congruence(atHead,headBody));

  Symbol l=len(v,word),t=len(v,tail),test=eq_value(t,z),local=both(g,test);
  Theorem tailZero=logic_and_right(logic_assume(local));
  Theorem same=chain(logic_weaken(local,logic_and_left(decomp)),fol_object_congruence(tailZero,unary(v->succ,context.Bvar0)));
  same=fol_align_conclusion(same,eq_value(l,one));
  Theorem includes=change_set(logic_weaken(local,oneBound),one,same);
  Theorem notSelf=set_fact(v,"membership-irreflexive",one,Y,local);
  Theorem impossible=logic_contradiction(includes,fol_align_conclusion(notSelf,neg(get_thm(includes)->y)),boolean.False);
  Theorem nonemptyTail=reject(test,impossible);
  Theorem zeroBound=zero_in_nonempty_length(v,tail,nonemptyTail);
  Theorem tailAt=apply(list_fact(v,"list-cons-tail-value",term(boolean.Pair,a,tail),z,g),zeroBound);
  Theorem firstAt=fol_object_congruence(first,at(v,context.Bvar0,ctx_lift(one)));
  Theorem secondHead=chain(logic_eq_symmetry(chain(firstAt,tailAt)),atSecond);
  Theorem tDef=apply(list_fact(v,"list-nonempty-decomposition",tail,Y,g),nonemptyTail);
  Theorem tValid=apply(list_fact(v,"list-nonempty-valid",tail,Y,g),nonemptyTail);
  Theorem tNorm=apply(list_fact(v,"to-list-identity",tail,Y,g),tValid);
  Symbol tail2=unary(tailOp,tail),subBody=term(cons,context.Bvar0,ctx_lift(tail2));
  Theorem second=chain(chain(logic_eq_symmetry(tNorm),logic_and_right(tDef)),fol_object_congruence(secondHead,subBody));
  Theorem result=chain(first,fol_object_congruence(second,term(cons,ctx_lift(a),context.Bvar0)));
  *tailOut=norm(v,tail2);
  Theorem body=list_equation(s,"list-cons-normalized",b,tail2);
  return chain(result,exact(g,proof_congruence(cons,proof_refl(a),proof_symm(body))));
}

static Theorem reroot_at(const Reroot *v,Theorem input,Symbol exists){
  DefinitionState *s=v->s;
  Symbol g=get_thm(input)->x,m=p0(X),r=p1(X),z=Y,i,tail,node=unary(require_map_node(s),m);
  Theorem data=logic_and_left(input),choice=logic_and_right(input),oldValid=logic_and_left(data);
  Theorem found=list_range_witness(s,r,z,logic_and_left(choice),&i);
  Theorem index=logic_and_left(found);
  Theorem natural=index_natural(v,r,i,index);
  Theorem rotationInfo=apply(ring_fact(v,"ring-rotate-by-properties",X,i,g),natural);
  Theorem rest=logic_and_right(rotationInfo),attributes=logic_and_right(rest);
  Theorem rangeEq=logic_and_left(rotationInfo),lengthEq=logic_and_left(rest);
  Theorem per=logic_and_left(logic_and_right(data)),quasi=logic_and_right(logic_and_right(data));
  per=rewrite(per,logic_eq_symmetry(logic_and_left(attributes)));
  quasi=rewrite(quasi,logic_eq_symmetry(logic_and_left(logic_and_right(attributes))));
  Theorem valid=apply(logic_and_right(logic_and_right(attributes)),oldValid);
  Symbol w=rotation(v,r,i),lenW=len(v,w),zero=boolean.False,nz=at(v,node,z);
  Theorem atHead=apply(ring_fact(v,"ring-rotate-by-head-value",r,i,g),index);
  Theorem same=logic_eq_symmetry(logic_and_right(found));
  atHead=chain(atHead,same);
  Theorem there=change_set(index,i,logic_eq_symmetry(lengthEq));
  Theorem nonempty=set_member_nonempty(lenW,i,there);
  Theorem firstBound=zero_in_nonempty_length(v,w,nonempty);
  Theorem second=node_head_and_bound(v,m,w,z,per,firstBound,atHead,logic_and_right(choice));
  Theorem wNormal=apply(list_fact(v,"to-list-identity",w,Y,g),valid);
  Symbol one=unary(v->succ,zero);
  Theorem toSecond=fol_object_congruence(wNormal,at(v,context.Bvar0,ctx_lift(one)));
  Theorem atSecond=logic_eq_symmetry(chain(logic_and_right(second),toSecond));
  Theorem shape=list_two_heads(v,w,z,nz,valid,atHead,atSecond,nonempty,logic_and_left(second),&tail);
  Theorem tailList=list_fact(v,"to-list-valid",unary(require_list_tail(s),unary(require_list_tail(s),w)),Y,g);
  Theorem criteria=bool_implications_conjoin(per,bool_implications_conjoin(quasi,rangeEq));
  Theorem payload=bool_implications_conjoin(index,bool_implications_conjoin(tailList,bool_implications_conjoin(shape,criteria)));
  return fol_exists_intro(exists,term(boolean.Pair,i,tail),payload);
}

static Theorem reroot_rlink_at(const Reroot *v,Theorem input,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(input)->x,m=p0(X),r=p1(X),x=Y,b=context.Bvar0,i;
  Theorem items=logic_and_right(input);
  Theorem found=list_range_witness(s,r,x,logic_and_right(items),&i);
  Theorem bound=logic_and_left(found),natural=index_natural(v,r,i,bound);
  Theorem info=apply(ring_fact(v,"ring-rotate-by-rlink",X,i,g),natural);
  Theorem facts=logic_and_right(info),rest=logic_and_right(facts);
  Symbol w=rotation(v,r,i),simple=require_map_simple_rlink_ring(s),cons=require_list_cons(s);
  Theorem typed=apply(logic_and_right(rest),logic_and_left(input));
  Theorem same=chain(apply(ring_fact(v,"ring-rotate-by-head-value",r,i,g),bound),logic_eq_symmetry(logic_and_right(found)));
  Theorem length=logic_and_left(facts),newMember=change_set(bound,i,logic_eq_symmetry(length));
  Theorem nonempty=set_member_nonempty(len(v,w),i,newMember);
  Theorem split=logic_and_right(apply(list_fact(v,"list-nonempty-decomposition",w,Y,g),nonempty));
  Theorem normal=apply(list_fact(v,"to-list-identity",w,Y,g),typed);
  Symbol tail=unary(require_list_tail(s),w),nTail=norm(v,tail);
  Theorem head=fol_object_congruence(same,term(cons,b,ctx_lift(tail)));
  Theorem fixed=exact(g,proof_symm(list_equation(s,"list-cons-normalized",x,tail)));
  Theorem newWord=chain(chain(chain(logic_eq_symmetry(normal),split),head),fixed);
  Theorem rlink=rewrite(logic_and_left(items),logic_eq_symmetry(logic_and_left(rest)));
  Theorem actual=rewrite(rlink,fol_object_congruence(newWord,term(simple,ctx_lift(m),b)));
  Theorem values=chain(fol_object_congruence(logic_eq_symmetry(newWord),range(v,b)),logic_and_left(info));
  Theorem lenNew=chain(fol_object_congruence(logic_eq_symmetry(newWord),len(v,b)),length);
  Theorem data=bool_implications_conjoin(list_fact(v,"to-list-valid",tail,Y,g),
    bool_implications_conjoin(actual,bool_implications_conjoin(values,lenNew)));
  return fol_exists_intro(goal,nTail,data);
}

typedef struct {
  const Reroot *v;
  Symbol g,source,w,n,image,step,closed,orbit,space;
  Theorem rangeSubset,cycle,wordValid,rootIn,carrierClosed;
} PerimeterOrbit;

static Symbol next_index(const Reroot *v,Symbol len,Symbol i){
  Symbol next=unary(v->natSucc,i);
  return ite(eq_value(next,len),boolean.False,next);
}

static Theorem from_image(const PerimeterOrbit *p,Symbol x,Theorem member,Symbol *index){
  const Reroot *v=p->v;
  Theorem data=list_range_witness(v->s,p->source,x,member,index);
  Symbol g=get_thm(member)->x;
  Theorem length=exact(g,proof_symm(list_equation(v->s,"list-length-normalized",p->source,X)));
  Theorem bound=change_set(logic_and_left(data),*index,length);
  return bool_implications_conjoin(bound,logic_and_right(data));
}

static Theorem node_cycle_value(const PerimeterOrbit *p,Symbol index,Theorem bound){
  const Reroot *v=p->v;
  Symbol g=get_thm(bound)->x,value=at(v,p->w,index),next=at(v,p->w,next_index(v,p->n,index));
  Theorem each=fol_all_eliminate(logic_weaken(g,p->cycle),index);
  return fol_align_conclusion(apply(each,bound),eq_value(at(v,p->step,value),next));
}

static Theorem node_perimeter_closed(const PerimeterOrbit *p){
  const Reroot *v=p->v;
  DefinitionState *s=v->s;
  Theorem def=opened(p->closed,p->image,p->step);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),g=both(p->g,set_in(x,p->image)),i;
  Theorem data=from_image(p,x,logic_and_right(logic_assume(g)),&i),bound=logic_and_left(data);
  Theorem j=apply(list_fact(v,"list-cyclic-index",p->w,i,g),bound);
  Symbol index=next_index(v,p->n,i);
  Theorem member=list_index_range(s,p->w,index,logic_weaken(g,p->wordValid),j);
  Theorem start=fol_object_congruence(logic_and_right(data),at(v,ctx_lift(p->step),context.Bvar0));
  Theorem value=logic_eq_symmetry(chain(start,node_cycle_value(p,i,bound)));
  Theorem result=rewrite(member,fol_object_congruence(value,set_in(context.Bvar0,ctx_lift(p->image))));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),def);
}

static Theorem reach_step(const PerimeterOrbit *p,Symbol i,Theorem index){
  const Reroot *v=p->v;
  DefinitionState *s=v->s;
  Symbol b=context.Bvar0,g=get_thm(index)->x;
  Symbol step=eq_value(at(v,ctx_lift(p->step),at(v,ctx_lift(p->w),b)),
    at(v,ctx_lift(p->w),unary(v->succ,b)));
  Symbol all=quant_all_implies(set_in(b,ctx_lift(i)),step),j=fol_witness(all,false);
  Symbol local=both(g,set_in(j,i)),sj=unary(v->succ,j),si=unary(v->succ,i);
  Theorem inI=logic_and_right(logic_assume(local)),inLen=logic_weaken(local,index);
  Theorem natI=index_natural(v,p->w,i,inLen);
  Theorem natJ=apply(set_fact(v,"nat-member",i,j,local),bool_implications_conjoin(natI,inI));
  Symbol ord=require_ordinal(s);
  Theorem ordI=logic_and_left(fol_rewrite(natI,opened(v->nat,i,i)));
  Theorem ordJ=logic_and_left(fol_rewrite(natJ,opened(v->nat,j,j)));
  ordI=fol_align_conclusion(ordI,unary(ord,i));
  ordJ=fol_align_conclusion(ordJ,unary(ord,j));
  Theorem order=apply(set_fact(v,"ordinal-successor-comparison",j,i,local),bool_implications_conjoin(ordJ,ordI));
  Theorem succIn=rewrite(inI,logic_eq_symmetry(order));
  Theorem trans=transitive_length(v,p->w,local);
  Theorem transitive=fol_rewrite_reverse(trans,opened(sets.IsTransitiveSet,p->n,p->n));
  Theorem subRule=apply(set_fact(v,"transitive-successor-subset",i,p->n,local),transitive);
  Theorem subset=rewrite(inLen,logic_eq_symmetry(subRule));
  Theorem criterion=apply(truth(local,set_subset_eliminate(sj,si,p->n)),subset);
  Theorem next=apply(criterion,succIn);
  Theorem now=set_theory_transitive_member(p->n,i,j,trans,inLen,inI);

  Theorem equal=nat_successor_view(v,j,natJ);
  Symbol nextActual=unary(v->natSucc,j),test=eq_value(nextActual,p->n);
  Theorem point=fol_object_congruence(logic_eq_symmetry(equal),set_in(context.Bvar0,ctx_lift(p->n)));
  Theorem notWrap=distinct_from_self_member(v,nextActual,p->n,rewrite(next,point));
  Theorem choose=four_color_walkup_choose(test,boolean.False,nextActual,false,notWrap);
  Theorem exactIndex=chain(choose,equal);
  Theorem value=node_cycle_value(p,j,now);
  Theorem body=at(v,ctx_lift(p->w),context.Bvar0);
  Theorem row=chain(value,fol_object_congruence(exactIndex,body));
  return fol_all_intro(all,logic_curry(row));
}

static Theorem perimeter_in_orbit(const PerimeterOrbit *p){
  const Reroot *v=p->v;
  Symbol x=set_subset_witness(p->image,p->orbit),g=both(p->g,set_in(x,p->image)),i;
  Theorem data=from_image(p,x,logic_and_right(logic_assume(g)),&i),index=logic_and_left(data);
  Theorem steps=reach_step(p,i,index);
  Theorem typed=bool_implications_conjoin(index_natural(v,p->w,i,index),bool_implications_conjoin(
    logic_weaken(g,p->carrierClosed),bool_implications_conjoin(logic_weaken(g,p->rootIn),steps)));
  Theorem path=apply(ring_fact(v,"orbit-sequence-reachable",p->space,term(boolean.Pair,i,p->w),g),typed);
  Theorem eq=fol_object_congruence(logic_eq_symmetry(logic_and_right(data)),
    set_in(context.Bvar0,ctx_lift(p->orbit)));
  Theorem atRoot=rewrite(path,eq);
  return set_subset_intro(p->image,p->orbit,logic_curry(atRoot));
}

static Theorem cycle_range(const Reroot *v,Symbol source,Symbol d,Symbol step,Theorem zero,
    Theorem carrierClosed,Theorem rangeSubset,Theorem cycle){
  DefinitionState *s=v->s;
  Symbol g=get_thm(zero)->x,w=norm(v,source),h=at(v,w,boolean.False),orbit=require_finite_orbit(s);
  Symbol image=unary(v->range,w),space=term(boolean.Pair,d,step),o=term(orbit,space,h);
  PerimeterOrbit p={.v=v,.g=g,.source=source,.w=w,.n=len(v,w),.image=image,.step=step,
    .closed=require_closed_under(s),.orbit=o,.space=space,.rangeSubset=rangeSubset,.cycle=cycle,
    .wordValid=list_fact(v,"to-list-valid",source,Y,g),.carrierClosed=carrierClosed};
  Theorem head=list_index_range(s,w,boolean.False,p.wordValid,zero);
  Theorem belongs=apply(truth(g,set_subset_eliminate(h,image,d)),p.rangeSubset);
  p.rootIn=apply(belongs,head);
  Theorem on=ring_fact(v,"orbit-least",space,term(boolean.Pair,h,image),g);
  Theorem down=apply(on,bool_implications_conjoin(p.rangeSubset,bool_implications_conjoin(head,node_perimeter_closed(&p))));
  Theorem up=perimeter_in_orbit(&p);
  return fol_rewrite(bool_implications_conjoin(up,down),set_extensionality(image,o));
}

static Theorem perimeter_orbit(const Reroot *v,Theorem assumptions){
  DefinitionState *s=v->s;
  Symbol m=X,r=Y,g=get_thm(assumptions)->x,w=norm(v,r),d=unary(require_map_darts(s),m);
  Symbol node=unary(require_map_node(s),m),h=at(v,w,boolean.False),image=unary(v->range,w);
  Symbol mapClosed=require_map_closed(s);
  Theorem pieces=fol_rewrite(logic_and_left(assumptions),opened(v->perimeter,m,r));
  Theorem closed=fol_rewrite(ring_fact(v,"map-closed-carrier",m,Y,g),opened(mapClosed,m,d));
  Theorem length=exact(g,proof_symm(list_equation(s,"list-length-normalized",r,Y)));
  Theorem zero=change_set(logic_and_right(assumptions),boolean.False,length);
  Theorem cycle=logic_and_right(logic_and_right(pieces));
  Theorem result=cycle_range(v,r,d,node,zero,logic_and_left(logic_and_right(closed)),logic_and_left(pieces),cycle);
  ThmBody endpoints=view(get_thm(result)->y,equality_axioms.Eq);
  Theorem body=opened(require_map_node_orbit(s),m,h);
  body=proof_trans(body,fol_equal(get_thm(body)->f,endpoints.y));
  return fol_rewrite_reverse(result,proof_congruence(equality_axioms.Eq,proof_refl(image),body));
}

Theorem four_color_ring_reroot(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  Reroot v=reroot_context(s);
  bool head=!strcmp(name,"ring-rotate-by-head-value");
  bool root=!strcmp(name,"ring-reroot-at");
  bool rlinkRoot=!strcmp(name,"map-rlink-ring-reroot-at");
  v.rlink=!strcmp(name,"ring-rotate-by-rlink");
  if(v.rlink)v.perimeter=require_map_simple_rlink_ring(s);
  bool orbit=!strcmp(name,"map-node-perimeter-orbit");
  bool cycle=!strcmp(name,"orbit-list-cycle-range");
  if(orbit||cycle){
    const char *deps[]={"orbit-sequence-reachable","orbit-least"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    if(orbit)(void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
    const char *lists[]={"list-length-natural","list-length-normalized","list-length-valid","list-cyclic-index","to-list-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    const char *sets[]={"nat-member","ordinal-successor-comparison","transitive-successor-subset","membership-irreflexive"};
    for(unsigned i=0;i<sizeof(sets)/sizeof(*sets);++i)(void)set_fact(&v,sets[i],X,Y,boolean.True);
    (void)fun_range_evaluation(X);
    (void)fun_apply_range(X,Y);
  }else if(root||rlinkRoot){
    const char *deps[]={"ring-rotate-by-head-value",rlinkRoot?"ring-rotate-by-rlink":"ring-rotate-by-properties"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    const char *lists[]={"list-length-natural","list-length-normalized","list-cyclic-index",
      "list-nonempty-decomposition","list-nonempty-valid","list-cons-tail-value","list-cons-normalized",
      "to-list-valid","to-list-identity"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)fun_range_evaluation(X);
    (void)set_fact(&v,"nat-member",X,Y,boolean.True);
    (void)set_fact(&v,"nat-zero",X,Y,boolean.True);
    (void)set_fact(&v,"ordinal-zero-order",X,Y,boolean.True);
    (void)set_fact(&v,"membership-irreflexive",X,Y,boolean.True);
  }else{
    (void)list_truth(s,"list-rotate-by-zero",X,Y);
    (void)four_color_finitary_fact(s,"ring-rotate-shape",X,Y);
    (void)set_fact(&v,"nat-weak-induction",X,Y,boolean.True);
  }
  if(head){
    (void)list_truth(s,"list-rotate-by-head",X,Y);
    (void)list_truth(s,"list-length-natural",X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);
    (void)four_color_finitary_fact(s,"ring-rotate-at",X,Y);
    (void)set_fact(&v,"nat-member",X,Y,boolean.True);
    (void)set_fact(&v,"successor-membership",X,Y,boolean.True);
    (void)set_fact(&v,"membership-irreflexive",X,Y,boolean.True);
    Symbol trans=set_subset(set_bigunion(X),X),outer=set_in(Y,X),inner=set_in(X,Y),g=both(trans,both(outer,inner));
    (void)set_theory_transitive_member(X,Y,X,logic_extract(g,trans),logic_extract(g,outer),logic_extract(g,inner));
  }else if(!root&&!rlinkRoot&&!orbit&&!cycle){
    (void)list_truth(s,"list-rotate-by-step",X,Y);
    const char *deps[]={"ring-rotate-range",v.rlink?"ring-rotate-rlink":"ring-rotate-perimeter","ring-rotate-quasicubic"};
    for(unsigned i=0;i<(v.rlink?2:3);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  }
  FolOperator ops[]={{v.iterate,0,2},{v.rotate,0,1},{v.len,0,1},{v.norm,0,1},{v.list,0,1},{v.range,0,1},
    {v.at,0,2},{v.succ,0,1},{v.nat,0,1},{v.natSucc,0,1},{v.perimeter,0,2},{v.quasi,0,2},
    {require_to_nat(s),0,1},{require_ordinal(s),0,1},{require_map_node(s),0,1},
    {require_list_cons(s),0,2},{require_list_tail(s),0,1},{require_closed_under(s),0,2},
    {require_map_darts(s),0,1},{require_map_closed(s),0,2},{require_finite_orbit(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolFold rlinkFold;
  if(rlinkRoot)fol_fold_begin(&rlinkFold,require_map_simple_rlink_ring(s));
  ThmBody contract=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(contract.x);
  Theorem result;
  if(orbit)result=perimeter_orbit(&v,input);
  else if(cycle){
    Theorem rest=logic_and_right(input),rows=logic_and_right(rest);
    result=cycle_range(&v,Y,p0(X),p1(X),logic_and_left(rest),logic_and_left(input),
      logic_and_left(rows),logic_and_right(rows));
  }
  else if(root)result=reroot_at(&v,input,contract.y);
  else if(rlinkRoot)result=reroot_rlink_at(&v,input,contract.y);
  else if(head)result=rotation_head(&v,input);
  else result=rotation_properties(&v,input);
  result=fol_align_conclusion(result,contract.y);
  if(rlinkRoot)fol_fold_end(&rlinkFold);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
