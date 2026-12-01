#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/walkup.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol g,m,h,z,tail,old,inner,reduced,edgeTarget,nodeTarget,faceTarget,added;
  Symbol at,cons,list,norm,range,len,oldD,newD,rawD,live[2],fields[2][3],drop,perimeter,quasi,orbit;
  Theorem base,nonfixed,oldPerimeter,oldQuasi,tailValid,oldCover,clipped,oldCarrier,oldZ;
  Theorem oldRange,innerRange,outerFresh,innerInj,tailInj,innerFresh,innerCover,nodeOrbit,faceLinks;
  Theorem faceIn,edgeIn,addedIn;
} PerimeterDeletion;

typedef struct {
  const PerimeterDeletion *v;
  Symbol g,word,space;
  Theorem shape,valid,injective,cover,survivors,faceStep,thirdStep,externalOrbit,absentEdge,absentAdded,fixedEdge;
  Theorem tailCover,faceLive,addedLive,nodeLive,faceAbsent;
  Theorem addedDistinctFace,faceDistinctEdge;
} ReducedBoundary;

enum { EDGE, NODE, FACE };

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}
static Symbol either(Symbol a,Symbol b){return term(boolean.Or,a,b);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem eq){return truth(g,eq_introduce(eq));}

static Theorem apply(Theorem law,Theorem input){
  return logic_apply(law,fol_align_conclusion(input,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem input,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(input,get_thm(law)->x),law);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem kernel_chain(Theorem a,Theorem b){
  if(get_thm(a)->f!=get_thm(b)->out)a=proof_trans(a,fol_equal(get_thm(a)->f,get_thm(b)->out));
  return proof_trans(a,b);
}

static Theorem rewrite(Theorem theorem,Theorem equality){
  return logic_eq_rewrite(fol_align_conclusion(theorem,view(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}

static Theorem contradict(Theorem on,Theorem off,Symbol conclusion){
  return logic_contradiction(on,fol_align_conclusion(off,neg(get_thm(on)->y)),conclusion);
}

static Theorem reject(Symbol test,Theorem failure){
  return fol_rewrite(logic_curry(failure),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem fact(const PerimeterDeletion *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(v->s,name,a,b));
}

static Theorem list_fact(const PerimeterDeletion *v,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,list_truth(v->s,name,a,b));
}

static Theorem set_fact(const PerimeterDeletion *v,const char *name,Symbol a,Symbol b,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Symbol op=require_set_theory_challenge(v->s,c);
  Theorem proved=require_set_theory_theorem(v->s,c);
  Theorem rule=kernel_chain(proof_equation(proved),opened(op,X,Y));
  return truth(g,proof_template_instantiate(rule,a,b));
}

static Symbol norm(const PerimeterDeletion *v,Symbol list){return unary(v->norm,list);}
static Symbol image(const PerimeterDeletion *v,Symbol list){return unary(v->range,norm(v,list));}
static Symbol length(const PerimeterDeletion *v,Symbol list){return unary(v->len,list);}
static Symbol at(const PerimeterDeletion *v,Symbol graph,Symbol x){return term(v->at,graph,x);}
static Symbol value(const PerimeterDeletion *v,unsigned side,unsigned field,Symbol x){return at(v,v->fields[side][field],x);}
static Symbol cons(const PerimeterDeletion *v,Symbol a,Symbol b){return term(v->cons,a,b);}
static Symbol orbit(const PerimeterDeletion *v,Symbol x){return term(v->orbit,v->m,x);}

static Theorem change_set(Theorem input,Theorem equality,Symbol x){
  return rewrite(input,fol_object_congruence(equality,set_in(ctx_lift(x),context.Bvar0)));
}

static Theorem change_point(Theorem input,Theorem equality,Symbol set){
  return rewrite(input,fol_object_congruence(equality,set_in(context.Bvar0,ctx_lift(set))));
}

static Theorem member_subset(Symbol x,Symbol a,Symbol b,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset)),member);
}

static Theorem not_in_subset(Symbol x,Symbol a,Symbol b,Theorem subset,Theorem absent){
  Symbol g=get_thm(absent)->x,trial=set_in(x,a),local=both(g,trial);
  Theorem present=member_subset(x,a,b,subset,logic_and_right(logic_assume(local)));
  return reject(trial,contradict(present,logic_weaken(local,absent),boolean.False));
}

static Theorem different_if_outside(Symbol x,Symbol y,Symbol set,Theorem xIn,Theorem yAbsent){
  Symbol g=get_thm(xIn)->x,test=eq_value(x,y),local=both(g,test);
  Theorem eq=logic_and_right(logic_assume(local));
  Theorem inside=change_point(logic_weaken(local,xIn),eq,set);
  return reject(test,contradict(inside,logic_weaken(local,yAbsent),boolean.False));
}

static Theorem different_if_inside(Symbol x,Symbol y,Symbol set,Theorem xAbsent,Theorem yIn){
  Symbol g=get_thm(yIn)->x,test=eq_value(x,y),local=both(g,test);
  Theorem eq=logic_eq_symmetry(logic_and_right(logic_assume(local)));
  Theorem inside=change_point(logic_weaken(local,yIn),eq,set);
  return reject(test,contradict(inside,logic_weaken(local,xAbsent),boolean.False));
}

static Theorem cons_valid(const PerimeterDeletion *v,Symbol x,Symbol tail,Symbol g){
  return list_fact(v,"list-cons-valid",x,tail,g);
}

static Theorem list_normal(const PerimeterDeletion *v,Symbol word,Theorem valid){
  return apply(list_fact(v,"to-list-identity",word,Y,get_thm(valid)->x),valid);
}

static Theorem cons_image(const PerimeterDeletion *v,Symbol x,Symbol tail,Symbol g){
  Symbol word=cons(v,x,tail),rhs=set_union2(set_singleton(x),image(v,tail));
  Theorem defined=fol_object_congruence(list_normal(v,word,cons_valid(v,x,tail,g)),unary(v->range,context.Bvar0));
  Theorem equals=exact(g,list_cons_image(v->s,x,tail));
  FolFold raw;fol_unfold_begin(&raw,v->range);
  Theorem out=fol_align_conclusion(chain(defined,equals),eq_value(image(v,word),rhs));
  fol_fold_end(&raw);
  return out;
}

static Theorem subset_cons_tail(const PerimeterDeletion *v,Symbol x,Symbol tail,Theorem shape){
  Symbol g=get_thm(shape)->x,there=image(v,tail);
  Theorem subset=truth(g,set_union_inclusion(set_singleton(x),there,true));
  Theorem move=fol_object_congruence(logic_eq_symmetry(shape),set_subset(ctx_lift(there),context.Bvar0));
  return rewrite(subset,move);
}

static Theorem cons_head_member(const PerimeterDeletion *v,Symbol x,Symbol tail,Theorem shape){
  Symbol g=get_thm(shape)->x,a=set_singleton(x),b=image(v,tail);
  Theorem here=fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
  here=fol_rewrite_reverse(logic_or_intro(here,set_in(x,b),false),set_union2_membership(x,a,b));
  return change_set(here,logic_eq_symmetry(shape),x);
}

static Theorem cons_second_member(const PerimeterDeletion *v,Symbol x,Symbol head,Symbol tail,Theorem shape,Theorem member){
  Symbol a=set_singleton(head),b=image(v,tail);
  Theorem inside=fol_rewrite_reverse(logic_or_intro(member,set_in(x,a),true),set_union2_membership(x,a,b));
  return change_set(inside,logic_eq_symmetry(shape),x);
}

static Theorem drop_cons_head(const PerimeterDeletion *v,Symbol x,Symbol head,Symbol tail,Theorem shape,
    Theorem member,Theorem distinct){
  Symbol g=get_thm(member)->x,a=set_singleton(head),b=image(v,tail);
  Theorem parts=fol_rewrite(change_set(member,shape,x),set_union2_membership(x,a,b));
  Symbol left=both(g,set_in(x,a)),right=both(g,set_in(x,b));
  Theorem same=fol_rewrite(logic_and_right(logic_assume(left)),set_singleton_membership(x,head));
  Theorem off=contradict(same,logic_weaken(left,distinct),set_in(x,b));
  return logic_or_cases(parts,off,logic_and_right(logic_assume(right)));
}

static Theorem delete_member(const PerimeterDeletion *v,Symbol area,Symbol removed,Symbol x){
  Theorem law=four_color_finitary_fact(v->s,"delete-dart-carrier-member",pair(area,pair(boolean.False,removed)),x);
  ThmBody eq=view(get_thm(law)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(law,equality_axioms.Eq,eq.x,eq.y));
}

static Theorem source_step_member(const PerimeterDeletion *v,unsigned i,Symbol x,Theorem member){
  DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,closed=require_map_closed(s),under=require_closed_under(s);
  Theorem all=fol_rewrite(fact(v,"map-closed-carrier",v->m,Y,g),opened(closed,v->m,v->oldD));
  if(i==EDGE)all=logic_and_left(all);
  else all=i==NODE?logic_and_left(logic_and_right(all)):logic_and_right(logic_and_right(all));
  Theorem step=fol_rewrite(all,opened(under,v->oldD,v->fields[0][i]));
  return fol_align_conclusion(apply(fol_all_eliminate(step,x),member),set_in(value(v,0,i,x),v->oldD));
}

static Theorem actual_head(const PerimeterDeletion *v,Symbol x,Symbol rest,Symbol g){
  Symbol word=cons(v,x,rest);
  Theorem raw=list_normal(v,word,cons_valid(v,x,rest,g));
  Theorem first=fol_object_congruence(raw,at(v,context.Bvar0,boolean.False));
  return chain(first,exact(g,list_equation(v->s,"list-cons-head",x,rest)));
}

static Theorem zero_in_cons(const PerimeterDeletion *v,Symbol x,Symbol tail,Symbol g){
  Symbol size=length(v,tail),word=cons(v,x,tail);
  Theorem shape=list_equation(v->s,"list-cons-length",x,tail);
  Theorem target=proof_congruence(sets.In,proof_refl(boolean.False),shape);
  Theorem natural=four_color_zero_successor_member(v->s,size);
  return fol_align_conclusion(truth(g,proof_symm(kernel_chain(target,natural))),set_in(boolean.False,length(v,word)));
}

static PerimeterDeletion perimeter_deletion(DefinitionState *s,Theorem info){
  Symbol m=p0(X),z=p1(X),g=get_thm(info)->x,h=term(require_map_paired_walkup(s),m,z);
  Symbol selectors[]={require_map_edge(s),require_map_node(s),require_map_face(s)};
  Symbol darts=require_map_darts(s),atOp=require_graph_apply(s),drop=require_delete_dart_carrier(s);
  PerimeterDeletion v={.s=s,.g=g,.m=m,.h=h,.z=z,.tail=Y,
    .at=atOp,.cons=require_list_cons(s),.list=require_is_list(s),.norm=require_to_list(s),
    .range=require_function_image(s),.len=require_list_length(s),.drop=drop,
    .oldD=unary(darts,m),.newD=unary(darts,h),.rawD=p0(m),
    .perimeter=require_map_node_perimeter(s),.quasi=require_map_quasicubic(s),.orbit=require_map_node_orbit(s)};
  for(unsigned i=0;i<3;++i){v.fields[0][i]=unary(selectors[i],m);v.fields[1][i]=unary(selectors[i],h);}
  v.edgeTarget=value(&v,0,EDGE,z);v.nodeTarget=value(&v,0,NODE,z);v.faceTarget=value(&v,0,FACE,z);
  v.added=value(&v,0,NODE,v.edgeTarget);
  v.inner=cons(&v,v.nodeTarget,Y);v.old=cons(&v,z,v.inner);
  v.reduced=term(require_map_paired_perimeter(s),X,Y);
  v.live[0]=term(drop,v.rawD,z);v.live[1]=term(drop,v.live[0],v.edgeTarget);
  Theorem main=logic_and_left(info),properties=logic_and_right(main),geometry=logic_and_right(properties);
  v.base=logic_and_left(main);v.nonfixed=logic_and_left(properties);
  v.tailValid=logic_and_left(geometry);
  v.oldPerimeter=logic_and_left(logic_and_right(geometry));v.oldQuasi=logic_and_right(logic_and_right(geometry));

  Theorem old=fol_rewrite(v.oldPerimeter,opened(v.perimeter,m,v.old));
  v.oldCover=logic_and_left(old);
  Theorem inj=logic_and_left(logic_and_right(old));
  v.oldRange=cons_image(&v,z,v.inner,g);v.innerRange=cons_image(&v,v.nodeTarget,Y,g);
  v.innerCover=subset_cons_tail(&v,z,v.inner,v.oldRange);
  Theorem oldUniq=list_fact(&v,"list-cons-injective",z,v.inner,g);
  Theorem oldNormal=list_normal(&v,v.old,cons_valid(&v,z,v.inner,g));
  Theorem all=fol_object_congruence(oldNormal,fun_injective(context.Bvar0));
  Theorem deductions=rewrite(rewrite(inj,all),oldUniq);
  v.innerInj=logic_and_left(deductions);v.outerFresh=logic_and_right(deductions);
  Theorem innerNormal=list_normal(&v,v.inner,cons_valid(&v,v.nodeTarget,Y,g));
  Theorem move=fol_object_congruence(innerNormal,fun_injective(context.Bvar0));
  Theorem second=list_fact(&v,"list-cons-injective",v.nodeTarget,Y,g);
  Theorem tail=rewrite(rewrite(v.innerInj,move),second);
  v.tailInj=logic_and_left(tail);v.innerFresh=logic_and_right(tail);

  Theorem valid=logic_and_left(logic_and_left(v.base));
  Symbol normalOp=require_to_finite_map(s);
  Theorem normal=compose(valid,four_color_normalization_identity(normalOp,m));
  v.oldCarrier=four_color_raw_map_field(s,darts,m,v.rawD,normal);
  v.oldZ=change_set(logic_and_right(v.base),logic_eq_symmetry(v.oldCarrier),z);
  Theorem shortened=apply(fact(&v,"map-paired-walkup-valid",m,z,g),v.base);
  v.clipped=logic_and_left(logic_and_left(logic_and_right(shortened)));
  v.faceIn=source_step_member(&v,FACE,z,v.oldZ);
  v.edgeIn=source_step_member(&v,EDGE,z,v.oldZ);
  v.addedIn=source_step_member(&v,NODE,v.edgeTarget,v.edgeIn);
  Theorem nfGuard=bool_implications_conjoin(logic_and_left(v.base),v.oldZ);
  v.faceLinks=apply(fact(&v,"map-node-face-edge",m,z,g),nfGuard);
  Theorem root=apply(fact(&v,"map-node-perimeter-orbit",m,v.old,g),
    bool_implications_conjoin(v.oldPerimeter,zero_in_cons(&v,z,v.inner,g)));
  Theorem headed=fol_object_congruence(actual_head(&v,z,v.inner,g),term(v.orbit,ctx_lift(m),context.Bvar0));
  v.nodeOrbit=chain(root,headed);
  return v;
}

static Theorem live_dart(const PerimeterDeletion *v,Symbol x,Theorem inOld,Theorem noZ,Theorem noEz){
  Symbol g=get_thm(inOld)->x;
  Theorem raw=change_set(inOld,logic_weaken(g,v->oldCarrier),x);
  Theorem first=fol_rewrite_reverse(bool_implications_conjoin(raw,noZ),delete_member(v,v->rawD,v->z,x));
  Theorem second=fol_rewrite_reverse(bool_implications_conjoin(first,noEz),delete_member(v,v->live[0],v->edgeTarget,x));
  return change_set(second,logic_eq_symmetry(logic_weaken(g,v->clipped)),x);
}

static Theorem scope_orbit(const PerimeterDeletion *v,Symbol x,Symbol space){
  Theorem raw=opened(v->orbit,v->m,x);
  Symbol aim=term(require_finite_orbit(v->s),space,x);
  return kernel_chain(raw,fol_equal(get_thm(raw)->f,aim));
}

static Theorem orbit_root_transfer(const PerimeterDeletion *v,Symbol root,Symbol point,Theorem member,Symbol space,Theorem permutation){
  Symbol g=get_thm(member)->x;
  Theorem applyLaw=fact(v,"orbit-equal",space,pair(root,point),g);
  Theorem translated=fol_rewrite(member,proof_congruence(sets.In,proof_refl(point),scope_orbit(v,root,space)));
  Theorem typed=logic_weaken(g,permutation);
  Theorem premises=bool_implications_conjoin(logic_and_left(typed),bool_implications_conjoin(logic_and_right(typed),translated));
  Theorem same=apply(applyLaw,premises);
  Theorem show=proof_congruence(equality_axioms.Eq,scope_orbit(v,root,space),scope_orbit(v,point,space));
  return fol_rewrite_reverse(same,show);
}

static Theorem same_old_orbit_outside(const PerimeterDeletion *v,Symbol x,Theorem faceToPoint,Theorem faceAbsent,
    Theorem permutation,Symbol space,Theorem faceSelf){
  Symbol g=get_thm(faceAbsent)->x,R=image(v,v->old),test=set_in(x,R),local=both(g,test);
  Theorem inR=logic_and_right(logic_assume(local));
  Theorem there=change_set(inR,logic_weaken(local,v->nodeOrbit),x);
  Theorem zToPoint=orbit_root_transfer(v,v->z,x,there,space,permutation);
  Theorem eq=chain(logic_weaken(local,faceToPoint),logic_eq_symmetry(zToPoint));
  Theorem toBoundary=chain(eq,logic_eq_symmetry(logic_weaken(local,v->nodeOrbit)));
  Theorem atOld=change_set(logic_weaken(local,faceSelf),toBoundary,v->faceTarget);
  return reject(test,contradict(atOld,logic_weaken(local,faceAbsent),boolean.False));
}

static ReducedBoundary external_boundary(const PerimeterDeletion *v,Theorem absent){
  DefinitionState *s=v->s;
  Symbol g=get_thm(absent)->x,f=v->faceTarget,e=v->edgeTarget,k=v->added;
  Symbol T=orbit(v,f),S=pair(v->oldD,v->fields[0][NODE]);
  Symbol card=require_nat_cardinality(s),a=set_singleton(f),b=set_singleton(e),c=set_singleton(k);
  Symbol tri=set_union2(set_union2(a,b),c);
  Theorem cubic=fol_rewrite(logic_weaken(g,v->oldQuasi),opened(v->quasi,v->m,v->old));
  Theorem size=apply(fol_all_eliminate(cubic,f),bool_implications_conjoin(logic_weaken(g,v->faceIn),absent));
  size=fol_rewrite(size,proof_congruence(equality_axioms.Eq,
    proof_diagonal_congruence(card,scope_orbit(v,f,S)),proof_refl(unary(require_successor(s),sets.Two))));
  Theorem kind=fact(v,"map-permutations",v->m,Y,g);
  Theorem fin=logic_and_left(kind),perm=logic_and_left(logic_and_right(logic_and_right(kind)));
  Theorem typed=bool_implications_conjoin(fin,bool_implications_conjoin(perm,logic_weaken(g,v->faceIn)));
  Theorem rule=fact(v,"permutation-orbit-three",S,f,g);
  Theorem three=apply(rule,bool_implications_conjoin(typed,size)),distinct=logic_and_left(logic_and_right(three));
  Theorem nodes=logic_weaken(g,v->faceLinks);
  Symbol fNext=value(v,0,NODE,f),fThird=value(v,0,NODE,fNext);
  Theorem move=fol_object_congruence(nodes,at(v,ctx_lift(v->fields[0][NODE]),context.Bvar0));
  move=fol_align_conclusion(move,eq_value(fThird,k));
  Theorem last=fol_object_congruence(move,at(v,ctx_lift(v->fields[0][NODE]),context.Bvar0));
  Theorem third=chain(logic_eq_symmetry(last),logic_and_left(three));

  Symbol body=set_union2(set_union2(ctx_lift(a),set_singleton(context.Bvar0)),set_singleton(ctx_lift(fThird)));
  Theorem firstSet=fol_object_congruence(nodes,body);
  Symbol secondBody=set_union2(ctx_lift(set_union2(a,b)),set_singleton(context.Bvar0));
  Theorem secondSet=fol_object_congruence(move,secondBody);
  Theorem family=chain(chain(exact(g,scope_orbit(v,f,S)),logic_and_right(logic_and_right(three))),firstSet);
  family=fol_align_conclusion(chain(family,secondSet),eq_value(T,tri));

  Symbol temp=set_union2(a,b);
  Theorem eIn=fol_rewrite_reverse(truth(g,eq_reflexive(e)),set_singleton_membership(e,e));
  eIn=fol_rewrite_reverse(logic_or_intro(eIn,set_in(e,a),true),set_union2_membership(e,a,b));
  eIn=fol_rewrite_reverse(logic_or_intro(eIn,set_in(e,c),false),set_union2_membership(e,temp,c));
  eIn=change_set(eIn,logic_eq_symmetry(family),e);
  Theorem kIn=fol_rewrite_reverse(truth(g,eq_reflexive(k)),set_singleton_membership(k,k));
  kIn=fol_rewrite_reverse(logic_or_intro(kIn,set_in(k,temp),true),set_union2_membership(k,temp,c));
  kIn=change_set(kIn,logic_eq_symmetry(family),k);
  Theorem support=bool_implications_conjoin(fin,perm);
  Theorem eEq=orbit_root_transfer(v,f,e,eIn,S,support),kEq=orbit_root_transfer(v,f,k,kIn,S,support);
  Theorem fSelf=apply(fact(v,"orbit-self",S,f,g),logic_weaken(g,v->faceIn));
  fSelf=fol_rewrite_reverse(fSelf,proof_congruence(sets.In,proof_refl(f),scope_orbit(v,f,S)));
  Theorem eOff=same_old_orbit_outside(v,e,eEq,absent,support,S,fSelf);
  Theorem kOff=same_old_orbit_outside(v,k,kEq,absent,support,S,fSelf);
  Symbol fWord=cons(v,f,v->inner),out=cons(v,k,fWord);
  Theorem kDifferent=fol_align_conclusion(logic_and_left(logic_and_right(distinct)),neg(eq_value(fThird,f)));
  Theorem kNeF=rewrite(kDifferent,fol_object_congruence(move,neg(eq_value(context.Bvar0,ctx_lift(f)))));
  Theorem fDifferent=fol_align_conclusion(logic_and_left(distinct),neg(eq_value(fNext,f)));
  Symbol swapped=eq_value(context.Bvar0,ctx_lift(f));
  Theorem fNeEdge=rewrite(fDifferent,fol_object_congruence(nodes,neg(swapped)));
  fNeEdge=fol_rewrite(fNeEdge,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(e,f)));
  return (ReducedBoundary){.v=v,.g=g,.word=out,.space=S,.externalOrbit=chain(logic_eq_symmetry(eEq),family),
    .faceStep=nodes,.thirdStep=third,.absentEdge=eOff,.absentAdded=kOff,
    .addedDistinctFace=kNeF,.faceDistinctEdge=fNeEdge,.faceAbsent=absent};
}

static Theorem not_fixed(const PerimeterDeletion *v,Theorem absent){
  Symbol g=get_thm(absent)->x,f=v->faceTarget,z=v->z,R=image(v,v->old),test=eq_value(f,z),local=both(g,test);
  Theorem there=cons_head_member(v,z,v->inner,logic_weaken(local,v->oldRange));
  Theorem equal=logic_eq_symmetry(logic_and_right(logic_assume(local)));
  Theorem inside=change_point(there,equal,R);
  return reject(test,contradict(inside,logic_weaken(local,absent),boolean.False));
}

static Theorem choose_ring(const PerimeterDeletion *v,Theorem decision,bool fixed){
  Symbol g=get_thm(decision)->x,op=require_map_paired_perimeter(v->s),f=v->faceTarget,k=v->added;
  Symbol yes=norm(v,v->tail),no=cons(v,k,cons(v,f,v->inner)),test=eq_value(f,v->z);
  FolFold raw[3];
  fol_unfold_begin(&raw[0],op);
  fol_unfold_begin(&raw[1],require_map_node(v->s));
  fol_unfold_begin(&raw[2],require_map_face(v->s));
  Theorem d=opened(op,X,Y);
  d=kernel_chain(d,fol_equal(get_thm(d)->f,ite(test,yes,no)));
  for(unsigned i=3;i--;)fol_fold_end(&raw[i]);
  return chain(exact(g,d),four_color_walkup_choose(test,yes,no,fixed,decision));
}

static Theorem transfer_absence(Theorem absent,Symbol dart,Theorem equal){
  return rewrite(absent,fol_object_congruence(equal,neg(eq_value(ctx_lift(dart),context.Bvar0))));
}

static Theorem tail_cover(const PerimeterDeletion *v,Symbol g,Theorem fixedOrAway,bool fixed){
  Symbol t=image(v,v->tail),inner=image(v,v->inner),R=image(v,v->old),a=set_subset_witness(t,v->newD),local=both(g,set_in(a,t));
  Theorem member=logic_and_right(logic_assume(local));
  Theorem innerEq=logic_weaken(local,v->innerRange);
  Theorem through=cons_second_member(v,a,v->nodeTarget,v->tail,innerEq,member);
  Theorem bound=member_subset(a,inner,R,v->innerCover,through);
  Theorem old=member_subset(a,R,v->oldD,v->oldCover,bound);
  Theorem noZ=different_if_outside(a,v->z,inner,through,logic_weaken(local,v->outerFresh));
  Theorem noEz;
  if(fixed){
    Theorem oldHead=different_if_outside(a,v->nodeTarget,t,member,logic_weaken(local,v->innerFresh));
    noEz=transfer_absence(oldHead,a,logic_weaken(local,fixedOrAway));
  }else noEz=different_if_outside(a,v->edgeTarget,R,bound,logic_weaken(local,fixedOrAway));
  Theorem kept=live_dart(v,a,old,noZ,noEz);
  return set_subset_intro(t,v->newD,logic_curry(kept));
}

static Theorem cons_cover(const PerimeterDeletion *v,Symbol a,Symbol tail,Theorem tailCover,Theorem member){
  Symbol g=get_thm(member)->x,T=image(v,tail),A=set_singleton(a),B=v->newD;
  Theorem sub=fol_rewrite_reverse(bool_implications_conjoin(truth(g,set_empty_subset(B)),member),set_insert_subset(boolean.False,a,B));
  sub=fol_rewrite(sub,proof_congruence(sets.Subset,set_union_empty(A),proof_refl(B)));
  Theorem known=apply(truth(g,set_union_subset(A,T,B)),bool_implications_conjoin(sub,tailCover));
  Theorem match=fol_object_congruence(logic_eq_symmetry(cons_image(v,a,tail,g)),set_subset(context.Bvar0,ctx_lift(B)));
  return rewrite(known,match);
}

static Theorem cons_injective(const PerimeterDeletion *v,Symbol a,Symbol tail,Theorem validTail,Theorem absent){
  Symbol g=get_thm(absent)->x,w=cons(v,a,tail);
  Theorem sum=bool_implications_conjoin(validTail,absent);
  Theorem proof=rewrite(sum,logic_eq_symmetry(list_fact(v,"list-cons-injective",a,tail,g)));
  Theorem normal=list_normal(v,w,cons_valid(v,a,tail,g));
  return rewrite(proof,fol_object_congruence(logic_eq_symmetry(normal),fun_injective(context.Bvar0)));
}

static Theorem new_face_not_added(const PerimeterDeletion *v,Symbol g,Symbol fWord,Theorem addedNotOld,Theorem addedNeqFace){
  Symbol k=v->added,f=v->faceTarget,test=set_in(k,image(v,fWord)),local=both(g,test);
  Theorem consShape=cons_image(v,f,v->inner,local),member=logic_and_right(logic_assume(local));
  Theorem inner=drop_cons_head(v,k,f,v->inner,consShape,member,logic_weaken(local,addedNeqFace));
  Theorem old=member_subset(k,image(v,v->inner),image(v,v->old),v->innerCover,inner);
  return reject(test,contradict(old,logic_weaken(local,addedNotOld),boolean.False));
}

static Symbol survivors_of_perimeter(const PerimeterDeletion *v){
  return term(v->drop,term(v->drop,image(v,v->old),v->z),v->edgeTarget);
}

static Theorem surviving_perimeter(const PerimeterDeletion *v,const ReducedBoundary *b,Theorem fixedEq,bool fixed){
  Symbol survivors=survivors_of_perimeter(v),range=image(v,b->word),R=image(v,v->old),z=v->z,e=v->edgeTarget;
  Symbol partial=term(v->drop,R,z),x=set_subset_witness(survivors,range),g=both(b->g,set_in(x,survivors));
  Theorem at=fol_rewrite(logic_and_right(logic_assume(g)),delete_member(v,partial,e,x));
  Theorem first=fol_rewrite(logic_and_left(at),delete_member(v,R,z,x));
  Theorem inner=drop_cons_head(v,x,z,v->inner,logic_weaken(g,v->oldRange),logic_and_left(first),logic_and_right(first));
  Theorem member;
  if(fixed){
    Theorem eq=logic_eq_symmetry(logic_weaken(g,fixedEq));
    Theorem notDeleted=transfer_absence(logic_and_right(at),x,eq);
    member=drop_cons_head(v,x,v->nodeTarget,v->tail,logic_weaken(g,v->innerRange),inner,notDeleted);
  }else{
    Symbol f=v->faceTarget,fWord=cons(v,f,v->inner);
    Theorem next=cons_second_member(v,x,f,v->inner,cons_image(v,f,v->inner,g),inner);
    member=cons_second_member(v,x,v->added,fWord,cons_image(v,v->added,fWord,g),next);
  }
  return set_subset_intro(survivors,range,logic_curry(member));
}

static ReducedBoundary fixed_vertices(const PerimeterDeletion *v,Theorem fixed){
  Symbol g=get_thm(fixed)->x,t=v->tail;
  Theorem a=fol_object_congruence(fixed,at(v,ctx_lift(v->fields[0][NODE]),context.Bvar0));
  Theorem equal=chain(logic_eq_symmetry(a),logic_weaken(g,v->faceLinks));
  Theorem tCover=tail_cover(v,g,equal,true);
  Theorem valid=logic_weaken(g,v->tailValid);
  Theorem shape=chain(choose_ring(v,fixed,true),list_normal(v,t,valid));
  ReducedBoundary b={.v=v,.g=g,.word=t,.shape=shape,.valid=valid,.cover=tCover,.tailCover=tCover,
    .injective=logic_weaken(g,v->tailInj),.fixedEdge=equal};
  b.survivors=surviving_perimeter(v,&b,equal,true);
  return b;
}

static ReducedBoundary external_vertices(const PerimeterDeletion *v,Theorem faceAbsent){
  ReducedBoundary b=external_boundary(v,faceAbsent);
  Symbol g=b.g,z=v->z,f=v->faceTarget,e=v->edgeTarget,k=v->added,n=v->nodeTarget;
  Symbol R=image(v,v->old),I=image(v,v->inner),fWord=cons(v,f,v->inner);
  Theorem zIn=cons_head_member(v,z,v->inner,logic_weaken(g,v->oldRange));
  Theorem nIn=cons_head_member(v,n,v->tail,logic_weaken(g,v->innerRange));
  Theorem nOnOld=member_subset(n,I,R,v->innerCover,nIn);
  Theorem nOld=member_subset(n,R,v->oldD,v->oldCover,nOnOld);
  Theorem nNeE=different_if_outside(n,e,R,nOnOld,b.absentEdge);
  Theorem nNeZ=logic_and_left(logic_weaken(g,v->nonfixed));
  b.tailCover=tail_cover(v,g,b.absentEdge,false);
  b.nodeLive=live_dart(v,n,nOld,nNeZ,nNeE);
  Theorem body=cons_cover(v,n,v->tail,b.tailCover,b.nodeLive);
  Theorem fNeZ=different_if_inside(f,z,R,faceAbsent,zIn);
  b.faceLive=live_dart(v,f,logic_weaken(g,v->faceIn),fNeZ,b.faceDistinctEdge);
  Theorem withFace=cons_cover(v,f,v->inner,body,b.faceLive);
  Theorem kNeZ=different_if_inside(k,z,R,b.absentAdded,zIn);
  Theorem kNeE=logic_and_right(logic_weaken(g,v->nonfixed));
  b.addedLive=live_dart(v,k,logic_weaken(g,v->addedIn),kNeZ,kNeE);
  b.cover=cons_cover(v,k,fWord,withFace,b.addedLive);
  Theorem fFresh=not_in_subset(f,I,R,v->innerCover,faceAbsent);
  Theorem fInj=cons_injective(v,f,v->inner,logic_weaken(g,v->innerInj),fFresh);
  Theorem kFresh=new_face_not_added(v,g,fWord,b.absentAdded,b.addedDistinctFace);
  b.injective=cons_injective(v,k,fWord,fInj,kFresh);
  b.valid=cons_valid(v,k,fWord,g);
  b.shape=choose_ring(v,not_fixed(v,faceAbsent),false);
  b.survivors=surviving_perimeter(v,&b,0,false);
  return b;
}

static Theorem boundary_vertices(const PerimeterDeletion *v,const ReducedBoundary *b){
  Symbol R=image(v,v->reduced),old=image(v,b->word);
  Theorem actual=logic_eq_symmetry(b->shape);
  Theorem typed=fol_object_congruence(actual,unary(v->list,context.Bvar0));
  Theorem injection=fol_object_congruence(actual,fun_injective(norm(v,context.Bvar0)));
  Theorem shape=bool_implications_conjoin(rewrite(b->valid,typed),rewrite(b->injective,injection));
  Theorem set=fol_object_congruence(actual,image(v,context.Bvar0));
  set=fol_align_conclusion(set,eq_value(old,R));
  Theorem cover=fol_object_congruence(set,set_subset(context.Bvar0,ctx_lift(v->newD)));
  Theorem survive=fol_object_congruence(set,set_subset(ctx_lift(survivors_of_perimeter(v)),context.Bvar0));
  return bool_implications_conjoin(shape,bool_implications_conjoin(rewrite(b->cover,cover),rewrite(b->survivors,survive)));
}

static Symbol head(const PerimeterDeletion *v,Symbol w){return at(v,norm(v,w),boolean.False);}
static Symbol last(const PerimeterDeletion *v,Symbol w,Symbol otherwise){return term(require_list_last_or(v->s),w,otherwise);}
static Symbol nonempty(const PerimeterDeletion *v,Symbol w){return neg(eq_value(length(v,w),boolean.False));}

static Theorem row_view(Symbol body,Symbol x,Symbol y){
  Symbol data=pair(x,y);
  return kernel_chain(ite_round_definition(ctx_let(data,body)),fol_evaluate(data,body));
}

static Theorem node_pair(const PerimeterDeletion *v,Theorem condition,unsigned side,Symbol x,Symbol y){
  Symbol body=four_color_node_link_body(v->s,side?v->h:v->m);
  Theorem row=fol_rewrite(condition,row_view(body,x,y));
  return fol_align_conclusion(row,eq_value(value(v,side,NODE,x),y));
}

static Theorem rounded_pair(Symbol body,Theorem row,Symbol x,Symbol y){
  return fol_rewrite_reverse(row,row_view(body,x,y));
}

static Theorem change_node_input(const PerimeterDeletion *v,unsigned side,Theorem eq){
  return fol_object_congruence(eq,at(v,ctx_lift(v->fields[side][NODE]),context.Bvar0));
}

static Theorem old_path(const PerimeterDeletion *v){
  Symbol g=v->g,body=four_color_node_link_body(v->s,v->m);
  Theorem rule=fact(v,"map-node-perimeter-cycle",v->m,v->old,g);
  Theorem cycle=logic_and_right(logic_and_right(rewrite(v->oldPerimeter,rule)));
  return rewrite(cycle,list_fact(v,"list-cycle-path",v->old,body,g));
}

static Theorem strip_head(const PerimeterDeletion *v,Symbol x,Symbol t,Symbol body,Theorem path){
  return rewrite(path,list_fact(v,"list-path-cons",pair(x,t),body,get_thm(path)->x));
}

static Theorem cons_last(const PerimeterDeletion *v,Symbol x,Symbol t,Symbol otherwise,Symbol g){
  return list_fact(v,"list-last-or-cons",pair(x,t),otherwise,g);
}

static Theorem old_closing(const PerimeterDeletion *v,Theorem closing){
  Symbol g=v->g,z=v->z,n=v->nodeTarget,zero=boolean.False;
  Theorem nonzero=set_member_nonempty(length(v,v->old),zero,zero_in_cons(v,z,v->inner,g));
  Theorem row=node_pair(v,apply(closing,nonzero),0,last(v,v->old,zero),head(v,v->old));
  Theorem shift=chain(cons_last(v,z,v->inner,zero,g),cons_last(v,n,v->tail,z,g));
  return chain(chain(change_node_input(v,0,logic_eq_symmetry(shift)),row),actual_head(v,z,v->inner,g));
}

static Theorem new_node_choice(const PerimeterDeletion *v,Symbol x,Theorem live,Theorem first,Theorem second,
    bool matchZ,bool matchEdge){
  Symbol g=get_thm(live)->x;
  Symbol old=value(v,0,NODE,x),a=eq_value(old,v->z),b=eq_value(old,v->edgeTarget);
  Symbol rest=ite(b,v->nodeTarget,old);
  Theorem raw=change_set(live,logic_weaken(g,v->clipped),x);
  Theorem typing=bool_implications_conjoin(logic_weaken(g,v->base),logic_weaken(g,v->nonfixed));
  Theorem rule=fact(v,"map-paired-walkup-node",pair(v->m,v->z),x,g);
  Theorem step=apply(rule,bool_implications_conjoin(typing,raw));
  Theorem pick=four_color_walkup_choose(a,v->added,rest,matchZ,first);
  Theorem out=chain(step,pick);
  if(matchZ)return out;
  return chain(out,four_color_walkup_choose(b,v->nodeTarget,old,matchEdge,second));
}

static Theorem keep_node_target(const ReducedBoundary *b,Symbol x,Symbol y,Theorem xLive,Theorem old,
    Theorem noZ,Theorem noEdge){
  const PerimeterDeletion *v=b->v;
  Theorem backward=logic_eq_symmetry(old);
  Symbol zTest=neg(eq_value(context.Bvar0,ctx_lift(v->z)));
  Symbol eTest=neg(eq_value(context.Bvar0,ctx_lift(v->edgeTarget)));
  Theorem first=rewrite(fol_align_conclusion(noZ,neg(eq_value(y,v->z))),fol_object_congruence(backward,zTest));
  Theorem second=rewrite(fol_align_conclusion(noEdge,neg(eq_value(y,v->edgeTarget))),fol_object_congruence(backward,eTest));
  return chain(new_node_choice(v,x,xLive,first,second,false,false),old);
}

static Theorem tail_new_step(const ReducedBoundary *b,Symbol x,Symbol y,Theorem xLive,Theorem old,Theorem yInTail){
  const PerimeterDeletion *v=b->v;
  Symbol g=get_thm(xLive)->x,T=image(v,v->tail),I=image(v,v->inner),R=image(v,v->old);
  Theorem larger=cons_second_member(v,y,v->nodeTarget,v->tail,logic_weaken(g,v->innerRange),yInTail);
  Theorem noZ=different_if_outside(y,v->z,I,larger,logic_weaken(g,v->outerFresh));
  Theorem noEdge;
  if(b->fixedEdge){
    Theorem noHead=different_if_outside(y,v->nodeTarget,T,yInTail,logic_weaken(g,v->innerFresh));
    noEdge=transfer_absence(noHead,y,logic_weaken(g,b->fixedEdge));
  }else{
    Theorem oldMember=member_subset(y,I,R,v->innerCover,larger);
    noEdge=different_if_outside(y,v->edgeTarget,R,oldMember,logic_weaken(g,b->absentEdge));
  }
  return keep_node_target(b,x,y,xLive,old,noZ,noEdge);
}

static Theorem tail_index(const PerimeterDeletion *v,Symbol i,Theorem bound){
  Symbol g=get_thm(bound)->x;
  Theorem lenEq=list_equation(v->s,"list-length-normalized",v->tail,Y);
  Theorem cast=proof_congruence(sets.In,proof_refl(i),proof_symm(lenEq));
  Theorem typed=list_fact(v,"to-list-valid",v->tail,Y,g);
  return list_index_range(v->s,norm(v,v->tail),i,typed,fol_rewrite(bound,cast));
}

static Theorem reduced_tail_path(const ReducedBoundary *b,Theorem path){
  const PerimeterDeletion *v=b->v;
  Symbol g=b->g,t=v->tail,body=four_color_node_link_body(v->s,v->h),pathOp=require_list_path(v->s);
  Symbol before=four_color_node_link_body(v->s,v->m);
  Theorem def=opened(pathOp,t,body);
  Symbol q=get_thm(def)->f,n=length(v,t),i=fol_witness(q,false),j=unary(require_successor(v->s),i);
  Symbol x=at(v,norm(v,t),i),y=at(v,norm(v,t),j);
  Symbol local=both(g,both(set_in(i,n),set_in(j,n)));
  Theorem adjacent=logic_and_right(logic_assume(local));
  Theorem universal=fol_rewrite(logic_weaken(local,path),opened(pathOp,t,before));
  Theorem old=fol_align_conclusion(apply(fol_all_eliminate(universal,i),adjacent),eq_value(value(v,0,NODE,x),y));
  Theorem xTail=tail_index(v,i,logic_and_left(adjacent)),yTail=tail_index(v,j,logic_and_right(adjacent));
  Theorem xLive=member_subset(x,image(v,t),v->newD,b->tailCover,xTail);
  Theorem row=tail_new_step(b,x,y,xLive,old,yTail);
  return fol_rewrite_reverse(fol_all_intro(q,logic_curry(row)),def);
}

static Theorem last_nonempty(const PerimeterDeletion *v,Symbol w,Symbol otherwise,Theorem nonzero){
  Symbol g=get_thm(nonzero)->x,z=boolean.False;
  Symbol read=at(v,norm(v,w),set_bigunion(length(v,w))),test=eq_value(length(v,w),z);
  Theorem def=opened(require_list_last_or(v->s),w,otherwise);
  Theorem open=kernel_chain(def,fol_equal(get_thm(def)->f,ite(test,otherwise,read)));
  return chain(exact(g,open),four_color_walkup_choose(test,otherwise,read,false,nonzero));
}

static Theorem new_closing_link(const ReducedBoundary *b,Symbol x,Theorem closing,Theorem live,Theorem atLast){
  const PerimeterDeletion *v=b->v;
  Symbol g=get_thm(live)->x;
  Theorem step=chain(change_node_input(v,0,atLast),logic_weaken(g,closing));
  return new_node_choice(v,x,live,step,0,true,false);
}

static Theorem fixed_closing(const ReducedBoundary *b,Theorem terminal,Theorem opening){
  const PerimeterDeletion *v=b->v;
  Symbol t=v->tail,g=both(b->g,nonempty(v,t)),zero=boolean.False,x=last(v,t,zero);
  Theorem bound=logic_and_right(logic_assume(g));
  Theorem oldDefault=last_nonempty(v,t,v->nodeTarget,bound),newDefault=last_nonempty(v,t,zero,bound);
  Theorem lastEq=chain(newDefault,logic_eq_symmetry(oldDefault));
  Theorem member=apply(list_fact(v,"list-last-or-member",t,zero,g),bound);
  Theorem live=member_subset(x,image(v,t),v->newD,b->tailCover,member);
  Theorem row=new_closing_link(b,x,terminal,live,lastEq);
  Theorem old=node_pair(v,apply(logic_weaken(g,opening),bound),0,v->nodeTarget,head(v,t));
  Theorem starts=chain(change_node_input(v,0,logic_eq_symmetry(logic_weaken(g,b->fixedEdge))),old);
  return logic_curry(rounded_pair(four_color_node_link_body(v->s,v->h),chain(row,starts),x,head(v,t)));
}

static Theorem new_head_link(const ReducedBoundary *b,Symbol x,Symbol tail,Theorem bond){
  const PerimeterDeletion *v=b->v;
  Symbol body=four_color_node_link_body(v->s,v->h),local=both(b->g,nonempty(v,tail));
  return logic_curry(rounded_pair(body,logic_weaken(local,bond),x,head(v,tail)));
}

static Theorem prepend_new_path(const ReducedBoundary *b,Symbol x,Symbol t,Theorem path,Theorem opening){
  const PerimeterDeletion *v=b->v;
  Symbol body=four_color_node_link_body(v->s,v->h);
  Theorem view=list_fact(v,"list-path-cons",pair(x,t),body,b->g);
  return rewrite(bool_implications_conjoin(path,opening),logic_eq_symmetry(view));
}

static Theorem head_in_nonempty(const PerimeterDeletion *v,Theorem active){
  Symbol g=get_thm(active)->x,n=length(v,v->tail),nat=require_natural(v->s);
  Theorem natural=list_fact(v,"list-length-natural",v->tail,Y,g);
  Theorem ordinal=logic_and_left(fol_rewrite(natural,opened(nat,n,n)));
  Theorem rule=apply(set_fact(v,"ordinal-zero-order",n,Y,g),ordinal);
  return tail_index(v,boolean.False,rewrite(active,logic_eq_symmetry(rule)));
}

static Theorem external_face_link(const ReducedBoundary *b){
  const PerimeterDeletion *v=b->v;
  Symbol g=b->g,z=v->z,e=v->edgeTarget,f=v->faceTarget,R=image(v,v->old);
  Theorem zIn=cons_head_member(v,z,v->inner,logic_weaken(g,v->oldRange));
  Theorem eNeZ=different_if_inside(e,z,R,b->absentEdge,zIn);
  Theorem neq=fol_object_congruence(logic_eq_symmetry(b->faceStep),neg(eq_value(context.Bvar0,ctx_lift(z))));
  return new_node_choice(v,f,b->faceLive,rewrite(eNeZ,neq),b->faceStep,false,true);
}

static Theorem external_path(const ReducedBoundary *b,Theorem tailPath,Theorem opening){
  const PerimeterDeletion *v=b->v;
  Symbol f=v->faceTarget,k=v->added,n=v->nodeTarget,z=v->z,t=v->tail;
  Symbol g=b->g,h=both(g,nonempty(v,t)),y=head(v,t),body=four_color_node_link_body(v->s,v->h);
  Theorem bound=logic_and_right(logic_assume(h));
  Theorem actual=node_pair(v,apply(logic_weaken(h,opening),bound),0,n,y);
  Theorem newPair=tail_new_step(b,n,y,logic_weaken(h,b->nodeLive),actual,head_in_nonempty(v,bound));
  Theorem first=logic_curry(rounded_pair(body,newPair,n,y));
  Theorem inner=prepend_new_path(b,n,t,tailPath,first);

  Theorem fNew=external_face_link(b);
  fNew=chain(fNew,logic_eq_symmetry(actual_head(v,n,t,g)));
  Symbol fWord=cons(v,f,v->inner);
  Theorem middle=prepend_new_path(b,f,v->inner,inner,new_head_link(b,f,v->inner,fNew));

  Theorem fNeZ=different_if_inside(f,z,image(v,v->old),b->faceAbsent,
    cons_head_member(v,z,v->inner,logic_weaken(g,v->oldRange)));
  Theorem kNew=keep_node_target(b,k,f,b->addedLive,b->thirdStep,fNeZ,b->faceDistinctEdge);
  kNew=chain(kNew,logic_eq_symmetry(actual_head(v,f,v->inner,g)));
  return prepend_new_path(b,k,fWord,middle,new_head_link(b,k,fWord,kNew));
}

static Theorem external_last_link(const ReducedBoundary *b,Theorem terminal,Theorem nonzero){
  const PerimeterDeletion *v=b->v;
  Symbol f=v->faceTarget,k=v->added,n=v->nodeTarget,zero=boolean.False,fWord=cons(v,f,v->inner);
  Symbol w=b->word,x=last(v,w,zero),g=get_thm(nonzero)->x;
  Theorem member=apply(list_fact(v,"list-last-or-member",w,zero,g),nonzero);
  Theorem live=member_subset(x,image(v,w),v->newD,b->cover,member);
  Theorem shift=chain(chain(cons_last(v,k,fWord,zero,g),cons_last(v,f,v->inner,k,g)),cons_last(v,n,v->tail,f,g));
  Theorem closes=new_closing_link(b,x,terminal,live,shift);
  return bool_implications_conjoin(live,closes);
}

static Theorem external_closing(const ReducedBoundary *b,Theorem terminal){
  const PerimeterDeletion *v=b->v;
  Symbol k=v->added,fWord=cons(v,v->faceTarget,v->inner),w=b->word,x=last(v,w,boolean.False);
  Symbol g=both(b->g,nonempty(v,w));
  Theorem closes=logic_and_right(external_last_link(b,terminal,logic_and_right(logic_assume(g))));
  closes=chain(closes,logic_eq_symmetry(actual_head(v,k,fWord,g)));
  return logic_curry(rounded_pair(four_color_node_link_body(v->s,v->h),closes,x,head(v,w)));
}

static Theorem boundary_fixed_links(const ReducedBoundary *b,Theorem path){
  Theorem closes=old_closing(b->v,logic_and_right(path));
  return bool_implications_conjoin(b->shape,bool_implications_conjoin(b->fixedEdge,logic_weaken(b->g,closes)));
}

static Theorem boundary_external_links(const ReducedBoundary *b,Theorem path){
  const PerimeterDeletion *v=b->v;
  Symbol w=b->word,k=v->added,fWord=cons(v,v->faceTarget,v->inner),zero=boolean.False;
  Theorem bound=set_member_nonempty(length(v,w),zero,zero_in_cons(v,k,fWord,b->g));
  Theorem closes=old_closing(v,logic_and_right(path));
  Theorem back=external_last_link(b,closes,bound);
  Symbol lastOp=require_list_last_or(v->s);
  Theorem lastEq=fol_object_congruence(logic_eq_symmetry(b->shape),term(lastOp,context.Bvar0,ctx_lift(zero)));
  Theorem member=change_point(logic_and_left(back),lastEq,v->newD);
  Theorem link=chain(change_node_input(v,1,logic_eq_symmetry(lastEq)),logic_and_right(back));
  Theorem front=bool_implications_conjoin(b->faceLive,external_face_link(b));
  return bool_implications_conjoin(b->shape,bool_implications_conjoin(front,
    bool_implications_conjoin(bool_implications_conjoin(member,link),b->addedLive)));
}

static Theorem reduced_cycle(const ReducedBoundary *b,Theorem path){
  const PerimeterDeletion *v=b->v;
  Symbol oldBody=four_color_node_link_body(v->s,v->m),newBody=four_color_node_link_body(v->s,v->h);
  Theorem inner=logic_and_left(strip_head(v,v->z,v->inner,oldBody,logic_and_left(path)));
  Theorem tail=strip_head(v,v->nodeTarget,v->tail,oldBody,inner);
  Theorem reduced=reduced_tail_path(b,logic_and_left(tail));
  Theorem opens=logic_and_right(tail),terminal=old_closing(v,logic_and_right(path));
  Theorem closing;
  if(b->fixedEdge)closing=fixed_closing(b,terminal,opens);
  else{
    reduced=external_path(b,reduced,opens);
    closing=external_closing(b,terminal);
  }
  Theorem rule=list_fact(v,"list-cycle-path",b->word,newBody,b->g);
  return rewrite(bool_implications_conjoin(reduced,closing),logic_eq_symmetry(rule));
}

static Theorem exclude_old_perimeter(const ReducedBoundary *b,Symbol x,Theorem noZ,Theorem noE,Theorem outside){
  const PerimeterDeletion *v=b->v;
  Symbol g=get_thm(outside)->x,R=image(v,v->old),test=set_in(x,R),local=both(g,test);
  Symbol partial=term(v->drop,R,v->z),remain=survivors_of_perimeter(v);
  Theorem old=logic_and_right(logic_assume(local));
  Theorem first=fol_rewrite_reverse(bool_implications_conjoin(old,logic_weaken(local,noZ)),delete_member(v,R,v->z,x));
  Theorem second=fol_rewrite_reverse(bool_implications_conjoin(first,logic_weaken(local,noE)),
    delete_member(v,partial,v->edgeTarget,x));
  Theorem grown=member_subset(x,remain,image(v,b->word),b->survivors,second);
  return reject(test,contradict(grown,logic_weaken(local,outside),boolean.False));
}

static Theorem own_node_orbit(const PerimeterDeletion *v,Symbol x,Symbol space,Theorem old){
  Symbol g=get_thm(old)->x;
  Theorem own=apply(fact(v,"orbit-self",space,x,g),old);
  Theorem alias=proof_congruence(sets.In,proof_refl(x),scope_orbit(v,x,space));
  return fol_rewrite_reverse(own,alias);
}

static Theorem avoid_root_orbit(const PerimeterDeletion *v,Symbol x,Symbol y,Theorem typed,Theorem self,
    Theorem yOrbit,Theorem off,Symbol space){
  Symbol g=get_thm(off)->x,test=set_in(y,orbit(v,x)),local=both(g,test);
  Theorem trial=logic_and_right(logic_assume(local));
  Theorem reach=orbit_root_transfer(v,x,y,trial,space,typed);
  Theorem shape=chain(reach,logic_weaken(local,yOrbit));
  Theorem in=change_set(logic_weaken(local,self),shape,x);
  return reject(test,contradict(in,logic_weaken(local,off),boolean.False));
}

static Theorem outside_new_triple(const ReducedBoundary *b,Symbol x,Theorem off,Theorem noE){
  const PerimeterDeletion *v=b->v;
  Symbol g=get_thm(off)->x,f=v->faceTarget,k=v->added,e=v->edgeTarget;
  Symbol a=set_singleton(f),d=set_singleton(e),c=set_singleton(k),ab=set_union2(a,d),triple=set_union2(ab,c);
  Symbol fWord=cons(v,f,v->inner),R=image(v,b->word);
  Theorem shape=cons_image(v,k,fWord,g);
  Theorem kIn=cons_head_member(v,k,fWord,shape);
  Theorem fIn=cons_head_member(v,f,v->inner,cons_image(v,f,v->inner,g));
  fIn=cons_second_member(v,f,k,fWord,shape,fIn);
  Theorem noF=different_if_inside(x,f,R,off,fIn),noK=different_if_inside(x,k,R,off,kIn);
  Symbol test=set_in(x,triple),local=both(g,test),intoAB=set_in(x,ab),intoK=set_in(x,c);
  Theorem cases=fol_rewrite(logic_and_right(logic_assume(local)),set_union2_membership(x,ab,c));
  Symbol left=both(local,intoAB),right=both(local,intoK);
  Theorem first=fol_rewrite(logic_and_right(logic_assume(left)),set_union2_membership(x,a,d));
  Symbol intoF=set_in(x,a),intoE=set_in(x,d),fg=both(left,intoF),eg=both(left,intoE);
  Theorem isF=fol_rewrite(logic_and_right(logic_assume(fg)),set_singleton_membership(x,f));
  Theorem isE=fol_rewrite(logic_and_right(logic_assume(eg)),set_singleton_membership(x,e));
  Theorem isK=fol_rewrite(logic_and_right(logic_assume(right)),set_singleton_membership(x,k));
  first=logic_or_cases(first,contradict(isF,logic_weaken(fg,noF),boolean.False),
    contradict(isE,logic_weaken(eg,noE),boolean.False));
  Theorem second=contradict(isK,logic_weaken(right,noK),boolean.False);
  return reject(test,logic_or_cases(cases,first,second));
}

static Theorem reduced_quasicubic(const ReducedBoundary *b){
  const PerimeterDeletion *v=b->v;
  DefinitionState *s=v->s;
  Symbol r=b->word,R=image(v,v->old),z=v->z,e=v->edgeTarget,S=pair(v->oldD,v->fields[0][NODE]);
  Theorem def=opened(v->quasi,v->h,r);
  Symbol q=get_thm(def)->f,x=fol_witness(q,false),local=both(b->g,both(set_in(x,v->newD),neg(set_in(x,image(v,r)))));
  Theorem data=logic_and_right(logic_assume(local)),inside=logic_and_left(data),off=logic_and_right(data);
  Theorem clipped=change_set(inside,logic_weaken(local,v->clipped),x);
  Theorem second=fol_rewrite(clipped,delete_member(v,v->live[0],e,x));
  Theorem first=fol_rewrite(logic_and_left(second),delete_member(v,v->rawD,z,x));
  Theorem noZ=logic_and_right(first),noE=logic_and_right(second);
  Theorem old=change_set(logic_and_left(first),logic_eq_symmetry(logic_weaken(local,v->oldCarrier)),x);
  Theorem oldOff=exclude_old_perimeter(b,x,noZ,noE,off);
  Theorem size=apply(fol_all_eliminate(fol_rewrite(logic_weaken(local,v->oldQuasi),opened(v->quasi,v->m,v->old)),x),
    bool_implications_conjoin(old,oldOff));
  Theorem types=fact(v,"map-permutations",v->m,Y,local);
  Theorem typed=bool_implications_conjoin(logic_and_left(types),logic_and_left(logic_and_right(logic_and_right(types))));
  Theorem self=own_node_orbit(v,x,S,old),equals=logic_weaken(local,v->nodeOrbit);
  Theorem avoidZ=avoid_root_orbit(v,x,z,typed,self,logic_eq_symmetry(equals),oldOff,S);
  Theorem avoidE;
  if(b->fixedEdge){
    Theorem nIn=cons_head_member(v,v->nodeTarget,v->tail,logic_weaken(local,v->innerRange));
    Theorem nOnOld=member_subset(v->nodeTarget,image(v,v->inner),R,v->innerCover,nIn);
    Theorem eOnOld=change_point(nOnOld,logic_weaken(local,b->fixedEdge),R);
    Theorem eIn=change_set(eOnOld,equals,e);
    Theorem eq=orbit_root_transfer(v,z,e,eIn,S,typed);
    avoidE=avoid_root_orbit(v,x,e,typed,self,logic_eq_symmetry(chain(equals,eq)),oldOff,S);
  }else{
    Theorem away=outside_new_triple(b,x,off,noE);
    avoidE=avoid_root_orbit(v,x,e,typed,self,b->externalOrbit,away,S);
  }
  Theorem basic=bool_implications_conjoin(logic_weaken(local,v->base),logic_weaken(local,v->nonfixed));
  Theorem live=bool_implications_conjoin(clipped,bool_implications_conjoin(avoidZ,avoidE));
  Theorem law=fact(v,"map-paired-walkup-node-orbit",pair(v->m,z),x,local);
  Theorem same=logic_eq_symmetry(apply(law,bool_implications_conjoin(basic,live)));
  Symbol card=require_nat_cardinality(s),three=unary(require_successor(s),sets.Two);
  Theorem move=fol_object_congruence(same,eq_value(unary(card,context.Bvar0),ctx_lift(three)));
  Theorem row=rewrite(size,move);
  return fol_rewrite_reverse(fol_all_intro(q,logic_curry(row)),def);
}

static Theorem boundary_geometry(const ReducedBoundary *b,Theorem oldPath){
  const PerimeterDeletion *v=b->v;
  Theorem cycle=reduced_cycle(b,oldPath);
  Theorem condition=bool_implications_conjoin(b->cover,bool_implications_conjoin(b->injective,cycle));
  Theorem asCycle=fact(v,"map-node-perimeter-cycle",v->h,b->word,b->g);
  Theorem perimeter=rewrite(condition,logic_eq_symmetry(asCycle));
  Theorem cubic=reduced_quasicubic(b),actual=logic_eq_symmetry(b->shape);
  Theorem a=fol_object_congruence(actual,unary(v->list,context.Bvar0));
  Theorem p=fol_object_congruence(actual,term(v->perimeter,ctx_lift(v->h),context.Bvar0));
  Theorem q=fol_object_congruence(actual,term(v->quasi,ctx_lift(v->h),context.Bvar0));
  return bool_implications_conjoin(rewrite(b->valid,a),bool_implications_conjoin(rewrite(perimeter,p),rewrite(cubic,q)));
}

Theorem four_color_paired_perimeter(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool geometry=!strcmp(name,"map-paired-perimeter-geometry");
  bool fixedLinks=!strcmp(name,"map-paired-perimeter-fixed-links");
  bool externalLinks=!strcmp(name,"map-paired-perimeter-external-links");
  theory_require(geometry||fixedLinks||externalLinks||!strcmp(name,"map-paired-perimeter-vertices"),"unknown paired perimeter proof");
  const char *deps[]={"map-paired-walkup-valid","map-closed-carrier","map-node-face-edge","map-node-perimeter-orbit",
    "delete-dart-carrier-member","permutation-orbit-three","orbit-equal","orbit-self","map-permutations"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *lists[]={"list-cons-valid","list-cons-injective","to-list-identity","to-list-valid","to-list-idempotent",
    "list-cons-head","list-cons-length"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)list_cons_image(s,X,Y);
  (void)four_color_zero_successor_member(s,X);
  if(geometry||fixedLinks||externalLinks){
    (void)four_color_finitary_fact(s,"map-node-perimeter-cycle",X,Y);
    (void)list_truth(s,"list-cycle-path",X,Y);
    (void)list_truth(s,"list-last-or-cons",X,Y);
  }
  if(geometry||externalLinks){
    (void)four_color_finitary_fact(s,"map-paired-walkup-node",X,Y);
    (void)list_truth(s,"list-last-or-member",X,Y);
  }
  if(geometry){
    (void)four_color_finitary_fact(s,"map-paired-walkup-node-orbit",X,Y);
    const char *paths[]={"list-path-cons","list-length-natural","list-length-normalized","list-length-valid"};
    for(unsigned i=0;i<sizeof(paths)/sizeof(*paths);++i)(void)list_truth(s,paths[i],X,Y);
    PerimeterDeletion prep={.s=s};
    (void)set_fact(&prep,"ordinal-zero-order",X,Y,boolean.True);
    (void)fun_apply_range(X,Y);
  }

  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_node_perimeter(s),0,2},{require_map_quasicubic(s),0,2},{require_map_node_orbit(s),0,2},
    {require_map_paired_walkup(s),0,2},{require_map_paired_perimeter(s),0,2},{require_to_finite_map(s),0,1},
    {require_is_finite_map(s),0,1},{require_delete_dart_carrier(s),0,2},{require_closed_under(s),0,2},
    {require_map_closed(s),0,2},{require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},
    {require_list_cons(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_function_image(s),0,1},{require_nat_cardinality(s),0,1},{require_permutation_on(s),0,2},
    {require_list_path(s),2,2},{require_list_cycle(s),2,2},{require_list_last_or(s),0,2},
    {require_natural(s),0,1},{require_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x),selection=logic_and_right(input);
  PerimeterDeletion v=perimeter_deletion(s,input);
  Symbol g=v.g,e=eq_value(v.faceTarget,v.z),absent=neg(set_in(v.faceTarget,image(&v,v.old)));
  Theorem result;
  if(fixedLinks){
    ReducedBoundary b=fixed_vertices(&v,selection);
    result=boundary_fixed_links(&b,old_path(&v));
  }else if(externalLinks){
    ReducedBoundary b=external_vertices(&v,selection);
    result=boundary_external_links(&b,old_path(&v));
  }else{
  selection=fol_align_conclusion(selection,either(e,absent));
  Theorem fixed=logic_and_right(logic_assume(both(g,e))),external=logic_and_right(logic_assume(both(g,absent)));
  ReducedBoundary fixedData=fixed_vertices(&v,fixed),externalData=external_vertices(&v,external);
  Theorem fixedProof,externalProof;
  if(geometry){
    Theorem path=old_path(&v);
    fixedProof=boundary_geometry(&fixedData,path);
    externalProof=boundary_geometry(&externalData,path);
  }else{
    fixedProof=boundary_vertices(&v,&fixedData);
    externalProof=boundary_vertices(&v,&externalData);
  }
  fixedProof=fol_align_conclusion(fixedProof,law.y);
  externalProof=fol_align_conclusion(externalProof,law.y);
  result=logic_or_cases(selection,fixedProof,externalProof);
  }
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
