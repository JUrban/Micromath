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

enum { EDGE, NODE, FACE };

typedef struct {
  DefinitionState *s;
  Symbol map,d,field[3],at,component,closed,closedMap;
} ComponentMap;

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
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}

static Theorem rewrite(Theorem premise,Theorem eq){
  return logic_eq_rewrite(fol_align_conclusion(premise,view(get_thm(eq)->y,equality_axioms.Eq).x),eq);
}

static Theorem change_set(Theorem member,Theorem equal,Symbol x){
  Symbol g=get_thm(member)->x;
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(g,equal),x,true));
}

static Theorem change_point(Theorem member,Theorem equal,Symbol set){
  Symbol g=get_thm(member)->x;
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(g,equal),set,false));
}

static Theorem by_subset(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  return apply(apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset)),member);
}

static ComponentMap component_map(DefinitionState *s,Symbol map){
  return (ComponentMap){.s=s,.map=map,.d=unary(require_map_darts(s),map),
    .field={unary(require_map_edge(s),map),unary(require_map_node(s),map),unary(require_map_face(s),map)},
    .at=require_graph_apply(s),.component=require_map_component(s),.closed=require_closed_under(s),
    .closedMap=require_map_closed(s)};
}

static Symbol at(const ComponentMap *m,Symbol p,Symbol x){return term(m->at,p,x);}
static Symbol comp(const ComponentMap *m,Symbol x){return term(m->component,m->map,x);}

static Theorem map_fact(const ComponentMap *m,const char *name,Symbol data,Symbol g){
  return truth(g,four_color_finitary_fact(m->s,name,m->map,data));
}

static Theorem closed_step(const ComponentMap *m,Symbol set,Symbol p,Symbol x,Theorem closed,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem read=fol_rewrite(logic_weaken(g,closed),opened(m->closed,set,p));
  return fol_align_conclusion(apply(fol_all_eliminate(read,x),member),set_in(at(m,p,x),set));
}

static void close_fields(const ComponentMap *m,Symbol set,Theorem closed,Theorem result[3]){
  Theorem parts=fol_rewrite(closed,opened(m->closedMap,m->map,set));
  result[EDGE]=logic_and_left(parts);
  parts=logic_and_right(parts);
  result[NODE]=logic_and_left(parts);
  result[FACE]=logic_and_right(parts);
}

static Theorem component_least(const ComponentMap *m,Symbol x,Symbol set,Theorem subset,Theorem member,Theorem closed){
  Symbol g=get_thm(member)->x;
  Theorem input=bool_implications_conjoin(logic_weaken(g,subset),bool_implications_conjoin(member,logic_weaken(g,closed)));
  return apply(map_fact(m,"component-least",pair(x,set),g),input);
}

static Theorem component_self(const ComponentMap *m,Symbol x,Theorem member){
  return apply(map_fact(m,"component-self",x,get_thm(member)->x),member);
}

static Theorem inverse_closed_subset(const ComponentMap *m,Symbol set,Symbol graph,Theorem finite,
    Theorem permutation,Theorem subset,Theorem closed){
  Symbol g=get_thm(closed)->x;
  Theorem rule=four_color_finitary_fact(m->s,"permutation-closed-inverse",pair(m->d,graph),set);
  Theorem input=bool_implications_conjoin(logic_weaken(g,finite),bool_implications_conjoin(logic_weaken(g,permutation),
    bool_implications_conjoin(logic_weaken(g,subset),closed)));
  return apply(truth(g,rule),input);
}

static Theorem permutation_injective(const ComponentMap *m,Symbol graph,Theorem permutation){
  Theorem properties=fol_rewrite(permutation,opened(require_permutation_on(m->s),m->d,graph));
  return fol_align_conclusion(logic_and_left(properties),fun_injective(graph));
}

static Theorem close_after_inverse_twice(const ComponentMap *m,Symbol set,Symbol graph,Theorem permutation,Theorem closed){
  Symbol g=get_thm(closed)->x;
  Theorem injective=permutation_injective(m,graph,logic_weaken(g,permutation));
  Theorem relation=logic_and_left(logic_and_left(injective));
  Theorem roundTrip=compose(relation,fun_inverse_involution(graph));
  Theorem moved=fol_object_congruence(roundTrip,term(m->closed,ctx_lift(set),context.Bvar0));
  return rewrite(closed,moved);
}

static Theorem closed_with_face(const ComponentMap *m,Symbol set,Theorem valid,
    Theorem subset,Theorem otherClosed,Theorem faces,bool edge){
  DefinitionState *s=m->s;
  unsigned vanished=edge?NODE:EDGE;
  Symbol g=get_thm(valid)->x,missing=m->field[vanished],other=m->field[edge?EDGE:NODE],f=m->field[FACE];
  Symbol q=fun_inverse(missing),first=edge?other:f,second=edge?f:other;
  Theorem property=map_fact(m,"map-permutations",Y,g),finite=logic_and_left(property);
  Theorem perms=logic_and_right(property);
  Theorem permutation=edge?logic_and_left(logic_and_right(perms)):logic_and_left(perms);
  Theorem inverse=apply(truth(g,four_color_finitary_fact(s,"permutation-inverse",m->d,missing)),permutation);
  Theorem definition=opened(m->closed,set,q);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),local=both(g,set_in(x,set));
  Theorem member=logic_and_right(logic_assume(local));
  Theorem firstIn=closed_step(m,set,first,x,edge?otherClosed:faces,member);
  Theorem secondIn=closed_step(m,set,second,at(m,first,x),edge?faces:otherClosed,firstIn);
  Theorem dIn=by_subset(set,m->d,x,subset,member);
  const char *law=edge?"map-node-inverse-normalized":"map-node-face-inverse-edge";
  Theorem value=apply(map_fact(m,law,x,local),bool_implications_conjoin(logic_weaken(local,valid),dIn));
  if(edge)value=logic_eq_symmetry(value);
  Theorem result=change_point(secondIn,value,set);
  Theorem inverseClosed=fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
  Theorem twiced=inverse_closed_subset(m,set,q,finite,inverse,subset,inverseClosed);
  Theorem closed=close_after_inverse_twice(m,set,missing,permutation,twiced);
  Theorem methods=bool_implications_conjoin(edge?otherClosed:closed,bool_implications_conjoin(edge?closed:otherClosed,faces));
  return fol_rewrite_reverse(methods,
    opened(m->closedMap,m->map,set));
}

static Theorem component_clink_closure(const ComponentMap *m,Symbol set,Theorem valid,Theorem subset){
  DefinitionState *s=m->s;
  Symbol g=get_thm(valid)->x,n=m->field[NODE],f=m->field[FACE],inverse=fun_inverse(n);
  Symbol left=term(m->closedMap,m->map,set),right=both(term(m->closed,set,inverse),term(m->closed,set,f));
  Theorem property=map_fact(m,"map-permutations",Y,g),finite=logic_and_left(property);
  Theorem nPerm=logic_and_left(logic_and_right(logic_and_right(property)));
  Theorem inv=apply(truth(g,four_color_finitary_fact(s,"permutation-inverse",m->d,n)),nPerm);
  Symbol before=both(g,left),after=both(g,right);
  Theorem fields[3];
  close_fields(m,set,logic_and_right(logic_assume(before)),fields);
  Theorem reversed=inverse_closed_subset(m,set,n,finite,nPerm,subset,fields[NODE]);
  Theorem forward=fol_align_conclusion(bool_implications_conjoin(reversed,fields[FACE]),right);
  Theorem given=logic_and_right(logic_assume(after));
  Theorem twice=inverse_closed_subset(m,set,inverse,finite,inv,subset,logic_and_left(given));
  Theorem nodes=close_after_inverse_twice(m,set,n,nPerm,twice);
  Theorem facts=bool_implications_conjoin(logic_weaken(after,valid),bool_implications_conjoin(logic_weaken(after,subset),
    bool_implications_conjoin(nodes,logic_and_right(given))));
  Theorem backward=apply(map_fact(m,"map-closed-node-face",set,after),facts);
  backward=fol_align_conclusion(backward,left);
  return logic_equivalence(logic_curry(forward),logic_curry(backward));
}

static Theorem map_orbits_in_component(const ComponentMap *m,Symbol x,Theorem member){
  DefinitionState *s=m->s;
  Symbol g=get_thm(member)->x,C=comp(m,x);
  Theorem subset=map_fact(m,"component-subset",x,g),self=component_self(m,x,member);
  Theorem closed[3],output[3];
  close_fields(m,C,map_fact(m,"component-closed",x,g),closed);
  for(unsigned i=0;i<3;++i){
    Theorem law=four_color_finitary_fact(s,"orbit-least",pair(m->d,m->field[i]),pair(x,C));
    Theorem premise=bool_implications_conjoin(subset,bool_implications_conjoin(self,closed[i]));
    output[i]=apply(truth(g,law),premise);
  }
  return bool_implications_conjoin(output[0],bool_implications_conjoin(output[1],output[2]));
}

typedef struct {
  ComponentMap old,next;
  Symbol z,drop,rawD,live,mapData,raw[2];
  Theorem base,oldValid,newValid,oldD,newD,oldField[2],zIn;
  Theorem nextCarrierClosed[3];
} WalkupComponents;

static Symbol without(const WalkupComponents *w,Symbol set){return term(w->drop,set,w->z);}

static WalkupComponents walkup_components(DefinitionState *s,Symbol map,Symbol z,Theorem base){
  Symbol g=get_thm(base)->x,raw=p0(map),fields=p1(p1(map)),newMap=term(require_map_walkup_edge(s),map,z);
  Theorem valid=logic_and_left(base),zIn=logic_and_right(base);
  WalkupComponents w={.old=component_map(s,map),.next=component_map(s,newMap),.z=z,
    .drop=require_delete_dart_carrier(s),.rawD=raw,.mapData=pair(map,z),.raw={p0(fields),p1(fields)},
    .base=base,.oldValid=valid};
  w.live=without(&w,raw);
  Theorem normalized=compose(valid,four_color_normalization_identity(require_to_finite_map(s),map));
  w.oldD=four_color_raw_map_field(s,require_map_darts(s),map,raw,normalized);
  w.zIn=change_set(zIn,logic_eq_symmetry(w.oldD),z);
  w.oldField[0]=four_color_raw_map_field(s,require_map_node(s),map,w.raw[0],normalized);
  w.oldField[1]=four_color_raw_map_field(s,require_map_face(s),map,w.raw[1],normalized);
  Theorem checked=apply(map_fact(&w.old,"map-walkup-e-valid",z,g),base);
  w.newValid=logic_and_left(checked);w.newD=logic_and_left(logic_and_right(checked));
  close_fields(&w.next,w.next.d,map_fact(&w.next,"map-closed-carrier",Y,g),w.nextCarrierClosed);
  return w;
}

static Theorem without_member(const WalkupComponents *w,Symbol set,Symbol x){
  DefinitionState *s=w->old.s;
  Theorem rule=four_color_finitary_fact(s,"delete-dart-carrier-member",pair(set,pair(boolean.False,w->z)),x);
  ThmBody form=view(get_thm(rule)->f,equality_axioms.Eq);
  return eq_eliminate(proof_as_application(rule,equality_axioms.Eq,form.x,form.y));
}

static Theorem enter_new_carrier(const WalkupComponents *w,Symbol x,Theorem old,Theorem distinct){
  Theorem raw=change_set(old,w->oldD,x);
  Theorem member=fol_rewrite_reverse(bool_implications_conjoin(raw,distinct),without_member(w,w->rawD,x));
  return change_set(member,logic_eq_symmetry(w->newD),x);
}

static Theorem leave_new_carrier(const WalkupComponents *w,Symbol x,Theorem member){
  Theorem raw=change_set(member,w->newD,x);
  Theorem parts=fol_rewrite(raw,without_member(w,w->rawD,x));
  Theorem old=change_set(logic_and_left(parts),logic_eq_symmetry(w->oldD),x);
  return bool_implications_conjoin(old,logic_and_right(parts));
}

static Theorem new_step_value(const WalkupComponents *w,unsigned field,Symbol x,Theorem member){
  const ComponentMap *m=&w->old;
  DefinitionState *s=m->s;
  Symbol g=get_thm(member)->x,z=w->z,p=m->field[field],q=w->next.field[field],b=context.Bvar0;
  Theorem rawMember=change_set(member,w->newD,x);
  Theorem rule=four_color_finitary_fact(s,"map-walkup-e-values",w->mapData,x);
  Theorem fields=apply(truth(g,rule),bool_implications_conjoin(logic_weaken(g,w->base),rawMember));
  Theorem read=field==NODE?logic_and_left(logic_and_right(fields)):logic_and_right(logic_and_right(fields));
  Symbol here=at(m,b,ctx_lift(x)),there=at(m,b,ctx_lift(z));
  Symbol expression=ite(eq_value(here,ctx_lift(z)),there,here);
  Theorem choice=fol_object_congruence(logic_eq_symmetry(logic_weaken(g,w->oldField[field-1])),expression);
  Theorem result=chain(read,choice);
  Symbol px=at(m,p,x),pz=at(m,p,z);
  return fol_align_conclusion(result,eq_value(at(m,q,x),ite(eq_value(px,z),pz,px)));
}

static Theorem choose_new_step(const WalkupComponents *w,unsigned field,Symbol x,Theorem member,Theorem test,bool hit){
  const ComponentMap *m=&w->old;
  Symbol p=m->field[field],px=at(m,p,x),pz=at(m,p,w->z);
  Theorem read=new_step_value(w,field,x,member);
  Theorem chosen=four_color_walkup_choose(eq_value(px,w->z),pz,px,hit,test);
  return chain(read,chosen);
}

static Theorem clipped_subset(const WalkupComponents *w,Symbol set,Theorem oldSubset){
  Symbol g=get_thm(oldSubset)->x,clipped=without(w,set),d=w->next.d,x=set_subset_witness(clipped,d);
  Symbol local=both(g,set_in(x,clipped));
  Theorem contents=fol_rewrite(logic_and_right(logic_assume(local)),without_member(w,set,x));
  Theorem original=by_subset(set,w->old.d,x,oldSubset,logic_and_left(contents));
  Theorem inside=enter_new_carrier(w,x,original,logic_and_right(contents));
  return set_subset_intro(clipped,d,logic_curry(inside));
}

static Theorem clipped_closed_field(const WalkupComponents *w,unsigned field,Symbol set,
                                    Theorem subset,Theorem oldClosed){
  const ComponentMap *m=&w->old,*r=&w->next;
  Symbol g=get_thm(oldClosed)->x,clipped=without(w,set),p=m->field[field],q=r->field[field];
  Theorem definition=opened(r->closed,clipped,q);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),local=both(g,set_in(x,clipped)),qx=at(r,q,x);
  Theorem input=logic_and_right(logic_assume(local));
  Theorem current=by_subset(clipped,r->d,x,subset,input);
  Theorem parts=fol_rewrite(input,without_member(w,set,x));
  Theorem old=closed_step(m,set,p,x,oldClosed,logic_and_left(parts));
  Symbol test=eq_value(at(m,p,x),w->z),yes=both(local,test),no=both(local,neg(test));
  Theorem hit=logic_and_right(logic_assume(yes)),miss=logic_and_right(logic_assume(no));
  Theorem zIn=change_point(logic_weaken(yes,old),hit,set);
  Theorem jumped=closed_step(m,set,p,w->z,oldClosed,zIn);
  Theorem first=choose_new_step(w,field,x,logic_weaken(yes,current),hit,true);
  Theorem second=choose_new_step(w,field,x,logic_weaken(no,current),miss,false);
  Theorem a=change_point(jumped,logic_eq_symmetry(first),set);
  Theorem b=change_point(logic_weaken(no,old),logic_eq_symmetry(second),set);
  Theorem inOld=logic_or_cases(truth(local,proof_symm(bool_or_complement(test))),a,b);
  Theorem inNew=closed_step(r,r->d,q,x,w->nextCarrierClosed[field],current);
  Theorem different=logic_and_right(leave_new_carrier(w,qx,inNew));
  Theorem output=fol_rewrite_reverse(bool_implications_conjoin(inOld,different),without_member(w,set,qx));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(output)),definition);
}

static Theorem node_face_closure_rule(const ComponentMap *m,Symbol set,Theorem valid,Theorem subset,
                                       Theorem nodes,Theorem faces){
  Symbol g=get_thm(nodes)->x;
  Theorem facts=bool_implications_conjoin(logic_weaken(g,valid),bool_implications_conjoin(logic_weaken(g,subset),
    bool_implications_conjoin(nodes,faces)));
  return apply(map_fact(m,"map-closed-node-face",set,g),facts);
}

static Theorem clipped_closed(const WalkupComponents *w,Symbol set,Theorem oldSubset,Theorem oldClosed){
  Theorem plain[3];
  close_fields(&w->old,set,oldClosed,plain);
  Theorem subset=clipped_subset(w,set,oldSubset);
  Theorem n=clipped_closed_field(w,NODE,set,subset,plain[NODE]);
  Theorem f=clipped_closed_field(w,FACE,set,subset,plain[FACE]);
  Theorem closed=node_face_closure_rule(&w->next,without(w,set),w->newValid,subset,n,f);
  return bool_implications_conjoin(subset,closed);
}

static Theorem clipped_closed_law(const WalkupComponents *w,Symbol set,Theorem subset,Theorem closure){
  Symbol g=get_thm(subset)->x;
  Theorem fact=four_color_finitary_fact(w->old.s,"map-walkup-e-closed-subset",w->mapData,set);
  return apply(truth(g,fact),bool_implications_conjoin(logic_weaken(g,w->base),
    bool_implications_conjoin(subset,closure)));
}

static Theorem restored_step(const WalkupComponents *w,unsigned field,Symbol oldSet,Symbol set,
                               Theorem clipped,Theorem typed,Theorem notOnZ,Theorem sourceClosed,Theorem targetClosed){
  const ComponentMap *m=&w->old,*r=&w->next;
  Symbol g=get_thm(notOnZ)->x,p=m->field[field],q=r->field[field];
  Theorem definition=opened(m->closed,set,p);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),local=both(g,set_in(x,set)),px=at(m,p,x);
  Theorem xIn=logic_and_right(logic_assume(local));
  Theorem within=by_subset(set,without(w,oldSet),x,clipped,xIn);
  Theorem oldIn=logic_and_left(fol_rewrite(within,without_member(w,oldSet,x)));
  Theorem oldNext=closed_step(m,oldSet,p,x,sourceClosed,oldIn);
  Symbol test=eq_value(px,w->z),bad=both(local,test);
  Theorem absent=logic_weaken(bad,notOnZ);
  Theorem hit=change_point(logic_weaken(bad,oldNext),logic_and_right(logic_assume(bad)),oldSet);
  Theorem proof=logic_curry(logic_contradiction(hit,absent,boolean.False));
  Theorem different=fol_rewrite(proof,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem xTyped=by_subset(set,r->d,x,typed,xIn);
  Theorem step=closed_step(r,set,q,x,targetClosed,xIn);
  Theorem equal=choose_new_step(w,field,x,xTyped,different,false);
  Theorem result=change_point(step,equal,set);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
}

static Theorem survivor_component(const WalkupComponents *w,Symbol x,Theorem member){
  const ComponentMap *m=&w->old,*r=&w->next;
  Symbol g=get_thm(member)->x,before=comp(m,x),after=comp(r,x),clipped=without(w,before);
  Theorem oldClosed=map_fact(m,"component-closed",x,g),oldSubset=map_fact(m,"component-subset",x,g);
  Theorem clip=clipped_closed_law(w,before,oldSubset,oldClosed);
  Theorem contents=leave_new_carrier(w,x,member);
  Theorem root=component_self(m,x,logic_and_left(contents));
  Theorem start=fol_rewrite_reverse(bool_implications_conjoin(root,logic_and_right(contents)),without_member(w,before,x));
  Theorem take=component_least(r,x,clipped,logic_and_left(clip),start,logic_and_right(clip));

  Symbol avoid=neg(set_in(w->z,before)),local=both(g,avoid);
  Theorem notOnZ=logic_and_right(logic_assume(local));
  Theorem currentSubset=map_fact(r,"component-subset",x,local),currentClosed=map_fact(r,"component-closed",x,local);
  Theorem concrete[3],reduced[3];
  close_fields(m,before,logic_weaken(local,oldClosed),concrete);
  close_fields(r,after,currentClosed,reduced);
  Theorem n=restored_step(w,NODE,before,after,take,currentSubset,notOnZ,concrete[NODE],reduced[NODE]);
  Theorem f=restored_step(w,FACE,before,after,take,currentSubset,notOnZ,concrete[FACE],reduced[FACE]);
  Symbol dart=set_subset_witness(after,m->d),guard=both(local,set_in(dart,after));
  Theorem rMember=logic_and_right(logic_assume(guard));
  Theorem newIn=by_subset(after,r->d,dart,currentSubset,rMember);
  Theorem d=logic_and_left(leave_new_carrier(w,dart,newIn));
  Theorem dSubset=set_subset_intro(after,m->d,logic_curry(d));
  Theorem complete=node_face_closure_rule(m,after,w->oldValid,dSubset,n,f);
  Theorem self=component_self(r,x,logic_weaken(local,member));
  Theorem beforeAfter=component_least(m,x,after,dSubset,self,complete);
  dart=set_subset_witness(after,before);guard=both(local,set_in(dart,after));
  Theorem in=logic_and_right(logic_assume(guard));
  Theorem on=by_subset(after,clipped,dart,take,in);
  Theorem retained=logic_and_left(fol_rewrite(on,without_member(w,before,dart)));
  Theorem afterBefore=set_subset_intro(after,before,logic_curry(retained));
  Theorem equal=fol_rewrite(bool_implications_conjoin(afterBefore,beforeAfter),set_extensionality(after,before));
  return bool_implications_conjoin(take,logic_curry(equal));
}

typedef struct {
  const WalkupComponents *w;
  Symbol oldSet,clipped,seeds[2],components[2],joined,extended;
  Theorem oldSubset,clip,seedIn[2],withinNext;
} AffectedRegion;

static AffectedRegion affected_region(const WalkupComponents *w){
  const ComponentMap *m=&w->old,*r=&w->next;
  Symbol g=get_thm(w->base)->x,z=w->z,source=comp(m,z);
  Theorem oldSubset=map_fact(m,"component-subset",z,g),oldClosed=map_fact(m,"component-closed",z,g);
  Theorem root=component_self(m,z,w->zIn),closure[3];
  close_fields(m,source,oldClosed,closure);
  AffectedRegion a={.w=w,.oldSet=source,.clipped=without(w,source),.oldSubset=oldSubset,
    .clip=clipped_closed_law(w,source,oldSubset,oldClosed)};
  Theorem subset[2];
  for(unsigned i=0;i<2;++i){
    Symbol p=m->field[i+1],seed=at(m,p,z);
    a.seeds[i]=seed;a.components[i]=comp(r,seed);
    a.seedIn[i]=closed_step(m,source,p,z,closure[i+1],root);
    subset[i]=map_fact(r,"component-subset",seed,g);
  }
  a.joined=set_union2(a.components[0],a.components[1]);
  a.extended=set_union2(a.joined,set_singleton(z));
  a.withinNext=compose(bool_implications_conjoin(subset[0],subset[1]),set_union_subset(a.components[0],a.components[1],r->d));
  return a;
}

static Theorem append_set(Symbol x,Symbol left,Symbol right,Theorem member,bool intoRight){
  Symbol other=intoRight?set_in(x,left):set_in(x,right);
  return fol_rewrite_reverse(logic_or_intro(member,other,intoRight),set_union2_membership(x,left,right));
}

static Theorem in_exact_singleton(Symbol x,Symbol z,Theorem same){
  return fol_rewrite_reverse(same,set_singleton_membership(x,z));
}

static Theorem missing_dart(const WalkupComponents *w,Symbol x,Theorem atZ){
  Symbol g=get_thm(atZ)->x,test=set_in(x,w->next.d),local=both(g,test);
  Theorem contents=leave_new_carrier(w,x,logic_and_right(logic_assume(local)));
  Theorem fails=logic_curry(logic_contradiction(logic_weaken(local,atZ),logic_and_right(contents),boolean.False));
  return fol_rewrite(fails,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem seed_in_carrier(const AffectedRegion *a,unsigned i,Theorem distinct){
  const WalkupComponents *w=a->w;
  Symbol g=get_thm(distinct)->x,x=a->seeds[i];
  Theorem old=by_subset(a->oldSet,w->old.d,x,a->oldSubset,logic_weaken(g,a->seedIn[i]));
  return enter_new_carrier(w,x,old,distinct);
}

static Theorem seed_component_subset(const AffectedRegion *a,unsigned i){
  const WalkupComponents *w=a->w;
  const ComponentMap *r=&w->next;
  Symbol g=get_thm(w->base)->x,x=a->seeds[i],z=w->z,test=eq_value(x,z);
  Symbol yes=both(g,test),no=both(g,neg(test));
  Theorem gone=missing_dart(w,x,logic_and_right(logic_assume(yes)));
  Theorem absent=apply(map_fact(r,"component-outside",x,yes),gone);
  Theorem eq=fol_object_congruence(logic_eq_symmetry(absent),set_subset(context.Bvar0,ctx_lift(a->clipped)));
  Theorem noPoints=rewrite(truth(yes,set_empty_subset(a->clipped)),eq);
  Theorem part=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(no,a->seedIn[i]),logic_and_right(logic_assume(no))),
    without_member(w,a->oldSet,x));
  Theorem retained=component_least(r,x,a->clipped,logic_and_left(a->clip),part,logic_and_right(a->clip));
  Symbol claim=set_subset(a->components[i],a->clipped);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),fol_align_conclusion(noPoints,claim),
    fol_align_conclusion(retained,claim));
}

static Theorem joined_next_value(const AffectedRegion *a,unsigned field,Symbol x,Theorem input){
  const ComponentMap *r=&a->w->next;
  Symbol g=get_thm(input)->x,p=r->field[field],step=at(r,p,x),left=a->components[0],right=a->components[1];
  Theorem either=fol_rewrite(input,set_union2_membership(x,left,right)),answers[2];
  for(unsigned i=0;i<2;++i){
    Symbol local=both(g,set_in(x,a->components[i]));
    Theorem closed[3];
    close_fields(r,a->components[i],map_fact(r,"component-closed",a->seeds[i],local),closed);
    Theorem in=closed_step(r,a->components[i],p,x,closed[field],logic_and_right(logic_assume(local)));
    answers[i]=append_set(step,left,right,in,i!=0);
  }
  return logic_or_cases(either,answers[0],answers[1]);
}

static Theorem old_step_from_survivor(const AffectedRegion *a,unsigned field,Symbol x,Theorem input){
  const WalkupComponents *w=a->w;
  const ComponentMap *m=&w->old,*r=&w->next;
  Symbol g=get_thm(input)->x,z=w->z,p=m->field[field],px=at(m,p,x),test=eq_value(px,z);
  Symbol yes=both(g,test),no=both(g,neg(test)),single=set_singleton(z);
  Theorem eq=logic_and_right(logic_assume(yes));
  Theorem first=append_set(px,a->joined,single,in_exact_singleton(px,z,eq),true);
  Theorem carrier=by_subset(a->joined,r->d,x,a->withinNext,input);
  Theorem step=joined_next_value(a,field,x,input);
  Theorem equal=choose_new_step(w,field,x,logic_weaken(no,carrier),logic_and_right(logic_assume(no)),false);
  Theorem kept=change_point(logic_weaken(no,step),equal,a->joined);
  Theorem second=append_set(px,a->joined,single,kept,false);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),first,second);
}

static Theorem seed_in_extended(const AffectedRegion *a,unsigned i,Symbol g){
  const WalkupComponents *w=a->w;
  Symbol z=w->z,x=a->seeds[i],test=eq_value(x,z),yes=both(g,test),no=both(g,neg(test)),single=set_singleton(z);
  Theorem fixed=in_exact_singleton(x,z,logic_and_right(logic_assume(yes)));
  Theorem first=append_set(x,a->joined,single,fixed,true);
  Theorem typed=seed_in_carrier(a,i,logic_and_right(logic_assume(no)));
  Theorem member=component_self(&w->next,x,typed);
  Theorem in=append_set(x,a->components[0],a->components[1],member,i!=0);
  Theorem second=append_set(x,a->joined,single,in,false);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),first,second);
}

static Theorem restore_region_field(const AffectedRegion *a,unsigned field,Symbol g){
  const WalkupComponents *w=a->w;
  const ComponentMap *m=&w->old;
  Symbol p=m->field[field],set=a->extended,single=set_singleton(w->z);
  Theorem definition=opened(m->closed,set,p);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),local=both(g,set_in(x,set));
  Theorem member=logic_and_right(logic_assume(local));
  Theorem parts=fol_rewrite(member,set_union2_membership(x,a->joined,single));
  Symbol after=both(local,set_in(x,a->joined)),removed=both(local,set_in(x,single));
  Theorem first=old_step_from_survivor(a,field,x,logic_and_right(logic_assume(after)));
  Theorem point=fol_rewrite(logic_and_right(logic_assume(removed)),set_singleton_membership(x,w->z));
  Theorem same=fol_object_congruence(point,at(m,ctx_lift(p),context.Bvar0));
  Theorem origin=seed_in_extended(a,field-1,removed);
  Theorem second=change_point(origin,logic_eq_symmetry(same),set);
  Theorem result=logic_or_cases(parts,first,second);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
}

static Theorem affected_region_equation(const WalkupComponents *w){
  const ComponentMap *m=&w->old,*r=&w->next;
  Symbol g=get_thm(w->base)->x,z=w->z,single=set_singleton(z);
  AffectedRegion a=affected_region(w);
  Theorem first=seed_component_subset(&a,0),second=seed_component_subset(&a,1);
  Theorem down=compose(bool_implications_conjoin(first,second),set_union_subset(a.components[0],a.components[1],a.clipped));
  Symbol x=set_subset_witness(a.joined,m->d),local=both(g,set_in(x,a.joined));
  Theorem live=by_subset(a.joined,r->d,x,a.withinNext,logic_and_right(logic_assume(local)));
  Theorem old=logic_and_left(leave_new_carrier(w,x,live));
  Theorem subset=set_subset_intro(a.joined,m->d,logic_curry(old));
  Theorem bounded=fol_rewrite_reverse(bool_implications_conjoin(subset,w->zIn),set_insert_subset(a.joined,z,m->d));
  Theorem nodes=restore_region_field(&a,NODE,g),faces=restore_region_field(&a,FACE,g);
  Theorem closed=node_face_closure_rule(m,a.extended,w->oldValid,bounded,nodes,faces);
  Theorem zIn=append_set(z,a.joined,single,in_exact_singleton(z,z,truth(g,eq_reflexive(z))),true);
  Theorem sup=component_least(m,z,a.extended,bounded,zIn,closed);

  x=set_subset_witness(a.clipped,a.joined);local=both(g,set_in(x,a.clipped));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(local)),without_member(w,a.oldSet,x));
  Theorem carrier=by_subset(a.oldSet,a.extended,x,sup,logic_and_left(parts));
  Theorem alternatives=fol_rewrite(carrier,set_union2_membership(x,a.joined,single));
  Symbol hit=both(local,set_in(x,a.joined)),miss=both(local,set_in(x,single));
  Theorem isZ=fol_rewrite(logic_and_right(logic_assume(miss)),set_singleton_membership(x,z));
  Theorem impossible=logic_contradiction(isZ,logic_weaken(miss,logic_and_right(parts)),set_in(x,a.joined));
  Theorem still=logic_or_cases(alternatives,logic_and_right(logic_assume(hit)),impossible);
  Theorem up=set_subset_intro(a.clipped,a.joined,logic_curry(still));
  return fol_rewrite(bool_implications_conjoin(down,up),set_extensionality(a.joined,a.clipped));
}

static Theorem inverse_node_root(const WalkupComponents *w){
  const ComponentMap *m=&w->old,*r=&w->next;
  DefinitionState *s=m->s;
  Symbol g=get_thm(w->base)->x,z=w->z,n=m->field[NODE],inv=fun_inverse(n),pre=at(m,inv,z),nz=at(m,n,z);
  Theorem permutations=map_fact(m,"map-permutations",Y,g),rule=logic_and_left(logic_and_right(logic_and_right(permutations)));
  Theorem fields=fol_rewrite(rule,opened(require_permutation_on(s),m->d,n)),parts=logic_and_right(fields);
  Theorem inj=fol_align_conclusion(logic_and_left(fields),fun_injective(n));
  Theorem domain=fol_align_conclusion(logic_and_left(parts),eq_value(fun_domain(n),m->d));
  Theorem image=fol_align_conclusion(logic_and_right(parts),eq_value(fun_image(n),m->d));
  Theorem bounds=bool_implications_conjoin(inj,change_set(w->zIn,logic_eq_symmetry(image),z));
  FolFold raw;fol_unfold_begin(&raw,m->at);
  Theorem found=compose(bounds,fun_inverse_readback(n,z));
  found=fol_align_conclusion(found,both(set_in(pre,fun_domain(n)),eq_value(at(m,n,pre),z)));
  fol_fold_end(&raw);
  Theorem preIn=change_set(logic_and_left(found),domain,pre),oldStep=logic_and_right(found);

  Symbol fixed=eq_value(nz,z),yes=both(g,fixed),no=both(g,neg(fixed));
  Theorem nFixed=logic_and_right(logic_assume(yes));
  Theorem zDom=change_set(logic_weaken(yes,w->zIn),logic_eq_symmetry(domain),z);
  Theorem invData=bool_implications_conjoin(logic_weaken(yes,inj),zDom);
  fol_unfold_begin(&raw,m->at);
  Theorem invert=compose(invData,fun_inverse_value(n,z));
  invert=fol_align_conclusion(invert,eq_value(at(m,inv,nz),z));
  fol_fold_end(&raw);
  Theorem equality=fol_object_congruence(nFixed,at(m,ctx_lift(inv),context.Bvar0));
  Theorem preZ=chain(logic_eq_symmetry(equality),invert);
  Theorem rooted=chain(preZ,logic_eq_symmetry(nFixed));
  Symbol body=term(r->component,ctx_lift(r->map),context.Bvar0);
  Theorem a=fol_object_congruence(rooted,body);

  Symbol test=eq_value(pre,z),bad=both(no,test);
  Theorem projected=fol_object_congruence(logic_and_right(logic_assume(bad)),at(m,ctx_lift(n),context.Bvar0));
  Theorem falseFixed=chain(logic_eq_symmetry(projected),logic_weaken(bad,oldStep));
  falseFixed=fol_align_conclusion(falseFixed,fixed);
  Theorem excludes=logic_curry(logic_contradiction(falseFixed,logic_extract(bad,neg(fixed)),boolean.False));
  Theorem different=fol_rewrite(excludes,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem stays=enter_new_carrier(w,pre,logic_weaken(no,preIn),different);
  Theorem read=choose_new_step(w,NODE,pre,stays,logic_weaken(no,oldStep),true);
  Symbol compPre=comp(r,pre),node=r->field[NODE];
  Theorem self=component_self(r,pre,stays),props[3];
  close_fields(r,compPre,map_fact(r,"component-closed",pre,no),props);
  Theorem next=closed_step(r,compPre,node,pre,props[NODE],self);
  Theorem member=change_point(next,read,compPre);
  Theorem b=apply(map_fact(r,"component-equal",pair(pre,nz),no),member);
  Symbol target=eq_value(compPre,comp(r,nz));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(fixed))),fol_align_conclusion(a,target),fol_align_conclusion(b,target));
}

static Theorem clink_region(const WalkupComponents *w){
  const ComponentMap *m=&w->old,*r=&w->next;
  Symbol g=get_thm(w->base)->x,z=w->z,face=comp(r,at(m,m->field[FACE],z));
  Theorem node=inverse_node_root(w);
  Theorem join=fol_object_congruence(node,set_union2(context.Bvar0,ctx_lift(face)));
  Theorem law=map_fact(m,"map-walkup-e-component-region",z,g);
  return chain(join,apply(law,w->base));
}

static Theorem component_image(const ComponentMap *m,Symbol x,Theorem typed){
  Symbol g=get_thm(typed)->x,set=comp(m,x),body=term(m->component,ctx_lift(m->map),context.Bvar0);
  Symbol image=set_image(set,body),singleton=set_singleton(set);
  Symbol z=set_subset_witness(image,singleton),local=both(g,set_in(z,image));
  Theorem law=set_image_membership(z,set,body);
  Theorem seen=fol_rewrite(logic_and_right(logic_assume(local)),law);
  Symbol y=fol_witness(get_thm(seen)->y,true);
  Theorem entry=fol_exists_eliminate(seen),value=logic_and_right(entry);
  Theorem equal=apply(map_fact(m,"component-equal",pair(x,y),local),logic_and_left(entry));
  Theorem exact=chain(value,logic_eq_symmetry(equal));
  Theorem forward=set_subset_intro(image,singleton,logic_curry(in_exact_singleton(z,set,exact)));
  z=set_subset_witness(singleton,image);local=both(g,set_in(z,singleton));
  Theorem in=fol_rewrite(logic_and_right(logic_assume(local)),set_singleton_membership(z,set));
  Theorem root=component_self(m,x,logic_weaken(local,typed));
  law=set_image_membership(z,set,body);
  Theorem witness=fol_exists_intro(get_thm(law)->f,x,bool_implications_conjoin(root,in));
  Theorem backward=set_subset_intro(singleton,image,logic_curry(fol_rewrite_reverse(witness,law)));
  return fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(image,singleton));
}

static Theorem edge_inverse_fixed(const WalkupComponents *w,Theorem fixed){
  const ComponentMap *m=&w->old;
  DefinitionState *s=m->s;
  Symbol g=get_thm(fixed)->x,z=w->z,e=m->field[EDGE],inv=fun_inverse(e);
  Theorem props=map_fact(m,"map-permutations",Y,g),perm=logic_and_left(logic_and_right(props));
  Theorem data=fol_rewrite(perm,opened(require_permutation_on(s),m->d,e));
  Theorem inj=fol_align_conclusion(logic_and_left(data),fun_injective(e));
  Theorem domain=fol_align_conclusion(logic_and_left(logic_and_right(data)),eq_value(fun_domain(e),m->d));
  Theorem typed=change_set(logic_weaken(g,w->zIn),logic_eq_symmetry(domain),z);
  Theorem input=bool_implications_conjoin(inj,typed);
  FolFold raw;fol_unfold_begin(&raw,m->at);
  Theorem inverse=compose(input,fun_inverse_value(e,z));
  inverse=fol_align_conclusion(inverse,eq_value(at(m,inv,at(m,e,z)),z));
  fol_fold_end(&raw);
  Theorem moved=fol_object_congruence(logic_eq_symmetry(fixed),at(m,ctx_lift(inv),context.Bvar0));
  return chain(moved,inverse);
}

static Theorem seed_successor_in_component(const WalkupComponents *w,Symbol root,Theorem typed,Theorem value){
  const ComponentMap *r=&w->next;
  Symbol g=get_thm(value)->x,target=comp(r,root),p=r->field[NODE];
  Theorem closure[3];
  close_fields(r,target,map_fact(r,"component-closed",root,g),closure);
  Theorem self=component_self(r,root,typed);
  Theorem next=closed_step(r,target,p,root,closure[NODE],self);
  return change_point(next,value,target);
}

static Theorem next_component_equal(const WalkupComponents *w,Symbol from,Symbol to,Theorem member){
  const ComponentMap *r=&w->next;
  Symbol g=get_thm(member)->x;
  return apply(map_fact(r,"component-equal",pair(from,to),g),member);
}

static Theorem seeds_join_when_edge_fixed(const WalkupComponents *w,Symbol n,Symbol f,Theorem fIn,Theorem fixed){
  const ComponentMap *m=&w->old;
  Symbol g=get_thm(fixed)->x,z=w->z;
  Theorem premise=bool_implications_conjoin(logic_weaken(g,w->oldValid),logic_weaken(g,w->zIn));
  Theorem step=apply(map_fact(m,"map-node-face-inverse-edge",z,g),premise);
  Theorem zNext=chain(step,edge_inverse_fixed(w,fixed));
  Theorem next=choose_new_step(w,NODE,f,logic_weaken(g,fIn),zNext,true);
  Theorem member=seed_successor_in_component(w,f,logic_weaken(g,fIn),next);
  return logic_eq_symmetry(next_component_equal(w,f,n,member));
}

static Theorem seeds_join_when_not_crossed(const WalkupComponents *w,Symbol n,Symbol f,
                                          Theorem nTyped,Theorem fTyped,Theorem conditions){
  const ComponentMap *m=&w->old,*r=&w->next;
  DefinitionState *s=m->s;
  Symbol g=get_thm(conditions)->x,z=w->z,e=m->field[EDGE],rawEdge=p0(p1(m->map)),orb=require_finite_orbit(s);
  Symbol a=at(m,fun_inverse(rawEdge),z),b=at(m,w->raw[0],z),q=term(require_walkup_edge_graph(s),m->map,z);
  Theorem equation=apply(map_fact(m,"map-walkup-e-edge-join",z,g),
    bool_implications_conjoin(logic_weaken(g,w->base),conditions));
  Theorem aLive=logic_and_left(equation),merges=logic_and_right(logic_and_right(equation));
  Theorem checked=apply(map_fact(m,"map-walkup-e-valid",z,g),logic_weaken(g,w->base));
  Theorem eField=logic_and_left(logic_and_right(logic_and_right(checked)));
  Theorem packed=logic_eq_congruence(boolean.Pair,logic_weaken(g,w->newD),eField);
  Theorem start=fol_object_congruence(packed,term(orb,context.Bvar0,ctx_lift(n)));
  Theorem oldNode=fol_object_congruence(logic_weaken(g,w->oldField[0]),at(m,context.Bvar0,ctx_lift(z)));
  oldNode=fol_align_conclusion(oldNode,eq_value(n,b));
  Theorem move=fol_object_congruence(oldNode,term(orb,ctx_lift(pair(w->live,q)),context.Bvar0));
  Theorem normal=chain(start,move);
  Theorem inside=change_set(merges,logic_eq_symmetry(normal),a);
  Theorem root=logic_weaken(g,nTyped);
  Theorem sets=apply(map_fact(r,"map-orbits-in-component",n,g),root);
  Symbol edgeOrbit=term(orb,pair(r->d,r->field[EDGE]),n);
  Theorem inNode=by_subset(edgeOrbit,comp(r,n),a,logic_and_left(sets),inside);

  Theorem curr=logic_weaken(g,w->oldValid);
  Theorem normalize=compose(curr,four_color_normalization_identity(require_to_finite_map(s),m->map));
  Theorem eRaw=four_color_raw_map_field(s,require_map_edge(s),m->map,rawEdge,normalize);
  Theorem graph=fol_object_congruence(eRaw,at(m,fun_inverse(context.Bvar0),ctx_lift(z)));
  graph=fol_align_conclusion(graph,eq_value(at(m,fun_inverse(e),z),a));
  Theorem products=bool_implications_conjoin(curr,logic_weaken(g,w->zIn));
  Theorem afterF=apply(map_fact(m,"map-node-face-inverse-edge",z,g),products);
  Theorem aEquals=chain(afterF,graph),aIn=change_set(aLive,logic_eq_symmetry(w->newD),a);
  Theorem oldTarget=change_point(aIn,logic_eq_symmetry(aEquals),r->d);
  Symbol original=at(m,m->field[NODE],f);
  Theorem remains=logic_and_right(leave_new_carrier(w,original,oldTarget));
  Theorem typed=logic_weaken(g,fTyped);
  Theorem step=choose_new_step(w,NODE,f,typed,remains,false);
  Theorem reached=chain(step,aEquals);
  Theorem inFace=seed_successor_in_component(w,f,typed,reached);
  return chain(next_component_equal(w,n,a,inNode),logic_eq_symmetry(next_component_equal(w,f,a,inFace)));
}

static Theorem seed_connection(const WalkupComponents *w,Theorem survivors){
  const ComponentMap *m=&w->old;
  DefinitionState *s=m->s;
  Symbol g=get_thm(survivors)->x,z=w->z,e=m->field[EDGE],p=m->field[NODE],q=m->field[FACE];
  Symbol n=at(m,p,z),f=at(m,q,z);
  Theorem carrier[3];
  close_fields(m,m->d,map_fact(m,"map-closed-carrier",Y,g),carrier);
  Theorem nOld=closed_step(m,m->d,p,z,carrier[NODE],w->zIn),fOld=closed_step(m,m->d,q,z,carrier[FACE],w->zIn);
  Theorem nTyped=enter_new_carrier(w,n,nOld,logic_and_left(survivors));
  Theorem fTyped=enter_new_carrier(w,f,fOld,logic_and_right(survivors));
  Symbol fixed=eq_value(at(m,e,z),z),loop=term(require_walkup_loop(s),m->map,z);
  Symbol cross=term(require_walkup_cross_edge(s),m->map,z),nonloop=both(neg(loop),neg(cross));
  Symbol one=both(g,fixed),two=both(g,nonloop);
  Theorem a=seeds_join_when_edge_fixed(w,n,f,fTyped,logic_and_right(logic_assume(one)));
  Theorem b=seeds_join_when_not_crossed(w,n,f,nTyped,fTyped,logic_and_right(logic_assume(two)));
  return bool_implications_conjoin(logic_curry(a),logic_curry(b));
}

Theorem four_color_walkup_components(DefinitionState *s,const char *name,Symbol target){
  bool withEdge=!strcmp(name,"map-closed-edge-face");
  ScratchMark mark=theory_scratch_mark();
  bool orbit=!strcmp(name,"map-orbits-in-component");
  bool clipped=!strcmp(name,"map-walkup-e-closed-subset"),component=!strcmp(name,"map-walkup-e-component-restrict");
  bool region=!strcmp(name,"map-walkup-e-component-region");
  bool clink=!strcmp(name,"map-clink-closure"),clinkRegion=!strcmp(name,"map-walkup-e-clink-region");
  bool image=!strcmp(name,"component-class-image");
  bool seed=!strcmp(name,"map-walkup-e-seed-joins");
  if(orbit){
    const char *laws[]={"component-subset","component-self","component-closed","orbit-least"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }else if(clipped||component||region||clinkRegion||seed){
    const char *laws[]={"map-walkup-e-valid","delete-dart-carrier-member","map-walkup-e-values",
      "map-closed-carrier","map-closed-node-face"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    if(component||region){
      const char *deps[]={"map-walkup-e-closed-subset","component-subset","component-self","component-closed","component-least"};
      for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    }
    if(region)(void)four_color_finitary_fact(s,"component-outside",X,Y);
    if(clinkRegion){
      const char *deps[]={"map-permutations","map-walkup-e-component-region","component-self","component-closed","component-equal"};
      for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
      (void)fun_inverse_value(X,Y);
      (void)fun_inverse_readback(X,Y);
    }
    if(seed){
      const char *deps[]={"map-permutations","map-walkup-e-edge-join","map-orbits-in-component",
        "map-node-face-inverse-edge","component-self","component-closed","component-equal"};
      for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
      (void)fun_inverse_value(X,Y);
    }
  }else if(image){
    (void)four_color_finitary_fact(s,"component-equal",X,Y);
    (void)four_color_finitary_fact(s,"component-self",X,Y);
  }else{
    theory_require(clink||withEdge||!strcmp(name,"map-closed-node-face"),"unknown component deletion proof");
    const char *laws[]={"map-permutations","permutation-inverse","map-node-face-inverse-edge","permutation-closed-inverse"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)fun_inverse_involution(X);
    if(clink)(void)four_color_finitary_fact(s,"map-closed-node-face",X,Y);
    if(withEdge)(void)four_color_finitary_fact(s,"map-node-inverse-normalized",X,Y);
  }
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_component(s),0,2},{require_closed_under(s),0,2},{require_map_closed(s),0,2},
    {require_finite_orbit(s),0,2},{require_permutation_on(s),0,2},{require_finite(s),0,1},
    {require_delete_dart_carrier(s),0,2},{require_to_finite_map(s),0,1},{require_map_walkup_edge(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(statement.x),result;
  ComponentMap m=component_map(s,X);
  if(orbit)result=map_orbits_in_component(&m,Y,input);
  else if(image)result=component_image(&m,Y,input);
  else if(clipped||component){
    WalkupComponents w=walkup_components(s,p0(X),p1(X),logic_and_left(input));
    Theorem typed=logic_and_right(input);
    if(clipped)result=clipped_closed(&w,Y,logic_and_left(typed),logic_and_right(typed));
    else result=survivor_component(&w,Y,typed);
  }
  else if(region||clinkRegion){
    WalkupComponents w=walkup_components(s,X,Y,input);
    result=region?affected_region_equation(&w):clink_region(&w);
  }
  else if(seed){
    WalkupComponents w=walkup_components(s,X,Y,logic_and_left(input));
    result=seed_connection(&w,logic_and_right(input));
  }
  else if(clink)result=component_clink_closure(&m,Y,logic_and_left(input),logic_and_right(input));
  else{
    Theorem data=logic_and_right(input),closed=logic_and_right(data);
    result=closed_with_face(&m,Y,logic_and_left(input),logic_and_left(data),logic_and_left(closed),logic_and_right(closed),withEdge);
  }
  result=fol_align_conclusion(result,statement.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
