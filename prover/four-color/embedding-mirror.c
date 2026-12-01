#include "internal.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/finitary.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/sets/algebra.h"
#include "prover/sets/graphs.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol guard,map[2],darts[2],edge[2],orbit,at;
  Theorem given,reflectedGiven,dartEq,edgeEq;
} Reflection;

static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}

static Theorem truth(Symbol guard,Theorem equation) {
  return logic_from_truth(guard,proof_equation(equation));
}

static Theorem apply(Theorem implication,Theorem premise) {
  Symbol expected=view(get_thm(implication)->y,boolean.Impl).x;
  return logic_apply(implication,fol_align_conclusion(premise,expected));
}

static Theorem compose(Theorem premise,Theorem law) {
  Symbol expected=get_thm(law)->x;
  return bool_implication_transitive(fol_align_conclusion(premise,expected),law);
}

static Theorem rewrite(Theorem premise,Theorem change) {
  Symbol expected=view(get_thm(change)->y,equality_axioms.Eq).x;
  return logic_eq_rewrite(fol_align_conclusion(premise,expected),change);
}

static Theorem chain(Theorem a,Theorem b) {
  ThmBody first=view(get_thm(a)->y,equality_axioms.Eq),second=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(first.y,second.y)));
}

static Reflection reflection(DefinitionState *s,Symbol map,Theorem given) {
  Symbol guard=get_thm(given)->x,mirror=unary(require_map_mirror(s),map),
    darts=require_map_darts(s),edge=require_map_edge(s);
  Reflection r={.s=s,.guard=guard,.map={map,mirror},.darts={unary(darts,map),unary(darts,mirror)},
    .edge={unary(edge,map),unary(edge,mirror)},.orbit=require_map_face_orbit(s),
    .at=require_graph_apply(s),.given=given};
  Theorem law=four_color_finitary_fact(s,"map-mirror-valid",map,Y);
  Theorem valid=apply(truth(guard,law),given);
  Theorem tail=logic_and_right(valid),fields=logic_and_right(tail);
  r.reflectedGiven=bool_implications_conjoin(logic_and_left(valid),logic_and_left(tail));
  Theorem normal=compose(logic_and_left(given),four_color_normalization_identity(require_to_finite_map(s),map));
  Theorem oldD=four_color_raw_map_field(s,darts,map,p0(map),normal);
  Theorem oldE=four_color_raw_map_field(s,edge,map,p0(p1(map)),normal);
  r.dartEq=chain(logic_and_left(fields),logic_eq_symmetry(oldD));
  r.edgeEq=chain(logic_and_left(logic_and_right(fields)),logic_eq_symmetry(oldE));
  r.dartEq=fol_align_conclusion(r.dartEq,eq_value(r.darts[1],r.darts[0]));
  r.edgeEq=fol_align_conclusion(r.edgeEq,eq_value(r.edge[1],r.edge[0]));
  return r;
}

static Theorem in_direction(Theorem equality,Symbol guard,unsigned destination) {
  return logic_weaken(guard,destination?logic_eq_symmetry(equality):equality);
}

static Theorem orbit_at(const Reflection *r,Symbol x,Symbol local,unsigned destination) {
  Theorem law=four_color_finitary_fact(r->s,"map-mirror-face-orbit",r->map[0],x);
  Theorem result=apply(truth(local,law),logic_weaken(local,r->given));
  result=fol_align_conclusion(result,eq_value(term(r->orbit,r->map[1],x),term(r->orbit,r->map[0],x)));
  return destination?logic_eq_symmetry(result):result;
}

static Theorem edge_at(const Reflection *r,Symbol x,Symbol local,unsigned destination) {
  Theorem equal=in_direction(r->edgeEq,local,destination);
  Theorem at=fol_object_congruence(equal,term(r->at,context.Bvar0,ctx_lift(x)));
  return fol_align_conclusion(at,eq_value(term(r->at,r->edge[1-destination],x),
    term(r->at,r->edge[destination],x)));
}

static Theorem binary_equation(const Reflection *r,Symbol op,Symbol y,Theorem body) {
  Theorem first=opened(op,r->map[1],y),second=opened(op,r->map[0],y);
  Theorem left=truth(r->guard,eq_introduce(first)),right=truth(r->guard,eq_introduce(proof_symm(second)));
  return chain(chain(left,body),right);
}

static Theorem mirror_region(const Reflection *r,Symbol set) {
  DefinitionState *s=r->s;Symbol region=require_map_region(s),select=require_select(s);
  Symbol predicate=set_in(context.Bvar0,ctx_lift(set));
  FolFold fold;fol_fold_binder_begin(&fold,select,2);
  Symbol lifted=ctx_comp(predicate,ctx_keep(context.Tail));
  Theorem eq=fol_object_congruence(r->dartEq,term(select,context.Bvar0,lifted));
  eq=fol_align_conclusion(eq,eq_value(term(select,r->darts[1],predicate),term(select,r->darts[0],predicate)));
  Theorem result=binary_equation(r,region,set,eq);
  fol_fold_end(&fold);
  return result;
}

static Theorem mirror_rlink(const Reflection *r,Symbol points) {
  Symbol g=r->guard,x=p0(points),y=p1(points),edge[2]={term(r->at,r->edge[0],x),term(r->at,r->edge[1],x)};
  Theorem typed=logic_eq_argument(sets.In,r->dartEq,x,true);
  Theorem value=edge_at(r,x,g,0);
  Theorem same=fol_object_congruence(value,term(r->orbit,ctx_lift(r->map[0]),context.Bvar0));
  same=fol_align_conclusion(same,eq_value(term(r->orbit,r->map[0],edge[1]),term(r->orbit,r->map[0],edge[0])));
  Theorem orbits=chain(orbit_at(r,edge[1],g,0),same);
  Theorem linked=logic_eq_argument(sets.In,orbits,y,true);
  return binary_equation(r,require_map_rlink(r->s),points,logic_eq_congruence(boolean.And,typed,linked));
}

static Theorem adjacent_direction(const Reflection *r,Symbol points,unsigned destination) {
  DefinitionState *s=r->s;Symbol op=require_map_face_adjacent(s),x=p0(points),y=p1(points);
  unsigned source=1-destination;
  Symbol old=term(op,r->map[source],points),g=both(r->guard,old);
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(g)),opened(op,r->map[source],points));
  Symbol z=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists);
  Theorem first=rewrite(logic_and_left(parts),logic_eq_argument(sets.In,orbit_at(r,x,g,destination),z,true));
  Symbol oldEdge=term(r->at,r->edge[source],z);
  Theorem changedEdge=edge_at(r,z,g,destination);
  Theorem changedFace=orbit_at(r,y,g,destination);
  Theorem second=rewrite(logic_and_right(parts),logic_eq_argument(sets.In,changedFace,oldEdge,true));
  second=rewrite(second,logic_eq_argument(sets.In,changedEdge,term(r->orbit,r->map[destination],y),false));
  Theorem definition=opened(op,r->map[destination],points);
  Theorem result=fol_exists_intro(get_thm(definition)->f,z,bool_implications_conjoin(first,second));
  return logic_curry(fol_rewrite_reverse(result,definition));
}

static Theorem mirror_adjacent(const Reflection *r,Symbol points) {
  Theorem forward=adjacent_direction(r,points,0),backward=adjacent_direction(r,points,1);
  return logic_equivalence(forward,backward);
}

static Theorem mirror_face_closure(const Reflection *r,Symbol set) {
  DefinitionState *s=r->s;Symbol op=require_map_face_closure(s);
  Symbol reflected=term(r->orbit,ctx_lift(r->map[1]),context.Bvar0);
  Symbol original=term(r->orbit,ctx_lift(r->map[0]),context.Bvar0);
  Theorem law=set_iunion_congruence(set,reflected,original);
  Symbol all=get_thm(law)->x,z=fol_witness(all,false),local=both(r->guard,set_in(z,set));
  Theorem pointwise=fol_all_intro(all,logic_curry(orbit_at(r,z,local,0)));
  return binary_equation(r,op,set,compose(pointwise,law));
}

static Theorem mirror_fact(const Reflection *r,const char *name,Symbol x,Symbol y,Symbol local) {
  Theorem law=four_color_finitary_fact(r->s,name,x,y);
  return apply(truth(local,law),logic_weaken(local,r->given));
}

static Theorem move_member(Theorem premise,Theorem set,Symbol witness) {
  return rewrite(premise,logic_eq_argument(sets.In,set,witness,true));
}

static Symbol bound_at(Symbol all,Symbol witness) {
  Theorem evaluated=fol_evaluate(witness,fol_body(all,false));
  return view(get_thm(evaluated)->f,boolean.Impl).x;
}

static Theorem path_direction(const Reflection *r,Symbol path,unsigned destination) {
  DefinitionState *s=r->s;
  Symbol op=require_map_rlink_path(s),link=require_map_rlink(s),image=require_function_image(s),
    list=require_to_list(s),cons=require_list_cons(s);
  unsigned source=1-destination;
  Symbol old=term(op,r->map[source],path),g=both(r->guard,old);
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(g)),opened(op,r->map[source],path));
  Symbol range=unary(image,term(cons,p0(path),unary(list,p1(path))));
  Theorem carrier=in_direction(r->dartEq,g,destination);
  Theorem subset=fol_object_congruence(carrier,set_subset(ctx_lift(range),context.Bvar0));
  Theorem contained=rewrite(logic_and_left(parts),subset);
  Theorem target=opened(op,r->map[destination],path);
  Symbol all=view(get_thm(target)->f,boolean.And).y,k=fol_witness(all,false);
  Symbol local=both(g,bound_at(all,k));
  Theorem step=apply(fol_all_eliminate(logic_weaken(local,logic_and_right(parts)),k),
    logic_and_right(logic_assume(local)));
  Symbol points=view(get_thm(step)->y,link).y;
  Theorem same=mirror_fact(r,"embedding-mirror-rlink",r->map[0],points,local);
  if(destination)same=logic_eq_symmetry(same);
  step=rewrite(step,same);
  Theorem conditions=bool_implications_conjoin(contained,fol_all_intro(all,logic_curry(step)));
  return logic_curry(fol_rewrite_reverse(conditions,target));
}

static Theorem mirror_path(const Reflection *r,Symbol path) {
  Theorem forward=path_direction(r,path,0),backward=path_direction(r,path,1);
  return logic_equivalence(forward,backward);
}

static Theorem at_radius_direction(const Reflection *r,Symbol set,Symbol points,unsigned destination) {
  DefinitionState *s=r->s;Symbol op=require_at_radius_two(s),adj=require_map_face_adjacent(s);
  unsigned source=1-destination;
  Symbol from=pair(r->map[source],set),to=pair(r->map[destination],set);
  Symbol old=term(op,from,points),g=both(r->guard,old);
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(g)),opened(op,from,points));
  Symbol middle=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists);
  Theorem region=mirror_fact(r,"embedding-mirror-region",r->map[0],set,g);
  if(destination)region=logic_eq_symmetry(region);
  Theorem inside=move_member(logic_and_left(parts),region,middle);
  Theorem steps=logic_and_right(parts),hops[2];
  for(unsigned i=0;i<2;++i){
    Theorem step=i?logic_and_right(steps):logic_and_left(steps);
    Symbol here=view(get_thm(step)->y,adj).y;
    Theorem equality=mirror_fact(r,"embedding-mirror-adjacent",r->map[0],here,g);
    if(destination)equality=logic_eq_symmetry(equality);
    hops[i]=rewrite(step,equality);
  }
  Theorem target=opened(op,to,points);
  Theorem data=bool_implications_conjoin(inside,bool_implications_conjoin(hops[0],hops[1]));
  Theorem result=fol_exists_intro(get_thm(target)->f,middle,data);
  return logic_curry(fol_rewrite_reverse(result,target));
}

static Theorem mirror_at_radius(const Reflection *r,Symbol set,Symbol points) {
  Theorem forward=at_radius_direction(r,set,points,0);
  Theorem backward=at_radius_direction(r,set,points,1);
  return logic_equivalence(forward,backward);
}

static Theorem radius_direction(const Reflection *r,Symbol set,unsigned destination) {
  DefinitionState *s=r->s;Symbol op=require_map_radius_two(s),at=require_at_radius_two(s),
    region=require_map_region(s);
  unsigned source=1-destination;
  Symbol before=term(region,r->map[source],set),after=term(region,r->map[destination],set);
  Symbol old=term(op,r->map[source],set),g=both(r->guard,old);
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(g)),opened(op,r->map[source],set));
  Symbol center=fol_witness(get_thm(exists)->y,true);
  Theorem data=fol_exists_eliminate(exists);
  Theorem change=mirror_fact(r,"embedding-mirror-region",r->map[0],set,g);
  if(destination)change=logic_eq_symmetry(change);
  change=fol_align_conclusion(change,eq_value(before,after));
  Theorem centerIn=move_member(logic_and_left(data),change,center);
  Theorem target=opened(op,r->map[destination],set);
  Symbol q=get_thm(target)->f;
  Symbol all=view(get_thm(fol_evaluate(center,fol_body(q,true)))->f,boolean.And).y;
  Symbol x=fol_witness(all,false),local=both(g,set_in(x,after));
  Theorem in=move_member(logic_and_right(logic_assume(local)),
    logic_eq_symmetry(logic_weaken(local,change)),x);
  Theorem hops=apply(fol_all_eliminate(logic_weaken(local,logic_and_right(data)),x),in);
  Symbol points=pair(center,x);
  Theorem same=mirror_fact(r,"embedding-mirror-at-radius",pair(r->map[0],before),points,local);
  if(destination)same=logic_eq_symmetry(same);
  hops=rewrite(hops,same);
  Theorem moved=fol_object_congruence(logic_weaken(local,change),
    term(at,pair(ctx_lift(r->map[destination]),context.Bvar0),ctx_lift(points)));
  hops=rewrite(hops,moved);
  Theorem every=fol_all_intro(all,logic_curry(hops));
  Theorem result=fol_exists_intro(q,center,bool_implications_conjoin(centerIn,every));
  return logic_curry(fol_rewrite_reverse(result,target));
}

static Theorem mirror_radius(const Reflection *r,Symbol set) {
  Theorem forward=radius_direction(r,set,0),backward=radius_direction(r,set,1);
  return logic_equivalence(forward,backward);
}

static Theorem in_region_darts(DefinitionState *s,Symbol map,Symbol set,Symbol x,Theorem member) {
  Theorem definition=opened(require_map_region(s),map,set);
  ThmBody selection=view(get_thm(definition)->f,require_select(s));
  Theorem membership=proof_congruence(sets.In,proof_refl(x),definition);
  membership=proof_trans(membership,set_select_membership(x,selection.x,selection.y));
  return logic_and_left(fol_rewrite(member,membership));
}

static Theorem link_start(const Reflection *r,unsigned side,Symbol x,Theorem member) {
  Symbol local=get_thm(member)->x;
  Theorem good=side?r->reflectedGiven:r->given;
  Theorem law=four_color_finitary_fact(r->s,"map-node-face-edge",r->map[side],x);
  return apply(truth(local,law),bool_implications_conjoin(logic_weaken(local,good),member));
}

static Theorem rlink_connected_direction(const Reflection *r,Symbol set,unsigned destination) {
  DefinitionState *s=r->s;Symbol op=require_map_rlink_connected(s),path=require_map_rlink_path(s),
    region=require_map_region(s),node=require_map_node(s),face=require_map_face(s),
    list=require_to_list(s),snoc=require_list_snoc(s),image=require_function_image(s);
  unsigned source=1-destination;
  Symbol before=term(region,r->map[source],set),after=term(region,r->map[destination],set);
  Symbol old=term(op,r->map[source],set),g=both(r->guard,old);
  Theorem sourceAll=fol_rewrite(logic_and_right(logic_assume(g)),opened(op,r->map[source],set));
  Theorem target=opened(op,r->map[destination],set);
  Symbol all=get_thm(target)->f,xy=fol_witness(all,false),x=p0(xy),y=p1(xy);
  Theorem inst=fol_evaluate(xy,fol_body(all,false));
  ThmBody formula=view(get_thm(inst)->f,boolean.Impl);
  Symbol local=both(g,formula.x);
  Theorem changed=mirror_fact(r,"embedding-mirror-region",r->map[0],set,local);
  if(destination)changed=logic_eq_symmetry(changed);
  changed=fol_align_conclusion(changed,eq_value(before,after));
  Theorem newBounds=logic_and_right(logic_assume(local));
  Theorem newX=logic_and_left(newBounds),newY=logic_and_right(newBounds);
  Theorem oldX=move_member(newX,logic_eq_symmetry(changed),x);
  Theorem oldY=move_member(newY,logic_eq_symmetry(changed),y);
  Theorem exists=apply(fol_all_eliminate(logic_weaken(local,sourceAll),xy),
    bool_implications_conjoin(oldX,oldY));
  Symbol listPart=fol_witness(get_thm(exists)->y,true),end=term(snoc,listPart,y);
  Theorem parts=fol_exists_eliminate(exists);
  Symbol domain=unary(image,unary(list,listPart));
  Theorem bounded=fol_object_congruence(changed,set_subset(ctx_lift(domain),context.Bvar0));
  bounded=rewrite(logic_and_left(parts),bounded);

  Symbol start[2];
  for(unsigned i=0;i<2;++i)
    start[i]=term(r->at,unary(node,r->map[i]),term(r->at,unary(face,r->map[i]),x));
  Theorem oldOn=in_region_darts(s,r->map[source],set,x,oldX);
  Theorem newOn=in_region_darts(s,r->map[destination],set,x,newX);
  Theorem begin=chain(link_start(r,source,x,oldOn),edge_at(r,x,local,destination));
  begin=chain(begin,logic_eq_symmetry(link_start(r,destination,x,newOn)));
  begin=fol_align_conclusion(begin,eq_value(start[source],start[destination]));
  Theorem reflectedPath=mirror_fact(r,"embedding-mirror-path",r->map[0],pair(start[source],end),local);
  if(destination)reflectedPath=logic_eq_symmetry(reflectedPath);
  Theorem route=rewrite(logic_and_right(parts),reflectedPath);
  Symbol moved=term(path,ctx_lift(r->map[destination]),pair(context.Bvar0,ctx_lift(end)));
  route=rewrite(route,fol_object_congruence(begin,moved));
  Theorem witnessed=fol_exists_intro(formula.y,listPart,bool_implications_conjoin(bounded,route));
  return logic_curry(fol_rewrite_reverse(fol_all_intro(all,logic_curry(witnessed)),target));
}

static Theorem mirror_rlink_connected(const Reflection *r,Symbol set) {
  Theorem forward=rlink_connected_direction(r,set,0);
  Theorem backward=rlink_connected_direction(r,set,1);
  return logic_equivalence(forward,backward);
}

static Theorem embeddable_mirror(DefinitionState *s) {
  const char *dependencies[]={"embedding-patch-valid","map-mirror-valid","map-mirror-planar",
    "map-mirror-bridgeless","map-mirror-connected","ring-mirror-simple","ring-mirror-quasicubic",
    "ring-mirror-arities","ring-mirror-kernel","embedding-mirror-radius"};
  for(unsigned i=0;i<sizeof(dependencies)/sizeof(*dependencies);++i)
    (void)four_color_finitary_fact(s,dependencies[i],X,Y);
  Symbol emb=require_map_embeddable(s),geometry=require_map_patch_geometry(s),
    mirror=require_map_mirror(s),ring=require_map_mirror_ring(s),kernel=require_map_ring_kernel(s),
    radius=require_map_radius_two(s),plain=require_map_plain(s),simple=require_map_simple_ring(s),
    cycle=require_map_node_ring(s);
  Symbol guard=term(emb,X,Y),m=unary(mirror,X),r=term(ring,X,Y),oldKernel=term(kernel,X,Y);
  FolOperator ops[]={{kernel,0,2},{radius,0,2},{plain,0,1},{simple,0,2},{cycle,0,2},
    {mirror,0,1},{ring,0,2},{require_map_planar(s),0,1},{require_map_bridgeless(s),0,1},
    {require_map_connected(s),0,1},{require_map_quasicubic(s),0,2},{require_map_ring_arities(s),0,2}};
  FolFold folds[12];fol_operators_begin(folds,12,ops);
  Theorem given=logic_assume(guard),parts=fol_rewrite(given,opened(emb,X,Y));
  Theorem geo=fol_rewrite(logic_and_left(parts),opened(geometry,X,Y));
  Theorem arities=logic_and_left(logic_and_right(parts));
  Theorem radiusTwo=logic_and_right(logic_and_right(parts));
  Theorem fields[6];
  for(unsigned i=0;i<5;++i){
    fields[i]=logic_and_left(geo);
    geo=logic_and_right(geo);
  }
  fields[5]=geo;
  Theorem valid=apply(truth(guard,four_color_finitary_fact(s,"embedding-patch-valid",X,Y)),given);
  Theorem good=bool_implications_conjoin(valid,fields[2]);
  Theorem mirrorValid=apply(truth(guard,four_color_finitary_fact(s,"map-mirror-valid",X,Y)),good);
  Theorem oldSimple=fol_rewrite(fields[4],opened(simple,X,Y));
  Theorem nodeCycle=bool_implications_conjoin(logic_and_left(oldSimple),
    logic_and_right(logic_and_right(oldSimple)));
  nodeCycle=fol_rewrite_reverse(nodeCycle,opened(cycle,X,Y));
  const char *invariance[4]={"map-mirror-planar","map-mirror-bridgeless",NULL,"map-mirror-connected"};
  for(unsigned i=0;i<4;++i){
    if(i==2)fields[i]=logic_and_left(logic_and_right(mirrorValid));
    else{
      Theorem law=four_color_finitary_fact(s,invariance[i],X,Y);
      fields[i]=rewrite(fields[i],logic_eq_symmetry(apply(truth(guard,law),good)));
    }
  }
  fields[4]=apply(truth(guard,four_color_finitary_fact(s,"ring-mirror-simple",X,Y)),
    bool_implications_conjoin(good,fields[4]));
  fields[5]=apply(truth(guard,four_color_finitary_fact(s,"ring-mirror-quasicubic",X,Y)),
    bool_implications_conjoin(good,fields[5]));
  arities=apply(truth(guard,four_color_finitary_fact(s,"ring-mirror-arities",X,Y)),
    bool_implications_conjoin(good,bool_implications_conjoin(nodeCycle,arities)));
  Theorem sameKernel=apply(truth(guard,four_color_finitary_fact(s,"ring-mirror-kernel",X,Y)),
    bool_implications_conjoin(good,nodeCycle));
  sameKernel=logic_and_right(sameKernel);
  Theorem radiusLaw=four_color_finitary_fact(s,"embedding-mirror-radius",X,oldKernel);
  radiusTwo=rewrite(radiusTwo,logic_eq_symmetry(apply(truth(guard,radiusLaw),good)));
  Theorem change=fol_object_congruence(logic_eq_symmetry(sameKernel),term(radius,ctx_lift(m),context.Bvar0));
  radiusTwo=rewrite(radiusTwo,change);
  Theorem reflected=fields[5];
  for(unsigned i=5;i>0;--i)reflected=bool_implications_conjoin(fields[i-1],reflected);
  reflected=fol_rewrite_reverse(reflected,opened(geometry,m,r));
  reflected=bool_implications_conjoin(reflected,bool_implications_conjoin(arities,radiusTwo));
  reflected=fol_rewrite_reverse(reflected,opened(emb,m,r));
  Theorem result=bool_implications_conjoin(reflected,sameKernel);
  fol_operators_end(folds,12);
  return result;
}

Theorem four_color_embedding_mirror(DefinitionState *s,const char *name) {
  if(!strcmp(name,"embedding-mirror-embeddable"))return embeddable_mirror(s);
  (void)four_color_finitary_fact(s,"map-mirror-valid",X,Y);
  bool region=!strcmp(name,"embedding-mirror-region");
  bool path=!strcmp(name,"embedding-mirror-path"),radius=!strcmp(name,"embedding-mirror-radius"),
    atRadius=!strcmp(name,"embedding-mirror-at-radius"),connected=!strcmp(name,"embedding-mirror-rlink-connected");
  if(path)(void)four_color_finitary_fact(s,"embedding-mirror-rlink",X,Y);
  else if(radius||atRadius){
    (void)four_color_finitary_fact(s,"embedding-mirror-region",X,Y);
    (void)four_color_finitary_fact(s,radius?"embedding-mirror-at-radius":"embedding-mirror-adjacent",X,Y);
  }else if(connected){
    (void)four_color_finitary_fact(s,"embedding-mirror-region",X,Y);
    (void)four_color_finitary_fact(s,"embedding-mirror-path",X,Y);
    (void)four_color_finitary_fact(s,"map-node-face-edge",X,Y);
  }else if(!region)(void)four_color_finitary_fact(s,"map-mirror-face-orbit",X,Y);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),mirror=require_map_mirror(s),
    face=require_map_face_orbit(s),darts=require_map_darts(s),edge=require_map_edge(s),
    at=require_graph_apply(s);
  Symbol map=atRadius?p0(X):X,guard=both(unary(valid,map),unary(plain,map));
  FolOperator ops[]={{valid,0,1},{plain,0,1},{mirror,0,1},{face,0,2},
    {darts,0,1},{edge,0,1},{at,0,2},{require_map_rlink(s),0,2},{require_map_face_adjacent(s),0,2},
    {require_at_radius_two(s),0,2},{require_map_region(s),0,2},{require_to_list(s),0,1},
    {require_list_length(s),0,1},{require_list_cons(s),0,2},{require_function_image(s),0,1},
    {require_map_rlink_path(s),0,2},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_list_snoc(s),0,2}};
  FolFold folds[19];fol_operators_begin(folds,19,ops);
  Reflection r=reflection(s,map,logic_assume(guard));
  Theorem result;
  Symbol root=region?require_map_region(s):path?require_map_rlink_path(s):
    atRadius?require_at_radius_two(s):radius?require_map_radius_two(s):connected?require_map_rlink_connected(s):
    !strcmp(name,"embedding-mirror-rlink")?require_map_rlink(s):
    !strcmp(name,"embedding-mirror-adjacent")?require_map_face_adjacent(s):require_map_face_closure(s);
  FolFold expose;
  fol_unfold_begin(&expose,root);
  if(region)result=mirror_region(&r,Y);
  else if(!strcmp(name,"embedding-mirror-rlink"))result=mirror_rlink(&r,Y);
  else if(!strcmp(name,"embedding-mirror-adjacent"))result=mirror_adjacent(&r,Y);
  else if(path)result=mirror_path(&r,Y);
  else if(atRadius)result=mirror_at_radius(&r,p1(X),Y);
  else if(radius)result=mirror_radius(&r,Y);
  else if(connected)result=mirror_rlink_connected(&r,Y);
  else{
    theory_require(!strcmp(name,"embedding-mirror-face-closure"),"unknown reflected embedding proof");
    result=mirror_face_closure(&r,Y);
  }
  fol_fold_end(&expose);
  fol_operators_end(folds,19);
  return result;
}
