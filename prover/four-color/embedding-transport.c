#include "internal.h"
#include "ring-normalization-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/finitary.h"
#include "definitions/functions.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include <string.h>

static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}

static Theorem truth(Symbol guard,Theorem equation){
  return logic_from_truth(guard,proof_equation(equation));
}

static Theorem apply(Theorem law,Theorem premise){
  return logic_apply(law,fol_align_conclusion(premise,view(get_thm(law)->y,boolean.Impl).x));
}

static Theorem compose(Theorem premise,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
}

static Theorem rewrite(Theorem premise,Theorem equality){
  return logic_eq_rewrite(fol_align_conclusion(premise,view(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody first=view(get_thm(a)->y,equality_axioms.Eq),second=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(first.y,second.y)));
}

static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Theorem premise){
  Symbol guard=get_thm(premise)->x;
  return apply(truth(guard,four_color_finitary_fact(s,name,x,y)),premise);
}

static Theorem move_member(Theorem member,Theorem equality,Symbol x){
  return rewrite(member,logic_eq_argument(sets.In,equality,x,true));
}

static Theorem object_at(Symbol op,Symbol data,Theorem equality){
  return fol_object_congruence(equality,term(op,ctx_lift(data),context.Bvar0));
}

static Theorem selected(DefinitionState *s,Symbol op,Symbol map,Symbol set,Symbol x){
  Theorem d=opened(op,map,set);
  ThmBody select=view(get_thm(d)->f,require_select(s));
  Theorem member=proof_congruence(sets.In,proof_refl(x),d);
  member=proof_trans(member,set_select_membership(x,select.x,select.y));
  return proof_trans(member,proof_congruence(boolean.And,proof_refl(set_in(x,select.x)),
    fol_evaluate(x,select.y)));
}

static Theorem kernel_inverse_step(DefinitionState *s,Symbol guard){
  const char *dependencies[]={"map-mirror-face-back","map-face-orbit-step","map-face-band-complement"};
  for(unsigned i=0;i<sizeof(dependencies)/sizeof(*dependencies);++i)
    (void)four_color_finitary_fact(s,dependencies[i],X,Y);
  Symbol m=p0(X),r=p1(X),x=Y,mirror=require_map_mirror(s),face=require_map_face(s),
    region=require_map_region(s),kernel=require_map_ring_kernel(s),band=require_map_face_band(s),
    darts=require_map_darts(s),at=require_graph_apply(s),orbit=require_map_face_orbit(s),
    list=require_to_list(s),image=require_function_image(s),disjoint=definition_symbol(s,"set.Disjoint");
  Symbol set=term(kernel,m,r),inv=unary(face,unary(mirror,m)),old=unary(face,m),back=term(at,inv,x);
  FolOperator ops[]={{darts,0,1},{at,0,2},{face,0,1},{mirror,0,1},{orbit,0,2},
    {band,0,2},{list,0,1},{image,0,1},{disjoint,0,2},{kernel,0,2},{region,0,2}};
  FolFold folds[11];fol_operators_begin(folds,11,ops);
  Theorem given=logic_assume(guard),good=logic_and_left(given);
  Theorem inRegion=fol_rewrite(logic_and_right(given),selected(s,region,m,set,x));
  Theorem typed=logic_and_left(inRegion);
  Theorem out=logic_and_right(fol_rewrite(logic_and_right(inRegion),selected(s,kernel,m,r,x)));
  Theorem step=fact(s,"map-mirror-face-back",m,x,bool_implications_conjoin(good,typed));
  Theorem backOn=logic_and_left(step),canceled=logic_and_left(logic_and_right(step));
  Symbol fx=term(at,old,back);
  Theorem normal=compose(logic_and_left(good),four_color_normalization_identity(require_to_finite_map(s),m));
  Theorem d=four_color_raw_map_field(s,darts,m,p0(m),normal);
  Theorem backRaw=move_member(backOn,d,back);
  Theorem invariant=fact(s,"map-face-orbit-step",m,back,bool_implications_conjoin(logic_and_left(good),backRaw));
  invariant=fol_align_conclusion(invariant,eq_value(term(orbit,m,fx),term(orbit,m,back)));
  Theorem moved=object_at(orbit,m,canceled);
  moved=fol_align_conclusion(moved,eq_value(term(orbit,m,fx),term(orbit,m,x)));
  Theorem orbitEq=chain(logic_eq_symmetry(moved),invariant);

  Theorem atX=truth(guard,four_color_finitary_fact(s,"map-face-band-complement",X,x));
  Theorem disj=rewrite(out,atX);
  Symbol range=unary(image,unary(list,r));
  Theorem disjChange=fol_object_congruence(orbitEq,term(disjoint,context.Bvar0,ctx_lift(range)));
  disj=rewrite(disj,disjChange);
  Theorem atBack=truth(guard,four_color_finitary_fact(s,"map-face-band-complement",X,back));
  Theorem outside=rewrite(disj,logic_eq_symmetry(atBack));
  Theorem inKernel=fol_rewrite_reverse(bool_implications_conjoin(backOn,outside),selected(s,kernel,m,r,back));
  Theorem inArea=fol_rewrite_reverse(bool_implications_conjoin(backOn,inKernel),selected(s,region,m,set,back));
  Theorem result=bool_implications_conjoin(inArea,canceled);
  fol_operators_end(folds,11);
  return result;
}

typedef struct {
  Symbol original,reflected,carrier[2],edge[2];
  Theorem good,darts,edges;
} TransportMap;

static TransportMap transport_map(DefinitionState *s,Symbol map,Theorem good){
  Symbol dart=require_map_darts(s),edge=require_map_edge(s);
  Symbol mirrored=unary(require_map_mirror(s),map);
  TransportMap m={.original=map,.reflected=mirrored,
    .carrier={unary(dart,map),unary(dart,mirrored)},.edge={unary(edge,map),unary(edge,mirrored)},
    .good=good};
  Theorem fields=logic_and_right(logic_and_right(fact(s,"map-mirror-valid",map,Y,good)));
  Theorem normal=compose(logic_and_left(good),four_color_normalization_identity(require_to_finite_map(s),map));
  Theorem oldD=four_color_raw_map_field(s,dart,map,p0(map),normal);
  Theorem oldE=four_color_raw_map_field(s,edge,map,p0(p1(map)),normal);
  m.darts=chain(logic_and_left(fields),logic_eq_symmetry(oldD));
  m.edges=chain(logic_and_left(logic_and_right(fields)),logic_eq_symmetry(oldE));
  m.darts=fol_align_conclusion(m.darts,eq_value(m.carrier[1],m.carrier[0]));
  m.edges=fol_align_conclusion(m.edges,eq_value(m.edge[1],m.edge[0]));
  return m;
}

typedef struct {
  DefinitionState *s;
  Symbol guard,patch,kernel,at,h,oldData,newData,region[2];
  TransportMap source,ambient;
  Theorem regionEq;
} Preembedding;

static Theorem typed_mirror(const Preembedding *v,Theorem typed){
  DefinitionState *s=v->s;Symbol op=require_map_preembedding_typed(s);
  Theorem old=fol_rewrite(typed,opened(op,v->oldData,v->h));
  Theorem definition=opened(op,v->newData,v->h);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),target=term(v->at,v->h,x);
  Symbol g=both(v->guard,set_in(x,v->source.carrier[1]));
  Theorem member=move_member(logic_and_right(logic_assume(g)),logic_weaken(g,v->source.darts),x);
  Theorem result=apply(fol_all_eliminate(logic_weaken(g,old),x),member);
  result=move_member(result,logic_eq_symmetry(logic_weaken(g,v->ambient.darts)),target);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
}

static Theorem faces_mirror(const Preembedding *v,Theorem typed,Theorem faces){
  DefinitionState *s=v->s;Symbol op=require_map_preembedding_faces(s),face=require_map_face(s),
    typedOp=require_map_preembedding_typed(s),region=require_map_region(s);
  Symbol orig=v->source.original,oldF=unary(face,orig),newF=unary(face,v->source.reflected);
  Symbol oldA=unary(face,v->ambient.original),newA=unary(face,v->ambient.reflected);
  Theorem old=fol_rewrite(faces,opened(op,v->oldData,v->h));
  typed=fol_rewrite(typed,opened(typedOp,v->oldData,v->h));
  Theorem definition=opened(op,v->newData,v->h);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),inv=term(v->at,newF,x);
  Symbol g=both(v->guard,set_in(x,v->region[1]));
  Theorem oldX=move_member(logic_and_right(logic_assume(g)),logic_weaken(g,v->regionEq),x);
  Theorem step=fact(s,"embedding-mirror-kernel-step",v->patch,x,
    bool_implications_conjoin(logic_weaken(g,v->source.good),oldX));
  Theorem invIn=logic_and_left(step);
  Theorem commutes=apply(fol_all_eliminate(logic_weaken(g,old),inv),invIn);
  Theorem inDarts=logic_and_left(fol_rewrite(invIn,selected(s,region,orig,v->kernel,inv)));
  Theorem image=apply(fol_all_eliminate(logic_weaken(g,typed),inv),inDarts);
  Symbol hi=term(v->at,v->h,inv),hx=term(v->at,v->h,x);
  Theorem hStep=object_at(v->at,v->h,logic_and_right(step));
  hStep=fol_align_conclusion(hStep,eq_value(term(v->at,v->h,term(v->at,oldF,inv)),hx));
  Theorem change=chain(logic_eq_symmetry(hStep),commutes);
  Theorem ambient=fact(s,"map-mirror-face-back",v->ambient.original,hi,
    bool_implications_conjoin(logic_weaken(g,v->ambient.good),image));
  Theorem inverse=logic_and_right(logic_and_right(ambient));
  Theorem throughInverse=object_at(v->at,newA,change);
  throughInverse=fol_align_conclusion(throughInverse,eq_value(term(v->at,newA,hx),
    term(v->at,newA,term(v->at,oldA,hi))));
  Theorem result=logic_eq_symmetry(chain(throughInverse,inverse));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
}

static Theorem arities_mirror(const Preembedding *v,Theorem arities){
  DefinitionState *s=v->s;Symbol op=require_map_preembedding_arities(s),count=require_nat_cardinality(s);
  Theorem old=fol_rewrite(arities,opened(op,v->oldData,v->h));
  Theorem definition=opened(op,v->newData,v->h);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),y=term(v->at,v->h,x);
  Symbol g=both(v->guard,set_in(x,v->region[1]));
  Theorem member=move_member(logic_and_right(logic_assume(g)),logic_weaken(g,v->regionEq),x);
  Theorem before=apply(fol_all_eliminate(logic_weaken(g,old),x),member);
  const TransportMap *maps[]={&v->source,&v->ambient};Symbol darts[]={x,y};
  Theorem sizes[2];
  for(unsigned i=0;i<2;++i){
    Theorem law=fact(s,"map-mirror-face-orbit",maps[i]->original,darts[i],logic_weaken(g,maps[i]->good));
    sizes[i]=fol_object_congruence(law,unary(count,context.Bvar0));
  }
  Theorem result=chain(chain(sizes[0],before),logic_eq_symmetry(sizes[1]));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
}

static Theorem central_mirror(const Preembedding *v,Symbol old,Symbol new){
  DefinitionState *s=v->s;Symbol op=require_map_edge_central(s),select=require_select(s);
  Theorem edges=logic_eq_congruence(boolean.Pair,v->source.edges,v->ambient.edges);
  Theorem parameters=logic_eq_congruence(boolean.Pair,v->source.darts,edges);
  Symbol inner=ctx_lift(context.Bvar0),from=p0(p1(inner)),to=p1(p1(inner));
  Symbol x=context.Bvar0,h=ctx_lift(ctx_lift(v->h));
  Symbol body=eq_value(term(v->at,h,term(v->at,from,x)),term(v->at,to,term(v->at,h,x)));
  Symbol selected=term(select,p0(context.Bvar0),body);
  Theorem equal=fol_object_congruence(parameters,selected);
  Theorem defNew=opened(op,pair(v->source.reflected,v->ambient.reflected),v->h);
  Theorem defOld=opened(op,pair(v->source.original,v->ambient.original),v->h);
  Theorem left=truth(v->guard,eq_introduce(defNew)),right=truth(v->guard,eq_introduce(proof_symm(defOld)));
  return fol_align_conclusion(chain(chain(left,equal),right),eq_value(new,old));
}

static Theorem cover_mirror(const Preembedding *v,Theorem cover,Symbol old,Symbol new,Theorem central){
  DefinitionState *s=v->s;Symbol op=require_map_preembedding_cover(s),closure=require_map_face_closure(s);
  Theorem part=fol_rewrite(cover,opened(op,v->oldData,v->h));
  Theorem sameClosure=fact(s,"embedding-mirror-face-closure",v->source.original,new,v->source.good);
  sameClosure=chain(sameClosure,object_at(closure,v->source.original,central));
  Symbol newClosure=term(closure,v->source.reflected,new),oldClosure=term(closure,v->source.original,old);
  sameClosure=fol_align_conclusion(sameClosure,eq_value(newClosure,oldClosure));
  Theorem parameters=logic_eq_congruence(boolean.Pair,v->regionEq,sameClosure);
  Theorem equal=fol_object_congruence(parameters,set_subset(p0(context.Bvar0),p1(context.Bvar0)));
  return fol_rewrite_reverse(rewrite(part,logic_eq_symmetry(equal)),opened(op,v->newData,v->h));
}

static Theorem connected_mirror(const Preembedding *v,Theorem connected,Symbol old,Theorem central){
  DefinitionState *s=v->s;Symbol op=require_map_preembedding_connected(s),meet=require_intersection(s),
    linked=require_map_rlink_connected(s);
  Theorem part=fol_rewrite(connected,opened(op,v->oldData,v->h));
  Symbol original=term(meet,v->region[0],old);
  Theorem same=fact(s,"embedding-mirror-rlink-connected",v->source.original,original,v->source.good);
  part=rewrite(part,logic_eq_symmetry(same));
  Theorem pairEq=logic_eq_congruence(boolean.Pair,v->regionEq,central);
  Theorem region=fol_object_congruence(pairEq,term(meet,p0(context.Bvar0),p1(context.Bvar0)));
  Theorem moved=object_at(linked,v->source.reflected,logic_eq_symmetry(region));
  return fol_rewrite_reverse(rewrite(part,moved),opened(op,v->newData,v->h));
}

static Theorem preembedding_mirror(DefinitionState *s,Symbol guard){
  const char *dependencies[]={"map-mirror-valid","map-mirror-face-back","map-mirror-face-orbit",
    "embedding-mirror-kernel-step","embedding-mirror-face-closure","embedding-mirror-region",
    "embedding-mirror-rlink-connected"};
  for(unsigned i=0;i<sizeof(dependencies)/sizeof(*dependencies);++i)
    (void)four_color_finitary_fact(s,dependencies[i],X,Y);
  Symbol patch=p0(X),m=p0(patch),a=p1(X),r=p1(patch),pre=require_map_preembedding(s),
    kernel=require_map_ring_kernel(s),region=require_map_region(s),central=require_map_edge_central(s);
  Symbol location=term(kernel,m,r),image=require_map_face_orbit(s),at=require_graph_apply(s);
  FolOperator ops[]={{region,0,2},{kernel,0,2},{central,0,2},{at,0,2},{image,0,2},
    {require_nat_cardinality(s),0,1},{require_map_face(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_select(s),2,2},{require_map_mirror(s),0,1},
    {require_map_face_closure(s),0,2},{require_intersection(s),0,2},{require_map_rlink_connected(s),0,2},
    {require_map_preembedding_typed(s),0,2},{require_map_preembedding_faces(s),0,2},
    {require_map_preembedding_arities(s),0,2},{require_map_preembedding_cover(s),0,2},
    {require_map_preembedding_connected(s),0,2}};
  FolFold folds[19];fol_operators_begin(folds,19,ops);
  Theorem given=logic_assume(guard),source=logic_and_left(given),other=logic_and_right(given);
  Theorem ambient=logic_and_left(other),assumed=logic_and_right(other);
  Preembedding v={.s=s,.guard=guard,.patch=patch,.kernel=location,.at=at,.h=Y,
    .source=transport_map(s,m,source),.ambient=transport_map(s,a,ambient)};
  Symbol mm=v.source.reflected,aa=v.ambient.reflected;
  v.oldData=pair(m,pair(a,location));v.newData=pair(mm,pair(aa,location));
  v.region[0]=term(region,m,location);v.region[1]=term(region,mm,location);
  v.regionEq=fact(s,"embedding-mirror-region",m,location,source);
  v.regionEq=fol_align_conclusion(v.regionEq,eq_value(v.region[1],v.region[0]));
  Theorem parts=fol_rewrite(assumed,opened(pre,v.oldData,Y)),fields[5];
  for(unsigned i=0;i<4;++i){
    fields[i]=logic_and_left(parts);
    parts=logic_and_right(parts);
  }
  fields[4]=parts;
  Symbol oldCentral=term(central,pair(m,a),Y),newCentral=term(central,pair(mm,aa),Y);
  Theorem centralEq=central_mirror(&v,oldCentral,newCentral);
  Theorem newFields[5]={typed_mirror(&v,fields[0]),faces_mirror(&v,fields[0],fields[1]),
    arities_mirror(&v,fields[2]),cover_mirror(&v,fields[3],oldCentral,newCentral,centralEq),
    connected_mirror(&v,fields[4],oldCentral,centralEq)};
  Theorem result=newFields[4];
  for(unsigned i=4;i>0;--i)result=bool_implications_conjoin(newFields[i-1],result);
  result=fol_rewrite_reverse(result,opened(pre,v.newData,Y));
  fol_operators_end(folds,19);
  return result;
}

static Theorem occurrence_mirror(DefinitionState *s,Symbol guard){
  const char *dependencies[]={"embedding-patch-valid","embedding-mirror-embeddable","embedding-mirror-preembedding"};
  for(unsigned i=0;i<sizeof(dependencies)/sizeof(*dependencies);++i)
    (void)four_color_finitary_fact(s,dependencies[i],X,Y);
  Symbol m=p0(X),r=p1(X),a=p0(Y),h=p1(Y),mirror=require_map_mirror(s),
    mm=unary(mirror,m),aa=unary(mirror,a),rr=term(require_map_mirror_ring(s),m,r);
  Symbol emb=require_map_embeddable(s),pre=require_map_preembedding(s),occurs=require_map_configuration_occurs(s),
    kernel=require_map_ring_kernel(s),geometry=require_map_patch_geometry(s),oldK=term(kernel,m,r),newK=term(kernel,mm,rr);
  FolOperator ops[]={{emb,0,2},{pre,0,2},{kernel,0,2},{geometry,0,2},{require_map_plain(s),0,1},
    {mirror,0,1},{require_map_mirror_ring(s),0,2}};
  FolFold folds[7];fol_operators_begin(folds,7,ops);
  Theorem given=logic_assume(guard),ambient=logic_and_left(given);
  Theorem data=fol_rewrite(logic_and_right(given),opened(occurs,X,Y));
  Theorem patch=logic_and_left(data);
  Theorem valid=fact(s,"embedding-patch-valid",m,r,patch);
  Theorem geom=fol_rewrite(logic_and_left(fol_rewrite(patch,opened(emb,m,r))),opened(geometry,m,r));
  Theorem plain=logic_and_left(logic_and_right(logic_and_right(geom)));
  Theorem reflected=fact(s,"embedding-mirror-embeddable",m,r,patch);
  Theorem premap=fact(s,"embedding-mirror-preembedding",pair(X,a),h,
    bool_implications_conjoin(bool_implications_conjoin(valid,plain),
      bool_implications_conjoin(ambient,logic_and_right(data))));
  Theorem kernelEq=fol_align_conclusion(logic_and_right(reflected),eq_value(newK,oldK));
  Symbol body=term(pre,pair(ctx_lift(mm),pair(ctx_lift(aa),context.Bvar0)),ctx_lift(h));
  Theorem changed=fol_object_congruence(logic_eq_symmetry(kernelEq),body);
  premap=rewrite(premap,changed);
  Theorem result=bool_implications_conjoin(logic_and_left(reflected),premap);
  result=fol_rewrite_reverse(result,opened(occurs,pair(mm,rr),pair(aa,h)));
  fol_operators_end(folds,7);
  return result;
}

static Theorem normalized_band(DefinitionState *s,Symbol band,Symbol normalized,Theorem idempotent){
  Theorem left=opened(band,X,normalized),right=opened(band,X,Y);
  ThmBody body=view(get_thm(right)->f,sets.Iunion);
  Theorem range=proof_diagonal_congruence(require_function_image(s),idempotent);
  Theorem change=proof_congruence(sets.Iunion,range,proof_refl(body.y));
  Theorem result=proof_trans(left,fol_equal(get_thm(left)->f,get_thm(change)->out));
  result=proof_trans(result,change);
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(right)->f));
  result=proof_trans(result,proof_symm(right));
  return proof_as_application(proof_symm(result),band,X,normalized);
}

static Theorem normalized_kernel(DefinitionState *s,Symbol kernel,Symbol normalized,Theorem band){
  Symbol select=require_select(s);
  Theorem left=opened(kernel,X,normalized),right=opened(kernel,X,Y);
  ThmBody before=view(get_thm(left)->f,select),after=view(get_thm(right)->f,select);
  Theorem moved=proof_diagonal_congruence(context.Lift,proof_equation_symm(band));
  moved=proof_congruence(sets.In,proof_refl(context.Bvar0),moved);
  moved=proof_diagonal_congruence(boolean.Not,moved);
  moved=proof_trans(fol_equal(before.y,get_thm(moved)->out),moved);
  moved=proof_trans(moved,fol_equal(get_thm(moved)->f,after.y));
  Theorem selection=proof_congruence(select,fol_equal(before.x,after.x),moved);
  Theorem result=proof_trans(proof_trans(left,selection),proof_symm(right));
  return proof_as_application(proof_symm(result),kernel,X,normalized);
}

static Theorem occurrence_normal_ring(DefinitionState *s){
  Symbol list=require_to_list(s),n=unary(list,Y),simple=require_map_simple_ring(s),
    quasi=require_map_quasicubic(s),arities=require_map_ring_arities(s),band=require_map_face_band(s),
    geometry=require_map_patch_geometry(s),kernel=require_map_ring_kernel(s),
    emb=require_map_embeddable(s),pre=require_map_preembedding(s),occurs=require_map_configuration_occurs(s);
  Theorem idempotent=list_equation(s,"to-list-idempotent",Y,Y);
  Symbol darts=require_map_darts(s);
  fol_prove_unary(darts);
  FolOperator ops[]={{list,0,1},{simple,0,2},{quasi,0,2},{arities,0,2},{band,0,2},{geometry,0,2},
    {kernel,0,2},{emb,0,2},{pre,0,2},{require_map_radius_two(s),0,2},
    {require_function_graph(s),2,2},{require_select(s),2,2},{require_graph_apply(s),0,2},
    {require_list_length(s),0,1},{require_map_face_orbit(s),0,2},{require_nat_cardinality(s),0,1},{darts,0,1}};
  FolFold folds[17];fol_operators_begin(folds,17,ops);
  Theorem fixed=proof_as_application(proof_symm(idempotent),list,n,n);
  Theorem leaf[4]={four_color_normalized_ring_argument(simple,n,1,&fixed),four_color_normalized_ring_argument(quasi,n,1,&fixed),
    four_color_normalized_ring_argument(arities,n,1,&fixed),normalized_band(s,band,n,idempotent)};
  Theorem outer[3]={four_color_normalized_ring_argument(geometry,n,2,leaf),leaf[2],normalized_kernel(s,kernel,n,leaf[3])};
  Theorem same=four_color_normalized_ring_argument(emb,n,3,outer);
  Symbol m=p0(X),r=p1(X),normal=unary(list,r),a=p0(Y),h=p1(Y);
  Theorem patchEq=proof_template_instantiate(proof_equation_symm(same),m,r);
  Theorem kernelEq=proof_template_instantiate(proof_equation_symm(outer[2]),m,r);
  Theorem data=proof_congruence(boolean.Pair,proof_refl(a),kernelEq);
  data=proof_congruence(boolean.Pair,proof_refl(m),data);
  Theorem witness=proof_congruence(pre,data,proof_refl(h));
  Theorem conditions=proof_congruence(boolean.And,patchEq,witness);
  Theorem left=opened(occurs,pair(m,normal),Y),right=opened(occurs,X,Y);
  left=proof_trans(left,fol_equal(get_thm(left)->f,get_thm(conditions)->out));
  Theorem result=proof_trans(left,conditions);
  result=proof_trans(result,fol_equal(get_thm(result)->f,get_thm(right)->f));
  result=proof_trans(result,proof_symm(right));
  fol_operators_end(folds,17);
  return proof_equation(eq_introduce(result));
}

Theorem four_color_embedding_transport(DefinitionState *s,const char *name,Symbol statement){
  ScratchMark mark=theory_scratch_mark();
  if(!strcmp(name,"embedding-occurs-normal-ring"))
    return theory_scratch_return(mark,occurrence_normal_ring(s));
  ThmBody shape=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Theorem result;
  if(!strcmp(name,"embedding-mirror-kernel-step"))result=kernel_inverse_step(s,shape.x);
  else if(!strcmp(name,"embedding-mirror-preembedding"))result=preembedding_mirror(s,shape.x);
  else{
    theory_require(!strcmp(name,"embedding-mirror-occurrence"),"unknown reflected occurrence proof");
    result=occurrence_mirror(s,shape.x);
  }
  return theory_scratch_return(mark,fol_align_conclusion(result,shape.y));
}
