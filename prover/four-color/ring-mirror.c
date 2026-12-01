#include "internal.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/masks.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include <string.h>

typedef struct {
  DefinitionState *s;
  Symbol map, ring, normalized, length, at, mirror, edge, reverse, body, graph;
} Ring;

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Theorem truth(Symbol guard,Theorem law){return logic_from_truth(guard,proof_equation(law));}

static Theorem apply(Theorem law,Theorem premise){
  Symbol expected=view(get_thm(law)->y,boolean.Impl).x;
  return logic_apply(law,fol_align_conclusion(premise,expected));
}

static Theorem compose(Theorem premise,Theorem law){
  Symbol expected=get_thm(law)->x;
  return bool_implication_transitive(fol_align_conclusion(premise,expected),law);
}

static Theorem rewrite(Theorem fact,Theorem equality){
  Symbol expected=view(get_thm(equality)->y,equality_axioms.Eq).x;
  return logic_eq_rewrite(fol_align_conclusion(fact,expected),equality);
}

static Theorem definition(const Ring *r){
  Theorem law=opened(require_map_mirror_ring(r->s),r->map,r->ring);
  return proof_trans(law,fol_equal(get_thm(law)->f,r->graph));
}

static Theorem list_shape(const Ring *r){
  DefinitionState *s=r->s;Symbol guard=boolean.True,valid=require_is_list(s),length=require_list_length(s);
  Theorem number=truth(guard,list_truth(s,"list-length-natural",r->normalized,Y));
  Theorem result=apply(truth(guard,list_truth(s,"list-graph-shape",r->length,r->body)),number);
  Theorem graph=definition(r);
  Theorem list=fol_rewrite_reverse(logic_and_left(result),proof_diagonal_congruence(valid,graph));
  Theorem size=fol_rewrite_reverse(logic_and_right(result),proof_congruence(equality_axioms.Eq,
    proof_diagonal_congruence(length,graph),proof_refl(r->length)));
  return logic_close(bool_implications_conjoin(list,size));
}

static Symbol reverse(const Ring *r,Symbol i){return term(r->reverse,r->length,i);}
static Symbol entry(const Ring *r,Symbol i){return term(r->at,r->edge,term(r->at,r->normalized,reverse(r,i)));}

static Theorem mirrored_entry(const Ring *r,Symbol i,Theorem member){
  Symbol expected=eq_value(term(r->at,r->graph,i),entry(r,i));
  Theorem result=compose(member,fun_graph_value(r->s,r->length,r->body,i));
  result=fol_align_conclusion(result,expected);
  Theorem value=proof_congruence(r->at,definition(r),proof_refl(i));
  return fol_rewrite_reverse(result,proof_congruence(equality_axioms.Eq,value,proof_refl(entry(r,i))));
}

static Theorem reverse_bound(const Ring *r,Symbol i,Theorem natural,Theorem member){
  Symbol guard=get_thm(member)->x;
  Theorem law=four_color_finitary_fact(r->s,"color-reverse-index-bound",r->length,i);
  Theorem result=apply(truth(guard,law),bool_implications_conjoin(logic_weaken(guard,natural),member));
  return fol_align_conclusion(logic_and_right(result),set_in(reverse(r,i),r->length));
}

static Theorem ring_entry_fact(const Ring *r,Symbol i,Theorem member){
  Symbol guard=get_thm(member)->x;
  Theorem law=four_color_finitary_fact(r->s,"ring-mirror-at",pair(r->map,r->ring),i);
  Theorem result=apply(truth(guard,law),member);
  return fol_align_conclusion(result,eq_value(fun_apply(r->mirror,i),
    fun_apply(r->edge,fun_apply(r->normalized,reverse(r,i)))));
}

static Theorem ring_range(const Ring *r){
  DefinitionState *s=r->s;Symbol guard=boolean.True,domain=require_function_domain(s),len=require_list_length(s);
  Symbol old=fun_image(r->normalized),fresh=fun_image(r->mirror),body=fun_apply(ctx_lift(r->edge),context.Bvar0),
    image=set_image(old,body);
  Theorem natural=truth(guard,list_truth(s,"list-length-natural",r->normalized,Y));
  Theorem valid=truth(guard,list_truth(s,"to-list-valid",r->ring,Y));
  Theorem oldLength=truth(guard,list_truth(s,"list-length-normalized",r->ring,Y));
  oldLength=fol_align_conclusion(oldLength,eq_value(r->length,unary(len,r->ring)));
  Theorem shape=truth(guard,four_color_finitary_fact(s,"ring-mirror-shape",r->map,r->ring));
  Theorem fn=list_function(s,r->mirror,logic_and_left(shape));
  Theorem mirrorDom=truth(guard,fun_graph_domain(s,r->length,r->body));
  mirrorDom=fol_rewrite_reverse(mirrorDom,proof_congruence(equality_axioms.Eq,
    proof_diagonal_congruence(domain,definition(r)),proof_refl(r->length)));
  mirrorDom=fol_align_conclusion(mirrorDom,eq_value(fun_domain(r->mirror),r->length));

  Symbol z=set_subset_witness(fresh,image),local=both(guard,set_in(z,fresh)),i;
  Theorem member=logic_and_right(logic_assume(local));
  Theorem found=fun_range_witness(r->mirror,z,logic_weaken(local,fn),member,&i);
  found=fol_align_conclusion(found,both(set_in(i,fun_domain(r->mirror)),eq_value(z,fun_apply(r->mirror,i))));
  Theorem index=rewrite(logic_and_left(found),logic_eq_argument(sets.In,logic_weaken(local,mirrorDom),i,true));
  Theorem jIn=reverse_bound(r,i,natural,index);
  Symbol j=reverse(r,i),u=fun_apply(r->normalized,j);
  Theorem oldEntry=list_index_range(s,r->normalized,j,logic_weaken(local,valid),jIn);
  oldEntry=fol_align_conclusion(oldEntry,set_in(u,old));
  Theorem equal=logic_eq_transitive(logic_and_right(found),ring_entry_fact(r,i,index));
  Theorem imageRule=set_image_membership(z,old,body);
  Theorem inside=fol_exists_intro(get_thm(imageRule)->f,u,bool_implications_conjoin(oldEntry,equal));
  inside=fol_rewrite_reverse(inside,imageRule);
  Theorem forward=set_subset_intro(fresh,image,logic_curry(inside));

  z=set_subset_witness(image,fresh);local=both(guard,set_in(z,image));
  imageRule=set_image_membership(z,old,body);
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(local)),imageRule);
  u=fol_witness(get_thm(exists)->y,true);
  Theorem origin=fol_align_conclusion(fol_exists_eliminate(exists),
    both(set_in(u,old),eq_value(z,fun_apply(r->edge,u))));
  found=list_range_witness(s,r->ring,u,logic_and_left(origin),&j);
  found=fol_align_conclusion(found,both(set_in(j,unary(len,r->ring)),eq_value(u,fun_apply(r->normalized,j))));
  jIn=rewrite(logic_and_left(found),logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(local,oldLength)),j,true));
  i=reverse(r,j);
  index=reverse_bound(r,j,natural,jIn);
  Theorem involution=four_color_finitary_fact(s,"ring-reverse-index-involution",r->length,j);
  involution=apply(truth(local,involution),bool_implications_conjoin(logic_weaken(local,natural),jIn));
  Symbol oldPoint=fun_apply(r->normalized,j);
  Theorem value=fol_object_congruence(involution,fun_apply(ctx_lift(r->edge),fun_apply(ctx_lift(r->normalized),context.Bvar0)));
  value=fol_align_conclusion(value,eq_value(fun_apply(r->edge,fun_apply(r->normalized,reverse(r,i))),
    fun_apply(r->edge,oldPoint)));
  Theorem at=logic_eq_transitive(ring_entry_fact(r,i,index),value);
  Theorem originEq=fol_object_congruence(logic_and_right(found),fun_apply(ctx_lift(r->edge),context.Bvar0));
  originEq=fol_align_conclusion(originEq,eq_value(fun_apply(r->edge,u),fun_apply(r->edge,oldPoint)));
  equal=logic_eq_transitive(logic_eq_transitive(logic_and_right(origin),originEq),logic_eq_symmetry(at));
  Theorem inDomain=rewrite(index,logic_eq_argument(sets.In,logic_eq_symmetry(logic_weaken(local,mirrorDom)),i,true));
  Theorem entry=compose(bool_implications_conjoin(logic_weaken(local,fn),inDomain),fun_apply_range(r->mirror,i));
  inside=rewrite(entry,logic_eq_argument(sets.In,logic_eq_symmetry(equal),fresh,false));
  Theorem backward=set_subset_intro(image,fresh,logic_curry(inside));
  Theorem same=fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(fresh,image));
  return logic_close(same);
}

typedef struct {
  const Ring *r;
  Symbol d, e, n, f, reflected, oldD, newD, oldEdge, oldNode, oldFace, newNode;
  Theorem mapGuard, valid, oldCarrier, newCarrier, edgeField, nodeField, faceField, reflectedNode;
  Theorem edgeInjective, edgeDomain, edgeImage, nodeInjective, nodeDomain;
} RingMap;

static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}

static Theorem applied(Theorem equal,Symbol graph,Symbol from,Symbol to){
  return fol_align_conclusion(fol_object_congruence(equal,fun_apply(ctx_lift(graph),context.Bvar0)),
    eq_value(fun_apply(graph,from),fun_apply(graph,to)));
}

static Theorem graph_application(Theorem equal,Symbol x,Symbol from,Symbol to){
  return fol_align_conclusion(fol_object_congruence(equal,fun_apply(context.Bvar0,ctx_lift(x))),
    eq_value(fun_apply(from,x),fun_apply(to,x)));
}

static Theorem move_member(Theorem member,Theorem equality,Symbol x){
  Symbol guard=get_thm(member)->x;
  return rewrite(member,logic_eq_argument(sets.In,logic_weaken(guard,equality),x,true));
}

static Theorem in_subset(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem member){
  Symbol guard=get_thm(member)->x;
  Theorem at=apply(truth(guard,set_subset_eliminate(x,a,b)),logic_weaken(guard,subset));
  return apply(at,member);
}

static RingMap ring_map(const Ring *r,Theorem guard){
  DefinitionState *s=r->s;Symbol m=r->map,raw=p1(m),nf=p1(raw),
    darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),
    reflected=unary(require_map_mirror(s),m),permutation=require_permutation_on(s),valid=require_is_finite_map(s);
  RingMap v={.r=r,.d=p0(m),.e=p0(raw),.n=p0(nf),.f=p1(nf),.reflected=reflected,
    .oldD=unary(darts,m),.newD=unary(darts,reflected),.oldEdge=r->edge,.oldNode=unary(node,m),
    .oldFace=unary(face,m),.newNode=unary(node,reflected),.mapGuard=guard,.valid=logic_and_left(guard)};
  Symbol g=get_thm(guard)->x;
  Theorem law=four_color_finitary_fact(s,"map-mirror-valid",m,Y);
  Theorem fields=logic_and_right(logic_and_right(apply(truth(g,law),guard)));
  v.newCarrier=fol_align_conclusion(logic_and_left(fields),eq_value(v.newD,v.d));
  fields=logic_and_right(logic_and_right(fields));
  v.reflectedNode=fol_align_conclusion(logic_and_left(fields),eq_value(v.newNode,fun_conjugate(v.e,fun_inverse(v.n))));
  Theorem normalized=compose(v.valid,four_color_normalization_identity(require_to_finite_map(s),m));
  v.oldCarrier=four_color_raw_map_field(s,darts,m,v.d,normalized);
  v.edgeField=four_color_raw_map_field(s,edge,m,v.e,normalized);
  v.nodeField=four_color_raw_map_field(s,node,m,v.n,normalized);
  v.faceField=four_color_raw_map_field(s,face,m,v.f,normalized);
  Theorem rawFields=logic_and_right(fol_rewrite(v.valid,opened(valid,m,m)));
  Theorem ep=fol_rewrite(logic_and_left(rawFields),opened(permutation,v.d,v.e));
  Theorem np=fol_rewrite(logic_and_left(logic_and_right(rawFields)),opened(permutation,v.d,v.n));
  v.edgeInjective=fol_align_conclusion(logic_and_left(ep),fun_injective(v.e));
  v.edgeDomain=fol_align_conclusion(logic_and_left(logic_and_right(ep)),eq_value(fun_domain(v.e),v.d));
  v.edgeImage=fol_align_conclusion(logic_and_right(logic_and_right(ep)),eq_value(fun_image(v.e),v.d));
  v.nodeInjective=fol_align_conclusion(logic_and_left(np),fun_injective(v.n));
  v.nodeDomain=fol_align_conclusion(logic_and_left(logic_and_right(np)),eq_value(fun_domain(v.n),v.d));
  return v;
}

static Theorem source_entry(const RingMap *v,Symbol i,Theorem member,Theorem subset){
  const Ring *r=v->r;Symbol g=get_thm(member)->x,a=fun_apply(r->normalized,i),range=fun_image(r->normalized);
  Theorem valid=truth(g,list_truth(r->s,"to-list-valid",r->ring,Y));
  Theorem entry=list_index_range(r->s,r->normalized,i,valid,member);
  Theorem onOld=in_subset(range,v->oldD,a,subset,fol_align_conclusion(entry,set_in(a,range)));
  return move_member(onOld,v->oldCarrier,a);
}

static Theorem raw_edge_range(const RingMap *v,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,ex=fun_apply(v->e,x);
  Theorem domain=move_member(member,logic_eq_symmetry(v->edgeDomain),x);
  Theorem function=logic_and_left(logic_weaken(g,v->edgeInjective));
  Theorem range=compose(bool_implications_conjoin(function,domain),fun_apply_range(v->e,x));
  return move_member(fol_align_conclusion(range,set_in(ex,fun_image(v->e))),v->edgeImage,ex);
}

static Symbol cyclic(const Ring *r,Symbol length,Symbol x){
  Symbol j=unary(require_natural_successor(r->s),x);
  return ite(eq_value(j,length),boolean.False,j);
}

static Theorem ring_steps(const Ring *r,Symbol guard){
  DefinitionState *s=r->s;
  Theorem given=logic_assume(guard),rest=logic_and_right(given),member=logic_and_right(rest);
  RingMap v=ring_map(r,logic_and_left(given));
  Theorem ring=logic_and_left(rest);
  Theorem clauses=fol_rewrite(ring,opened(require_map_node_ring(s),r->map,r->ring));
  Theorem subset=logic_and_left(clauses),cycle=logic_and_right(clauses);
  Symbol i=Y,si=cyclic(r,r->length,i),j=reverse(r,i),k=reverse(r,si),sk=cyclic(r,r->length,k);
  Theorem natural=truth(guard,list_truth(s,"list-length-natural",r->normalized,Y));
  Theorem nextMember=apply(truth(guard,list_truth(s,"list-cyclic-index",r->normalized,i)),member);
  nextMember=fol_align_conclusion(nextMember,set_in(si,r->length));
  Theorem jMember=reverse_bound(r,i,natural,member),kMember=reverse_bound(r,si,natural,nextMember);
  Theorem rjMember=source_entry(&v,j,jMember,subset),rkMember=source_entry(&v,k,kMember,subset);
  Symbol rj=fun_apply(r->normalized,j),rk=fun_apply(r->normalized,k),rsk=fun_apply(r->normalized,sk);
  Theorem step=apply(fol_all_eliminate(cycle,k),kMember);
  step=fol_align_conclusion(step,eq_value(fun_apply(v.oldNode,rk),rsk));
  Theorem indexLaw=four_color_finitary_fact(s,"ring-reverse-cyclic-index",r->normalized,i);
  Theorem sameIndex=fol_align_conclusion(apply(truth(guard,indexLaw),member),eq_value(sk,j));
  step=logic_eq_transitive(step,applied(sameIndex,r->normalized,sk,j));
  Theorem rawNode=graph_application(v.nodeField,rk,v.oldNode,v.n);
  step=logic_eq_transitive(logic_eq_symmetry(rawNode),step);

  Symbol nx=fun_apply(v.n,rk),ni=fun_inverse(v.n),e_rj=fun_apply(v.e,rj),f_erj=fun_apply(v.f,e_rj);
  Theorem onNodeDomain=move_member(rkMember,logic_eq_symmetry(v.nodeDomain),rk);
  Theorem canceled=compose(bool_implications_conjoin(v.nodeInjective,onNodeDomain),fun_inverse_value(v.n,rk));
  canceled=fol_align_conclusion(canceled,eq_value(fun_apply(ni,nx),rk));
  Theorem inverseAt=applied(step,ni,nx,rj);
  inverseAt=logic_eq_transitive(logic_eq_symmetry(inverseAt),canceled);
  Theorem inverseLaw=four_color_finitary_fact(s,"map-inverse-values",r->map,rj);
  Theorem inverse=apply(truth(guard,inverseLaw),bool_implications_conjoin(v.valid,rjMember));
  inverse=fol_align_conclusion(logic_and_left(inverse),eq_value(fun_apply(ni,rj),f_erj));
  Theorem faceStep=logic_eq_transitive(logic_eq_symmetry(inverse),inverseAt);

  Symbol zi=fun_apply(r->mirror,i);
  Theorem entryI=ring_entry_fact(r,i,member),entryS=ring_entry_fact(r,si,nextMember);
  Theorem rawEntry=logic_eq_transitive(entryI,graph_application(v.edgeField,rj,v.oldEdge,v.e));
  Theorem rawTarget=logic_eq_transitive(entryS,graph_application(v.edgeField,rk,v.oldEdge,v.e));
  Theorem ziMember=raw_edge_range(&v,rj,rjMember);
  ziMember=rewrite(ziMember,logic_eq_argument(sets.In,logic_eq_symmetry(rawEntry),v.d,false));
  Theorem nodeLaw=four_color_finitary_fact(s,"map-mirror-node-value",r->map,zi);
  Theorem reflected=apply(truth(guard,nodeLaw),bool_implications_conjoin(v.mapGuard,ziMember));
  Symbol conjugated=fun_conjugate(v.e,ni),fzi=fun_apply(v.f,zi);
  reflected=fol_align_conclusion(reflected,eq_value(fun_apply(conjugated,zi),fun_apply(v.e,fzi)));
  Theorem node=logic_eq_transitive(graph_application(v.reflectedNode,zi,v.newNode,conjugated),reflected);
  faceStep=logic_eq_transitive(applied(rawEntry,v.f,zi,e_rj),faceStep);
  Theorem nodeStep=logic_eq_transitive(node,applied(faceStep,v.e,fzi,rk));
  nodeStep=logic_eq_transitive(nodeStep,logic_eq_symmetry(rawTarget));
  Theorem publicFace=logic_eq_transitive(graph_application(v.faceField,zi,v.oldFace,v.f),faceStep);
  return bool_implications_conjoin(nodeStep,publicFace);
}

static Theorem ring_face_orbit(const Ring *r,Symbol guard){
  DefinitionState *s=r->s;Symbol orbit=require_map_face_orbit(s);
  Theorem given=logic_assume(guard),parts=logic_and_right(given);
  RingMap v=ring_map(r,logic_and_left(given));
  Theorem cycle=logic_and_left(parts),index=logic_and_right(parts);
  Theorem subset=logic_and_left(fol_rewrite(cycle,opened(require_map_node_ring(s),r->map,r->ring)));
  Symbol i=Y,j=reverse(r,i),k=reverse(r,cyclic(r,r->length,i));
  Symbol x=fun_apply(r->mirror,i),origin=fun_apply(r->normalized,j),preceding=fun_apply(r->normalized,k);
  Theorem natural=truth(guard,list_truth(s,"list-length-natural",r->normalized,Y));
  Theorem source=source_entry(&v,j,reverse_bound(r,i,natural,index),subset);
  Theorem inD=raw_edge_range(&v,origin,source);
  Theorem edge=graph_application(v.edgeField,origin,v.oldEdge,v.e);
  Theorem at=logic_eq_transitive(ring_entry_fact(r,i,index),edge);
  inD=rewrite(inD,logic_eq_argument(sets.In,logic_eq_symmetry(at),v.d,false));
  Theorem old=four_color_finitary_fact(s,"map-face-orbit-step",r->map,x);
  old=apply(truth(guard,old),bool_implications_conjoin(v.valid,inD));
  Symbol fx=fun_apply(v.oldFace,x),oldAt=term(orbit,r->map,x),oldNext=term(orbit,r->map,fx);
  old=fol_align_conclusion(old,eq_value(oldNext,oldAt));
  Theorem mirror=four_color_finitary_fact(s,"map-mirror-face-orbit",r->map,x);
  mirror=apply(truth(guard,mirror),v.mapGuard);
  mirror=fol_align_conclusion(mirror,eq_value(term(orbit,v.reflected,x),oldAt));
  Theorem law=four_color_finitary_fact(s,"ring-mirror-steps",pair(r->map,r->ring),i);
  Theorem face=logic_and_right(apply(truth(guard,law),given));
  face=fol_align_conclusion(face,eq_value(fx,preceding));
  FolFold fold;fol_fold_begin(&fold,orbit);
  Theorem moved=fol_object_congruence(face,term(orbit,ctx_lift(r->map),context.Bvar0));
  moved=fol_align_conclusion(moved,eq_value(oldNext,term(orbit,r->map,preceding)));
  fol_fold_end(&fold);
  return logic_eq_transitive(logic_eq_transitive(mirror,logic_eq_symmetry(old)),moved);
}

typedef struct {
  Symbol word, length;
  Theorem normalized, lengthEq, domainEq, valid;
} MirroredList;

static MirroredList mirror_list(const Ring *r,Symbol guard){
  DefinitionState *s=r->s;Symbol list=require_to_list(s),len=require_list_length(s),w=r->mirror;
  MirroredList result={.word=unary(list,w)};
  result.length=unary(len,result.word);
  Theorem facts=truth(guard,four_color_finitary_fact(s,"ring-mirror-shape",r->map,r->ring));
  Theorem valid=logic_and_left(facts);
  result.valid=truth(guard,list_truth(s,"to-list-valid",w,Y));
  result.normalized=apply(truth(guard,list_truth(s,"to-list-identity",w,Y)),valid);
  result.normalized=fol_align_conclusion(result.normalized,eq_value(result.word,w));
  Theorem equal=truth(guard,list_truth(s,"list-length-normalized",w,Y));
  equal=fol_align_conclusion(equal,eq_value(result.length,unary(len,w)));
  Theorem shape=fol_align_conclusion(logic_and_right(facts),eq_value(unary(len,w),r->length));
  result.lengthEq=logic_eq_transitive(equal,shape);
  Theorem definition=opened(len,w,w);
  definition=proof_trans(definition,fol_equal(get_thm(definition)->f,fun_domain(result.word)));
  result.domainEq=logic_eq_transitive(truth(guard,eq_introduce(proof_symm(definition))),shape);
  return result;
}

static Theorem ring_range_subset(const RingMap *v,const MirroredList *mirror,Theorem subset){
  const Ring *r=v->r;DefinitionState *s=r->s;Symbol guard=get_thm(subset)->x,
    a=fun_image(r->normalized),b=fun_image(mirror->word),fresh=fun_image(r->mirror),
    body=fun_apply(ctx_lift(v->oldEdge),context.Bvar0),image=set_image(a,body);
  Theorem normalized=fol_object_congruence(mirror->normalized,fun_image(context.Bvar0));
  normalized=fol_align_conclusion(normalized,eq_value(b,fresh));
  Theorem range=truth(guard,four_color_finitary_fact(s,"ring-mirror-range",r->map,r->ring));
  range=fol_align_conclusion(range,eq_value(fresh,image));
  range=logic_eq_transitive(normalized,range);
  Symbol z=set_subset_witness(b,v->newD),local=both(guard,set_in(z,b)),x;
  Theorem member=move_member(logic_and_right(logic_assume(local)),range,z);
  Theorem exists=fol_rewrite(member,set_image_membership(z,a,body));
  x=fol_witness(get_thm(exists)->y,true);
  Symbol public=fun_apply(v->oldEdge,x);
  Theorem witness=fol_align_conclusion(fol_exists_eliminate(exists),both(set_in(x,a),eq_value(z,public)));
  Theorem source=in_subset(a,v->oldD,x,subset,logic_and_left(witness));
  source=move_member(source,v->oldCarrier,x);
  Theorem target=raw_edge_range(v,x,source);
  Theorem edge=graph_application(logic_weaken(local,v->edgeField),x,v->oldEdge,v->e);
  Theorem equal=logic_eq_transitive(logic_and_right(witness),edge);
  target=rewrite(target,logic_eq_argument(sets.In,logic_eq_symmetry(equal),v->d,false));
  target=move_member(target,logic_eq_symmetry(v->newCarrier),z);
  return set_subset_intro(b,v->newD,logic_curry(target));
}

static Theorem mirror_cycle(const Ring *r,Symbol guard){
  DefinitionState *s=r->s;Symbol op=require_map_node_ring(s);
  Theorem given=logic_assume(guard),original=logic_and_right(given);
  RingMap v=ring_map(r,logic_and_left(given));
  MirroredList list=mirror_list(r,guard);
  Theorem source=fol_rewrite(original,opened(op,r->map,r->ring));
  Theorem subset=ring_range_subset(&v,&list,logic_and_left(source));
  Theorem target=opened(op,v.reflected,r->mirror);
  Symbol every=view(get_thm(target)->f,boolean.And).y,x=fol_witness(every,false);
  Symbol local=both(guard,set_in(x,list.length)),sx=cyclic(r,r->length,x),tx=cyclic(r,list.length,x);
  Theorem member=move_member(logic_and_right(logic_assume(local)),list.lengthEq,x);
  Theorem premise=bool_implications_conjoin(logic_weaken(local,v.mapGuard),
    bool_implications_conjoin(logic_weaken(local,original),member));
  Theorem law=four_color_finitary_fact(s,"ring-mirror-steps",pair(r->map,r->ring),x);
  Theorem step=logic_and_left(apply(truth(local,law),premise));
  Symbol rx=fun_apply(r->mirror,x),rs=fun_apply(r->mirror,sx),lx=fun_apply(list.word,x),lt=fun_apply(list.word,tx);
  step=fol_align_conclusion(step,eq_value(fun_apply(v.newNode,rx),rs));
  Theorem listEq=logic_weaken(local,list.normalized);
  Theorem lhs=applied(graph_application(listEq,x,list.word,r->mirror),v.newNode,lx,rx);
  Symbol next=ctx_lift(unary(require_natural_successor(s),x));
  Symbol indexBody=ite(eq_value(next,context.Bvar0),boolean.False,next);
  Theorem index=fol_object_congruence(logic_weaken(local,list.lengthEq),indexBody);
  index=fol_align_conclusion(index,eq_value(tx,sx));
  Theorem rhs=logic_eq_transitive(graph_application(listEq,tx,list.word,r->mirror),
    applied(index,r->mirror,tx,sx));
  rhs=fol_align_conclusion(rhs,eq_value(lt,rs));
  Theorem points=logic_eq_transitive(logic_eq_transitive(lhs,step),logic_eq_symmetry(rhs));
  Theorem all=fol_all_intro(every,logic_curry(points));
  return fol_rewrite_reverse(bool_implications_conjoin(subset,all),target);
}

static Theorem mirrored_injective(const RingMap *v,const MirroredList *list,Theorem subset,Theorem inj){
  const Ring *r=v->r;DefinitionState *s=r->s;Symbol guard=get_thm(subset)->x,word=list->word,
    domain=fun_domain(word),oldDom=fun_domain(r->normalized);
  Theorem length=opened(require_list_length(s),r->ring,r->ring);
  length=proof_trans(length,fol_equal(get_thm(length)->f,oldDom));
  Theorem lengthEq=truth(guard,list_truth(s,"list-length-normalized",r->ring,Y));
  lengthEq=fol_align_conclusion(lengthEq,eq_value(r->length,get_thm(length)->out));
  Theorem oldD=logic_eq_symmetry(logic_eq_transitive(lengthEq,truth(guard,eq_introduce(length))));
  Theorem natural=truth(guard,list_truth(s,"list-length-natural",r->normalized,Y));
  Symbol criterion=fun_value_injectivity(word),w=fol_witness(criterion,false),x=p0(w),y=p1(w);
  Symbol members=both(set_in(x,domain),set_in(y,domain)),equal=eq_value(fun_apply(word,x),fun_apply(word,y));
  Symbol local=both(both(guard,members),equal);
  Symbol indices[]={x,y},reversed[2],entries[2];Theorem bounds[2],imageDomain[2],oldDomain[2],values[2];
  for(unsigned i=0;i<2;++i){
    Symbol a=indices[i],j=reverse(r,a),point=fun_apply(r->normalized,j);
    reversed[i]=j;entries[i]=point;
    bounds[i]=move_member(logic_extract(local,set_in(a,domain)),list->domainEq,a);
    Theorem revBound=reverse_bound(r,a,natural,bounds[i]);
    Theorem dart=source_entry(v,j,revBound,subset);
    imageDomain[i]=move_member(dart,logic_eq_symmetry(v->edgeDomain),point);
    oldDomain[i]=move_member(revBound,logic_eq_symmetry(oldD),j);
    Theorem raw=graph_application(logic_weaken(local,list->normalized),a,word,r->mirror);
    Theorem entry=logic_eq_transitive(raw,ring_entry_fact(r,a,bounds[i]));
    values[i]=logic_eq_transitive(entry,graph_application(logic_weaken(local,v->edgeField),point,v->oldEdge,v->e));
  }
  Theorem same=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(values[0]),
    logic_and_right(logic_assume(local))),values[1]);
  Theorem premise=bool_implications_conjoin(logic_weaken(local,v->edgeInjective),
    bool_implications_conjoin(bool_implications_conjoin(imageDomain[0],imageDomain[1]),same));
  Theorem cancel=compose(premise,fun_injective_values(v->e,entries[0],entries[1]));
  premise=bool_implications_conjoin(logic_weaken(local,inj),
    bool_implications_conjoin(bool_implications_conjoin(oldDomain[0],oldDomain[1]),cancel));
  cancel=compose(premise,fun_injective_values(r->normalized,reversed[0],reversed[1]));
  FolFold fold;fol_fold_begin(&fold,r->reverse);
  Theorem twice=fol_object_congruence(cancel,term(r->reverse,ctx_lift(r->length),context.Bvar0));
  twice=fol_align_conclusion(twice,eq_value(reverse(r,reversed[0]),reverse(r,reversed[1])));
  fol_fold_end(&fold);
  Theorem order[2];
  for(unsigned i=0;i<2;++i){
    Symbol a=indices[i];
    Theorem law=four_color_finitary_fact(s,"ring-reverse-index-involution",r->length,a);
    order[i]=apply(truth(local,law),bool_implications_conjoin(logic_weaken(local,natural),bounds[i]));
    order[i]=fol_align_conclusion(order[i],eq_value(reverse(r,reversed[i]),a));
  }
  Theorem xy=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(order[0]),twice),order[1]);
  Theorem all=fol_all_intro(criterion,logic_curry(logic_curry(xy)));
  Theorem fn=list_function(s,word,list->valid);
  return compose(bool_implications_conjoin(fn,all),fun_injective_from_values(word));
}

static Theorem mirror_perimeter(const Ring *r,Symbol guard){
  DefinitionState *s=r->s;Symbol unique=require_map_node_perimeter(s),cycle=require_map_node_ring(s);
  Theorem given=logic_assume(guard),perimeter=logic_and_right(given);
  RingMap v=ring_map(r,logic_and_left(given));
  MirroredList list=mirror_list(r,guard);
  Theorem parts=fol_rewrite(perimeter,opened(unique,r->map,r->ring));
  Theorem sub=logic_and_left(parts),rest=logic_and_right(parts),inj=logic_and_left(rest),links=logic_and_right(rest);
  Theorem source=fol_rewrite_reverse(bool_implications_conjoin(sub,links),opened(cycle,r->map,r->ring));
  Theorem law=four_color_finitary_fact(s,"ring-mirror-node-cycle",r->map,r->ring);
  Theorem target=apply(truth(guard,law),bool_implications_conjoin(v.mapGuard,source));
  target=fol_rewrite(target,opened(cycle,v.reflected,r->mirror));
  Theorem injective=mirrored_injective(&v,&list,sub,inj);
  Theorem result=bool_implications_conjoin(logic_and_left(target),
    bool_implications_conjoin(injective,logic_and_right(target)));
  return fol_rewrite_reverse(result,opened(unique,v.reflected,r->mirror));
}

static Theorem preceding_index(const Ring *r,Symbol i,Theorem member,Symbol *k){
  DefinitionState *s=r->s;Symbol g=get_thm(member)->x,next=cyclic(r,r->length,i);
  Theorem natural=truth(g,list_truth(s,"list-length-natural",r->normalized,Y));
  Theorem successor=apply(truth(g,list_truth(s,"list-cyclic-index",r->normalized,i)),member);
  successor=fol_align_conclusion(successor,set_in(next,r->length));
  *k=reverse(r,next);
  return reverse_bound(r,next,natural,successor);
}

static Theorem boundary_face(const RingMap *v,Symbol i,Theorem member,Theorem nodeRing){
  const Ring *r=v->r;Symbol g=get_thm(member)->x,op=require_map_face_orbit(r->s);
  Symbol origin=fun_apply(r->normalized,reverse(r,cyclic(r,r->length,i)));
  Theorem law=four_color_finitary_fact(r->s,"ring-mirror-face-orbit",pair(r->map,r->ring),i);
  Theorem premise=bool_implications_conjoin(logic_weaken(g,v->mapGuard),
    bool_implications_conjoin(logic_weaken(g,nodeRing),member));
  Theorem same=apply(truth(g,law),premise);
  return fol_align_conclusion(same,eq_value(term(op,v->reflected,fun_apply(r->mirror,i)),term(op,r->map,origin)));
}

static Theorem index_cancel(const Ring *r,const Symbol index[2],const Symbol prior[2],
    const Theorem member[2],Theorem equality){
  DefinitionState *s=r->s;Symbol g=get_thm(equality)->x,n=r->length;
  Symbol ri=reverse(r,index[0]),rj=reverse(r,index[1]);
  Theorem cyclic_eq=fol_object_congruence(equality,cyclic(r,ctx_lift(n),context.Bvar0));
  cyclic_eq=fol_align_conclusion(cyclic_eq,eq_value(cyclic(r,n,prior[0]),cyclic(r,n,prior[1])));
  Theorem at[2];
  for(unsigned i=0;i<2;++i){
    Theorem law=four_color_finitary_fact(s,"ring-reverse-cyclic-index",r->normalized,index[i]);
    at[i]=apply(truth(g,law),member[i]);
    at[i]=fol_align_conclusion(at[i],eq_value(cyclic(r,n,prior[i]),reverse(r,index[i])));
  }
  Theorem reverseEq=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(at[0]),cyclic_eq),at[1]);
  FolFold fold;fol_fold_begin(&fold,r->reverse);
  Theorem doubled=fol_object_congruence(reverseEq,term(r->reverse,ctx_lift(n),context.Bvar0));
  doubled=fol_align_conclusion(doubled,eq_value(reverse(r,ri),reverse(r,rj)));
  fol_fold_end(&fold);
  Theorem natural=truth(g,list_truth(s,"list-length-natural",r->normalized,Y));
  for(unsigned i=0;i<2;++i){
    Theorem law=four_color_finitary_fact(s,"ring-reverse-index-involution",n,index[i]);
    at[i]=apply(truth(g,law),bool_implications_conjoin(natural,member[i]));
    at[i]=fol_align_conclusion(at[i],eq_value(reverse(r,reverse(r,index[i])),index[i]));
  }
  return logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(at[0]),doubled),at[1]);
}

static Theorem face_at(Symbol op,Symbol map,Symbol word,Symbol length,Symbol body,
    DefinitionState *s,Symbol i,Theorem index){
  Symbol graph=fun_graph(s,length,body);
  Theorem law=compose(index,fun_graph_value(s,length,body,i));
  return fol_align_conclusion(law,eq_value(fun_apply(graph,i),term(op,map,fun_apply(word,i))));
}

static Theorem simple_faces(const RingMap *v,const MirroredList *list,Theorem cycle,Theorem injective){
  const Ring *r=v->r;DefinitionState *s=r->s;Symbol g=get_thm(cycle)->x,op=require_map_face_orbit(s);
  Symbol b=context.Bvar0;
  Symbol folded[2]={term(op,ctx_lift(r->map),term(r->at,ctx_lift(r->normalized),b)),
    term(op,ctx_lift(v->reflected),term(r->at,ctx_lift(list->word),b))};
  Symbol old=fun_graph(s,r->length,folded[0]),new=fun_graph(s,list->length,folded[1]);
  Symbol domain=fun_domain(new),oldDomain=fun_domain(old);
  Theorem nd=truth(g,fun_graph_domain(s,list->length,folded[1])),od=truth(g,fun_graph_domain(s,r->length,folded[0]));
  nd=fol_align_conclusion(nd,eq_value(domain,list->length));
  od=fol_align_conclusion(od,eq_value(oldDomain,r->length));
  Symbol criterion=fun_value_injectivity(new),w=fol_witness(criterion,false),x=p0(w),y=p1(w);
  Symbol members=both(set_in(x,domain),set_in(y,domain)),equal=eq_value(fun_apply(new,x),fun_apply(new,y));
  Symbol local=both(both(g,members),equal);
  Symbol index[]={x,y},prior[2];Theorem roots[2],oldRoots[2],equations[2];
  for(unsigned i=0;i<2;++i){
    Symbol a=index[i],value=fun_apply(list->word,a),raw=fun_apply(r->mirror,a);
    Theorem ii=move_member(logic_extract(local,set_in(a,domain)),nd,a);
    roots[i]=move_member(ii,list->lengthEq,a);
    Theorem kk=preceding_index(r,a,roots[i],&prior[i]);
    oldRoots[i]=move_member(kk,logic_eq_symmetry(od),prior[i]);
    Theorem left=face_at(op,v->reflected,list->word,list->length,folded[1],s,a,ii);
    Theorem right=face_at(op,r->map,r->normalized,r->length,folded[0],s,prior[i],kk);
    Theorem normal=graph_application(logic_weaken(local,list->normalized),a,list->word,r->mirror);
    Theorem change=fol_object_congruence(normal,term(op,ctx_lift(v->reflected),context.Bvar0));
    change=fol_align_conclusion(change,eq_value(term(op,v->reflected,value),term(op,v->reflected,raw)));
    Theorem same=boundary_face(v,a,roots[i],cycle);
    equations[i]=logic_eq_transitive(logic_eq_transitive(logic_eq_transitive(left,change),same),logic_eq_symmetry(right));
  }
  Theorem same=logic_eq_transitive(logic_eq_transitive(logic_eq_symmetry(equations[0]),
    logic_and_right(logic_assume(local))),equations[1]);
  Theorem given=bool_implications_conjoin(logic_weaken(local,injective),
    bool_implications_conjoin(bool_implications_conjoin(oldRoots[0],oldRoots[1]),same));
  Theorem priorEqual=compose(given,fun_injective_values(old,prior[0],prior[1]));
  Theorem canceled=index_cancel(r,index,prior,roots,priorEqual);
  Theorem all=fol_all_intro(criterion,logic_curry(logic_curry(canceled)));
  Theorem fn=truth(g,fun_graph_function(s,list->length,folded[1]));
  return compose(bool_implications_conjoin(fn,all),fun_injective_from_values(new));
}

static Theorem mirror_simple(const Ring *r,Symbol g){
  DefinitionState *s=r->s;Symbol op=require_map_simple_ring(s),node=require_map_node_ring(s);
  Theorem given=logic_assume(g);RingMap v=ring_map(r,logic_and_left(given));MirroredList list=mirror_list(r,g);
  Theorem old=fol_rewrite(logic_and_right(given),opened(op,r->map,r->ring));
  Theorem fields=logic_and_right(old),injective=logic_and_left(fields);
  Theorem cycle=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(old),logic_and_right(fields)),
    opened(node,r->map,r->ring));
  Theorem law=four_color_finitary_fact(s,"ring-mirror-node-cycle",r->map,r->ring);
  Theorem target=apply(truth(g,law),bool_implications_conjoin(v.mapGuard,cycle));
  target=fol_rewrite(target,opened(node,v.reflected,r->mirror));
  (void)four_color_finitary_fact(s,"ring-mirror-face-orbit",X,Y);
  (void)four_color_finitary_fact(s,"ring-reverse-cyclic-index",X,Y);
  FolOperator operators[]={{require_map_face_orbit(s),0,2},{r->reverse,0,2},
    {require_function_graph(s),2,2},{require_to_list(s),0,1},{require_list_length(s),0,1}};
  FolFold folds[5];fol_operators_begin(folds,5,operators);
  injective=simple_faces(&v,&list,cycle,injective);
  Theorem result=bool_implications_conjoin(logic_and_left(target),bool_implications_conjoin(injective,logic_and_right(target)));
  result=fol_rewrite_reverse(result,opened(op,v.reflected,r->mirror));
  fol_operators_end(folds,5);
  return result;
}

static Theorem mirror_arities(const Ring *r,Symbol g){
  DefinitionState *s=r->s;Symbol op=require_map_ring_arities(s),orbit=require_map_face_orbit(s),
    len=require_list_length(s),count=require_nat_cardinality(s);
  Theorem given=logic_assume(g);RingMap v=ring_map(r,logic_and_left(given));MirroredList list=mirror_list(r,g);
  Theorem cycle=logic_and_left(logic_and_right(given)),arity=logic_and_right(logic_and_right(given));
  arity=fol_rewrite(arity,opened(op,r->map,r->ring));
  Theorem definition=opened(op,v.reflected,r->mirror);
  Symbol every=get_thm(definition)->f,y=fol_witness(every,false),range=fun_image(list.word);
  Symbol local=both(g,set_in(y,range)),i,k;
  Theorem found=list_range_witness(s,r->mirror,y,logic_and_right(logic_assume(local)),&i);
  found=fol_align_conclusion(found,both(set_in(i,unary(len,r->mirror)),eq_value(y,fun_apply(list.word,i))));
  Theorem length=truth(local,list_truth(s,"list-length-normalized",r->mirror,Y));
  length=fol_align_conclusion(length,eq_value(list.length,unary(len,r->mirror)));
  Theorem equal=logic_eq_transitive(logic_eq_symmetry(length),logic_weaken(local,list.lengthEq));
  Theorem member=move_member(logic_and_left(found),equal,i);
  Theorem prior=preceding_index(r,i,member,&k);
  Symbol old=fun_apply(r->normalized,k),fresh=fun_apply(r->mirror,i);
  Theorem valid=truth(local,list_truth(s,"to-list-valid",r->ring,Y));
  Theorem inRange=list_index_range(s,r->normalized,k,valid,prior);
  Theorem same=boundary_face(&v,i,member,cycle);
  Theorem at=logic_eq_transitive(logic_and_right(found),
    graph_application(logic_weaken(local,list.normalized),i,list.word,r->mirror));
  FolOperator operators[]={{orbit,0,2},{count,0,1}};
  FolFold folds[2];fol_operators_begin(folds,2,operators);
  Theorem oldArity=apply(fol_all_eliminate(logic_weaken(local,arity),old),inRange);
  Symbol newOrbit=term(orbit,v.reflected,y),freshOrbit=term(orbit,v.reflected,fresh),oldOrbit=term(orbit,r->map,old);
  Theorem moved=fol_object_congruence(at,term(orbit,ctx_lift(v.reflected),context.Bvar0));
  moved=fol_align_conclusion(moved,eq_value(newOrbit,freshOrbit));
  moved=logic_eq_transitive(moved,same);
  Theorem size=fol_object_congruence(moved,unary(count,context.Bvar0));
  size=fol_align_conclusion(size,eq_value(unary(count,newOrbit),unary(count,oldOrbit)));
  ThmBody tests=view(get_thm(oldArity)->y,boolean.And);
  ThmBody lower=view(tests.x,sets.In),upper=view(tests.y,sets.In);
  size=logic_eq_symmetry(size);
  Theorem lowerChange=logic_eq_argument(sets.In,size,lower.x,true),upperChange=logic_eq_argument(sets.In,size,upper.y,false);
  Theorem bounds=bool_implications_conjoin(rewrite(logic_and_left(oldArity),lowerChange),
    rewrite(logic_and_right(oldArity),upperChange));
  Theorem all=fol_all_intro(every,logic_curry(bounds));
  fol_operators_end(folds,2);
  return fol_rewrite_reverse(all,definition);
}

static Theorem predecessor_involution(const Ring *r,Symbol i,Symbol j,Theorem member){
  DefinitionState *s=r->s;Symbol g=get_thm(member)->x;
  Theorem law=four_color_finitary_fact(s,"ring-reverse-cyclic-index",r->normalized,i);
  Theorem next=apply(truth(g,law),member);
  Symbol sj=cyclic(r,r->length,j),ri=reverse(r,i);
  next=fol_align_conclusion(next,eq_value(sj,ri));
  FolFold fold;fol_fold_begin(&fold,r->reverse);
  Theorem moved=fol_object_congruence(next,term(r->reverse,ctx_lift(r->length),context.Bvar0));
  moved=fol_align_conclusion(moved,eq_value(reverse(r,sj),reverse(r,ri)));
  fol_fold_end(&fold);
  law=four_color_finitary_fact(s,"ring-reverse-index-involution",r->length,i);
  Theorem natural=truth(g,list_truth(s,"list-length-natural",r->normalized,Y));
  Theorem inverse=apply(truth(g,law),bool_implications_conjoin(natural,member));
  inverse=fol_align_conclusion(inverse,eq_value(reverse(r,ri),i));
  return logic_eq_transitive(moved,inverse);
}

static Theorem reflected_quasicubic(const Ring *r,Symbol guard){
  DefinitionState *s=r->s;Symbol quasi=require_map_quasicubic(s),plain=require_map_plain(s),
    orbit=require_map_node_orbit(s),count=require_nat_cardinality(s),list=require_to_list(s),
    edge=require_map_edge(s);
  (void)four_color_finitary_fact(s,"map-mirror-valid",X,Y);
  (void)four_color_finitary_fact(s,"map-mirror-node-cardinality",X,Y);
  (void)four_color_finitary_fact(s,"ring-mirror-shape",X,Y);
  (void)four_color_finitary_fact(s,"ring-mirror-range",X,Y);
  RingMap v=ring_map(r,logic_and_left(logic_assume(guard)));
  MirroredList mirror=mirror_list(r,guard);
  Symbol oldRange=fun_image(r->normalized),newRange=fun_image(mirror.word);
  Symbol body=fun_apply(ctx_lift(v.oldEdge),context.Bvar0),rangeImage=set_image(oldRange,body);
  FolOperator ops[]={{orbit,0,2},{count,0,1},{list,0,1},{edge,0,1}};
  FolFold folds[4];fol_operators_begin(folds,4,ops);
  Theorem word=fol_object_congruence(mirror.normalized,fun_image(context.Bvar0));
  word=fol_align_conclusion(word,eq_value(newRange,fun_image(r->mirror)));
  Theorem range=truth(guard,four_color_finitary_fact(s,"ring-mirror-range",r->map,r->ring));
  range=fol_align_conclusion(range,eq_value(fun_image(r->mirror),rangeImage));
  range=logic_eq_transitive(word,range);

  Theorem original=fol_rewrite(logic_and_right(logic_assume(guard)),opened(quasi,r->map,r->ring));
  Theorem definition=opened(quasi,v.reflected,r->mirror);
  Symbol all=get_thm(definition)->f,y=fol_witness(all,false),rawBack=fun_apply(v.e,y);
  Symbol out=unary(boolean.Not,set_in(y,newRange)),condition=both(set_in(y,v.newD),out),local=both(guard,condition);
  Theorem given=logic_and_right(logic_assume(local));
  Theorem yIn=move_member(logic_and_left(given),v.newCarrier,y);
  Theorem oldY=move_member(yIn,logic_eq_symmetry(v.oldCarrier),y);
  Theorem rawIn=raw_edge_range(&v,y,yIn);
  Theorem oldBack=move_member(rawIn,logic_eq_symmetry(v.oldCarrier),rawBack);

  Theorem plainAll=fol_rewrite(logic_weaken(local,logic_and_right(v.mapGuard)),opened(plain,r->map,r->map));
  Theorem atY=apply(fol_all_eliminate(plainAll,y),oldY);
  Symbol ey=fun_apply(v.oldEdge,y),eyy=fun_apply(v.oldEdge,ey);
  Theorem twice=fol_align_conclusion(logic_and_left(atY),eq_value(eyy,y));
  Theorem value=graph_application(logic_weaken(local,v.edgeField),y,v.oldEdge,v.e);
  Theorem back=applied(value,v.oldEdge,ey,rawBack);
  Symbol rawDouble=fun_apply(v.e,rawBack);
  back=logic_eq_transitive(logic_eq_symmetry(back),twice);
  Theorem rawDoubleEq=logic_eq_transitive(
    logic_eq_symmetry(graph_application(logic_weaken(local,v.edgeField),rawBack,v.oldEdge,v.e)),back);

  /* An old ring point at e(y) would put y in the reflected range. */
  Symbol oldMember=set_in(rawBack,oldRange),assumeOld=both(local,oldMember);
  Theorem imageMember=set_image_membership(y,oldRange,body);
  Theorem witness=bool_implications_conjoin(logic_extract(assumeOld,oldMember),
    logic_weaken(assumeOld,logic_eq_symmetry(back)));
  Theorem in=fol_exists_intro(get_thm(imageMember)->f,rawBack,witness);
  in=fol_rewrite_reverse(in,imageMember);
  in=move_member(in,logic_eq_symmetry(range),y);
  Theorem forward=logic_curry(in);
  Theorem contra=fol_rewrite(forward,bool_implies_contrapositive(oldMember,set_in(y,newRange)));
  Theorem outside=apply(contra,logic_and_right(given));
  Theorem oldRule=fol_all_eliminate(logic_weaken(local,original),rawBack);
  Theorem cubic=apply(oldRule,bool_implications_conjoin(oldBack,outside));
  Theorem law=four_color_finitary_fact(s,"map-mirror-node-cardinality",r->map,rawBack);
  Theorem size=apply(truth(local,law),bool_implications_conjoin(logic_weaken(local,v.mapGuard),rawIn));
  Symbol oldSize=unary(count,term(orbit,r->map,rawBack));
  Symbol newSize=unary(count,term(orbit,v.reflected,rawDouble));
  size=fol_align_conclusion(size,eq_value(newSize,oldSize));
  Theorem moved=fol_object_congruence(rawDoubleEq,unary(count,term(orbit,ctx_lift(v.reflected),context.Bvar0)));
  moved=fol_align_conclusion(moved,eq_value(newSize,unary(count,term(orbit,v.reflected,y))));
  Theorem sizeChange=logic_eq_transitive(logic_eq_symmetry(size),moved);
  ThmBody arity=view(get_thm(cubic)->y,equality_axioms.Eq);
  Theorem at= rewrite(cubic,logic_eq_argument(equality_axioms.Eq,sizeChange,arity.y,false));
  Theorem result=fol_rewrite_reverse(fol_all_intro(all,logic_curry(at)),definition);
  fol_operators_end(folds,4);
  return result;
}

static Theorem band_equation(const RingMap *v,const MirroredList *list,Theorem cycle){
  const Ring *r=v->r;DefinitionState *s=r->s;
  Symbol g=get_thm(cycle)->x,band=require_map_face_band(s),orbit=require_map_face_orbit(s),len=require_list_length(s);
  Symbol maps[]={r->map,v->reflected},data[]={r->ring,r->mirror},words[]={r->normalized,list->word},
    ranges[]={fun_image(words[0]),fun_image(words[1])};
  Symbol bands[]={term(band,maps[0],data[0]),term(band,maps[1],data[1])},body[2];
  Theorem length[2],valid[2],definitions[2],inclusions[2];
  length[0]=truth(g,list_truth(s,"list-length-normalized",r->ring,Y));
  length[0]=logic_eq_symmetry(fol_align_conclusion(length[0],eq_value(r->length,unary(len,data[0]))));
  Theorem shape=truth(g,four_color_finitary_fact(s,"ring-mirror-shape",r->map,r->ring));
  length[1]=fol_align_conclusion(logic_and_right(shape),eq_value(unary(len,data[1]),r->length));
  valid[0]=truth(g,list_truth(s,"to-list-valid",r->ring,Y));valid[1]=list->valid;
  (void)four_color_finitary_fact(s,"ring-mirror-face-orbit",X,Y);
  (void)four_color_finitary_fact(s,"ring-reverse-cyclic-index",X,Y);
  FolOperator operator={orbit,0,2};
  FolFold fold;fol_operators_begin(&fold,1,&operator);
  for(unsigned i=0;i<2;++i){
    body[i]=term(orbit,ctx_lift(maps[i]),context.Bvar0);
    Theorem d=opened(band,maps[i],data[i]);
    definitions[i]=proof_trans(d,fol_equal(get_thm(d)->f,set_iunion(ranges[i],body[i])));
  }
  for(unsigned i=0;i<2;++i){
    unsigned other=1-i;
    Symbol z=set_subset_witness(bands[i],bands[other]),guard=both(g,set_in(z,bands[i])),j,k;
    Theorem member=fol_rewrite(logic_and_right(logic_assume(guard)),proof_congruence(sets.In,proof_refl(z),definitions[i]));
    Theorem law=set_iunion_membership(z,ranges[i],body[i]);
    Theorem exists=fol_rewrite(member,law);
    Symbol x=fol_witness(get_thm(exists)->y,true),ox=term(orbit,maps[i],x);
    Theorem point=fol_align_conclusion(fol_exists_eliminate(exists),both(set_in(x,ranges[i]),set_in(z,ox)));
    Theorem row=list_range_witness(s,data[i],x,logic_and_left(point),&j);
    Symbol jvalue=fun_apply(words[i],j);
    row=fol_align_conclusion(row,both(set_in(j,unary(len,data[i])),eq_value(x,jvalue)));
    Theorem jIn=move_member(logic_and_left(row),length[i],j);
    Theorem kIn=preceding_index(r,j,jIn,&k);
    Symbol kvalue=fun_apply(words[other],k);
    Theorem same;
    if(i){
      same=boundary_face(v,j,jIn,cycle);
      Theorem normalize=graph_application(logic_weaken(guard,list->normalized),j,list->word,r->mirror);
      Theorem moved=fol_object_congruence(normalize,term(orbit,ctx_lift(maps[1]),context.Bvar0));
      moved=fol_align_conclusion(moved,eq_value(term(orbit,maps[1],jvalue),term(orbit,maps[1],fun_apply(r->mirror,j))));
      same=logic_eq_transitive(moved,same);
    }else{
      same=boundary_face(v,k,kIn,cycle);
      Theorem twice=predecessor_involution(r,j,k,jIn);
      Symbol previous=reverse(r,cyclic(r,r->length,k)),value=fun_apply(r->normalized,previous);
      Theorem change=applied(twice,r->normalized,previous,j);
      change=fol_align_conclusion(fol_object_congruence(change,term(orbit,ctx_lift(maps[0]),context.Bvar0)),
        eq_value(term(orbit,maps[0],value),term(orbit,maps[0],jvalue)));
      same=logic_eq_transitive(same,change);
      Theorem normalize=graph_application(logic_weaken(guard,list->normalized),k,list->word,r->mirror);
      Theorem moved=fol_object_congruence(normalize,term(orbit,ctx_lift(maps[1]),context.Bvar0));
      moved=fol_align_conclusion(moved,eq_value(term(orbit,maps[1],kvalue),term(orbit,maps[1],fun_apply(r->mirror,k))));
      same=logic_eq_symmetry(logic_eq_transitive(moved,same));
      kIn=move_member(kIn,logic_eq_symmetry(list->lengthEq),k);
    }
    same=fol_align_conclusion(same,eq_value(term(orbit,maps[i],jvalue),term(orbit,maps[other],kvalue)));
    Theorem at=fol_object_congruence(logic_and_right(row),term(orbit,ctx_lift(maps[i]),context.Bvar0));
    at=fol_align_conclusion(at,eq_value(ox,term(orbit,maps[i],jvalue)));
    Theorem orbitEq=logic_eq_transitive(at,same);
    Theorem reached=rewrite(logic_and_right(point),logic_eq_argument(sets.In,orbitEq,z,true));
    Theorem ringMember=list_index_range(s,words[other],k,logic_weaken(guard,valid[other]),kIn);
    ringMember=fol_align_conclusion(ringMember,set_in(kvalue,ranges[other]));
    law=set_iunion_membership(z,ranges[other],body[other]);
    Theorem indexed=fol_exists_intro(get_thm(law)->f,kvalue,bool_implications_conjoin(ringMember,reached));
    indexed=fol_rewrite_reverse(indexed,law);
    indexed=fol_rewrite_reverse(indexed,proof_congruence(sets.In,proof_refl(z),definitions[other]));
    inclusions[i]=set_subset_intro(bands[i],bands[other],logic_curry(indexed));
  }
  Theorem result=fol_rewrite(bool_implications_conjoin(inclusions[1],inclusions[0]),set_extensionality(bands[1],bands[0]));
  fol_operators_end(&fold,1);
  return result;
}

static Theorem mirror_kernel(const Ring *r,Symbol guard){
  DefinitionState *s=r->s;Symbol kernel=require_map_ring_kernel(s),band=require_map_face_band(s),b=context.Bvar0;
  Theorem given=logic_assume(guard);RingMap v=ring_map(r,logic_and_left(given));MirroredList list=mirror_list(r,guard);
  Theorem sameBand=band_equation(&v,&list,logic_and_right(given));
  Symbol old=term(band,r->map,r->ring),new=term(band,v.reflected,r->mirror);
  Symbol body1=set_select(ctx_lift(v.newD),unary(boolean.Not,set_in(b,ctx_lift(b))));
  Symbol body2=set_select(b,unary(boolean.Not,set_in(b,ctx_lift(ctx_lift(old)))));
  FolOperator operators[]={{require_select(s),2,2},{band,0,2}};FolFold folds[2];
  fol_operators_begin(folds,2,operators);
  Theorem changeBand=fol_object_congruence(sameBand,body1);
  Theorem carrier=logic_eq_transitive(v.newCarrier,logic_eq_symmetry(v.oldCarrier));
  Theorem changeDarts=fol_object_congruence(carrier,body2);
  Symbol middle=set_select(v.newD,unary(boolean.Not,set_in(b,ctx_lift(old))));
  Symbol newSet=set_select(v.newD,unary(boolean.Not,set_in(b,ctx_lift(new))));
  Symbol oldSet=set_select(v.oldD,unary(boolean.Not,set_in(b,ctx_lift(old))));
  changeBand=fol_align_conclusion(changeBand,eq_value(newSet,middle));
  changeDarts=fol_align_conclusion(changeDarts,eq_value(middle,oldSet));
  Theorem left=opened(kernel,v.reflected,r->mirror),right=opened(kernel,r->map,r->ring);
  left=proof_trans(left,fol_equal(get_thm(left)->f,newSet));
  right=proof_trans(right,fol_equal(get_thm(right)->f,oldSet));
  Theorem result=logic_eq_transitive(logic_eq_transitive(truth(guard,eq_introduce(left)),changeBand),changeDarts);
  result=logic_eq_transitive(result,truth(guard,eq_introduce(proof_symm(right))));
  fol_operators_end(folds,2);
  return bool_implications_conjoin(sameBand,result);
}

static Theorem mirror_list_set(DefinitionState *s,const char *name,Symbol a,Symbol b,Symbol g){
  const DefinitionChallenge *t=set_theory_challenge(name);
  Theorem law=proof_equation(require_set_theory_theorem(s,t));
  law=proof_trans(law,opened(definition_require(s,&t->recipe),X,Y));
  return truth(g,proof_template_instantiate(law,a,b));
}

static Theorem mirror_list_last(const Ring *r,Symbol target){
  DefinitionState *s=r->s;
  const char *const deps[]={"ring-mirror-at","ring-mirror-shape","color-reverse-index-last"};
  for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  const char *const lists[]={"list-length-natural","list-last-at-index","to-list-identity"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)mirror_list_set(s,"nat-predecessor",X,Y,boolean.True);
  (void)mirror_list_set(s,"successor-membership",X,Y,boolean.True);
  FolOperator ops[]={{r->at,0,2},{r->reverse,0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},
    {require_list_last_or(s),0,2},{require_map_mirror_ring(s),0,2},{require_map_edge(s),0,1},
    {require_successor(s),0,1},{require_natural(s),0,1},{require_is_list(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,z=boolean.False,n=r->length,i=set_bigunion(n),b=context.Bvar0;
  Theorem positive=set_member_nonempty(n,z,logic_assume(g));
  Theorem natural=truth(g,list_truth(s,"list-length-natural",r->normalized,Y));
  Theorem previous=apply(mirror_list_set(s,"nat-predecessor",n,Y,g),bool_implications_conjoin(natural,positive));
  Theorem iNat=logic_and_left(previous),iSize=logic_and_right(previous);
  Theorem equal=truth(g,four_color_finitary_fact(s,"ring-mirror-shape",r->map,r->ring));
  Theorem size=logic_eq_transitive(logic_and_right(equal),logic_eq_symmetry(iSize));
  Theorem last=apply(truth(g,list_truth(s,"list-last-at-index",pair(r->mirror,i),z)),bool_implications_conjoin(iNat,size));
  Theorem fixed=apply(truth(g,list_truth(s,"to-list-identity",r->mirror,Y)),logic_and_left(equal));
  last=logic_eq_transitive(last,fol_object_congruence(fixed,term(r->at,b,ctx_lift(i))));
  Theorem self=logic_or_intro(truth(g,eq_reflexive(i)),set_in(i,i),true);
  Theorem inside=rewrite(self,logic_eq_symmetry(mirror_list_set(s,"successor-membership",i,i,g)));
  Theorem given=move_member(inside,iSize,i);
  Theorem read=apply(truth(g,four_color_finitary_fact(s,"ring-mirror-at",pair(r->map,r->ring),i)),given);
  Theorem next=apply(truth(g,four_color_finitary_fact(s,"color-reverse-index-last",i,Y)),iNat);
  Theorem index=fol_object_congruence(logic_eq_symmetry(iSize),term(r->reverse,b,ctx_lift(i)));
  Theorem shift=logic_eq_transitive(index,next);
  Symbol atHead=term(r->at,ctx_lift(r->edge),term(r->at,ctx_lift(r->normalized),b));
  Theorem end=fol_object_congruence(shift,atHead);
  Theorem result=logic_eq_transitive(logic_eq_transitive(last,read),end);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}

Theorem four_color_ring_mirror(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool at=!strcmp(name,"ring-mirror-at"),steps=!strcmp(name,"ring-mirror-steps"),
    faceOrbit=!strcmp(name,"ring-mirror-face-orbit");
  bool indexed=at||steps||faceOrbit;
  Ring r={.s=s,.map=indexed?p0(X):X,.ring=indexed?p1(X):Y,
    .at=require_graph_apply(s),.reverse=require_color_reverse_index(s)};
  r.normalized=unary(require_to_list(s),r.ring);
  r.length=unary(require_list_length(s),r.normalized);
  r.edge=unary(require_map_edge(s),r.map);
  r.mirror=term(require_map_mirror_ring(s),r.map,r.ring);
  Symbol j=term(r.reverse,ctx_lift(r.length),context.Bvar0);
  r.body=term(r.at,ctx_lift(r.edge),term(r.at,ctx_lift(r.normalized),j));
  r.graph=fun_graph(s,r.length,r.body);
  Theorem result;
  if(indexed){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=steps?ring_steps(&r,statement.x):faceOrbit?ring_face_orbit(&r,statement.x):
      mirrored_entry(&r,Y,logic_assume(statement.x));
    result=fol_align_conclusion(result,statement.y);
  }else if(!strcmp(name,"ring-mirror-shape"))result=list_shape(&r);
  else if(!strcmp(name,"ring-mirror-last"))result=mirror_list_last(&r,target);
  else if(!strcmp(name,"ring-mirror-node-cycle")||!strcmp(name,"ring-mirror-perimeter")){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=!strcmp(name,"ring-mirror-node-cycle")?mirror_cycle(&r,statement.x):mirror_perimeter(&r,statement.x);
    result=fol_align_conclusion(result,statement.y);
  }
  else if(!strcmp(name,"ring-mirror-simple")||!strcmp(name,"ring-mirror-arities")){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=!strcmp(name,"ring-mirror-simple")?mirror_simple(&r,statement.x):mirror_arities(&r,statement.x);
    result=fol_align_conclusion(result,statement.y);
  }
  else if(!strcmp(name,"ring-mirror-kernel")){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=fol_align_conclusion(mirror_kernel(&r,statement.x),statement.y);
  }
  else if(!strcmp(name,"ring-mirror-quasicubic")){
    ThmBody statement=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
    result=fol_align_conclusion(reflected_quasicubic(&r,statement.x),statement.y);
  }
  else{
    theory_require(!strcmp(name,"ring-mirror-range"),"unknown ring mirror proof");
    result=ring_range(&r);
  }
  return theory_scratch_return(mark,result);
}
