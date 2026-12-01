#include "internal.h"
#include "color-bits.h"
#include "walkup-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/arithmetic.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/masks.h"
#include "definitions/graphs.h"
#include "definitions/four-color/patch.h"
#include "definitions/four-color/replacements.h"
#include "definitions/four-color/snip.h"
#include "definitions/four-color/spoke.h"
#include "definitions/four-color/sew.h"
#include "definitions/four-color/walkup.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/lists/theorems.h"
#include "prover/arithmetic/linear.h"
#include "prover/arithmetic/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"

#include <string.h>

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}

static Theorem truth(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(t));}
static Theorem exact(Symbol g,Theorem t){return truth(g,eq_introduce(t));}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,x,y));
}
static Theorem list(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){return truth(g,list_truth(s,name,x,y));}
static Theorem apply(Theorem law,Theorem premise){
  return logic_apply(law,fol_align_conclusion(premise,view(get_thm(law)->y,boolean.Impl).x));
}
static Theorem chain(Theorem from,Theorem to){
  ThmBody a=view(get_thm(from)->y,equality_axioms.Eq),b=view(get_thm(to)->y,equality_axioms.Eq);
  return logic_eq_transitive(from,fol_align_conclusion(to,eq_value(a.y,b.y)));
}
static Theorem rewrite(Theorem premise,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(premise,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}
static Theorem move_set(Symbol x,Theorem member,Theorem equal){
  return rewrite(member,logic_eq_argument(sets.In,equal,x,true));
}
static Theorem move_point(Symbol a,Theorem member,Theorem equal){
  return rewrite(member,logic_eq_argument(sets.In,equal,a,false));
}

static Theorem graph_body_value(DefinitionState *s,Symbol graph,Symbol i,Theorem bound){
  Symbol g=get_thm(bound)->x,at=require_graph_apply(s);
  ThmBody call=view(graph,require_function_graph(s));
  Theorem read=apply(truth(g,fun_graph_value(s,call.x,call.y,i)),bound);
  Theorem value=chain(read,exact(g,fol_value(i,call.y)));
  return chain(exact(g,opened(at,graph,i)),value);
}

typedef struct {
  DefinitionState *s;
  Symbol m,r,data,darts,rim,region,at,node,inverse,edge,face,predicate;
  Symbol path,cons,last,image,len,normal;
} DiskRegion;

static DiskRegion disk_region(DefinitionState *s,Symbol m,Symbol r){
  Symbol data=pair(m,r),image=require_function_image(s),normal=require_to_list(s),node=unary(require_map_node(s),m);
  return (DiskRegion){.s=s,.m=m,.r=r,.data=data,.darts=unary(require_map_darts(s),m),
    .rim=unary(image,unary(normal,r)),.region=term(require_map_disk_node_region(s),m,r),.at=require_graph_apply(s),
    .node=node,.inverse=unary(require_inverse(s),node),.edge=unary(require_map_edge(s),m),.face=unary(require_map_face(s),m),
    .predicate=term(require_map_disk_link(s),ctx_lift(data),context.Bvar0),.path=require_list_path(s),
    .cons=require_list_cons(s),.last=require_list_last_or(s),.image=image,.len=require_list_length(s),.normal=normal};
}

static Theorem disk_membership(const DiskRegion *v,Symbol x){
  Theorem def=opened(require_map_disk_node_region(v->s),v->m,v->r);
  ThmBody select=view(get_thm(def)->f,require_select(v->s));
  Theorem displayed=proof_congruence(sets.In,proof_refl(x),def);
  Theorem both=set_select_membership(x,select.x,select.y);
  Theorem test=proof_congruence(boolean.And,proof_refl(set_in(x,select.x)),fol_evaluate(x,select.y));
  return proof_trans(proof_trans(displayed,both),test);
}

static Theorem disk_insert(const DiskRegion *v,Symbol x,Symbol witness,Theorem in,Theorem parts){
  Theorem rule=disk_membership(v,x);
  ThmBody member=view(get_thm(rule)->f,boolean.And);
  Theorem path=fol_exists_intro(member.y,witness,parts);
  Theorem combined=bool_implications_conjoin(in,path);
  return fol_rewrite_reverse(fol_align_conclusion(combined,member.out),rule);
}

static Theorem disk_field_bound(const DiskRegion *v,unsigned field,Symbol x,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,op=require_closed_under(s);
  Theorem all=fact(s,"map-closed-carrier",v->m,Y,g);
  all=fol_rewrite(all,opened(require_map_closed(s),v->m,v->darts));
  Theorem fields[]={logic_and_left(all),logic_and_left(logic_and_right(all)),logic_and_right(logic_and_right(all))};
  Symbol graphs[]={v->edge,v->node,v->face};Symbol graph=graphs[field];
  Theorem close=fol_rewrite(fields[field],opened(op,v->darts,graph));
  return apply(fol_all_eliminate(close,x),in);
}

static Theorem disk_inverse_bound(const DiskRegion *v,Symbol x,Theorem valid,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x;
  Theorem e=disk_field_bound(v,0,x,in),f=disk_field_bound(v,2,term(v->at,v->edge,x),e);
  Theorem inv=apply(fact(s,"map-node-inverse-normalized",v->m,x,g),bool_implications_conjoin(valid,in));
  return move_point(v->darts,f,logic_eq_symmetry(inv));
}

static Theorem disk_false(Theorem impossible,Symbol goal){
  Symbol g=get_thm(impossible)->x;
  Theorem no=truth(g,proof_symm(bool_evaluate(neg(boolean.False))));
  return logic_contradiction(fol_align_conclusion(impossible,boolean.False),no,goal);
}

static Theorem empty_path(DefinitionState *s,Symbol predicate,Symbol g){
  Symbol z=boolean.False;
  Theorem definition=opened(require_list_path(s),z,predicate);
  Symbol all=get_thm(definition)->f,i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x);
  Theorem first=logic_and_left(logic_and_right(logic_assume(local)));
  first=move_set(i,first,exact(local,list_equation(s,"list-length-empty",X,Y)));
  Theorem bad=fol_rewrite(first,set_empty(i));
  Theorem vacuous=fol_all_intro(all,logic_curry(disk_false(bad,row.y)));
  return fol_rewrite_reverse(vacuous,definition);
}

Theorem four_color_single_list_path(DefinitionState *s,Symbol predicate,Symbol x,Symbol g){
  Symbol z=boolean.False;
  Theorem law=list(s,"list-path-cons",pair(x,z),predicate,g);
  ThmBody endpoints=view(get_thm(law)->y,equality_axioms.Eq);
  ThmBody fields=view(endpoints.y,boolean.And),row=view(fields.y,boolean.Impl);
  Symbol local=both(g,row.x),len=unary(require_list_length(s),z);
  Theorem empty=exact(local,list_equation(s,"list-length-empty",X,Y));
  Theorem same=fol_object_congruence(empty,eq_value(context.Bvar0,z));
  Theorem reduce=chain(same,exact(local,proof_equation_symm(eq_reflexive(z))));
  reduce=fol_align_conclusion(reduce,eq_value(eq_value(len,z),boolean.True));
  Theorem no=logic_and_right(logic_assume(local));
  Theorem falseCase=rewrite(no,fol_object_congruence(reduce,neg(context.Bvar0)));
  falseCase=fol_rewrite(falseCase,bool_evaluate(neg(boolean.True)));
  Theorem vacuous=logic_curry(disk_false(falseCase,row.y));
  Theorem forms=bool_implications_conjoin(empty_path(s,predicate,g),vacuous);
  return rewrite(forms,logic_eq_symmetry(law));
}

Theorem four_color_empty_list_image(DefinitionState *s,Symbol g){
  Symbol zero=boolean.False,image=require_function_image(s),normal=require_to_list(s);
  Theorem typed=list(s,"list-empty",X,Y,g);
  Theorem normalized=apply(list(s,"to-list-identity",zero,Y,g),typed);
  Theorem body=opened(image,zero,zero);
  ThmBody form=view(get_thm(body)->f,sets.Image);
  Theorem image0=proof_trans(body,set_image_empty(form.y));
  Theorem result=chain(fol_object_congruence(normalized,unary(image,context.Bvar0)),exact(g,image0));
  return fol_align_conclusion(result,eq_value(unary(image,unary(normal,zero)),zero));
}

static Theorem disk_seed(const DiskRegion *v,Symbol z,Theorem valid,Theorem rim,Theorem darts){
  DefinitionState *s=v->s;Symbol g=get_thm(valid)->x,zero=boolean.False,x=term(v->at,v->inverse,z);
  Theorem bound=disk_inverse_bound(v,z,valid,darts);
  Theorem read=exact(g,list_cons_image(s,x,zero));
  Theorem none=four_color_empty_list_image(s,g);
  Symbol single=set_singleton(x),b=context.Bvar0;
  Theorem reduce=fol_object_congruence(none,set_union2(ctx_lift(single),b));
  Theorem only=chain(chain(read,reduce),exact(g,set_union_empty_right(single)));
  Theorem sub=set_singleton_subset_member(x,v->darts);
  Theorem inside=bool_implication_transitive(fol_align_conclusion(bound,get_thm(sub)->x),sub);
  Theorem image=fol_object_congruence(logic_eq_symmetry(only),set_subset(b,ctx_lift(v->darts)));
  Theorem cover=rewrite(inside,image);
  Theorem path=four_color_single_list_path(s,v->predicate,x,g);
  Theorem last=chain(list(s,"list-last-or-cons",pair(x,zero),zero,g),list(s,"list-last-or-empty",x,Y,g));
  Theorem parts=bool_implications_conjoin(rim,bool_implications_conjoin(cover,bool_implications_conjoin(path,last)));
  return disk_insert(v,x,pair(z,zero),bound,parts);
}

static Theorem disk_extend(const DiskRegion *v,Symbol x,Symbol y,Theorem reach,Theorem inside,Theorem link){
  DefinitionState *s=v->s;
  Symbol g=get_thm(reach)->x,z=boolean.False,b=context.Bvar0,snoc=require_list_snoc(s);
  Theorem membership=fol_rewrite(reach,disk_membership(v,x));
  Theorem exists=logic_and_right(membership),facts=fol_exists_eliminate(exists);
  Symbol witness=fol_witness(get_thm(exists)->y,true),root=p0(witness),tail=p1(witness),start=term(v->at,v->inverse,root);
  Symbol w=term(v->cons,start,tail),nextTail=term(snoc,tail,y);
  Theorem data=logic_and_right(facts),oldInfo=logic_and_right(data);
  Theorem oldPath=logic_and_left(oldInfo),oldLast=logic_and_right(oldInfo);
  Theorem move=fol_object_congruence(logic_eq_symmetry(oldLast),term(require_map_disk_link(s),ctx_lift(v->data),pair(b,ctx_lift(y))));
  Theorem newLink=rewrite(link,move);
  Theorem pathRule=list(s,"list-path-snoc",pair(w,y),v->predicate,g);
  ThmBody before=view(view(get_thm(pathRule)->y,boolean.Impl).x,boolean.And);
  Symbol condition=view(before.y,boolean.Impl).x,h=both(g,condition);
  ThmBody want=view(before.y,boolean.Impl);
  Symbol endpoints=pair(term(v->last,w,z),y);
  Theorem evaluate=ite_round_definition(ctx_let(endpoints,v->predicate));
  Theorem value=fol_evaluate(endpoints,v->predicate);
  evaluate=proof_trans(proof_trans(evaluate,fol_equal(get_thm(evaluate)->f,get_thm(value)->out)),value);
  Theorem first=fol_rewrite_reverse(fol_align_conclusion(newLink,get_thm(evaluate)->f),evaluate);
  Theorem append=logic_curry(fol_align_conclusion(logic_weaken(h,first),want.y));
  Theorem path=apply(pathRule,bool_implications_conjoin(oldPath,append));
  Theorem snocCons=list(s,"list-snoc-cons",pair(start,tail),y,g);
  Theorem changed=fol_object_congruence(snocCons,term(v->path,b,ctx_comp(v->predicate,ctx_keep(context.Tail))));
  Theorem outPath=rewrite(path,changed);

  Theorem normal=apply(list(s,"to-list-identity",w,Y,g),list(s,"list-cons-valid",start,tail,g));
  Theorem range=fol_object_congruence(normal,unary(v->image,b));
  Theorem extend=list(s,"list-snoc-image",w,y,g);
  Symbol single=set_singleton(y),oldImage=unary(v->image,w);
  Theorem image=chain(extend,fol_object_congruence(range,set_union2(b,ctx_lift(single))));
  Theorem sub=set_singleton_subset_member(y,v->darts);
  Theorem singleSubset=bool_implication_transitive(fol_align_conclusion(inside,get_thm(sub)->x),sub);
  Theorem other=set_union_subset(oldImage,single,v->darts);
  Theorem subsets=bool_implications_conjoin(logic_and_left(data),singleSubset);
  Theorem all=bool_implication_transitive(fol_align_conclusion(subsets,get_thm(other)->x),other);
  Theorem rebuilt=chain(logic_eq_symmetry(fol_object_congruence(snocCons,unary(v->image,b))),image);
  Theorem cover=rewrite(all,fol_object_congruence(logic_eq_symmetry(rebuilt),set_subset(b,ctx_lift(v->darts))));
  Theorem last=logic_and_right(list(s,"list-snoc-prefix",w,pair(y,z),g));
  last=chain(fol_object_congruence(logic_eq_symmetry(snocCons),term(v->last,b,z)),last);
  Theorem parts=bool_implications_conjoin(logic_and_left(facts),bool_implications_conjoin(cover,bool_implications_conjoin(outPath,last)));
  return disk_insert(v,y,pair(root,nextTail),inside,parts);
}

#include "snip-node-closure.inc"
#include "orbit-simple-path.inc"
#include "orbit-simple-cycle.inc"
#include "orbit-path-step.inc"
#include "orbit-path-backward.inc"
#include "orbit-approach.inc"
#include "snip-contour-step.inc"
#include "snip-ring-faces.inc"
#include "snip-contour-segment.inc"
#include "snip-contour-forward.inc"
#include "snip-ring-successor.inc"
#include "snip-ring-orbit.inc"
#include "snip-contour-cover.inc"
#include "snip-contour-cycle.inc"
#include "snip-contour-interval.inc"
#include "snip-disk-face.inc"
#include "snip-contour-exterior.inc"
#include "snip-no-crossing.inc"
#include "snip-exterior-face.inc"
#include "snip-ring-contact.inc"
#include "snip-edge-contact.inc"
#include "snip-jordan-return.inc"
#include "snip-map-construction.inc"
#include "snip-permutation-blocks.inc"
#include "snip-carriers.inc"
#include "snip-cut-maps.inc"
#include "snip-disk-geometry.inc"
#include "snip-disk-orbits.inc"
#include "snip-remainder-perimeter.inc"
#include "snip-perimeter-complement.inc"
#include "snip-patch.inc"
#include "snip-remainder-faces.inc"
#include "snip-remainder-return.inc"
#include "orbit-return.inc"
#include "snip-remainder-orbits.inc"
#include "snip-disk-face-hit.inc"
#include "snip-disk-face-exact.inc"
#include "orbit-family-projection.inc"
#include "snip-ring-face-count.inc"
#include "snip-face-accounting.inc"
#include "orbit-closed-agreement.inc"
#include "orbit-block-count.inc"
#include "snip-field-accounting.inc"
#include "snip-remainder-plain.inc"
#include "snip-boundary-orbits.inc"
#include "closed-edge-node.inc"
#include "connected-component.inc"
#include "snip-side-components.inc"
#include "snip-complement-component.inc"
#include "snip-planarity.inc"
#include "sew-planarity.inc"
#include "snip-reverse-rlink.inc"
#include "snip-proper-ring.inc"
#include "snip-reverse-cut.inc"
#include "snip-strict-faces.inc"
#include "snip-nontrivial.inc"
#include "snip-remainder-face-count.inc"
#include "orbit-uniform-count.inc"
#include "perimeter-euler.inc"
#include "perimeter-node-count.inc"
#include "quasicubic-euler.inc"
#include "snip-remainder-size.inc"
#include "snip-reverse-boundary.inc"
#include "coloring-face-orbit.inc"
#include "snip-reverse-carrier.inc"
#include "snip-reverse-representative.inc"
#include "snip-reverse-faces.inc"
#include "snip-reverse-coloring.inc"
#include "snip-reverse-cotrace.inc"
#include "snip-reverse-trace-family.inc"
#include "snip-remainder-quasicubic.inc"
#include "snip-disk-properties.inc"
#include "snip-kempe.inc"
#include "snip-replacement.inc"
#include "snip-birkhoff.inc"
#include "snip-chord-region.inc"
#include "snip-chord-partition.inc"
#include "snip-chord-faces.inc"
#include "snip-chord-witness.inc"
#include "snip-chord-cut.inc"
#include "snip-rim-views.inc"
#include "snip-birkhoff-full.inc"
#include "snip-small-faces.inc"
#include "snip-double-dart.inc"
#include "sew-boundaries.inc"
#include "sew-injections.inc"
#include "sew-carriers.inc"
#include "sew-fields.inc"
#include "sew-patch.inc"
#include "orbit-transport-image.inc"
#include "snip-region-least.inc"
#include "snip-nesting.inc"
#include "snip-kernel-side.inc"
#include "snip-rim-invariance.inc"
#include "snip-rlink-side.inc"
#include "snip-arc-outside.inc"
#include "snip-root-last.inc"
#include "snip-short-side.inc"
#include "snip-small-strict.inc"
#include "snip-pentagon.inc"

Theorem four_color_snip_region(DefinitionState *s,const char *name,Symbol target){
  if(!strcmp(name,"map-snip-nontrivial-sides"))return snip_nontrivial_sides_theorem(s,target);
  if(!strcmp(name,"map-snip-short-ring-small-side"))return snip_short_side_theorem(s,target);
  if(!strcmp(name,"map-disk-strict-face-small-count"))return snip_small_strict_theorem(s,target);
  if(!strcmp(name,"map-snip-pentagon-spoke-cycle"))return snip_pentagon_spoke_theorem(s,target);
  if(!strcmp(name,"map-perimeter-complement-valid"))return snip_perimeter_complement(s,target,0);
  if(!strcmp(name,"map-perimeter-complement-rim"))return snip_perimeter_complement(s,target,1);
  if(!strcmp(name,"map-perimeter-complement-carrier"))return snip_perimeter_complement(s,target,2);
  if(!strcmp(name,"map-perimeter-complement-component"))return perimeter_complement_component(s,target);
  if(!strcmp(name,"map-disk-node-least"))return disk_node_least_theorem(s,target);
  if(!strcmp(name,"map-disk-node-nesting"))return snip_nesting_theorem(s,target);
  if(!strcmp(name,"map-disk-node-kernel-side"))return snip_kernel_side_theorem(s,target);
  if(!strcmp(name,"map-disk-node-rim-invariance"))return snip_same_rim_theorem(s,target);
  if(!strcmp(name,"map-disk-rlink-side"))return snip_rlink_side_theorem(s,target);
  if(!strcmp(name,"map-disk-rlink-arc-outside"))return snip_arc_side_theorem(s,target,true);
  if(!strcmp(name,"map-disk-rlink-arc-inside"))return snip_arc_side_theorem(s,target,false);
  if(!strcmp(name,"map-rlink-ring-root-at-last"))return snip_root_last_theorem(s,target);
  if(!strcmp(name,"map-sew-carrier-partitions"))return sew_carrier_theorem(s,target);
  if(!strcmp(name,"map-sew-patch-valid"))return sew_patch_theorem(s,target);
  if(!strcmp(name,"map-sew-field-laws"))return sew_fields_theorem(s,target);
  if(!strcmp(name,"map-sew-injections"))return sew_injections_theorem(s,target);
  if(!strcmp(name,"map-sew-disk-boundary")||!strcmp(name,"map-sew-remainder-boundary"))return sew_boundary_theorem(s,name,target);
  if(!strcmp(name,"map-from-edge-node"))return snip_from_edge_node(s,target);
  if(!strcmp(name,"map-snip-carrier-partitions"))return snip_carrier_partitions(s,target);
  if(!strcmp(name,"map-snip-disk-valid")||!strcmp(name,"map-snip-remainder-valid"))return snip_cut_valid(s,name,target);
  if(!strcmp(name,"map-snip-disk-face-transport"))return snip_disk_face_geometry(s,target);
  if(!strcmp(name,"map-snip-disk-face-orbit")||!strcmp(name,"map-snip-disk-edge-cycle"))return snip_disk_orbits(s,name,target);
  if(!strcmp(name,"map-snip-remainder-perimeter"))return snip_remainder_perimeter(s,target);
  if(!strcmp(name,"map-snip-patch-valid"))return snip_patch_valid(s,target);
  if(!strcmp(name,"map-snip-remainder-face-value"))return snip_remainder_faces(s,target);
  if(!strcmp(name,"map-snip-remainder-first-return"))return snip_remainder_first_return(s,target);
  if(!strcmp(name,"orbit-image-transport"))return orbit_image_transport_theorem(s,target);
  if(!strcmp(name,"orbit-uniform-count"))return uniform_orbit_count_theorem(s,target);
  if(!strcmp(name,"orbit-first-return"))return orbit_first_return_theorem(s,target);
  if(!strcmp(name,"map-snip-remainder-face-orbit"))return snip_remainder_orbit_theorem(s,target);
  if(!strcmp(name,"map-snip-disk-face-ring-hit"))return snip_disk_ring_hit_theorem(s,target);
  if(!strcmp(name,"map-snip-disk-face-exact"))return snip_disk_face_exact_theorem(s,target);
  if(!strcmp(name,"orbit-projected-family-count"))return orbit_family_projection_theorem(s,target);
  if(!strcmp(name,"map-rlink-ring-face-count"))return snip_ring_face_count_theorem(s,target);
  if(!strcmp(name,"map-snip-face-count"))return snip_face_count_theorem(s,target);
  if(!strcmp(name,"orbit-closed-agreement"))return orbit_closed_agreement_theorem(s,target);
  if(!strcmp(name,"orbit-closed-block-count"))return orbit_block_count_theorem(s,target);
  if(!strcmp(name,"map-snip-edge-node-count"))return snip_field_count_theorem(s,target);
  if(!strcmp(name,"map-snip-boundary-orbits"))return snip_boundary_orbits_theorem(s,target);
  if(!strcmp(name,"map-closed-edge-node"))return map_closed_edge_node_theorem(s,target);
  if(!strcmp(name,"map-connected-component"))return map_connected_component_theorem(s,target);
  if(!strcmp(name,"map-connected-from-singleton"))return map_connected_from_singleton_theorem(s,target);
  if(!strcmp(name,"map-snip-disk-component")||!strcmp(name,"map-snip-remainder-component"))return snip_side_component_theorem(s,name,target);
  if(!strcmp(name,"patch-planar-from-sides"))return sew_planarity_theorem(s,target,true);
  if(!strcmp(name,"patch-planar-sides"))return sew_planarity_theorem(s,target,false);
  if(!strcmp(name,"map-snip-planarity"))return snip_planarity_theorem(s,target);
  if(!strcmp(name,"map-rlink-ring-reverse"))return snip_reverse_rlink_theorem(s,target);
  if(!strcmp(name,"map-rlink-ring-next-face")||!strcmp(name,"map-rlink-ring-edge-pair"))return snip_proper_ring_theorem(s,name,target);
  if(!strcmp(name,"map-rlink-ring-proper-unpaired"))return snip_unpaired_ring_theorem(s,target);
  if(!strcmp(name,"map-rlink-ring-proper-rim-length"))return snip_proper_rim_length_theorem(s,target);
  if(!strcmp(name,"map-disk-rim-invariance"))return snip_rim_views_theorem(s,target);
  if(!strcmp(name,"map-snip-reverse-cut"))return snip_reverse_cut_theorem(s,target);
  if(!strcmp(name,"map-rlink-ring-reverse-band")||!strcmp(name,"map-snip-reverse-strict-faces"))
    return snip_strict_faces_theorem(s,target,!strcmp(name,"map-rlink-ring-reverse-band"));
  if(!strcmp(name,"map-snip-reverse-nontrivial"))return snip_reverse_nontrivial_theorem(s,target);
  if(!strcmp(name,"map-snip-nontrivial-proper")||!strcmp(name,"map-rlink-ring-two-positions"))
    return snip_nontrivial_theorem(s,target,!strcmp(name,"map-rlink-ring-two-positions"));
  if(!strcmp(name,"map-snip-remainder-strict-face-count"))return snip_rem_strict_face_count_theorem(s,target);
  if(!strcmp(name,"map-plain-edge-count"))return snip_plain_edge_count_theorem(s,target);
  if(!strcmp(name,"map-perimeter-node-count"))return snip_perimeter_node_count_theorem(s,target);
  if(!strcmp(name,"map-quasicubic-euler"))return snip_quasicubic_euler_theorem(s,target);
  if(!strcmp(name,"map-snip-remainder-dart-count"))return snip_remainder_dart_count_theorem(s,target);
  if(!strcmp(name,"map-snip-remainder-lower-bound"))return snip_remainder_lower_bound_theorem(s,target);
  if(!strcmp(name,"map-snip-replacement-colorable"))return snip_replacement_colorable_theorem(s,target);
  if(!strcmp(name,"map-snip-replacement-trace-hit"))return snip_replacement_trace_hit_theorem(s,target);
  if(!strcmp(name,"map-snip-edge-region"))return snip_chord_edge_region_theorem(s,target);
  if(!strcmp(name,"map-snip-chord-region-partition"))return snip_chord_partition_theorem(s,target);
  if(!strcmp(name,"map-snip-chord-cut"))return snip_chord_cut_theorem(s,target,false,false);
  if(!strcmp(name,"map-snip-chord-cut-strict"))return snip_chord_cut_theorem(s,target,true,false);
  if(!strcmp(name,"map-snip-chord-cut-bands"))return snip_chord_cut_theorem(s,target,false,true);
  if(!strcmp(name,"map-snip-chord-band-contained")||!strcmp(name,"map-snip-chord-face-transfer")||
     !strcmp(name,"map-snip-strict-points-nontrivial"))
    return snip_chord_faces_theorem(s,target,name);
  if(!strcmp(name,"map-snip-chord-witness"))return snip_chord_witness_theorem(s,target);
  if(!strcmp(name,"map-rlink-ring-from-face-match"))return snip_rlink_face_match_theorem(s,target);
  if(!strcmp(name,"map-edge-face-distinct")||!strcmp(name,"map-minimal-node-third-face"))
    return small_node_face_theorem(s,target,!strcmp(name,"map-minimal-node-third-face"));
  if(!strcmp(name,"map-double-dart"))return snip_double_dart_theorem(s,target);
  if(!strcmp(name,"map-snip-birkhoff-four")||!strcmp(name,"map-snip-birkhoff-five"))
    return snip_birkhoff_full_theorem(s,target,!strcmp(name,"map-snip-birkhoff-four")?4:5);
  if(!strcmp(name,"map-snip-opposite-trace-glue")||!strncmp(name,"map-snip-birkhoff-",18))
    return snip_birkhoff_theorem(s,target,name);
  if(!strcmp(name,"map-snip-reverse-boundary"))return snip_reverse_boundary_theorem(s,target);
  if(!strcmp(name,"map-coloring-face-orbit")||!strcmp(name,"map-contract-coloring-face-orbit"))
    return map_coloring_face_orbit_theorem(s,target,!strcmp(name,"map-contract-coloring-face-orbit"));
  if(!strcmp(name,"map-snip-reverse-carrier"))return snip_reverse_carrier_theorem(s,target);
  if(!strcmp(name,"map-snip-reverse-representative")||!strcmp(name,"map-snip-reverse-pull-edge"))return snip_reverse_rep_theorem(s,name,target);
  if(!strcmp(name,"map-snip-reverse-face-pull"))return snip_reverse_face_pull_theorem(s,target);
  if(!strcmp(name,"map-snip-reverse-extend-coloring")||!strcmp(name,"map-snip-reverse-restrict-coloring"))return snip_reverse_color_theorem(s,name,target);
  if(!strcmp(name,"map-snip-reverse-cotrace"))return snip_reverse_cotrace_theorem(s,target);
  if(!strcmp(name,"map-snip-reverse-trace-family"))return snip_reverse_trace_family_theorem(s,target);
  if(!strcmp(name,"map-snip-remainder-node-orbit")||!strcmp(name,"map-snip-remainder-quasicubic"))return snip_remainder_degree_theorem(s,name,target);
  if(!strcmp(name,"map-snip-disk-kempe-closed")||!strcmp(name,"map-snip-remainder-kempe-closed"))return snip_kempe_theorem(s,name,target);
  if(!strcmp(name,"map-snip-remainder-plain"))return snip_remainder_plain_theorem(s,target);
  if(!strcmp(name,"map-snip-disk-precubic")||!strcmp(name,"map-snip-disk-plain-off-seam"))
    return snip_disk_property_theorem(s,target,!strcmp(name,"map-snip-disk-precubic"));
  if(!strcmp(name,"permutation-restrict-closed")||!strcmp(name,"permutation-disjoint-union"))return snip_permutation_blocks(s,name,target);
  if(!strcmp(name,"orbit-simple-path"))return orbit_simple_path(s,target);
  if(!strcmp(name,"orbit-simple-path-in-orbit"))return orbit_path_in_orbit(s,target);
  if(!strcmp(name,"orbit-simple-cycle-range"))return orbit_simple_cycle_range(s,target);
  if(!strcmp(name,"orbit-simple-path-step"))return orbit_path_step(s,target);
  if(!strcmp(name,"orbit-simple-path-predecessor"))return orbit_path_predecessor(s,target);
  if(!strcmp(name,"orbit-simple-path-backward"))return orbit_path_backward(s,target);
  if(!strcmp(name,"orbit-simple-path-approach"))return orbit_approach(s,target);
  if(!strcmp(name,"map-disk-contour-values"))return disk_contour_values(s,target);
  if(!strcmp(name,"map-disk-contour-segment"))return disk_contour_segment(s,target);
  if(!strcmp(name,"map-disk-contour-ring-forward"))return disk_contour_ring_forward(s,target,false);
  if(!strcmp(name,"map-disk-contour-seed-forward"))return disk_contour_ring_forward(s,target,true);
  if(!strcmp(name,"map-disk-contour-ring-cover"))return contour_cover(s,target);
  if(!strcmp(name,"map-disk-contour-cycle"))return disk_contour_cycle(s,target);
  if(!strcmp(name,"map-disk-contour-face-interval"))return disk_contour_face_interval(s,target);
  if(!strncmp(name,"map-disk-face-",14))return snip_disk_face(s,name,target);
  if(!strcmp(name,"map-contour-exterior-face-return"))return snip_exterior_face_return(s,target);
  if(!strncmp(name,"map-contour-exterior-",21))return snip_contour_exterior(s,name,target);
  if(!strcmp(name,"map-disk-contour-node-exit"))return disk_node_contour_exit(s,target);
  if(!strcmp(name,"map-disk-edge-ring-contact"))return snip_ring_contact(s,target);
  if(!strcmp(name,"map-disk-edge-contact"))return snip_edge_contact(s,target);
  if(!strcmp(name,"map-disk-contour-return-impossible")||!strcmp(name,"map-disk-edge-closed"))return snip_jordan_return(s,name,target);
  if(!strcmp(name,"map-rlink-ring-successor"))return rlink_ring_successor(s,target,false);
  if(!strcmp(name,"ring-list-cyclic-successor"))return rlink_ring_successor(s,target,true);
  if(!strcmp(name,"map-rlink-ring-successor-orbit"))return rlink_successor_orbit(s,target);
  if(!strncmp(name,"map-rlink-ring-face-",20))return ring_faces_theorem(s,name,target,false);
  if(!strncmp(name,"map-simple-node-ring-face-",26))return ring_faces_theorem(s,name,target,true);
  if(!strcmp(name,"map-simple-node-ring-orbit"))return snip_node_ring_orbit_theorem(s,target);
  ScratchMark mark=theory_scratch_mark();
  bool seed=!strcmp(name,"map-disk-seed");
  bool close=!strcmp(name,"map-disk-node-closed");
  if(close){
    const char *const laws[]={"map-disk-seed","map-disk-step","map-permutations","map-closed-carrier",
      "map-node-inverse-normalized","map-rotation-products","permutation-inverse","permutation-closed-inverse"};
    for(unsigned k=0;k<sizeof(laws)/sizeof(*laws);++k)(void)four_color_finitary_fact(s,laws[k],X,Y);
    (void)fun_inverse_involution(X);
  }else if(seed){
    const char *const lists[]={"list-empty","list-length-empty","to-list-identity","list-path-cons","list-last-or-cons","list-last-or-empty"};
    for(unsigned k=0;k<sizeof(lists)/sizeof(*lists);++k)(void)list_truth(s,lists[k],X,Y);
    (void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
    (void)four_color_finitary_fact(s,"map-node-inverse-normalized",X,Y);
    (void)list_cons_image(s,X,Y);
  }else{
    const char *const lists[]={"to-list-identity","list-cons-valid","list-path-snoc","list-snoc-cons","list-snoc-image","list-snoc-prefix"};
    for(unsigned k=0;k<sizeof(lists)/sizeof(*lists);++k)(void)list_truth(s,lists[k],X,Y);
  }
  FolOperator ops[]={{require_map_disk_node_region(s),0,2},{require_map_disk_link(s),0,2},
    {require_map_clink(s),0,2},{require_is_finite_map(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_inverse(s),0,1},
    {require_graph_apply(s),0,2},{require_is_list(s),0,1},{require_to_list(s),0,1},{require_list_length(s),0,1},
    {require_list_cons(s),0,2},{require_list_last_or(s),0,2},{require_list_snoc(s),0,2},
    {require_list_path(s),2,2},{require_function_image(s),0,1},{require_select(s),2,2},
    {require_closed_under(s),0,2},{require_map_closed(s),0,2},{sets.Image,2,2},
    {require_permutation_on(s),0,2},{require_injective_function(s),0,1},{require_function(s),0,1},{require_finite(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem assumptions=logic_assume(law.x),rest=logic_and_right(assumptions),result;
  DiskRegion v=disk_region(s,p0(X),p1(X));
  if(close)result=disk_node_closure(&v,assumptions);
  else if(seed)result=disk_seed(&v,Y,logic_and_left(assumptions),logic_and_left(rest),logic_and_right(rest));
  else result=disk_extend(&v,p0(Y),p1(Y),logic_and_left(assumptions),logic_and_left(rest),logic_and_right(rest));
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
