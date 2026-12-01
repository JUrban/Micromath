#include "patch-proof.h"
#include "color-bits.h"
#include "definitions/auxiliary.h"
#include "definitions/cardinals.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/patch.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/sets/graphs.h"
#include <string.h>

typedef struct {
  Patch patch;
  PatchSide side[2];
  Symbol at,clamp,k,restricted[2];
  Theorem coloring;
} Restriction;

static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol neg(Symbol a){return unary(boolean.Not,a);}

static Theorem truth(Symbol g,Theorem eq){return logic_from_truth(g,proof_equation(eq));}

static Theorem apply(Theorem implication,Theorem premise){
  return logic_apply(implication,fol_align_conclusion(premise,view(get_thm(implication)->y,boolean.Impl).x));
}

static Theorem compose(Theorem premise,Theorem law){
  return bool_implication_transitive(fol_align_conclusion(premise,get_thm(law)->x),law);
}

static Theorem rewrite(Theorem premise,Theorem equality){
  return logic_eq_rewrite(fol_align_conclusion(premise,view(get_thm(equality)->y,equality_axioms.Eq).x),equality);
}

static Theorem chain(Theorem a,Theorem b){
  ThmBody left=view(get_thm(a)->y,equality_axioms.Eq),right=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(left.y,right.y)));
}

static Theorem negate_eq(Theorem equation){return logic_eq_congruence(boolean.Not,equation,equation);}

static Symbol color(const Restriction *r,Symbol graph,Symbol x){
  return unary(r->clamp,term(r->at,graph,x));
}

static Symbol image(const Restriction *r,unsigned side,Symbol x){
  return term(r->at,r->side[side].graph,x);
}

static Symbol pulled(const Restriction *r,unsigned side,Symbol x){return color(r,r->k,image(r,side,x));}

static Symbol value_body(const Restriction *r,unsigned side){
  return color(r,ctx_lift(r->k),term(r->at,ctx_lift(r->side[side].graph),context.Bvar0));
}

static Theorem moved_color(const Restriction *r,Symbol a,Symbol b,Theorem equal){
  Theorem result=fol_object_congruence(equal,color(r,ctx_lift(r->k),context.Bvar0));
  return fol_align_conclusion(result,eq_value(color(r,r->k,a),color(r,r->k,b)));
}

static Restriction restriction(DefinitionState *s,Symbol k,Theorem valid){
  Restriction r={.patch=four_color_patch_data(s,valid),.at=require_graph_apply(s),
    .clamp=require_to_four_color(s),.k=k};
  for(unsigned i=0;i<2;++i){
    r.side[i]=four_color_patch_side(&r.patch,i);
    Symbol op=four_color_patch_require(s,i?PATCH_RESTRICT_REMAINDER:PATCH_RESTRICT_DISK);
    r.restricted[i]=term(op,X,k);
  }
  return r;
}

static Theorem restricted_value(const Restriction *r,unsigned side,Symbol x,Theorem member){
  DefinitionState *s=r->patch.s;Symbol g=get_thm(member)->x,point=image(r,side,x),at=r->at;
  Symbol op=four_color_patch_require(s,side?PATCH_RESTRICT_REMAINDER:PATCH_RESTRICT_DISK);
  Symbol body=value_body(r,side),graph=fun_graph(s,r->side[side].carrier,body),value=pulled(r,side,x);
  Theorem definition=opened(op,X,r->k);
  definition=proof_trans(definition,fol_equal(get_thm(definition)->f,graph));
  Theorem read=compose(member,fun_graph_value(s,r->side[side].carrier,body,x));
  FolFold raw;fol_unfold_begin(&raw,at);
  read=fol_align_conclusion(read,eq_value(term(at,graph,x),value));
  fol_fold_end(&raw);
  Theorem lookup=truth(g,eq_introduce(proof_congruence(at,definition,proof_refl(x))));
  read=chain(lookup,read);
  Theorem clamped=fol_object_congruence(read,unary(r->clamp,context.Bvar0));
  Theorem memberColor=truth(g,four_color_member(s,term(at,r->k,point)));
  Theorem fixed=compose(memberColor,four_color_normalization_identity(r->clamp,value));
  return chain(clamped,fixed);
}

static Theorem ambient_colors(const Restriction *r,Symbol a,Theorem member){
  const Patch *p=&r->patch;Symbol g=get_thm(member)->x,col=require_map_coloring(p->s);
  Theorem given=fol_rewrite(logic_weaken(g,r->coloring),opened(col,p->ambientMap,r->k));
  return apply(fol_all_eliminate(given,a),member);
}

static Theorem pulled_face_off(const Restriction *r,unsigned side,Symbol x,Theorem typed,Theorem outside){
  const Patch *p=&r->patch;DefinitionState *s=p->s;Symbol at=r->at,hx=image(r,side,x);
  Symbol f=unary(require_map_face(s),r->side[side].map),a=unary(require_map_face(s),p->ambientMap);
  const char *name=side?"patch-remainder-face-off-boundary":"patch-disk-face-off-boundary";
  Theorem law=four_color_patch_fact(p,name,x,bool_implications_conjoin(typed,outside));
  Symbol source=image(r,side,term(at,f,x)),dest=term(at,a,hx);
  Theorem point=four_color_patch_into_ambient(p,&r->side[side],side,x,typed);
  Theorem colors=ambient_colors(r,hx,point);
  return chain(moved_color(r,source,dest,law),logic_and_left(colors));
}

static Theorem set_contents(Symbol orbit,Symbol body,Symbol x){
  Theorem eq=set_select_membership(x,orbit,body);
  Theorem pred=fol_evaluate(x,body);
  return proof_trans(eq,proof_congruence(boolean.And,proof_refl(set_in(x,orbit)),pred));
}

static Theorem subset_use(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem law=apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset));
  return apply(law,member);
}

static Theorem orbit_fact(const Restriction *r,const char *name,Symbol x,Symbol y,Theorem premise){
  Symbol g=get_thm(premise)->x;
  return apply(truth(g,four_color_finitary_fact(r->patch.s,name,x,y)),premise);
}

/* On the orbit of a boundary dart x, a point with a different color is
 * off the boundary, so its forward face step keeps the different color. */
static Theorem different_dart_off_ring(const Restriction *r,Symbol x,Symbol z,Theorem xRing,
                                     Theorem zOrbit,Theorem different){
  const Patch *p=&r->patch;DefinitionState *s=p->s;Symbol g=get_thm(different)->x;
  Symbol zRing=set_in(z,r->side[0].range),bad=both(g,zRing),good=both(g,neg(zRing));
  Symbol oldOrbit=require_map_face_orbit(s),disk=r->side[0].map;
  Theorem named=proof_congruence(sets.In,proof_refl(z),opened(oldOrbit,disk,x));
  Theorem in=fol_rewrite_reverse(logic_weaken(bad,zOrbit),named);
  Theorem inputs=bool_implications_conjoin(logic_weaken(bad,xRing),
    bool_implications_conjoin(logic_and_right(logic_assume(bad)),in));
  Theorem same=four_color_patch_fact(p,"patch-disk-face-simple",pair(x,z),inputs);
  Theorem equal=fol_object_congruence(logic_eq_symmetry(same),value_body(r,0));
  equal=fol_align_conclusion(equal,eq_value(pulled(r,0,z),pulled(r,0,x)));
  Theorem denial=fol_align_conclusion(logic_weaken(bad,different),neg(get_thm(equal)->y));
  Theorem first=logic_contradiction(equal,denial,neg(zRing));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(zRing))),first,logic_extract(good,neg(zRing)));
}

static Theorem disk_face_at_boundary(const Restriction *r,Symbol x,Theorem typed,Theorem xRing){
  const Patch *p=&r->patch;DefinitionState *s=p->s;Symbol guard=get_thm(xRing)->x;
  Symbol m=r->side[0].map,d=r->side[0].carrier,f=unary(require_map_face(s),m),
    orbit=require_finite_orbit(s),desc=pair(d,f),O=term(orbit,desc,x),fx=term(r->at,f,x);
  Symbol cx=pulled(r,0,x),cf=pulled(r,0,fx),eq=eq_value(cf,cx),different=neg(eq),g=both(guard,different);
  Symbol body=neg(eq_value(value_body(r,0),ctx_lift(cx)));
  Symbol closed=require_closed_under(s),T=set_select(O,body);
  Theorem properties=truth(g,four_color_finitary_fact(s,"map-permutations",m,Y));
  Theorem finite=logic_and_left(properties),perm=logic_and_right(logic_and_right(logic_and_right(properties)));
  Theorem carrier=orbit_fact(r,"permutation-closed-carrier",d,f,perm);
  Theorem closedOrbit=orbit_fact(r,"orbit-closed",desc,x,carrier);
  Theorem all=fol_rewrite(closedOrbit,opened(closed,O,f));
  Theorem root=orbit_fact(r,"orbit-self",desc,x,logic_weaken(g,typed));
  Theorem next=apply(fol_all_eliminate(all,x),root);
  Theorem nextIn=fol_rewrite_reverse(bool_implications_conjoin(next,logic_and_right(logic_assume(g))),
    set_contents(O,body,fx));

  Theorem oSubset=truth(g,four_color_finitary_fact(s,"orbit-subset",desc,x));
  Theorem tSubset=apply(truth(g,set_subset_transitive(T,O,d)),
    bool_implications_conjoin(truth(g,set_select_subset(O,body)),oSubset));
  Theorem closure=opened(closed,T,f);
  Symbol reaches=get_thm(closure)->f,z=fol_witness(reaches,false),here=both(g,set_in(z,T));
  Theorem point=fol_rewrite(logic_and_right(logic_assume(here)),set_contents(O,body,z));
  Theorem zOrbit=logic_and_left(point),notX=logic_and_right(point);
  Theorem zIn=subset_use(O,d,z,oSubset,zOrbit);
  Theorem outside=different_dart_off_ring(r,x,z,xRing,zOrbit,notX);
  Theorem face=pulled_face_off(r,0,z,zIn,outside);
  Theorem move=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(face),cx,false);
  Theorem differentNext=rewrite(notX,negate_eq(move));
  Symbol fz=term(r->at,f,z);
  Theorem stays=apply(fol_all_eliminate(logic_weaken(here,all),z),zOrbit);
  Theorem nextMember=fol_rewrite_reverse(bool_implications_conjoin(stays,differentNext),set_contents(O,body,fz));
  Theorem every=fol_rewrite_reverse(fol_all_intro(reaches,logic_curry(nextMember)),closure);
  Theorem hypotheses=bool_implications_conjoin(tSubset,bool_implications_conjoin(nextIn,every));
  Theorem least=orbit_fact(r,"orbit-least",desc,pair(fx,T),hypotheses);
  Theorem same=orbit_fact(r,"orbit-equal",desc,pair(x,fx),
    bool_implications_conjoin(finite,bool_implications_conjoin(perm,next)));
  Theorem xOrigin=rewrite(root,logic_eq_argument(sets.In,same,x,true));
  Theorem inT=subset_use(term(orbit,desc,fx),T,x,least,xOrigin);
  Theorem no=logic_and_right(fol_rewrite(inT,set_contents(O,body,x)));
  no=fol_align_conclusion(no,neg(eq_value(cx,cx)));
  Theorem absurd=logic_contradiction(truth(g,eq_reflexive(cx)),no,eq);
  Theorem trueCase=logic_extract(both(guard,eq),eq);
  return logic_or_cases(truth(guard,proof_symm(bool_or_complement(eq))),trueCase,absurd);
}

static Theorem disk_color_face(const Restriction *r,Symbol x,Theorem member){
  const Patch *p=&r->patch;Symbol g=p->g,ring=set_in(x,r->side[0].range);
  Symbol hit=both(g,ring),miss=both(g,neg(ring));
  Theorem a=disk_face_at_boundary(r,x,logic_weaken(hit,member),logic_and_right(logic_assume(hit)));
  Theorem b=pulled_face_off(r,0,x,logic_weaken(miss,member),logic_and_right(logic_assume(miss)));
  Symbol fx=term(r->at,unary(require_map_face(p->s),r->side[0].map),x);
  Symbol target=eq_value(pulled(r,0,fx),pulled(r,0,x));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(ring))),
    fol_align_conclusion(a,target),fol_align_conclusion(b,target));
}

static Theorem restriction_at(const Restriction *r,unsigned side,Symbol x,Theorem typed){
  const char *name=side?"patch-restrict-remainder-value":"patch-restrict-disk-value";
  return four_color_patch_fact(&r->patch,name,pair(r->k,x),typed);
}

static Theorem disk_face_lookup(const Restriction *r,Symbol x,Theorem typed){
  const Patch *p=&r->patch;Symbol g=get_thm(typed)->x;
  Theorem facts=bool_implications_conjoin(logic_weaken(g,r->coloring),typed);
  return four_color_patch_fact(p,"patch-disk-color-face",pair(r->k,x),facts);
}

static Theorem move_index(const Restriction *r,Symbol graph,Symbol x,Symbol y,Theorem same){
  Theorem result=fol_object_congruence(same,term(r->at,ctx_lift(graph),context.Bvar0));
  return fol_align_conclusion(result,eq_value(term(r->at,graph,x),term(r->at,graph,y)));
}

static Theorem member_set(Theorem premise,Theorem equality,Symbol x){
  return rewrite(premise,logic_eq_argument(sets.In,logic_weaken(get_thm(premise)->x,equality),x,true));
}

/* n(f(e(x)))=x follows here from the inverse-edge equation and the
 * checked permutation domain, with either map's public selectors. */
static Theorem node_after_face_edge(const Restriction *r,const MapStructure *m,Symbol x,
                                   Theorem xIn,Symbol ex,Theorem exIn){
  const Patch *p=&r->patch;DefinitionState *s=p->s;Symbol g=get_thm(xIn)->x;
  Symbol at=r->at,edge=m->edge.graph,ix=term(at,fun_inverse(edge),ex);
  Theorem law=four_color_finitary_fact(s,"map-node-face-inverse-edge",m->map,ex);
  Theorem nf=apply(truth(g,law),bool_implications_conjoin(logic_weaken(g,m->valid),exIn));
  Theorem domain=member_set(xIn,logic_eq_symmetry(m->edge.domain),x);
  Theorem info=bool_implications_conjoin(logic_weaken(g,m->edge.injective),domain);
  FolFold raw;fol_unfold_begin(&raw,at);
  Theorem canceled=compose(info,fun_inverse_value(edge,x));
  canceled=fol_align_conclusion(canceled,eq_value(ix,x));
  fol_fold_end(&raw);
  return chain(nf,canceled);
}

static Theorem disk_pulled_edge(const Restriction *r,const MapStructure *disk,const MapStructure *ambient,
                               Symbol x,Theorem typed){
  const Patch *p=&r->patch;Symbol g=get_thm(typed)->x,at=r->at,h=r->side[0].graph,hx=image(r,0,x);
  Symbol de=term(at,disk->edge.graph,x),ae=term(at,ambient->edge.graph,hx);
  Symbol fde=term(at,disk->face.graph,de),fae=term(at,ambient->face.graph,ae),hdfe=image(r,0,fde);
  Theorem hxIn=four_color_patch_into_ambient(p,&r->side[0],0,x,typed);
  Theorem deIn=four_color_patch_permutation_value(p,&disk->edge,x,typed);
  Theorem aeIn=four_color_patch_permutation_value(p,&ambient->edge,hx,hxIn);
  Theorem dfIn=four_color_patch_permutation_value(p,&disk->face,de,deIn);
  Theorem afIn=four_color_patch_permutation_value(p,&ambient->face,ae,aeIn);
  Theorem hdIn=four_color_patch_into_ambient(p,&r->side[0],0,fde,dfIn);
  Theorem diskCycle=node_after_face_edge(r,disk,x,typed,de,deIn);
  Theorem ambientCycle=node_after_face_edge(r,ambient,hx,hxIn,ae,aeIn);
  Theorem preserve=apply(fol_all_eliminate(logic_weaken(g,p->nodePreserved[0]),fde),dfIn);
  Symbol dnf=term(at,disk->node.graph,fde);
  Theorem node=chain(logic_eq_symmetry(preserve),move_index(r,h,dnf,x,diskCycle));
  Theorem compare=chain(node,logic_eq_symmetry(ambientCycle));
  Theorem equal=four_color_patch_cancel_values(p,ambient->node.graph,ambient->node.injective,
    ambient->node.domain,hdfe,fae,hdIn,afIn,compare);
  Theorem faces=chain(moved_color(r,hdfe,fae,equal),logic_and_left(ambient_colors(r,ae,aeIn)));
  Theorem edge=chain(logic_eq_symmetry(disk_face_lookup(r,de,deIn)),faces);
  Symbol here=color(r,r->k,hx);
  Theorem equalColors=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(edge),here,false);
  return rewrite(logic_and_right(ambient_colors(r,hx,hxIn)),negate_eq(equalColors));
}

static Theorem remainder_pulled_edge(const Restriction *r,const MapStructure *m,const MapStructure *ambient,
                                    Symbol x,Theorem typed){
  const Patch *p=&r->patch;Symbol g=get_thm(typed)->x,at=r->at,hx=image(r,1,x);
  Symbol ex=term(at,m->edge.graph,x),e=term(at,ambient->edge.graph,hx);
  Theorem eq=apply(fol_all_eliminate(logic_weaken(g,p->edgePreserved[1]),x),typed);
  Theorem value=moved_color(r,image(r,1,ex),e,eq);
  Theorem before=logic_eq_argument(equality_axioms.Eq,logic_eq_symmetry(value),color(r,r->k,hx),false);
  Theorem in=four_color_patch_into_ambient(p,&r->side[1],1,x,typed);
  return rewrite(logic_and_right(ambient_colors(r,hx,in)),negate_eq(before));
}

static Theorem remainder_pulled_face(const Restriction *r,const MapStructure *m,const MapStructure *disk,
                                    const MapStructure *ambient,Symbol x,Theorem typed){
  const Patch *p=&r->patch;Symbol g=get_thm(typed)->x,at=r->at,fx=term(at,m->face.graph,x);
  Symbol z=image(r,1,fx),a=image(r,1,x),on=set_in(fx,r->side[1].range),hit=both(g,on),miss=both(g,neg(on));
  Theorem fIn=four_color_patch_permutation_value(p,&m->face,x,typed);
  Theorem seam=four_color_patch_fact(p,"patch-remainder-seam",fx,logic_weaken(hit,fIn));
  Theorem in=rewrite(logic_and_right(logic_assume(hit)),logic_eq_symmetry(seam));
  Symbol d;
  Theorem origin=four_color_patch_preimage(p,&r->side[0],z,in,&d);
  Theorem dIn=logic_and_left(origin),same=logic_and_right(origin);
  Theorem pairIn=bool_implications_conjoin(dIn,logic_weaken(hit,typed));
  Theorem mixed=four_color_patch_fact(p,"patch-mixed-face",pair(d,x),pairIn);
  Theorem face=rewrite(same,logic_eq_symmetry(mixed));
  Symbol diskFace=term(at,disk->face.graph,d),ambientFace=term(at,ambient->face.graph,a);
  Theorem root=four_color_patch_into_ambient(p,&r->side[1],1,x,logic_weaken(hit,typed));
  Theorem first=moved_color(r,z,image(r,0,d),logic_eq_symmetry(same));
  first=chain(first,logic_eq_symmetry(disk_face_lookup(r,d,dIn)));
  first=chain(first,moved_color(r,image(r,0,diskFace),ambientFace,face));
  first=chain(first,logic_and_left(ambient_colors(r,a,root)));
  Theorem second=pulled_face_off(r,1,x,logic_weaken(miss,typed),logic_and_right(logic_assume(miss)));
  Symbol result=eq_value(pulled(r,1,fx),pulled(r,1,x));
  Theorem cases=truth(g,proof_symm(bool_or_complement(on)));
  return logic_or_cases(cases,fol_align_conclusion(first,result),fol_align_conclusion(second,result));
}

static Theorem restriction_side(const Restriction *r,const MapStructure *m,const MapStructure *disk,
                                const MapStructure *ambient,unsigned side){
  const Patch *p=&r->patch;DefinitionState *s=p->s;Symbol g=p->g,col=require_map_coloring(s);
  Symbol restricted=r->restricted[side];
  Theorem definition=opened(col,m->map,restricted);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false),guard=both(g,set_in(x,r->side[side].carrier));
  Symbol ex=term(r->at,m->edge.graph,x),fx=term(r->at,m->face.graph,x);
  Theorem typed=logic_and_right(logic_assume(guard));
  Theorem eIn=four_color_patch_permutation_value(p,&m->edge,x,typed);
  Theorem fIn=four_color_patch_permutation_value(p,&m->face,x,typed);
  Theorem edge=side?remainder_pulled_edge(r,m,ambient,x,typed):disk_pulled_edge(r,m,ambient,x,typed);
  Theorem face=side?remainder_pulled_face(r,m,disk,ambient,x,typed):disk_face_lookup(r,x,typed);
  Theorem sameRoot=restriction_at(r,side,x,typed),sameEdge=restriction_at(r,side,ex,eIn),
    sameFace=restriction_at(r,side,fx,fIn);
  face=chain(chain(sameFace,face),logic_eq_symmetry(sameRoot));
  Theorem comparison=logic_eq_congruence(equality_axioms.Eq,sameEdge,sameRoot);
  edge=rewrite(edge,negate_eq(logic_eq_symmetry(comparison)));
  Theorem colors=bool_implications_conjoin(face,edge);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(colors)),definition);
}

static Theorem restriction_agreement(const Restriction *r){
  const Patch *p=&r->patch;DefinitionState *s=p->s;
  Symbol op=four_color_patch_require(s,PATCH_COLOR_AGREEMENT);
  Theorem definition=opened(op,X,pair(r->restricted[0],r->restricted[1]));
  Symbol all=get_thm(definition)->f,w=fol_witness(all,false),x=p0(w),y=p1(w);
  Theorem instance=fol_evaluate(w,fol_body(all,false));
  Symbol guard=both(p->g,view(get_thm(instance)->f,boolean.Impl).x);
  Theorem input=logic_and_right(logic_assume(guard)),typed=logic_and_left(input);
  Theorem disk=restriction_at(r,0,x,logic_and_left(typed));
  Theorem rem=restriction_at(r,1,y,logic_and_right(typed));
  Theorem equal=moved_color(r,image(r,0,x),image(r,1,y),logic_and_right(input));
  Theorem result=chain(chain(disk,equal),logic_eq_symmetry(rem));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),definition);
}

static Theorem restrict_both(const Restriction *r){
  const Patch *p=&r->patch;
  MapStructure disk=four_color_patch_map(p,r->side[0].map,PATCH_DISK_ROLE);
  MapStructure rem=four_color_patch_map(p,r->side[1].map,PATCH_REMAINDER_ROLE);
  MapStructure ambient=four_color_patch_map(p,p->ambientMap,PATCH_AMBIENT_ROLE);
  Theorem a=restriction_side(r,&disk,&disk,&ambient,0);
  Theorem b=restriction_side(r,&rem,&disk,&ambient,1);
  return bool_implications_conjoin(a,bool_implications_conjoin(b,restriction_agreement(r)));
}

Theorem four_color_patch_restriction(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool disk=!strcmp(name,"patch-restrict-disk-value"),rem=!strcmp(name,"patch-restrict-remainder-value");
  bool face=!strcmp(name,"patch-disk-color-face");
  bool bothSides=!strcmp(name,"patch-restrict-colorings");
  theory_require(disk||rem||face||bothSides,"unknown patch restriction proof");
  if(face){
    const char *deps[]={"map-permutations","permutation-closed-carrier","orbit-closed","orbit-self",
      "orbit-subset","orbit-least","orbit-equal","patch-disk-face-simple","patch-disk-face-off-boundary"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  }
  if(bothSides){
    const char *deps[]={"map-permutations","map-node-face-inverse-edge","patch-disk-color-face",
      "patch-remainder-seam","patch-mixed-face","patch-remainder-face-off-boundary",
      "patch-restrict-disk-value","patch-restrict-remainder-value"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
  }
  FolOperator ops[]={{require_graph_apply(s),0,2},{require_to_four_color(s),0,1},{require_map_darts(s),0,1},
    {require_function_graph(s),2,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_list_map(s),2,2},
    {require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},
    {require_map_face(s),0,1},{require_finite_orbit(s),0,2},{require_map_face_orbit(s),0,2},
    {require_permutation_on(s),0,2},{require_closed_under(s),0,2},{require_select(s),2,2},
    {require_map_node(s),0,1},{require_map_edge(s),0,1}};
  FolFold folds[17];fol_operators_begin(folds,17,ops);
  ThmBody form=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(form.x),tail=logic_and_right(given);
  Restriction r=restriction(s,bothSides?Y:p0(Y),logic_and_left(given));
  Theorem result;
  if(face){
    r.coloring=logic_and_left(tail);
    result=disk_color_face(&r,p1(Y),logic_and_right(tail));
  }else if(bothSides){
    r.coloring=tail;
    result=restrict_both(&r);
  }else result=restricted_value(&r,rem,p1(Y),tail);
  fol_operators_end(folds,17);
  return theory_scratch_return(mark,fol_align_conclusion(result,form.y));
}
