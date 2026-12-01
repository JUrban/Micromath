#include "internal.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/replacements.h"
#include "definitions/four-color/snip.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"
#include "definitions/four-color/spoke.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/lists/theorems.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/sets/algebra.h"
#include "prover/sets/basic.h"
#include "prover/sets/cardinals.h"
#include "prover/sets/context.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"

#include <string.h>

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol x){return unary(boolean.P0,x);}
static Symbol p1(Symbol x){return unary(boolean.P1,x);}
static Symbol neg(Symbol x){return unary(boolean.Not,x);}
static Theorem truth(Symbol g,Theorem law){return logic_from_truth(g,proof_equation(law));}
static Theorem exact(Symbol g,Theorem law){return truth(g,eq_introduce(law));}
static Theorem fact(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  return truth(g,four_color_finitary_fact(s,name,x,y));
}
static Theorem apply(Theorem law,Theorem argument){
  return logic_apply(law,fol_align_conclusion(argument,view(get_thm(law)->y,boolean.Impl).x));
}
static Theorem chain(Theorem a,Theorem b){
  ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
  return logic_eq_transitive(a,fol_align_conclusion(b,eq_value(x.y,y.y)));
}
static Theorem rewrite(Theorem proof,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}
static Theorem move_set(Symbol point,Theorem member,Theorem equal){
  return rewrite(member,logic_eq_argument(sets.In,equal,point,true));
}

typedef struct {
  DefinitionState *s;
  Symbol map,darts,face,space,orbit,at;
  Theorem finite,permutation,closed;
} OccurrenceFaceSpace;

static OccurrenceFaceSpace occurrence_face_space(DefinitionState *s,Symbol map,Symbol g){
  Symbol D=unary(require_map_darts(s),map),F=unary(require_map_face(s),map),space=pair(D,F);
  Theorem fields=fact(s,"map-permutations",map,Y,g);
  Theorem finite=logic_and_left(fields),perm=logic_and_right(logic_and_right(logic_and_right(fields)));
  Theorem closed=apply(fact(s,"permutation-closed-carrier",D,F,g),perm);
  return (OccurrenceFaceSpace){.s=s,.map=map,.darts=D,.face=F,.space=space,.orbit=require_finite_orbit(s),
    .at=require_graph_apply(s),.finite=finite,.permutation=perm,.closed=closed};
}

static Theorem occurrence_subset_member(Symbol a,Symbol b,Symbol x,Theorem subset,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem rule=apply(truth(g,set_subset_eliminate(x,a,b)),logic_weaken(g,subset));
  return apply(rule,member);
}

static Theorem occurrence_closed_value(DefinitionState *s,Symbol a,Symbol f,Symbol point,Theorem closed,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem rows=fol_rewrite(logic_weaken(g,closed),opened(require_closed_under(s),a,f));
  return apply(fol_all_eliminate(rows,point),member);
}

static Theorem occurrence_face_equal(const OccurrenceFaceSpace *v,Symbol x,Symbol y,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->finite),bool_implications_conjoin(logic_weaken(g,v->permutation),in));
  return apply(fact(v->s,"orbit-equal",v->space,pair(x,y),g),input);
}

static Theorem occurrence_face_step(const OccurrenceFaceSpace *v,Symbol x,Theorem on){
  DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,Fx=term(v->at,v->face,x),face=term(v->orbit,v->space,x);
  Theorem self=apply(fact(s,"orbit-self",v->space,x,g),on);
  Theorem closed=apply(fact(s,"orbit-closed",v->space,x,g),logic_weaken(g,v->closed));
  Theorem in=occurrence_closed_value(s,face,v->face,x,closed,self);
  return occurrence_face_equal(v,x,Fx,in);
}

static Theorem occurrence_face_view(const OccurrenceFaceSpace *v,Symbol x){
  Symbol op=require_map_face_orbit(v->s);
  Theorem raw=opened(op,v->map,x);
  Symbol target=term(v->orbit,v->space,x);
  FolFold scope;
  fol_unfold_begin(&scope,op);
  Theorem result=proof_trans(raw,fol_equal(get_thm(raw)->f,target));
  fol_fold_end(&scope);
  return result;
}

static Theorem occurrence_select_member(DefinitionState *s,Theorem definition,Symbol point){
  ThmBody raw=view(get_thm(definition)->f,require_select(s));
  Theorem visible=proof_congruence(sets.In,proof_refl(point),definition);
  Theorem member=set_select_membership(point,raw.x,raw.y);
  Theorem value=proof_congruence(boolean.And,proof_refl(set_in(point,raw.x)),fol_evaluate(point,raw.y));
  return proof_trans(proof_trans(visible,member),value);
}

static Theorem occurrence_kernel_stays(const OccurrenceFaceSpace *v,Symbol ring,Symbol point,Theorem in,Theorem kernel){
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,m=v->map,fp=term(v->at,v->face,point),space=pair(m,ring),b=context.Bvar0;
  Theorem faceLive=occurrence_closed_value(s,v->darts,v->face,point,v->closed,in);
  Theorem from=fact(s,"map-face-band-complement",space,point,g),to=fact(s,"map-face-band-complement",space,fp,g);
  Theorem membership=rewrite(kernel,from);
  ThmBody raw=view(get_thm(membership)->y,sets.Disjoint);
  Theorem change=chain(chain(exact(g,occurrence_face_view(v,point)),occurrence_face_step(v,point,in)),
    exact(g,proof_symm(occurrence_face_view(v,fp))));
  Theorem moved=rewrite(membership,fol_object_congruence(change,term(sets.Disjoint,b,ctx_lift(raw.y))));
  Theorem off=rewrite(moved,logic_eq_symmetry(to));
  return bool_implications_conjoin(faceLive,off);
}

static Theorem occurrence_kernel_face_closed(DefinitionState *s,Symbol map,Symbol ring){
  Symbol g=boolean.True;
  OccurrenceFaceSpace v=occurrence_face_space(s,map,g);
  Theorem kernel=opened(require_map_ring_kernel(s),map,ring);
  Symbol K=get_thm(kernel)->out;
  ThmBody select=view(get_thm(kernel)->f,require_select(s));
  Theorem below=truth(g,set_select_subset(select.x,select.y));
  Theorem subset=rewrite(below,fol_object_congruence(exact(g,proof_symm(kernel)),
    set_subset(context.Bvar0,ctx_lift(v.darts))));
  Theorem def=opened(require_closed_under(s),K,v.face);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem point=fol_rewrite(logic_and_right(logic_assume(h)),occurrence_select_member(s,kernel,x));
  Theorem step=occurrence_kernel_stays(&v,ring,x,logic_and_left(point),logic_and_right(point));
  Theorem next=fol_rewrite_reverse(step,occurrence_select_member(s,kernel,term(v.at,v.face,x)));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(next,row.y)));
  return bool_implications_conjoin(subset,fol_rewrite_reverse(rows,def));
}

typedef struct {
  DefinitionState *s;
  Symbol g,source,target,graph,kernel,pre,at,anchor;
  OccurrenceFaceSpace old,next;
  Theorem typed,faces,arities,kernelSubset,kernelClosed,occurs,anchorIn,preProof;
} OccurrenceFaces;

typedef enum {
  OCCURRENCE_FACE_ROWS,
  OCCURRENCE_FACE_ARITIES,
  OCCURRENCE_TYPED,
  OCCURRENCE_PREEMBEDDING
} OccurrenceData;

static OccurrenceFaces occurrence_faces_at(DefinitionState *s,Symbol occurrence,Symbol x,Theorem occurs,Theorem kernelIn,OccurrenceData data){
  Symbol g=get_thm(occurs)->x,a=p0(occurrence),b=p1(occurrence),u=p0(a),r=p1(a),v=p0(b),h=p1(b);
  Symbol K=term(require_map_ring_kernel(s),u,r),pre=pair(u,pair(v,K));
  Theorem proof=apply(fact(s,"embedding-occurs-pre",a,b,g),occurs);
  Theorem typed=0,faces=0,arities=0;
  if(data==OCCURRENCE_FACE_ROWS||data==OCCURRENCE_TYPED)
    typed=apply(fact(s,"embedding-pre-typed",pre,h,g),proof);
  if(data==OCCURRENCE_FACE_ROWS)faces=apply(fact(s,"embedding-pre-faces",pre,h,g),proof);
  if(data==OCCURRENCE_FACE_ARITIES)arities=apply(fact(s,"embedding-pre-arities",pre,h,g),proof);
  Theorem kernel=fact(s,"map-ring-kernel-face-closed",u,r,g);
  return (OccurrenceFaces){.s=s,.g=g,.source=u,.target=v,.graph=h,.kernel=K,.pre=pre,.at=require_graph_apply(s),
    .anchor=x,.old=occurrence_face_space(s,u,g),.next=occurrence_face_space(s,v,g),
    .typed=typed,.faces=faces,.arities=arities,.kernelSubset=logic_and_left(kernel),.kernelClosed=logic_and_right(kernel),
    .occurs=occurs,.anchorIn=kernelIn,.preProof=proof};
}

static OccurrenceFaces occurrence_faces(DefinitionState *s,Symbol x,Theorem occurs,Theorem kernelIn,OccurrenceData data){
  return occurrence_faces_at(s,X,x,occurs,kernelIn,data);
}

static Theorem occurrence_region_member(const OccurrenceFaces *v,Symbol x,Theorem in){
  DefinitionState *s=v->s;
  Theorem live=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,in);
  Theorem region=opened(require_map_region(s),v->source,v->kernel);
  return fol_rewrite_reverse(bool_implications_conjoin(live,in),occurrence_select_member(s,region,x));
}

static Theorem occurrence_orbit_agrees(const OccurrenceFaces *v,Symbol small){
  DefinitionState *s=v->s;Symbol g=v->g,F=v->old.face;
  Theorem law=fact(s,"orbit-closed-agreement",pair(v->old.space,small),v->anchor,g);
  ThmBody rule=view(get_thm(law)->y,boolean.Impl),a=view(rule.x,boolean.And),b=view(a.y,boolean.And);
  ThmBody c=view(b.y,boolean.And),data=view(c.y,boolean.And);
  Symbol all=data.x,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem equal=fol_align_conclusion(truth(h,eq_reflexive(term(v->at,F,x))),row.y);
  Theorem same=fol_all_intro(all,logic_curry(equal));
  Theorem known=bool_implications_conjoin(same,v->anchorIn);
  return apply(law,bool_implications_conjoin(v->old.closed,bool_implications_conjoin(v->kernelSubset,bool_implications_conjoin(v->kernelClosed,known))));
}

static Theorem occurrence_morphism_rows(const OccurrenceFaces *v,Symbol all){
  DefinitionState *s=v->s;Symbol g=v->g,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem kernel=logic_and_right(logic_assume(h));
  Theorem source=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,kernel);
  Theorem region=occurrence_region_member(v,x,kernel);
  Theorem typed=fol_rewrite(logic_weaken(h,v->typed),opened(require_map_preembedding_typed(s),v->pre,v->graph));
  Theorem faces=fol_rewrite(logic_weaken(h,v->faces),opened(require_map_preembedding_faces(s),v->pre,v->graph));
  Theorem on=apply(fol_all_eliminate(typed,x),source),step=apply(fol_all_eliminate(faces,x),region);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(bool_implications_conjoin(on,step),row.y)));
}

static Theorem occurrence_orbit_image(const OccurrenceFaces *v){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,x=v->anchor,h=v->graph;
  Symbol q=term(v->at,h,x),source=pair(v->kernel,v->old.face),target=v->next.space;
  Theorem law=fact(s,"orbit-image-transport",pair(source,target),pair(h,x),g);
  ThmBody needs=view(get_thm(law)->y,boolean.Impl),first=view(needs.x,boolean.And),tail=view(first.y,boolean.And);
  Symbol rows=view(tail.y,boolean.And).x;
  Theorem morphism=occurrence_morphism_rows(v,rows);
  Theorem premise=bool_implications_conjoin(v->kernelClosed,bool_implications_conjoin(v->next.closed,
    bool_implications_conjoin(morphism,v->anchorIn)));
  Theorem equal=logic_eq_symmetry(apply(law,premise));
  Theorem original=chain(exact(g,occurrence_face_view(&v->old,x)),occurrence_orbit_agrees(v,source));
  Symbol body=term(v->at,ctx_lift(h),b);
  Theorem image=fol_object_congruence(original,set_image(b,ctx_comp(body,ctx_keep(context.Tail))));
  return chain(chain(image,equal),exact(g,proof_symm(occurrence_face_view(&v->next,q))));
}

static Theorem occurrence_card_finite(const OccurrenceFaceSpace *v,Symbol x,Symbol g){
  Theorem raw=apply(fact(v->s,"orbit-finite",v->space,x,g),logic_weaken(g,v->finite));
  Theorem transport=proof_diagonal_congruence(require_finite(v->s),occurrence_face_view(v,x));
  return fol_rewrite_reverse(raw,transport);
}

static Theorem occurrence_face_cancel(const OccurrenceFaces *v,Symbol y,Theorem sameFace,Theorem collide){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0,x=v->anchor,hx=term(v->at,v->graph,x),op=require_map_face_orbit(s);
  Symbol A=term(op,v->source,x),B=term(op,v->target,hx),body=term(v->at,ctx_lift(v->graph),b);
  Theorem seen=apply(fact(s,"embedding-occurs-face-image",X,x,g),bool_implications_conjoin(v->occurs,v->anchorIn));
  Theorem picture=fol_object_congruence(seen,unary(require_cardinality(s),b));
  Theorem finiteA=occurrence_card_finite(&v->old,x,g),finiteB=occurrence_card_finite(&v->next,hx,g);
  Theorem a=apply(truth(g,cardinal_truth(s,"finite-cardinality",A,Y)),finiteA);
  Theorem z=apply(truth(g,cardinal_truth(s,"finite-cardinality",B,Y)),finiteB);
  Theorem arities=fol_rewrite(v->arities,opened(require_map_preembedding_arities(s),v->pre,v->graph));
  Theorem equal=apply(fol_all_eliminate(arities,x),occurrence_region_member(v,x,v->anchorIn));
  Theorem counted=chain(chain(chain(picture,logic_eq_symmetry(z)),logic_eq_symmetry(equal)),a);
  Theorem xLive=occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,v->anchorIn);
  Theorem self=apply(fact(s,"orbit-self",v->old.space,x,g),xLive);
  Theorem xOn=move_set(x,self,exact(g,proof_symm(occurrence_face_view(&v->old,x))));
  Theorem law=truth(g,cardinal_truth(s,"finite-equal-image-cancel",pair(A,pair(x,y)),body));
  Theorem keys=bool_implications_conjoin(xOn,bool_implications_conjoin(sameFace,collide));
  return apply(law,bool_implications_conjoin(finiteA,bool_implications_conjoin(counted,keys)));
}

#include "embedding-central.inc"
#include "embedding-central-walk.inc"
#include "embedding-central-edge.inc"
#include "embedding-central-cycle.inc"
#include "embedding-edge-proper.inc"
#include "embedding-exception-root.inc"
#include "embedding-edge-oriented.inc"
#include "embedding-splice.inc"
#include "embedding-child-common.inc"
#include "embedding-child-nohit.inc"
#include "embedding-child-contact.inc"
#include "embedding-child-second-hit.inc"
#include "embedding-child-first.inc"
#include "embedding-exception-descent.inc"
#include "embedding-kernel-links.inc"
#include "embedding-hom-ring.inc"
#include "embedding-hom-proper.inc"
#include "embedding-hom-labels.inc"
#include "embedding-hom-mirror-image.inc"
#include "embedding-hom-endpoints.inc"
#include "embedding-hom-reverse.inc"
#include "embedding-hom-prune.inc"
#include "embedding-hom-short-side.inc"
#include "embedding-hom-empty.inc"
#include "embedding-hom-reflect.inc"
#include "embedding-hom-empty-descent.inc"
#include "embedding-hom-empty-induction.inc"
#include "embedding-pentagon-local.inc"
#include "embedding-pentagon-ring.inc"
#include "embedding-hom-short-close.inc"
#include "embedding-fullness.inc"
#include "embedding-kernel-injective.inc"

Theorem four_color_occurrence_faces(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  if(!strcmp(name,"embedding-central-edge-typed")||!strcmp(name,"embedding-central-carrier"))
    return theory_scratch_return(mark,embedding_central_slice(s,target,!strcmp(name,"embedding-central-edge-typed")));
  if(!strcmp(name,"embedding-hom-face-labels"))return theory_scratch_return(mark,hom_face_labels(s,target));
  bool kernel=!strcmp(name,"map-ring-kernel-face-closed"),image=!strcmp(name,"embedding-occurs-face-image");
  bool central=!strcmp(name,"embedding-occurs-central-triangle");
  bool cover=!strcmp(name,"embedding-occurs-central-cover"),walk=!strcmp(name,"embedding-occurs-central-walk");
  bool edge=!strcmp(name,"embedding-occurs-central-edge");
  bool cycle=!strcmp(name,"embedding-occurs-central-cycle");
  bool proper=!strcmp(name,"embedding-occurs-exceptional-proper");
  bool oriented=!strcmp(name,"embedding-occurs-oriented-exception");
  bool rooted=!strcmp(name,"embedding-occurs-rooted-exception");
  bool splice=!strcmp(name,"embedding-occurs-splice-data");
  bool child=!strcmp(name,"embedding-occurs-second-child-nohit");
  bool childContact=!strcmp(name,"embedding-occurs-second-child-contact");
  bool childFirst=!strcmp(name,"embedding-occurs-first-child");
  bool descent=!strcmp(name,"embedding-occurs-exception-descent");
  bool kernelEdge=!strcmp(name,"embedding-occurs-kernel-edge-preserving");
  bool contained=!strcmp(name,"map-ring-kernel-face-contained"),faceStep=!strcmp(name,"embedding-occurs-kernel-face-step");
  bool predecessor=!strcmp(name,"embedding-occurs-kernel-face-predecessor");
  bool morphismPredecessor=!strcmp(name,"embedding-kernel-face-predecessor");
  bool kernelCubic=!strcmp(name,"map-ring-kernel-node-cubic");
  bool faceLift=!strcmp(name,"embedding-occurs-lift-face-dart"),kernelLink=!strcmp(name,"embedding-occurs-kernel-rlink");
  bool pathImage=!strcmp(name,"embedding-occurs-kernel-path-image");
  bool homIntro=!strcmp(name,"embedding-occurs-hom-ring-intro");
  bool homProper=!strcmp(name,"embedding-occurs-hom-ring-proper");
  bool homMirrorImage=!strcmp(name,"embedding-occurs-mirror-kernel-word-image");
  bool homClose=!strcmp(name,"embedding-occurs-hom-ring-closing-image");
  bool homPrefixMates=!strcmp(name,"embedding-occurs-kernel-path-prefix-mates");
  bool homReverse=!strcmp(name,"embedding-occurs-hom-ring-reverse");
  bool homPrune=!strcmp(name,"embedding-occurs-kernel-path-collision");
  bool homShortSide=!strcmp(name,"embedding-occurs-short-hom-ring-side");
  bool homEmptyContact=!strcmp(name,"embedding-occurs-empty-hom-ring-contact");
  bool homReflect=!strcmp(name,"embedding-occurs-hom-ring-reflect-link");
  bool homEmptyChild=!strcmp(name,"embedding-occurs-empty-hom-ring-child");
  bool homEmptyClose=!strcmp(name,"embedding-occurs-empty-hom-ring-close");
  bool spokeLift=!strcmp(name,"embedding-occurs-spoke-link-lift"),spokeClose=!strcmp(name,"embedding-occurs-spoke-link-close");
  bool pentagon=!strcmp(name,"embedding-occurs-pentagon-hom-ring-close");
  bool homShortClose=!strcmp(name,"embedding-occurs-short-hom-ring-close");
  bool fullPath=!strcmp(name,"embedding-occurs-kernel-full-path"),full=!strcmp(name,"embedding-occurs-kernel-full");
  bool kernelInjective=!strcmp(name,"embedding-occurs-kernel-injective");
  const char *const base[]={"map-permutations","permutation-closed-carrier","orbit-self","orbit-equal","orbit-closed"};
  for(unsigned i=0;i<sizeof(base)/sizeof(*base);++i)(void)four_color_finitary_fact(s,base[i],X,Y);
  if(kernel||kernelCubic){
    (void)four_color_finitary_fact(s,"map-face-band-complement",X,Y);
    if(kernelCubic)(void)four_color_finitary_fact(s,"permutation-orbit-three",X,Y);
  }else if(morphismPredecessor){
    const char *const facts[]={"map-ring-kernel-face-closed","map-ring-kernel-face-contained","map-rotation-products","map-closed-carrier"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    (void)fun_injective_values(X,X,Y);
  }
  else if(homClose){
    (void)four_color_finitary_fact(s,"map-rlink-ring-list-cycle",X,Y);
    const char *const names[]={"list-map-cons","list-map-valid","list-map-length","list-cycle-path","list-cons-length",
      "list-last-or-cons","list-cons-head","list-last-or-map","to-list-identity"};
    for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)list_truth(s,names[i],X,Y);
    (void)four_color_zero_successor_member(s,X);
  }else{
    (void)four_color_finitary_fact(s,"map-ring-kernel-face-closed",X,Y);
    if(!contained)(void)four_color_finitary_fact(s,"embedding-occurs-pre",X,Y);
    if(contained)(void)four_color_finitary_fact(s,"orbit-least",X,Y);
    else if(faceStep){
      (void)four_color_finitary_fact(s,"embedding-pre-typed",X,Y);
      (void)four_color_finitary_fact(s,"embedding-pre-faces",X,Y);
    }else if(predecessor){
      const char *const facts[]={"map-rotation-products","map-closed-carrier","embedding-occurs-patch","embedding-patch-valid",
        "embedding-occurs-ambient-valid","map-ring-kernel-face-contained","embedding-occurs-kernel-face-step"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      (void)fun_injective_values(X,X,Y);
    }else if(kernelInjective){
      const char *const facts[]={"embedding-occurs-kernel-full","embedding-occurs-central-walk","map-rlink-path-linear","embedding-occurs-patch",
        "embedding-patch-geometry","minimal-map-eligible","map-closed-carrier","embedding-occurs-kernel-rlink","embedding-occurs-face-image",
        "embedding-occurs-lift-face-dart","embedding-occurs-kernel-edge-preserving","embedding-occurs-face-injective"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      const char *const names[]={"to-list-identity","to-list-valid","list-length-normalized","list-path-cons","list-path-value-successor"};
      for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)list_truth(s,names[i],X,Y);
    }else if(fullPath){
      const char *const facts[]={"embedding-occurs-kernel-path-collision","embedding-occurs-short-hom-ring-close","embedding-occurs-hom-ring-intro",
        "embedding-hom-face-labels","embedding-occurs-kernel-face-step","embedding-occurs-face-image","map-ring-kernel-face-contained",
        "embedding-occurs-kernel-edge-preserving","embedding-occurs-face-injective","embedding-occurs-patch","embedding-patch-geometry",
        "minimal-map-eligible","map-closed-carrier","map-rlink-ring-from-face-match"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      const char *const names[]={"list-map-cons","list-length-natural","list-nonempty-decomposition","to-list-valid","to-list-identity",
        "list-cons-normalized","list-path-cons","list-cons-valid","list-last-or-cons"};
      for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)list_truth(s,names[i],X,Y);
      (void)require_set_theory_theorem(s,set_theory_challenge("nat-induction"));
      (void)four_color_ordinal_literal_natural(s,6);(void)list_cons_image(s,X,Y);
    }else if(full){
      (void)four_color_finitary_fact(s,"embedding-occurs-kernel-full-path",X,Y);
      (void)four_color_finitary_fact(s,"embedding-occurs-patch",X,Y);
      (void)four_color_finitary_fact(s,"embedding-patch-kernel-radius-path",X,Y);
      for(unsigned i=0;i<5;++i)(void)four_color_ordinal_literal_next(s,i);
      (void)four_color_ordinal_literal_member(s,5,6);
    }else if(homShortClose){
      const char *const names[]={"embedding-occurs-short-hom-ring-side","embedding-occurs-empty-hom-ring-close","embedding-occurs-pentagon-hom-ring-close"};
      for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
      (void)list_truth(s,"list-map-cons",X,Y);
    }else if(pentagon){
      const char *const facts[]={"embedding-occurs-hom-ring-proper","embedding-occurs-ambient-valid","map-snip-pentagon-spoke-cycle",
        "map-rlink-ring-successor","embedding-occurs-spoke-link-lift","embedding-occurs-spoke-link-close","embedding-patch-valid",
        "embedding-occurs-patch","embedding-patch-kernel-incidence-bounds","embedding-occurs-kernel-face-predecessor",
        "map-rlink-ring-face-indices","map-rotation-products","orbit-finite","map-closed-carrier"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      const char *const names[]={"list-map-cons","list-map-length","list-length-normalized","list-cons-length","list-cons-valid",
        "list-last-or-member","list-last-or-cons","list-last-or-map","list-cons-head","to-list-identity","to-list-valid","list-map-valid",
        "list-map-value","list-map-image","list-cycle-path","list-path-membership-inside","list-injective-range-count","list-image-finite"};
      for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)list_truth(s,names[i],X,Y);
      const char *const orders[]={"nat-zero","membership-irreflexive"};
      for(unsigned i=0;i<sizeof(orders)/sizeof(*orders);++i)(void)require_set_theory_theorem(s,set_theory_challenge(orders[i]));
      const char *const cards[]={"finite-subset","finite-cardinality","finite-subset-cardinality"};
      for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
      (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
      (void)four_color_zero_successor_member(s,X);(void)list_cons_image(s,X,Y);(void)fun_graph_injective(s,X,Y);
    }else if(spokeLift||spokeClose){
      const char *const facts[]={"embedding-occurs-patch","embedding-patch-valid","embedding-occurs-ambient-valid","embedding-patch-geometry",
        "minimal-map-eligible","map-closed-carrier","map-rotation-products","permutation-orbit-three","map-face-band-complement",
        "embedding-occurs-kernel-rlink","embedding-occurs-kernel-edge-preserving","embedding-occurs-face-injective","embedding-occurs-kernel-face-step",
        "embedding-occurs-kernel-face-predecessor","map-ring-kernel-face-contained","map-minimal-spoke-node","map-rlink-ring-from-face-match"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    }else if(homEmptyClose){
      (void)four_color_finitary_fact(s,"embedding-occurs-empty-hom-ring-child",X,Y);
      (void)require_set_theory_theorem(s,set_theory_challenge("nat-induction"));
      (void)list_truth(s,"list-length-natural",X,Y);
    }else if(homEmptyChild){
      const char *const facts[]={"embedding-occurs-empty-hom-ring-contact","embedding-occurs-hom-ring-proper","embedding-occurs-hom-ring-reflect-link",
        "embedding-occurs-hom-ring-closing-image","embedding-occurs-kernel-face-predecessor","embedding-occurs-kernel-rlink",
        "embedding-occurs-kernel-edge-preserving","embedding-occurs-face-injective","embedding-occurs-patch","embedding-patch-valid",
        "embedding-occurs-ambient-valid","embedding-patch-geometry","minimal-map-eligible","map-minimal-connected","map-closed-carrier",
        "map-disk-node-closed","map-disk-edge-closed","map-rotation-products","permutation-orbit-three","map-face-band-complement",
        "map-rlink-ring-list-cycle","map-rlink-ring-face-unique","map-rlink-ring-proper-rim-length","ring-rotate-rlink","ring-rotate-cons",
        "ring-rotate-range","ring-rotate-shape","map-disk-rim-invariance","map-snip-chord-cut","map-snip-chord-cut-strict",
        "map-rlink-retarget-end","map-rlink-list-path-snoc","map-rlink-ring-from-face-match","map-minimal-spoke-node"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      const char *const names[]={"list-map-cons","list-map-snoc","list-map-length","list-length-normalized","list-cons-length","list-cons-valid",
        "list-last-or-member","list-nonempty-snoc-decomposition","list-last-or-fallback","list-snoc-valid","list-snoc-image",
        "list-length-natural","list-prefix-take","list-first-matching-split","list-concat-assoc","list-snoc-cons","list-cons-concat",
        "list-concat-valid","list-concat-image","list-concat-path-split","list-last-or-cons","list-path-snoc-split","list-map-valid",
        "list-map-image","list-cons-injective","list-map-concat","list-concat-cons-shorter","list-snoc-length","list-last-or-snoc",
        "list-cons-head","to-list-identity"};
      for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)list_truth(s,names[i],X,Y);
      const char *const orders[]={"nat-zero","membership-irreflexive","nat-predecessor","successor-membership","ordinal-subset-order"};
      for(unsigned i=0;i<sizeof(orders)/sizeof(*orders);++i)(void)require_set_theory_theorem(s,set_theory_challenge(orders[i]));
      (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
      (void)four_color_zero_successor_member(s,X);(void)list_cons_image(s,X,Y);
    }else if(homReflect){
      (void)four_color_finitary_fact(s,"embedding-occurs-kernel-rlink",X,Y);
      (void)four_color_finitary_fact(s,"map-rlink-ring-face-indices",X,Y);
      const char *const names[]={"list-length-natural","list-cons-length","list-last-at-index","list-last-or-cons","list-map-cons",
        "to-list-valid","list-map-valid","to-list-identity","list-length-normalized","list-map-length","list-map-value"};
      for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)list_truth(s,names[i],X,Y);
      const char *const orders[]={"nat-predecessor","nat-member","ordinal-successor-comparison","successor-membership"};
      for(unsigned i=0;i<sizeof(orders)/sizeof(*orders);++i)(void)require_set_theory_theorem(s,set_theory_challenge(orders[i]));
      (void)four_color_zero_successor_member(s,X);
    }else if(homEmptyContact){
      const char *const facts[]={"embedding-occurs-ambient-valid","embedding-occurs-hom-ring-proper","embedding-occurs-hom-ring-closing-image",
        "map-disk-node-closed","map-minimal-node-third-face"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      const char *const lists[]={"list-map-cons","list-map-length","list-length-normalized","list-cons-length","list-cons-valid",
        "list-last-or-member","list-map-valid","list-map-image","to-list-identity"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      (void)require_set_theory_theorem(s,set_theory_challenge("nat-zero"));
      (void)require_set_theory_theorem(s,set_theory_challenge("membership-irreflexive"));
      (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
      (void)list_cons_image(s,X,Y);
    }else if(homShortSide){
      const char *const facts[]={"embedding-occurs-ambient-valid","embedding-occurs-hom-ring-proper","embedding-occurs-hom-ring-reverse",
        "map-snip-short-ring-small-side","map-disk-strict-face-small-count","map-snip-reverse-strict-faces","map-rlink-ring-reverse",
        "map-disk-rim-invariance","ring-rotate-range","minimal-map-eligible","map-minimal-connected"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      const char *const lists[]={"list-map-cons","list-map-length","list-length-normalized"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    }else if(homPrune){
      const char *const facts[]={"embedding-occurs-lift-face-dart","embedding-occurs-kernel-rlink","embedding-occurs-kernel-edge-preserving",
        "embedding-occurs-face-injective","embedding-occurs-kernel-face-step","embedding-occurs-hom-ring-intro","embedding-hom-face-labels",
        "embedding-occurs-ambient-valid","embedding-occurs-patch","embedding-patch-geometry","minimal-map-eligible","map-edge-face-distinct",
        "map-rlink-list-path-snoc","map-rlink-retarget-end"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      const char *const lists[]={"list-map-cons","list-map-snoc","list-map-collision-factor","list-cons-concat","list-concat-image","list-concat-valid",
        "list-concat-path-split","list-concat-path","list-concat-block-lengths","list-concat-right-last","list-concat-assoc","list-cons-injective",
        "list-cons-valid","list-cons-length","list-cons-head","list-path-cons","list-last-or-cons","list-last-or-empty","list-last-or-fallback",
        "list-last-or-snoc","list-nonempty-decomposition","list-cons-normalized","list-snoc-cons","list-snoc-injective","list-snoc-valid",
        "list-snoc-image","list-snoc-length","list-length-natural","list-length-empty","to-list-identity"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      (void)require_set_theory_theorem(s,set_theory_challenge("ordinal-zero-order"));
      (void)list_cons_image(s,X,Y);(void)four_color_zero_successor_member(s,X);
    }else if(homReverse){
      const char *const facts[]={"embedding-occurs-hom-ring-proper","embedding-occurs-hom-ring-closing-image","embedding-occurs-lift-face-dart",
        "embedding-occurs-kernel-path-prefix-mates","embedding-occurs-mirror-kernel-word-image","embedding-occurs-kernel-edge-preserving",
        "embedding-occurs-face-injective","embedding-occurs-kernel-face-step","embedding-occurs-kernel-rlink","embedding-occurs-patch",
        "embedding-patch-valid","embedding-patch-geometry","minimal-map-eligible","map-rlink-mirror-path","map-rlink-ring-reverse",
        "map-rlink-ring-from-face-match","map-rlink-list-path-snoc","map-closed-carrier","ring-mirror-snoc","ring-mirror-last",
        "ring-rotate-cons","ring-rotate-rlink","ring-rotate-shape"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      const char *const lists[]={"list-map-cons","list-map-snoc","list-map-length","list-nonempty-snoc-decomposition","list-last-or-fallback",
        "list-last-or-member","list-last-or-snoc","list-last-or-cons","list-path-snoc-split","list-snoc-cons","list-snoc-valid","list-snoc-image",
        "list-cons-valid","list-cons-length","list-cons-head","list-length-normalized","to-list-identity"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      (void)require_set_theory_theorem(s,set_theory_challenge("nat-zero"));
      (void)require_set_theory_theorem(s,set_theory_challenge("membership-irreflexive"));
      (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
      (void)list_cons_image(s,X,Y);(void)four_color_zero_successor_member(s,X);(void)arithmetic_successor_zero(s);
    }else if(homPrefixMates){
      const char *const facts[]={"embedding-occurs-kernel-rlink","ring-mirror-shape","ring-mirror-range"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      const char *const lists[]={"list-snoc-valid","list-snoc-length","list-snoc-image","list-snoc-old-value","list-length-natural",
        "list-length-normalized","to-list-valid","to-list-identity"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      const char *const rules[]={"nat-member","ordinal-successor-comparison","successor-membership"};
      for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)require_set_theory_theorem(s,set_theory_challenge(rules[i]));
      (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
    }else if(homMirrorImage){
      const char *const facts[]={"embedding-occurs-kernel-edge-preserving","ring-mirror-shape","ring-mirror-at","color-reverse-index-bound"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      const char *const lists[]={"list-map-valid","list-map-length","list-map-value","list-length-natural","list-length-normalized","to-list-valid","to-list-identity"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    }else if(homProper){
      const char *const names[]={"embedding-occurs-kernel-rlink","embedding-occurs-kernel-edge-preserving","embedding-occurs-face-injective",
        "embedding-occurs-ambient-valid","map-edge-face-distinct","map-rlink-ring-successor","map-rlink-ring-list-cycle",
        "map-rlink-ring-two-positions","map-rlink-ring-from-face-match","embedding-occurs-patch","embedding-patch-geometry","minimal-map-eligible"};
      for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
      const char *const lists[]={"list-map-cons","list-cons-valid","list-map-valid","list-map-image","list-cons-length","list-map-length",
        "list-path-cons","list-last-at-index","list-length-normalized","list-length-natural","list-injective-range-count","to-list-identity","to-list-valid"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      const char *const cards[]={"finite-singleton","finite-insert","finite-cardinality","cardinality-singleton"};
      for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
      (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
      (void)require_set_theory_theorem(s,set_theory_challenge("successor-injective"));
      (void)arithmetic_successor_one(s);(void)arithmetic_successor_zero(s);
      (void)four_color_ordinal_literal_natural(s,0);(void)four_color_ordinal_literal_member(s,0,1);
      (void)list_cons_image(s,X,Y);(void)four_color_zero_successor_member(s,X);
    }else if(homIntro){
      (void)four_color_finitary_fact(s,"embedding-occurs-kernel-path-image",X,Y);
      (void)four_color_finitary_fact(s,"map-rlink-cycle-from-tail",X,Y);
      const char *const names[]={"list-map-cons","list-cons-valid","list-cons-injective","list-last-or-map","to-list-identity"};
      for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)list_truth(s,names[i],X,Y);
      (void)list_cons_image(s,X,Y);
    }else if(pathImage){
      (void)four_color_finitary_fact(s,"embedding-occurs-kernel-rlink",X,Y);
      (void)four_color_finitary_fact(s,"embedding-occurs-kernel-face-step",X,Y);
      const char *const names[]={"list-map-valid","list-map-image","list-map-length","list-map-value","list-length-normalized","to-list-valid","to-list-identity"};
      for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)list_truth(s,names[i],X,Y);
    }else if(faceLift||kernelLink){
      (void)four_color_finitary_fact(s,"map-ring-kernel-face-contained",X,Y);
      (void)four_color_finitary_fact(s,"embedding-occurs-face-image",X,Y);
      if(kernelLink){
        (void)four_color_finitary_fact(s,"embedding-occurs-kernel-edge-preserving",X,Y);
        (void)four_color_finitary_fact(s,"embedding-occurs-kernel-face-step",X,Y);
      }
    }else if(image){
      const char *const laws[]={"embedding-pre-typed","embedding-pre-faces","orbit-closed-agreement","orbit-image-transport"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    }else if(central){
      const char *const laws[]={"embedding-pre-typed","embedding-pre-faces","embedding-occurs-patch","embedding-patch-valid",
        "embedding-occurs-ambient-valid","embedding-patch-geometry","map-face-band-complement","map-closed-carrier",
        "permutation-orbit-three","map-spoke-inverse","map-minimal-spoke-node"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      (void)fun_injective_values(X,X,Y);
    }else if(cover){
      (void)four_color_finitary_fact(s,"embedding-pre-cover",X,Y);
      (void)four_color_finitary_fact(s,"map-face-band-complement",X,Y);
    }else if(walk){
      const char *const laws[]={"embedding-occurs-central-cover","embedding-pre-connected","embedding-occurs-patch",
        "embedding-patch-valid","embedding-patch-geometry","map-node-face-edge","map-rlink-path-retarget-start"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      const char *const lists[]={"list-snoc-image","list-snoc-valid","list-snoc-length","to-list-identity","list-last-or-snoc"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      (void)four_color_zero_successor_member(s,X);
    }else if(edge){
      const char *const laws[]={"embedding-pre-typed","embedding-occurs-patch","embedding-patch-geometry",
        "minimal-map-eligible","map-closed-carrier"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    }else if(cycle){
      const char *const laws[]={"embedding-occurs-central-walk","map-rlink-path-linear","map-rlink-path-simplify","map-rlink-path-close"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      (void)list_truth(s,"list-last-or-fallback",X,Y);
      (void)list_truth(s,"to-list-identity",X,Y);
    }else if(proper||oriented||rooted){
      const char *const laws[]={"embedding-occurs-patch","embedding-patch-geometry","minimal-map-eligible",
        "embedding-occurs-central-edge","map-rlink-ring-two-positions"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      const char *const lists[]={"list-cons-valid","to-list-identity","list-length-normalized","list-cons-length"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      (void)list_cons_image(s,X,Y);(void)four_color_zero_successor_member(s,X);
      if(oriented||rooted){
        const char *const cuts[]={"embedding-occurs-central-cycle","embedding-occurs-exceptional-proper","embedding-patch-valid",
          "map-disk-node-kernel-side","map-rlink-ring-reverse","ring-mirror-shape","ring-mirror-range"};
        for(unsigned i=0;i<sizeof(cuts)/sizeof(*cuts);++i)(void)four_color_finitary_fact(s,cuts[i],X,Y);
      }
      if(rooted){
        (void)four_color_finitary_fact(s,"map-rlink-ring-root-at-last",X,Y);
        (void)four_color_finitary_fact(s,"ring-mirror-last",X,Y);
        const char *const laws[]={"list-cons-normalized","to-list-valid","to-list-idempotent","list-cons-head"};
        for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)list_truth(s,laws[i],X,Y);
      }
    }else if(splice){
      const char *const laws[]={"embedding-occurs-patch","embedding-patch-valid","map-rlink-ring-list-cycle",
        "map-disk-node-closed","map-spoke-inverse","map-closed-carrier","map-face-band-complement",
        "map-rlink-retarget-end","map-rlink-list-path-snoc"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      const char *const lists[]={"list-cons-valid","to-list-identity","list-cons-length","list-cons-head","list-cycle-path",
        "list-last-or-cons","list-map-valid","list-map-cons","list-cons-injective","list-snoc-injective","list-map-snoc",
        "list-snoc-valid","list-snoc-image"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      (void)list_cons_image(s,X,Y);(void)four_color_zero_successor_member(s,X);
    }else if(child||childContact||childFirst||descent){
      const char *const laws[]={"embedding-occurs-patch","embedding-patch-valid","embedding-patch-geometry",
        "embedding-occurs-splice-data","embedding-occurs-central-edge","map-disk-node-closed","map-disk-node-nesting",
        "map-spoke-inverse","map-closed-carrier","map-face-band-complement","permutation-orbit-three","map-snip-edge-region",
        "map-rlink-path-linear","map-rlink-path-retarget-start","map-rlink-ring-from-face-match","map-rlink-cycle-from-tail"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      const char *const lists[]={"list-cons-valid","to-list-identity","list-map-valid","list-map-image","list-last-or-snoc",
        "list-snoc-valid","list-snoc-image","to-list-idempotent"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      (void)list_cons_image(s,X,Y);
      const char *const cards[]={"finite-subset","finite-cardinality","finite-proper-subset-cardinality"};
      for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
      if(childContact||childFirst){
        const char *const arcs[]={"map-rlink-retarget-end","map-disk-face-disjoint-contained","map-disk-rlink-arc-outside"};
        for(unsigned i=0;i<sizeof(arcs)/sizeof(*arcs);++i)(void)four_color_finitary_fact(s,arcs[i],X,Y);
        const char *const splits[]={"list-first-matching-split","list-concat-path-split","list-concat-injective-split",
          "list-concat-assoc","list-snoc-cons","list-cons-concat","list-concat-valid","list-concat-image",
          "list-map-cons","list-map-concat","list-cons-head","list-cons-length","list-cons-injective",
          "list-last-or-cons","list-cons-positive-in-tail"};
        for(unsigned i=0;i<sizeof(splits)/sizeof(*splits);++i)(void)list_truth(s,splits[i],X,Y);
        (void)four_color_zero_successor_member(s,X);
      }
      if(childFirst){
        const char *const laws[]={"embedding-occurs-central-walk","map-rlink-path-simplify","map-rlink-ring-list-cycle",
          "map-disk-rlink-arc-inside"};
        for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
        const char *const lists[]={"list-last-or-member","list-last-or-fallback","list-path-snoc-split",
          "list-concat-path","list-concat-right-last","list-concat-injective"};
        for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      }
      if(descent){
        const char *const laws[]={"embedding-occurs-first-child","embedding-occurs-second-child-contact",
          "embedding-occurs-second-child-nohit","embedding-occurs-central-triangle","map-edge-face-distinct"};
        for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      }
    }else if(kernelEdge){
      (void)four_color_finitary_fact(s,"embedding-occurs-rooted-exception",X,Y);
      (void)four_color_finitary_fact(s,"embedding-occurs-exception-descent",X,Y);
      (void)require_set_theory_theorem(s,set_theory_challenge("nat-induction"));
      (void)cardinal_truth(s,"nat-cardinality-natural",X,Y);
    }else{
      const char *const laws[]={"embedding-occurs-face-image","embedding-pre-arities","orbit-finite"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      (void)cardinal_truth(s,"finite-cardinality",X,Y);
      (void)cardinal_truth(s,"finite-equal-image-cancel",X,Y);
    }
  }
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},
    {require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},{require_closed_under(s),0,2},{require_permutation_on(s),0,2},
    {require_map_ring_kernel(s),0,2},{require_map_face_band(s),0,2},{require_select(s),2,2},{require_map_region(s),0,2},
    {require_map_configuration_occurs(s),0,2},{require_map_preembedding(s),0,2},{require_map_preembedding_typed(s),0,2},
    {require_map_preembedding_faces(s),0,2},{require_map_preembedding_arities(s),0,2},{require_finite(s),0,1},
    {require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {sets.Disjoint,0,2},{require_map_spoke(s),0,2},{require_map_node_orbit(s),0,2},{require_map_edge(s),0,1},
    {require_map_node(s),0,1},{require_map_closed(s),0,2},{require_map_patch_geometry(s),0,2},{require_map_quasicubic(s),0,2},
    {require_map_edge_central(s),0,2},{require_map_embeddable(s),0,2},{require_is_finite_map(s),0,1},
    {require_map_minimal_counterexample(s),0,1},{require_injective_function(s),0,1},{require_function_domain(s),0,1},
    {require_map_face_closure(s),0,2},{require_map_preembedding_cover(s),0,2},{require_map_preembedding_connected(s),0,2},
    {require_map_rlink_connected(s),0,2},{require_map_rlink_path(s),0,2},{require_map_plain(s),0,1},{require_map_eligible(s),0,1},
    {require_intersection(s),0,2},{require_list_length(s),0,1},{require_list_snoc(s),0,2},{require_list_last_or(s),0,2},
    {require_natural_successor(s),0,1},{require_is_list(s),0,1},{require_map_rlink_simplification(s),0,2},
    {require_list_cons(s),0,2},{require_list_prefix(s),0,2},{require_list_path(s),2,2},{require_list_map(s),2,2},
    {require_map_rlink(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},
    {require_map_bridgeless(s),0,1},{require_map_mirror_ring(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_simple_ring(s),0,2},{require_map_planar(s),0,1},{require_map_connected(s),0,1},{require_list_cycle(s),2,2},
    {require_list_concat(s),0,2},{require_list_singleton(s),0,1},{require_map_disk_edge_interior(s),0,2},
    {require_natural(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolFold pathSuccessor;
  bool ordinaryStep=pathImage||homProper||homPrefixMates||homReverse||homReflect||pentagon||kernelInjective;
  if(ordinaryStep)fol_operators_begin(&pathSuccessor,1,&(FolOperator){require_successor(s),0,1});
  FolFold mirroredIndex;
  if(homMirrorImage)fol_operators_begin(&mirroredIndex,1,&(FolOperator){require_color_reverse_index(s),0,2});
  FolOperator reverseOps[]={{require_list_rotate_once(s),0,1},{require_map_occurrence_hom_ring(s),0,2}};
  FolFold homRotation[sizeof(reverseOps)/sizeof(*reverseOps)];
  bool withHom=homReverse||homShortSide||homEmptyContact||homReflect||homEmptyChild||homEmptyClose||pentagon||homShortClose||fullPath;
  if(withHom)fol_operators_begin(homRotation,sizeof(reverseOps)/sizeof(*reverseOps),reverseOps);
  FolOperator shortSideOps[]={{require_map_disk_face_interior(s),0,2},{require_map_disk_face_exterior(s),0,2},{sets.Image,2,2}};
  FolFold shortSide[sizeof(shortSideOps)/sizeof(*shortSideOps)];
  bool withStrict=homShortSide||homEmptyContact||homEmptyChild||homEmptyClose||pentagon||homShortClose;
  if(withStrict)fol_operators_begin(shortSide,sizeof(shortSideOps)/sizeof(*shortSideOps),shortSideOps);
  FolFold emptyOrder;
  if(homEmptyChild)fol_operators_begin(&emptyOrder,1,&(FolOperator){require_ordinal(s),0,1});
  FolOperator cycleOps[]={{require_ring_cyclic_successor(s),0,1},{require_function_graph(s),2,2}};
  FolFold pentagonFold[sizeof(cycleOps)/sizeof(*cycleOps)];
  if(pentagon)fol_operators_begin(pentagonFold,sizeof(cycleOps)/sizeof(*cycleOps),cycleOps);
  FolOperator fullnessOps[]={{require_list_tail(s),0,1},{require_ordinal(s),0,1},{sets.Image,2,2}};
  FolFold fullnessFold[sizeof(fullnessOps)/sizeof(*fullnessOps)];
  if(fullPath)fol_operators_begin(fullnessFold,sizeof(fullnessOps)/sizeof(*fullnessOps),fullnessOps);
  FolOperator pruneOps[]={{require_list_tail(s),0,1},{require_ordinal(s),0,1},{require_map_occurrence_hom_ring(s),0,2}};
  FolFold pruning[sizeof(pruneOps)/sizeof(*pruneOps)];
  if(homPrune)fol_operators_begin(pruning,sizeof(pruneOps)/sizeof(*pruneOps),pruneOps);
  Symbol goal=get_thm(opened(target,X,Y))->f;
  Theorem result;
  if(kernel)result=logic_close(fol_align_conclusion(occurrence_kernel_face_closed(s,X,Y),goal));
  else {
    ThmBody rule=view(goal,boolean.Impl);
    Theorem input=logic_assume(rule.x),rest=contained||homClose?0:logic_and_right(input);
    if(kernelCubic){
      Symbol m=p0(X),r=p1(X);
      OccurrenceFaces faces={.s=s,.source=m,.old=occurrence_face_space(s,m,rule.x),.at=require_graph_apply(s)};
      OccurrenceNodes data={.faces=&faces,.node=unary(require_map_node(s),m),.ring=r,.quasicubic=logic_and_left(input)};
      result=occurrence_node_cubic(&data,Y,rest);
    }else if(morphismPredecessor){
      Symbol source=p0(X),target=p1(X),m=p0(source),r=p1(source),a=p0(target),h=p1(target);
      Symbol K=term(require_map_ring_kernel(s),m,r),pre=pair(m,pair(a,K)),g=rule.x;
      Theorem valid=logic_and_left(input),properties=logic_and_left(rest);
      Theorem kernel=fact(s,"map-ring-kernel-face-closed",m,r,g);
      OccurrenceFaces morphism={.s=s,.g=g,.source=m,.target=a,.graph=h,.kernel=K,.pre=pre,.at=require_graph_apply(s),
        .anchor=Y,.anchorIn=logic_and_right(rest),.old=occurrence_face_space(s,m,g),.next=occurrence_face_space(s,a,g),
        .typed=logic_and_left(properties),.faces=logic_and_right(properties),.kernelSubset=logic_and_left(kernel)};
      result=kernel_face_predecessor(&morphism,source,logic_and_left(valid),logic_and_right(valid));
    }else if(contained)result=occurrence_kernel_face_contained(s,input);
    else if(homEmptyClose)result=occurrence_empty_hom_close(s,rule);
    else if(fullPath)result=occurrence_kernel_full_path(s,rule);
    else if(full)result=occurrence_kernel_full_radius(s,input);
    else if(kernelInjective){
      Theorem points=logic_and_right(rest),equal=logic_and_right(points);
      OccurrenceFaces faces=occurrence_faces(s,p0(Y),logic_and_left(input),logic_and_left(points),OCCURRENCE_PREEMBEDDING);
      result=occurrence_kernel_injective(&faces,p1(Y),logic_and_left(rest),logic_and_left(equal),logic_and_right(equal));
    }
    else if(homShortClose){
      Symbol h=both(rule.x,neg(rule.y));
      Theorem seen=logic_assume(h),initial=logic_and_left(seen),data=logic_and_right(initial),facts=logic_and_right(data);
      OccurrenceFaces faces=occurrence_faces(s,p0(Y),logic_and_left(initial),0,OCCURRENCE_PREEMBEDDING);
      Theorem impossible=occurrence_short_hom_close(&faces,logic_and_left(data),logic_and_left(facts),logic_and_right(facts),logic_and_right(seen));
      Theorem no=hom_negated(neg(rule.y),impossible);
      result=fol_rewrite(no,boolean_equation(neg(neg(rule.y)),rule.y,1,&rule.y));
    }
    else if(pentagon){
      Symbol h=both(rule.x,neg(rule.y)),root=p0(Y);
      Theorem all=logic_assume(h),gave=logic_and_left(all),rest=logic_and_right(gave),data=logic_and_right(rest),last=logic_and_right(data);
      OccurrenceFaces faces=occurrence_faces(s,p0(root),logic_and_left(gave),0,OCCURRENCE_PREEMBEDDING);
      OccurrenceHomRing ring=occurrence_hom_ring(&faces,p0(root),p1(root));
      Theorem impossible=occurrence_pentagon_hom_close(&ring,root,p1(Y),logic_and_left(rest),logic_and_left(data),
        logic_and_left(last),logic_and_right(last),logic_and_right(all));
      Theorem no=hom_negated(neg(rule.y),impossible);
      result=fol_rewrite(no,boolean_equation(neg(neg(rule.y)),rule.y,1,&rule.y));
    }
    else if(spokeLift||spokeClose){
      Theorem body=logic_and_right(rest),data=logic_and_right(body);
      OccurrenceFaces faces=occurrence_faces(s,p0(Y),logic_and_left(input),logic_and_left(body),OCCURRENCE_PREEMBEDDING);
      Theorem minimal=logic_and_left(rest),yIn=logic_and_left(data),facts=logic_and_right(data);
      result=spokeLift?occurrence_spoke_link_lift(&faces,p1(Y),minimal,yIn,facts):occurrence_spoke_link_close(&faces,p1(Y),minimal,yIn,facts);
    }
    else if(homMirrorImage)result=hom_mirror_image(s,input);
    else if(homPrefixMates)result=hom_kernel_prefix_mates(s,input);
    else if(homClose){
      OccurrenceFaces faces={.s=s,.g=rule.x,.source=p0(p0(X)),.target=p0(p1(X)),.graph=p1(p1(X)),.at=require_graph_apply(s)};
      OccurrenceHomRing ring=occurrence_hom_ring(&faces,p0(Y),p1(Y));
      result=hom_ambient_closing_link(&ring,input);
    }
    else if(faceStep){
      OccurrenceFaces faces=occurrence_faces(s,Y,logic_and_left(input),rest,OCCURRENCE_FACE_ROWS);
      result=occurrence_kernel_face_step(&faces);
    }else if(predecessor){
      OccurrenceFaces faces=occurrence_faces(s,Y,logic_and_left(input),rest,OCCURRENCE_PREEMBEDDING);
      result=occurrence_kernel_face_predecessor(&faces);
    }else if(faceLift){
      OccurrenceFaces faces=occurrence_faces(s,p0(Y),logic_and_left(input),logic_and_left(rest),OCCURRENCE_PREEMBEDDING);
      result=occurrence_kernel_lift_face(&faces,p1(Y),logic_and_right(rest),rule.y);
    }else if(pathImage){
      Theorem data=logic_and_right(rest);
      OccurrenceFaces faces=occurrence_faces(s,Y,logic_and_left(input),0,OCCURRENCE_PREEMBEDDING);
      result=occurrence_kernel_path_image(&faces,logic_and_left(rest),logic_and_left(data),logic_and_right(data));
    }else if(homReflect){
      Symbol occ=p0(X),root=p1(X),u=p0(Y),z=p1(Y);
      OccurrenceFaces faces=occurrence_faces_at(s,occ,u,logic_and_left(input),0,OCCURRENCE_PREEMBEDDING);
      OccurrenceHomRing ring=occurrence_hom_ring(&faces,p0(root),p1(root));
      Theorem fields=logic_and_right(rest);
      result=hom_reflect_link(&ring,occ,root,u,z,logic_and_left(rest),logic_and_left(fields),logic_and_right(fields));
    }else if(homIntro||homProper||homReverse||homPrune||homShortSide||homEmptyContact||homEmptyChild){
      OccurrenceFaces faces=occurrence_faces(s,p0(Y),logic_and_left(input),0,OCCURRENCE_PREEMBEDDING);
      OccurrenceHomRing ring=occurrence_hom_ring(&faces,p0(Y),p1(Y));
      Theorem data=logic_and_right(rest);
      if(homPrune)result=hom_prune_collision(&ring,logic_and_left(rest),data,rule.y);
      else if(homEmptyContact||homEmptyChild){
        Theorem defect=logic_and_right(data);
        Theorem given=logic_and_left(data),minimal=logic_and_left(rest),no=logic_and_left(defect),empty=logic_and_right(defect);
        result=homEmptyChild?occurrence_empty_hom_child(&ring,given,minimal,no,empty,rule.y):occurrence_empty_hom_contact(&ring,given,minimal,no,empty,rule.y);
      }
      else if(homShortSide){
        Theorem defect=logic_and_right(data);
        result=occurrence_short_hom_side(&ring,logic_and_left(data),logic_and_left(rest),logic_and_left(defect),logic_and_right(defect),rule.y);
      }
      else if(homReverse)result=occurrence_hom_reverse(&ring,logic_and_left(rest),logic_and_left(data),logic_and_right(data),rule.y);
      else if(homProper)result=occurrence_hom_proper(&ring,logic_and_left(rest),logic_and_left(data),logic_and_right(data));
      else result=occurrence_hom_intro(&ring,logic_and_left(rest),data);
    }else if(kernelLink){
      Theorem data=logic_and_right(rest),last=logic_and_right(data);
      OccurrenceFaces faces=occurrence_faces(s,p0(Y),logic_and_left(input),logic_and_left(data),OCCURRENCE_PREEMBEDDING);
      result=occurrence_kernel_rlink(&faces,p1(Y),logic_and_left(rest),logic_and_left(last),logic_and_right(last));
    }else if(central){
      Theorem m=logic_and_left(rest),tail=logic_and_right(rest),inside=logic_and_left(tail),edges=logic_and_right(tail);
      OccurrenceFaces faces=occurrence_faces(s,Y,logic_and_left(input),logic_and_left(inside),OCCURRENCE_FACE_ROWS);
      Theorem points=logic_and_right(inside);
      result=occurrence_central_triangle(&faces,m,logic_and_left(points),logic_and_right(points),logic_and_left(edges),logic_and_right(edges));
    }else if(image){
      OccurrenceFaces faces=occurrence_faces(s,Y,logic_and_left(input),rest,OCCURRENCE_FACE_ROWS);
      result=occurrence_orbit_image(&faces);
    }else if(cover){
      OccurrenceFaces faces=occurrence_faces(s,Y,logic_and_left(input),rest,OCCURRENCE_PREEMBEDDING);
      result=occurrence_central_cover(&faces,rule.y);
    }else if(walk){
      Symbol x=p0(Y),y=p1(Y),m=p0(p0(X)),ex=term(require_graph_apply(s),unary(require_map_edge(s),m),x);
      Theorem inside=logic_and_right(rest);
      OccurrenceFaces faces=occurrence_faces(s,ex,logic_and_left(input),logic_and_left(inside),OCCURRENCE_PREEMBEDDING);
      result=occurrence_central_walk(&faces,x,y,logic_and_left(rest),logic_and_right(inside),rule.y);
    }else if(edge){
      OccurrenceFaces faces=occurrence_faces(s,Y,logic_and_left(input),0,OCCURRENCE_TYPED);
      result=occurrence_central_edge(&faces,logic_and_left(rest),logic_and_right(rest));
    }else if(cycle){
      OccurrenceFaces faces=occurrence_faces(s,Y,logic_and_left(input),logic_and_left(rest),OCCURRENCE_PREEMBEDDING);
      result=occurrence_central_cycle(&faces,logic_and_right(rest),rule.y);
    }else if(proper){
      Symbol x=p0(Y),p=p1(Y);
      Theorem exceptional=logic_and_right(rest),a=logic_and_right(exceptional),b=logic_and_right(a);
      OccurrenceFaces faces=occurrence_faces(s,x,logic_and_left(input),logic_and_left(exceptional),OCCURRENCE_PREEMBEDDING);
      result=occurrence_exceptional_proper(&faces,x,p,logic_and_left(rest),logic_and_left(a),logic_and_left(b),logic_and_right(b));
    }else if(oriented||rooted){
      Theorem shape=logic_and_right(rest),bad=logic_and_right(shape);
      OccurrenceFaces faces=occurrence_faces(s,Y,logic_and_left(input),logic_and_left(shape),OCCURRENCE_PREEMBEDDING);
      result=occurrence_oriented_exception(&faces,logic_and_left(rest),logic_and_left(bad),logic_and_right(bad),rule.y,rooted);
    }else if(splice){
      Symbol x=p0(Y),p=p1(Y);
      OccurrenceFaces faces=occurrence_faces(s,x,logic_and_left(input),0,OCCURRENCE_PREEMBEDDING);
      result=occurrence_splice_data(&faces,x,p,logic_and_left(rest),logic_and_right(rest));
    }else if(child||childContact||childFirst||descent){
      Symbol x=p0(Y),p=p1(Y);
      Theorem data=logic_and_right(rest),nodes=logic_and_right(data),area=logic_and_right(nodes),known=logic_and_right(area);
      OccurrenceFaces faces=occurrence_faces(s,x,logic_and_left(input),0,OCCURRENCE_PREEMBEDDING);
      OccurrenceChildGeometry geometry=occurrence_child_geometry(&faces,x,p,logic_and_left(rest),
        logic_and_left(data),logic_and_left(nodes),logic_and_left(area));
      Theorem next=logic_and_right(known);
      if(descent)result=child_descent(&geometry,rule.y,logic_and_left(known),next);
      else if(childFirst)result=child_first_next(&geometry,rule.y,logic_and_left(known),next);
      else if(childContact)result=child_second_at_contact(&geometry,rule.y,logic_and_left(known),logic_and_left(next),logic_and_right(next));
      else result=child_nohit_second(&geometry,rule.y,logic_and_left(known),logic_and_left(next),logic_and_right(next));
    }else if(kernelEdge){
      Theorem inside=logic_and_right(rest);
      OccurrenceFaces faces=occurrence_faces(s,Y,logic_and_left(input),logic_and_left(inside),OCCURRENCE_PREEMBEDDING);
      result=occurrence_edge_kernel_law(&faces,logic_and_left(rest),inside,rule.y);
    }else{
      OccurrenceFaces faces=occurrence_faces(s,p0(Y),logic_and_left(input),logic_and_left(rest),OCCURRENCE_FACE_ARITIES);
      Theorem keys=logic_and_right(rest);
      result=occurrence_face_cancel(&faces,p1(Y),logic_and_left(keys),logic_and_right(keys));
    }
    result=fol_align_conclusion(result,rule.y);
  }
  if(homPrune)fol_operators_end(pruning,sizeof(pruneOps)/sizeof(*pruneOps));
  if(fullPath)fol_operators_end(fullnessFold,sizeof(fullnessOps)/sizeof(*fullnessOps));
  if(pentagon)fol_operators_end(pentagonFold,sizeof(cycleOps)/sizeof(*cycleOps));
  if(homEmptyChild)fol_operators_end(&emptyOrder,1);
  if(withStrict)fol_operators_end(shortSide,sizeof(shortSideOps)/sizeof(*shortSideOps));
  if(withHom)fol_operators_end(homRotation,sizeof(reverseOps)/sizeof(*reverseOps));
  if(homMirrorImage)fol_operators_end(&mirroredIndex,1);
  if(ordinaryStep)fol_operators_end(&pathSuccessor,1);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
