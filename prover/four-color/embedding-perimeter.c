#include "internal.h"
#include "ring-normalization-proof.h"
#include "definitions/auxiliary.h"
#include "definitions/four-color/contracts.h"
#include "definitions/four-color/embedding.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/patch.h"
#include "definitions/four-color/replacements.h"
#include "definitions/four-color/snip.h"
#include "definitions/four-color/spoke.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
#include "definitions/lists.h"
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
static Theorem chain(Theorem first,Theorem second){
  ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
  return logic_eq_transitive(first,fol_align_conclusion(second,eq_value(a.y,b.y)));
}
static Theorem rewrite(Theorem proof,Theorem relative){
  return logic_eq_rewrite(fol_align_conclusion(proof,view(get_thm(relative)->y,equality_axioms.Eq).x),relative);
}

static Theorem perimeter_set(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const DefinitionChallenge *c=set_theory_challenge(name);
  Symbol op=definition_require(s,&c->recipe);
  Theorem law=proof_template_instantiate(proof_equation(require_set_theory_theorem(s,c)),x,y);
  return fol_rewrite(truth(g,law),opened(op,x,y));
}

typedef struct {
  DefinitionState *s;
  Symbol m,r,darts,rim,edge,node,face,at,orbit;
  Theorem patch,valid,planar,bridgeless,plain,connected,quasicubic,simple,range,finite,edgePerm,nodePerm,facePerm;
} EmbeddingPerimeter;

static EmbeddingPerimeter embedding_perimeter(DefinitionState *s,Symbol m,Symbol r,Theorem patch){
  Symbol g=get_thm(patch)->x,geometry=require_map_patch_geometry(s),simple=require_map_simple_ring(s);
  Symbol D=unary(require_map_darts(s),m),rim=unary(require_function_image(s),unary(require_to_list(s),r));
  Theorem valid=apply(fact(s,"embedding-patch-valid",m,r,g),patch);
  Theorem geom=fol_rewrite(apply(fact(s,"embedding-patch-geometry",m,r,g),patch),opened(geometry,m,r));
  Theorem fields=logic_and_right(logic_and_right(geom)),rest=logic_and_right(logic_and_right(fields));
  Theorem nodeRing=logic_and_left(rest);
  Theorem range=logic_and_left(fol_rewrite(nodeRing,opened(simple,m,r)));
  Theorem perms=fact(s,"map-permutations",m,Y,g),parts=logic_and_right(logic_and_right(perms));
  return (EmbeddingPerimeter){.s=s,.m=m,.r=r,.darts=D,.rim=rim,.edge=unary(require_map_edge(s),m),
    .node=unary(require_map_node(s),m),.face=unary(require_map_face(s),m),.at=require_graph_apply(s),
    .orbit=require_finite_orbit(s),.patch=patch,.valid=valid,.planar=logic_and_left(geom),
    .bridgeless=logic_and_left(logic_and_right(geom)),.plain=logic_and_left(fields),
    .connected=logic_and_left(logic_and_right(fields)),.quasicubic=logic_and_right(rest),.simple=nodeRing,.range=range,
    .finite=logic_and_left(perms),.edgePerm=logic_and_left(logic_and_right(perms)),
    .nodePerm=logic_and_left(parts),.facePerm=logic_and_right(parts)};
}

static Theorem perimeter_dart(const EmbeddingPerimeter *p,Symbol x,Theorem on){
  Symbol g=get_thm(on)->x;
  Theorem rule=apply(truth(g,set_subset_eliminate(x,p->rim,p->darts)),logic_weaken(g,p->range));
  return apply(rule,on);
}

static Theorem perimeter_selection_member(DefinitionState *s,Theorem definition,Symbol x){
  ThmBody parts=view(get_thm(definition)->f,require_select(s));
  Theorem move=proof_congruence(sets.In,proof_refl(x),definition);
  Theorem read=set_select_membership(x,parts.x,parts.y);
  Theorem evaluated=proof_congruence(boolean.And,proof_refl(set_in(x,parts.x)),fol_evaluate(x,parts.y));
  return proof_trans(proof_trans(move,read),evaluated);
}

static Theorem perimeter_closed_value(const EmbeddingPerimeter *p,Symbol set,Symbol field,Symbol x,
    Theorem closed,Theorem in){
  Theorem rows=fol_rewrite(closed,opened(require_closed_under(p->s),set,field));
  return apply(fol_all_eliminate(rows,x),in);
}

static Theorem perimeter_node_closed(const EmbeddingPerimeter *p,Symbol x,Theorem on){
  DefinitionState *s=p->s;
  Symbol g=get_thm(on)->x,b=context.Bvar0,m=p->m,D=p->darts,N=p->node;
  Symbol nodeClass=term(require_map_node_orbit(s),m,x),nodeSpace=pair(D,N),rawClass=term(p->orbit,nodeSpace,x);
  Theorem rim=apply(fact(s,"map-simple-node-ring-orbit",pair(m,p->r),x,g),
    bool_implications_conjoin(logic_weaken(g,p->simple),on));
  Theorem display=exact(g,opened(require_map_node_orbit(s),m,x));
  display=fol_align_conclusion(display,eq_value(nodeClass,rawClass));
  Theorem onD=apply(fact(s,"permutation-closed-carrier",D,N,g),logic_weaken(g,p->nodePerm));
  Theorem closed=apply(fact(s,"orbit-closed",nodeSpace,x,g),onD);
  Theorem toRim=fol_object_congruence(logic_eq_symmetry(chain(rim,display)),term(require_closed_under(s),b,ctx_lift(N)));
  return rewrite(closed,toRim);
}

static Theorem perimeter_node_inverse(const EmbeddingPerimeter *p,Symbol x,Theorem on){
  Symbol g=get_thm(on)->x,nodeSpace=pair(p->darts,p->node);
  Theorem input=bool_implications_conjoin(logic_weaken(g,p->finite),bool_implications_conjoin(logic_weaken(g,p->nodePerm),
    bool_implications_conjoin(logic_weaken(g,p->range),perimeter_node_closed(p,x,on))));
  return apply(fact(p->s,"permutation-closed-inverse",nodeSpace,p->rim,g),input);
}

static Theorem perimeter_edge_returns(const EmbeddingPerimeter *p,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x;
  Theorem plain=fol_rewrite(logic_weaken(g,p->plain),opened(require_map_plain(p->s),p->m,p->m));
  return logic_and_left(apply(fol_all_eliminate(plain,x),live));
}

static Theorem perimeter_face_step(const EmbeddingPerimeter *p,Symbol x,Theorem live){
  DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,m=p->m,D=p->darts,F=p->face,space=pair(D,F),y=term(p->at,F,x),op=require_map_face_orbit(s);
  Symbol from=term(p->orbit,space,x),to=term(p->orbit,space,y);
  Theorem carrier=apply(fact(s,"permutation-closed-carrier",D,F,g),logic_weaken(g,p->facePerm));
  Theorem closed=apply(fact(s,"orbit-closed",space,x,g),carrier);
  Theorem self=apply(fact(s,"orbit-self",space,x,g),live);
  Theorem member=perimeter_closed_value(p,from,F,x,closed,self);
  Theorem input=bool_implications_conjoin(logic_weaken(g,p->finite),bool_implications_conjoin(logic_weaken(g,p->facePerm),member));
  Theorem equal=apply(fact(s,"orbit-equal",space,pair(x,y),g),input);
  equal=fol_align_conclusion(equal,eq_value(from,to));
  return chain(chain(exact(g,opened(op,m,y)),logic_eq_symmetry(equal)),exact(g,proof_symm(opened(op,m,x))));
}

static Theorem perimeter_fixed_face(const EmbeddingPerimeter *p,Symbol x,Theorem on,Theorem mateOn){
  DefinitionState *s=p->s;
  Symbol g=get_thm(on)->x,m=p->m,E=p->edge,F=p->face,at=p->at,b=context.Bvar0;
  Symbol e=term(at,E,x),f=term(at,F,x),inverse=unary(require_inverse(s),p->node);
  Theorem live=perimeter_dart(p,x,on),eLive=perimeter_dart(p,e,mateOn);
  Theorem back=perimeter_edge_returns(p,x,live);
  Theorem nBack=apply(fact(s,"map-node-inverse-normalized",m,e,g),bool_implications_conjoin(logic_weaken(g,p->valid),eLive));
  Theorem same=chain(nBack,fol_object_congruence(back,term(at,ctx_lift(F),b)));
  Theorem from=perimeter_closed_value(p,p->rim,inverse,e,perimeter_node_inverse(p,x,on),mateOn);
  Theorem fOn=rewrite(from,logic_eq_argument(sets.In,same,p->rim,false));
  Theorem sameFace=perimeter_face_step(p,x,live);
  Theorem data=bool_implications_conjoin(logic_weaken(g,p->simple),bool_implications_conjoin(fOn,bool_implications_conjoin(on,sameFace)));
  return apply(fact(s,"map-simple-node-ring-face-unique",pair(m,p->r),pair(f,x),g),data);
}

static Theorem perimeter_singleton_arity(const EmbeddingPerimeter *p,Symbol x,Theorem on,Theorem fixed){
  DefinitionState *s=p->s;
  Symbol g=get_thm(on)->x,b=context.Bvar0,m=p->m,D=p->darts,F=p->face,faceSpace=pair(D,F);
  Symbol faceClass=term(require_map_face_orbit(s),m,x),rawClass=term(p->orbit,faceSpace,x),one=set_singleton(x);
  Theorem onD=apply(fact(s,"permutation-closed-carrier",D,F,g),logic_weaken(g,p->facePerm));
  Theorem law=apply(fact(s,"orbit-fixed-singleton",faceSpace,x,g),bool_implications_conjoin(onD,perimeter_dart(p,x,on)));
  Theorem collapsed=rewrite(fixed,logic_eq_symmetry(law));
  Theorem view=fol_align_conclusion(exact(g,opened(require_map_face_orbit(s),m,x)),eq_value(faceClass,rawClass));
  Theorem size=fol_object_congruence(chain(view,collapsed),unary(require_nat_cardinality(s),b));
  Theorem typed=truth(g,cardinal_truth(s,"finite-singleton",x,Y));
  Theorem ordinal=apply(truth(g,cardinal_truth(s,"finite-cardinality",one,Y)),typed);
  return chain(chain(size,ordinal),truth(g,cardinal_truth(s,"cardinality-singleton",x,Y)));
}

static Theorem perimeter_edge_off(const EmbeddingPerimeter *p,Symbol x,Theorem on){
  DefinitionState *s=p->s;
  Symbol g=get_thm(on)->x,test=set_in(term(p->at,p->edge,x),p->rim),h=both(g,test);
  Symbol one=boolean.True,two=definition_symbol(s,"set.Two"),arities=require_map_ring_arities(s);
  Theorem rim=logic_weaken(h,on),mate=logic_and_right(logic_assume(h));
  Theorem fixed=perimeter_fixed_face(p,x,rim,mate);
  Theorem size=perimeter_singleton_arity(p,x,rim,fixed);
  Theorem bounds=apply(fact(s,"embedding-patch-arities",p->m,p->r,h),logic_weaken(h,p->patch));
  bounds=fol_rewrite(bounds,opened(arities,p->m,p->r));
  Theorem min=logic_and_left(apply(fol_all_eliminate(bounds,x),rim));
  Theorem impossibleSize=rewrite(min,logic_eq_argument(sets.In,size,two,true));
  Theorem successor=perimeter_set(s,"successor-membership",one,one,h);
  Theorem yes=logic_or_intro(truth(h,eq_reflexive(one)),set_in(one,one),true);
  Theorem oneInTwo=rewrite(rewrite(yes,logic_eq_symmetry(successor)),logic_eq_argument(sets.In,exact(h,arithmetic_successor_one(s)),one,true));
  Theorem absent=perimeter_set(s,"membership-asymmetric",one,two,h);
  Theorem bad=logic_contradiction(bool_implications_conjoin(oneInTwo,impossibleSize),absent,boolean.False);
  return fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

#include "embedding-radius-path.inc"
#include "embedding-edge-word.inc"
#include "embedding-source-disk.inc"
#include "embedding-source-empty.inc"
#include "contract-ring-child.inc"
#include "contract-ring-interior.inc"
#include "contract-ring-sides.inc"
#include "contract-ring-length.inc"
#include "contract-ring-short.inc"
#include "contract-pentagon-center.inc"
#include "contract-pentagon-endpoints.inc"
#include "contract-triad.inc"
#include "contract-no-ring.inc"
#include "embedding-source-nonempty.inc"
#include "embedding-source-chord.inc"
#include "embedding-perimeter-incidence.inc"
#include "embedding-kernel-incidence.inc"
#include "embedding-boundary-cases.inc"
#include "embedding-source-disk-data.inc"
#include "embedding-source-contract-faces.inc"
#include "embedding-source-disk-coloring.inc"
#include "embedding-source-disk-colors.inc"

Theorem four_color_embedding_perimeter(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  if(!strcmp(name,"embedding-patch-kernel-mate-off")||!strcmp(name,"embedding-patch-disk-face-membership"))
    return theory_scratch_return(mark,embedding_source_contract_face(s,target,!strcmp(name,"embedding-patch-kernel-mate-off")));
  if(!strcmp(name,"map-contract-ring-rooted-interior"))return theory_scratch_return(mark,contract_interior_rooted(s,target));
  if(!strcmp(name,"map-contract-ring-nontrivial"))return theory_scratch_return(mark,contract_ring_nontrivial(s,target));
  if(!strcmp(name,"map-rlink-ring-reverse-proper"))return theory_scratch_return(mark,proper_mirror_ring(s,target));
  if(!strcmp(name,"map-snip-pentagon-center-band"))return theory_scratch_return(mark,pentagon_center_band(s,target));
  if(!strcmp(name,"map-contract-ring-endpoint-band"))return theory_scratch_return(mark,contract_ring_endpoint_band(s,target));
  if(!strcmp(name,"map-contract-triad-band-impossible"))return theory_scratch_return(mark,contract_triad_band_impossible(s,target));
  if(!strcmp(name,"map-four-contract-no-ring")||!strcmp(name,"map-valid-contract-no-ring"))
    return theory_scratch_return(mark,contract_no_ring_theorem(s,target,!strcmp(name,"map-four-contract-no-ring")));
  if(!strcmp(name,"map-contract-ring-tail-injection")||!strcmp(name,"map-contract-ring-length"))
    return theory_scratch_return(mark,contract_ring_measure(s,target,!strcmp(name,"map-contract-ring-tail-injection")));
  if(!strcmp(name,"map-contract-ring-five")||!strcmp(name,"map-short-contract-no-ring"))
    return theory_scratch_return(mark,contract_ring_small(s,target,!strcmp(name,"map-contract-ring-five")));
  if(!strcmp(name,"embedding-patch-source-disk-nonempty"))return theory_scratch_return(mark,source_interior_nonempty(s,target));
  if(!strcmp(name,"embedding-patch-source-chordless"))return theory_scratch_return(mark,source_perimeter_chordless(s,target));
  if(!strcmp(name,"embedding-patch-perimeter-dart-count"))return theory_scratch_return(mark,source_perimeter_incidence(s,target,false));
  if(!strcmp(name,"embedding-patch-kernel-incidence-bounds"))return theory_scratch_return(mark,source_perimeter_incidence(s,target,true));
  bool radius=!strcmp(name,"embedding-patch-kernel-radius-path");
  bool edgeRing=!strcmp(name,"embedding-patch-perimeter-edge-ring");
  bool edgeDisk=!strcmp(name,"embedding-patch-perimeter-edge-disk");
  bool contractChild=!strcmp(name,"map-contract-ring-empty-child");
  bool emptyChild=contractChild||!strcmp(name,"embedding-patch-source-empty-child");
  bool offNode=!strcmp(name,"embedding-patch-off-perimeter-node"),offCases=!strcmp(name,"embedding-patch-off-perimeter-kernel-cases");
  bool kernelOff=!strcmp(name,"embedding-patch-kernel-off-perimeter");
  bool diskData=!strcmp(name,"embedding-patch-disk-data");
  bool diskContract=!strcmp(name,"embedding-patch-contract-disk-colors");
  bool diskColor=!strcmp(name,"embedding-patch-disk-coloring"),diskColors=diskContract||!strcmp(name,"embedding-patch-disk-colors");
  if(!contractChild){
    (void)four_color_finitary_fact(s,"embedding-patch-valid",X,Y);
    (void)four_color_finitary_fact(s,"embedding-patch-geometry",X,Y);
  }
  (void)four_color_finitary_fact(s,"map-permutations",X,Y);
  (void)four_color_finitary_fact(s,"orbit-equal",X,Y);
  if(contractChild){
    const char *const geo[]={"minimal-map-eligible","minimal-map-noncolorable","map-counterexample-valid","map-minimal-connected",
      "map-minimal-cubic","map-sparse-node-separated","contract-endpoints-list"};
    for(unsigned i=0;i<sizeof(geo)/sizeof(*geo);++i)(void)four_color_finitary_fact(s,geo[i],X,Y);
  }
  if(diskData){
    const char *const names[]={"embedding-patch-perimeter-edge-ring","embedding-patch-perimeter-edge-disk","map-snip-disk-valid",
      "map-snip-disk-edge-cycle","map-snip-disk-component","map-connected-from-singleton"};
    for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
    const char *const lists[]={"list-length-natural","list-length-normalized","list-empty","list-length-empty","to-list-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    Symbol len=require_list_length(s);
    (void)list_empty_from_length(s,X,logic_assume(eq_value(unary(len,X),boolean.False)));
    (void)require_set_theory_theorem(s,set_theory_challenge("ordinal-zero-order"));
    (void)fun_graph_injective(s,X,Y);(void)fun_empty_properties();
  }else if(diskColor||diskColors){
    const char *const laws[]={"embedding-patch-disk-data","embedding-patch-perimeter-edge-disk","embedding-patch-perimeter-edge-ring",
      "map-rotation-products","map-snip-disk-face-transport","map-coloring-face-orbit","permutation-closed-carrier"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const lists[]={"list-map-valid","list-map-image","list-map-length","list-map-value","to-list-identity",
      "to-list-valid","list-length-normalized","list-length-valid","list-cyclic-index","list-length-natural"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    if(diskColors){
      const char *const seam[]={"boundary-color-word","boundary-color-value","natural-cyclic-indices","ring-rotate-back-shape",
        "ring-rotate-back-at","ring-rotate-back-inverses","ring-rotate-trace","color-trace-list"};
      for(unsigned i=0;i<sizeof(seam)/sizeof(*seam);++i)(void)four_color_finitary_fact(s,seam[i],X,Y);
    }
  }else if(offNode||offCases||kernelOff){
    const char *const laws[]={"map-simple-node-ring-orbit","permutation-closed-carrier","orbit-closed","permutation-closed-inverse",
      "map-node-inverse-normalized","map-rotation-products","permutation-orbit-three","map-closed-carrier","orbit-self","map-face-band-complement"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    if(offCases){
      const char *const cases[]={"embedding-patch-off-perimeter-node","embedding-patch-source-chordless","map-simple-node-ring-face-unique",
        "orbit-period-two-count","embedding-patch-arities","map-ring-kernel-face-contained"};
      for(unsigned i=0;i<sizeof(cases)/sizeof(*cases);++i)(void)four_color_finitary_fact(s,cases[i],X,Y);
      (void)require_set_theory_theorem(s,set_theory_challenge("membership-irreflexive"));
    }
  }else if(radius){
    const char *const laws[]={"map-ring-kernel-face-closed","orbit-least","map-closed-carrier",
      "map-rlink-ring-from-face-match","map-rlink-list-path-snoc"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const lists[]={"list-last-or-empty","list-length-empty","list-path-cons","list-empty","to-list-identity",
      "list-snoc-valid","list-snoc-image","list-snoc-length","list-last-or-snoc"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  }else if(edgeRing||edgeDisk||emptyChild){
    const char *const laws[]={"map-simple-node-ring-orbit","map-simple-node-ring-face-unique","map-simple-node-ring-face-indices",
      "permutation-closed-carrier","orbit-closed","permutation-closed-inverse","map-node-inverse-normalized","orbit-self",
      "map-rotation-products","map-rlink-ring-from-face-match"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const lists[]={"list-map-valid","list-map-length","list-map-value","list-map-image",
      "to-list-valid","to-list-identity","list-length-normalized","list-cyclic-index"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)fun_graph_injective(s,X,Y);
    if(edgeDisk){
      const char *const cut[]={"embedding-patch-perimeter-edge-off","embedding-patch-perimeter-edge-ring",
        "map-rlink-ring-two-positions","ring-mirror-shape","ring-mirror-range","map-disk-node-least",
        "map-disk-node-closed","map-snip-reverse-cut"};
      for(unsigned i=0;i<sizeof(cut)/sizeof(*cut);++i)(void)four_color_finitary_fact(s,cut[i],X,Y);
    }
    if(emptyChild){
      const char *const facts[]={"map-rlink-ring-list-cycle","map-disk-node-closed","map-disk-edge-closed","permutation-orbit-three",
        "map-edge-face-distinct","map-rlink-ring-face-unique"};
      for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
      if(!contractChild){
        (void)four_color_finitary_fact(s,"orbit-period-two-count",X,Y);
        (void)four_color_finitary_fact(s,"embedding-patch-arities",X,Y);
      }
      const char *const cuts[]={"map-disk-rim-invariance",
        "map-rlink-ring-proper-rim-length","map-snip-chord-cut","map-snip-chord-cut-strict","ring-rotate-cons","ring-rotate-rlink",
        "ring-rotate-range","ring-rotate-shape"};
      for(unsigned i=0;i<sizeof(cuts)/sizeof(*cuts);++i)(void)four_color_finitary_fact(s,cuts[i],X,Y);
      const char *const lists[]={"list-nonempty-decomposition","list-cons-normalized","list-cons-valid","list-cons-length","list-concat-valid",
        "list-concat-image","list-cycle-path","list-path-cons","list-first-matching-split","list-concat-assoc","list-snoc-cons",
        "list-cons-concat","list-snoc-length","list-concat-empty-left","list-concat-cons-shorter"};
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      (void)list_cons_image(s,X,Y);(void)four_color_zero_successor_member(s,X);(void)arithmetic_successor_zero(s);
      (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
      (void)require_set_theory_theorem(s,set_theory_challenge("nat-zero"));
      (void)require_set_theory_theorem(s,set_theory_challenge("membership-irreflexive"));
    }
  }else{
    theory_require(!strcmp(name,"embedding-patch-perimeter-edge-off"),"embedding perimeter theorem");
    const char *const laws[]={"embedding-patch-arities","map-simple-node-ring-orbit","map-simple-node-ring-face-unique",
      "permutation-closed-carrier","orbit-closed","permutation-closed-inverse","map-node-inverse-normalized","orbit-self","orbit-fixed-singleton"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const cards[]={"finite-singleton","finite-cardinality","cardinality-singleton"};
    for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
    const char *const setlaws[]={"successor-membership","membership-asymmetric"};
    for(unsigned i=0;i<sizeof(setlaws)/sizeof(*setlaws);++i)(void)require_set_theory_theorem(s,set_theory_challenge(setlaws[i]));
    (void)arithmetic_successor_one(s);
  }
  FolOperator ops[]={{require_map_embeddable(s),0,2},{require_map_patch_geometry(s),0,2},{require_map_ring_arities(s),0,2},
    {require_map_simple_ring(s),0,2},{require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},
    {require_map_node_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {require_graph_apply(s),0,2},{require_closed_under(s),0,2},{require_permutation_on(s),0,2},{require_inverse(s),0,1},
    {require_finite(s),0,1},{require_cardinality(s),0,1},{require_nat_cardinality(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  FolOperator paths[]={{require_map_ring_kernel(s),0,2},{require_map_region(s),0,2},{require_map_radius_two(s),0,2},
    {require_at_radius_two(s),0,2},{require_map_face_adjacent(s),0,2},{require_map_closed(s),0,2},{require_select(s),2,2},
    {require_list_path(s),2,2},{require_list_snoc(s),0,2},{require_list_length(s),0,1},{require_natural_successor(s),0,1},
    {require_list_cons(s),0,2},{require_list_last_or(s),0,2},{require_map_rlink(s),0,2},{require_is_list(s),0,1}};
  FolFold pathFolds[sizeof(paths)/sizeof(*paths)];
  if(radius)fol_operators_begin(pathFolds,sizeof(paths)/sizeof(*paths),paths);
  FolOperator words[]={{require_list_map(s),2,2},{require_list_length(s),0,1},{require_is_list(s),0,1},
    {require_natural_successor(s),0,1},{require_map_rlink(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_map_face_band(s),0,2},{require_function_graph(s),2,2},{require_injective_function(s),0,1}};
  FolFold wordFolds[sizeof(words)/sizeof(*words)];
  if(edgeRing||edgeDisk||emptyChild||diskColor||diskColors)fol_operators_begin(wordFolds,sizeof(words)/sizeof(*words),words);
  FolOperator cuts[]={{require_map_proper_ring(s),0,2},{require_map_mirror_ring(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_disk_link(s),0,2},{require_select(s),2,2},{require_map_ring_kernel(s),0,2},{require_map_disk_face_interior(s),0,2},
    {require_map_planar(s),0,1},{require_map_connected(s),0,1},{require_map_bridgeless(s),0,1}};
  FolFold cutFolds[sizeof(cuts)/sizeof(*cuts)];
  if(edgeDisk||emptyChild)fol_operators_begin(cutFolds,sizeof(cuts)/sizeof(*cuts),cuts);
  FolOperator childOps[]={{require_map_quasicubic(s),0,2},{require_list_cons(s),0,2},{require_list_concat(s),0,2},
    {require_list_snoc(s),0,2},{require_list_singleton(s),0,1},{require_list_tail(s),0,1},{require_list_rotate_once(s),0,1},
    {require_list_cycle(s),2,2},{require_list_path(s),2,2},{require_intersection(s),0,2}};
  FolFold childFolds[sizeof(childOps)/sizeof(*childOps)];
  if(emptyChild)fol_operators_begin(childFolds,sizeof(childOps)/sizeof(*childOps),childOps);
  FolFold contractFolds[5];
  if(contractChild){
    FolOperator contractOps[]={{require_map_minimal_counterexample(s),0,1},{require_map_eligible(s),0,1},
      {require_map_contract_sparse(s),0,2},{require_map_contract_darts(s),0,2},{require_map_sparse(s),0,2}};
    fol_operators_begin(contractFolds,sizeof(contractFolds)/sizeof(*contractFolds),contractOps);
  }
  FolOperator boundaryOps[]={{require_map_embedding_disk_carrier(s),0,2},{require_map_ring_kernel(s),0,2},{require_select(s),2,2},
    {require_map_quasicubic(s),0,2},{require_map_face_band(s),0,2},{require_map_closed(s),0,2},{sets.Disjoint,0,2}};
  FolFold boundaryFolds[sizeof(boundaryOps)/sizeof(*boundaryOps)];
  if(offNode||offCases||kernelOff)fol_operators_begin(boundaryFolds,sizeof(boundaryOps)/sizeof(*boundaryOps),boundaryOps);
  FolOperator diskOps[]={{require_map_embedding_disk_rim(s),0,2},{require_map_embedding_disk_map(s),0,2},
    {require_map_embedding_disk_carrier(s),0,2},{require_map_snip_disk(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_map_simple_edge_cycle(s),0,2},{require_map_connected(s),0,1},
    {require_map_planar(s),0,1},{require_list_length(s),0,1},{require_is_list(s),0,1},{require_list_map(s),2,2},
    {require_select(s),2,2},{require_injective_function(s),0,1},{require_function_graph(s),2,2},
    {require_natural(s),0,1},{require_ordinal(s),0,1},{require_map_components(s),0,1}};
  FolFold diskFolds[sizeof(diskOps)/sizeof(*diskOps)];
  if(diskData||diskColor||diskColors)fol_operators_begin(diskFolds,sizeof(diskOps)/sizeof(*diskOps),diskOps);
  FolOperator colorOps[]={{require_map_coloring(s),0,2},{require_to_four_color(s),0,1}};
  FolFold colorFolds[sizeof(colorOps)/sizeof(*colorOps)];
  if(diskColor||diskColors)fol_operators_begin(colorFolds,sizeof(colorOps)/sizeof(*colorOps),colorOps);
  FolOperator seamOps[]={{four_color_patch_require(s,PATCH_BOUNDARY_COLORS),0,2},{require_ring_rotate_back(s),0,1},
    {require_list_rotate_once(s),0,1},{require_color_reverse_index(s),0,2},{require_is_color_word(s),0,1},{require_color_trace(s),0,1}};
  FolFold seamFolds[sizeof(seamOps)/sizeof(*seamOps)];
  if(diskColors)fol_operators_begin(seamFolds,sizeof(seamOps)/sizeof(*seamOps),seamOps);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x);
  EmbeddingPerimeter p;
  if(!contractChild)p=embedding_perimeter(s,p0(X),p1(X),edgeRing||kernelOff||diskData?given:logic_and_left(given));
  Theorem result;
  if(edgeRing)result=edge_word_ring(&p);
  else if(edgeDisk)result=source_perimeter_disk(&p,logic_and_right(given));
  else if(contractChild)result=contract_ring_empty_child(s,given,rule.y);
  else if(emptyChild)result=source_empty_disk_child(&p,p0(Y),p1(Y),logic_and_right(given),rule.y);
  else if(kernelOff)result=perimeter_kernel_off(&p);
  else if(diskData)result=source_disk_data(&p,rule.y);
  else if(diskColor)result=source_disk_coloring(&p,Y,logic_and_right(given),rule.y);
  else if(diskColors){
    Symbol k=diskContract?p1(Y):Y,args=diskContract?pair(p.m,p0(Y)):p.m;
    Symbol color=diskContract?require_map_contract_coloring(s):require_map_coloring(s);
    result=source_disk_colors(&p,k,fol_rewrite(logic_and_right(given),opened(color,args,k)));
  }
  else if(offNode)result=perimeter_disk_node(&p,Y,logic_and_right(given));
  else if(offCases){
    Theorem data=logic_and_right(given),rest=logic_and_right(data);
    result=perimeter_boundary_cases(&p,Y,logic_and_left(data),logic_and_left(rest),logic_and_right(rest));
  }
  else{
    Theorem data=logic_and_right(given);
    if(radius)result=radius_kernel_path(&p,p0(Y),p1(Y),logic_and_left(data),logic_and_right(data),rule.y);
    else result=perimeter_edge_off(&p,Y,data);
  }
  result=fol_align_conclusion(result,rule.y);
  if(diskColors)fol_operators_end(seamFolds,sizeof(seamOps)/sizeof(*seamOps));
  if(diskColor||diskColors)fol_operators_end(colorFolds,sizeof(colorOps)/sizeof(*colorOps));
  if(diskData||diskColor||diskColors)fol_operators_end(diskFolds,sizeof(diskOps)/sizeof(*diskOps));
  if(offNode||offCases||kernelOff)fol_operators_end(boundaryFolds,sizeof(boundaryOps)/sizeof(*boundaryOps));
  if(contractChild)fol_operators_end(contractFolds,sizeof(contractFolds)/sizeof(*contractFolds));
  if(emptyChild)fol_operators_end(childFolds,sizeof(childOps)/sizeof(*childOps));
  if(edgeDisk||emptyChild)fol_operators_end(cutFolds,sizeof(cuts)/sizeof(*cuts));
  if(edgeRing||edgeDisk||emptyChild||diskColor||diskColors)fol_operators_end(wordFolds,sizeof(words)/sizeof(*words));
  if(radius)fol_operators_end(pathFolds,sizeof(paths)/sizeof(*paths));
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
