static Theorem spoke_field_live(DefinitionState *s,Symbol map,unsigned field,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x,darts=unary(require_map_darts(s),map),op=require_map_closed(s),closed=require_closed_under(s);
  Symbol fields[]={require_map_edge(s),require_map_node(s),require_map_face(s)},graph=unary(fields[field],map);
  Theorem all=fol_rewrite(fact(s,"map-closed-carrier",map,Y,g),opened(op,map,darts));
  Theorem row=field==0?logic_and_left(all):field==1?logic_and_left(logic_and_right(all)):logic_and_right(logic_and_right(all));
  Theorem property=fol_rewrite(row,opened(closed,darts,graph));
  return apply(fol_all_eliminate(property,x),live);
}

static Theorem spoke_inverse_law(DefinitionState *s,Theorem valid,Theorem live){
  Symbol g=get_thm(live)->x,m=X,z=Y,at=require_graph_apply(s),darts=unary(require_map_darts(s),m);
  Symbol edge=unary(require_map_edge(s),m),node=unary(require_map_node(s),m),op=require_map_spoke(s);
  Symbol e=term(at,edge,z),n=term(at,node,z),spoke=term(op,m,z);
  FolFold rawFields[4];
  fol_unfold_begin(&rawFields[0],require_map_face(s));
  fol_unfold_begin(&rawFields[1],require_map_edge(s));
  fol_unfold_begin(&rawFields[2],require_map_node(s));
  fol_unfold_begin(&rawFields[3],op);
  Theorem eLive=spoke_field_live(s,m,0,z,live);
  Theorem raw=spoke_field_live(s,m,2,e,eLive);
  Theorem faceField=opened(require_map_face(s),m,m),edgeField=opened(require_map_edge(s),m,m);
  Theorem rawStep=proof_congruence(at,faceField,proof_congruence(at,edgeField,proof_refl(z)));
  Theorem namedStep=opened(op,m,z);
  namedStep=proof_trans(namedStep,fol_equal(get_thm(namedStep)->f,get_thm(rawStep)->out));
  Theorem display=proof_trans(namedStep,rawStep);
  Theorem spokeLive=fol_rewrite_reverse(raw,proof_congruence(sets.In,display,proof_refl(darts)));
  Theorem nodeLive=spoke_field_live(s,m,1,z,live);
  Theorem product=apply(fact(s,"map-rotation-products",m,z,g),bool_implications_conjoin(valid,live));
  Theorem left=fol_rewrite_reverse(logic_and_left(product),proof_congruence(equality_axioms.Eq,
    proof_congruence(at,proof_refl(node),opened(op,m,z)),proof_refl(z)));
  Theorem right=fol_rewrite_reverse(logic_and_left(logic_and_right(product)),proof_congruence(equality_axioms.Eq,opened(op,m,n),proof_refl(z)));
  left=fol_align_conclusion(left,eq_value(term(at,node,spoke),z));
  right=fol_align_conclusion(right,eq_value(term(op,m,n),z));
  for(unsigned i=4;i-->0;)fol_fold_end(&rawFields[i]);
  return bool_implications_conjoin(spokeLive,bool_implications_conjoin(nodeLive,bool_implications_conjoin(left,right)));
}

static Theorem spoke_index_law(DefinitionState *s,Theorem valid,Theorem minimal,Theorem live){
  Symbol g=get_thm(live)->x,at=require_graph_apply(s),node=unary(require_map_node(s),X),op=require_map_spoke(s);
  Symbol a=Y,b=term(at,node,a),c=term(at,node,b),d=term(at,node,c),hole=context.Bvar0;
  Theorem v[2],next=live;
  Symbol input[]={a,b};
  for(unsigned i=0;i<2;++i){
    v[i]=apply(fact(s,"map-spoke-inverse",X,input[i],g),bool_implications_conjoin(valid,next));
    next=logic_and_left(logic_and_right(v[i]));
  }
  Theorem fromC=apply(fact(s,"map-spoke-inverse",X,c,g),bool_implications_conjoin(valid,next));
  Theorem n3=logic_and_left(logic_and_right(apply(fact(s,"map-minimal-cubic",X,a,g),bool_implications_conjoin(minimal,live))));
  n3=fol_align_conclusion(n3,eq_value(d,a));
  Symbol S=term(op,ctx_lift(X),hole);
  Theorem lift=fol_object_congruence(logic_eq_symmetry(n3),S);
  Theorem squares=chain(lift,logic_and_right(logic_and_right(logic_and_right(fromC))));
  Theorem other=logic_and_right(logic_and_right(logic_and_right(v[1])));
  Theorem twice=chain(fol_object_congruence(squares,S),other);
  return bool_implications_conjoin(squares,twice);
}

typedef struct {
  DefinitionState *s;
  Symbol g,m,x,darts,face,edge,node,center,cycle,reversed,ring,mapper,at,len,normal;
  Theorem valid,anchor;
} SpokeBoundary;

static SpokeBoundary spoke_boundary(DefinitionState *s,Symbol map,Symbol anchor,Theorem valid,Theorem live){
  Symbol g=get_thm(live)->x,face=unary(require_map_face(s),map),cycle=term(require_map_face_cycle(s),map,anchor);
  Symbol ringOp=require_map_spoke_ring(s);
  Theorem ring=opened(ringOp,map,anchor);
  ThmBody mapped=view(get_thm(ring)->f,require_list_map(s));
  return (SpokeBoundary){.s=s,.g=g,.m=map,.x=anchor,.darts=unary(require_map_darts(s),map),.face=face,
    .edge=unary(require_map_edge(s),map),.node=unary(require_map_node(s),map),.center=term(require_map_face_orbit(s),map,anchor),
    .cycle=cycle,.reversed=mapped.x,.ring=get_thm(ring)->out,.mapper=mapped.y,.at=require_graph_apply(s),.len=require_list_length(s),
    .normal=require_to_list(s),.valid=valid,.anchor=live};
}

static Theorem spoke_face_cycle(const SpokeBoundary *v){
  DefinitionState *s=v->s;Symbol g=v->g,space=pair(v->darts,v->face);
  Theorem perms=fact(s,"map-permutations",v->m,Y,g);
  Theorem perm=logic_and_right(logic_and_right(logic_and_right(perms)));
  return apply(fact(s,"orbit-cycle-word",space,v->x,g),bool_implications_conjoin(logic_and_left(perms),bool_implications_conjoin(perm,v->anchor)));
}

static Theorem spoke_ring_shape(const SpokeBoundary *v,Symbol goal){
  DefinitionState *s=v->s;Symbol g=v->g,b=context.Bvar0;
  Symbol image=require_function_image(s),count=require_nat_cardinality(s),norm=v->normal,len=v->len;
  Symbol r=v->ring,w=v->cycle,rev=v->reversed;
  Theorem cycle=spoke_face_cycle(v),shape=logic_and_left(cycle),counting=logic_and_right(logic_and_right(cycle));
  Symbol mapped=term(require_list_map(s),rev,v->mapper);
  Theorem ring=opened(require_map_spoke_ring(s),v->m,v->x);
  FolFold raw[2];
  fol_unfold_begin(&raw[0],require_map_face_cycle(s));
  fol_unfold_begin(&raw[1],require_map_face_orbit(s));
  Theorem size=fol_align_conclusion(logic_and_right(counting),eq_value(unary(len,w),unary(count,v->center)));
  Theorem domain=fol_align_conclusion(logic_and_left(counting),eq_value(unary(image,unary(norm,w)),v->center));
  Theorem present=fol_align_conclusion(logic_and_left(logic_and_right(shape)),set_in(boolean.False,unary(len,w)));
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  Theorem reversed=fact(s,"patch-reverse-shape",w,Y,g),revTyped=logic_and_left(reversed);
  Theorem revLength=chain(logic_and_right(reversed),list(s,"list-length-normalized",w,Y,g));
  Theorem mapLength=list(s,"list-map-length",rev,v->mapper,g);
  FolFold showRing;
  fol_unfold_begin(&showRing,require_map_spoke_ring(s));
  Theorem asNamed=exact(g,proof_diagonal_congruence(len,ring));
  Theorem length=chain(chain(asNamed,mapLength),revLength);
  Theorem defined=proof_diagonal_congruence(require_is_list(s),ring);
  Theorem typed=fol_rewrite_reverse(list(s,"list-map-valid",rev,v->mapper,g),defined);
  Theorem some= rewrite(present,logic_eq_argument(sets.In,logic_eq_symmetry(length),boolean.False,true));
  Theorem revRange=fact(s,"patch-reverse-range",w,Y,g);
  Theorem toRev=apply(list(s,"to-list-identity",rev,Y,g),revTyped);
  Theorem source=chain(chain(fol_object_congruence(toRev,unary(image,b)),revRange),domain);
  Theorem rangeLaw=list(s,"list-map-image",rev,v->mapper,g);
  Theorem typedRing=fol_align_conclusion(typed,unary(require_is_list(s),r));
  Theorem fixed=apply(list(s,"to-list-identity",r,Y,g),typedRing);
  Theorem rim=chain(fol_object_congruence(fixed,unary(image,b)),exact(g,proof_diagonal_congruence(image,ring)));
  Theorem align=fol_object_congruence(source,set_image(b,ctx_comp(v->mapper,ctx_keep(context.Tail))));
  align=fol_align_conclusion(align,eq_value(set_image(unary(image,unary(norm,rev)),v->mapper),set_image(v->center,v->mapper)));
  Theorem values=chain(chain(rim,fol_align_conclusion(rangeLaw,eq_value(unary(image,mapped),
    set_image(unary(image,unary(norm,rev)),v->mapper)))),align);
  Theorem result=fol_align_conclusion(bool_implications_conjoin(typedRing,bool_implications_conjoin(some,
    bool_implications_conjoin(chain(length,size),values))),goal);
  fol_fold_end(&showRing);
  return result;
}

#include "spoke-range.inc"
#include "spoke-order.inc"
#include "spoke-simple.inc"
#include "spoke-band.inc"
#include "spoke-disk.inc"
#include "spoke-chord.inc"
#include "spoke-small-color.inc"
#include "spoke-arity.inc"
#include "spoke-adjacency.inc"
#include "spoke-cycle.inc"
#include "spoke-common.inc"
#include "spoke-quad.inc"
#include "spoke-cycle-triangle.inc"
#include "spoke-common-bound.inc"

static Theorem spoke_word_theorem(DefinitionState *s,Symbol target,const char *name){
  ScratchMark mark=theory_scratch_mark();
  bool inverse=!strcmp(name,"map-spoke-inverse"),cubic=!strcmp(name,"map-minimal-spoke-node");
  bool shape=!strcmp(name,"map-spoke-ring-shape"),range=!strcmp(name,"map-spoke-ring-range");
  bool next=!strcmp(name,"map-spoke-ring-next"),simple=!strcmp(name,"map-spoke-ring-simple");
  bool band=!strcmp(name,"map-spoke-ring-band"),disk=!strcmp(name,"map-spoke-disk-interior");
  bool chordless=!strcmp(name,"map-spoke-ring-chordless");
  bool arity=!strcmp(name,"map-spoke-face-arity");
  bool count=!strcmp(name,"map-spoke-adjacent-common-count"),edgeRim=!strcmp(name,"map-spoke-adjacent-edge-rim");
  bool third=!strcmp(name,"map-minimal-node-third-adjacent"),quad=!strcmp(name,"map-minimal-four-cycle-chord");
  bool triangle=!strcmp(name,"map-spoke-ring-no-face-triangle"),maximum=!strcmp(name,"map-spoke-common-count-max");
  theory_require(inverse||cubic||shape||range||next||simple||band||disk||chordless||arity||count||edgeRim||third||quad||triangle||maximum,
    "unknown spoke geometry theorem");
  if(inverse){
    (void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
    (void)four_color_finitary_fact(s,"map-rotation-products",X,Y);
  }else if(cubic){
    (void)four_color_finitary_fact(s,"map-spoke-inverse",X,Y);
    (void)four_color_finitary_fact(s,"map-minimal-cubic",X,Y);
  }else if(shape){
    const char *const facts[]={"map-permutations","orbit-cycle-word","patch-reverse-shape","patch-reverse-range"};
    const char *const lists[]={"list-length-normalized","list-map-length","list-map-valid","to-list-identity","list-map-image"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  }else {
    if(!third&&!quad)(void)four_color_finitary_fact(s,"map-spoke-ring-shape",X,Y);
    if(!quad)(void)four_color_finitary_fact(s,"map-spoke-inverse",X,Y);
    (void)four_color_finitary_fact(s,"orbit-subset",X,Y);
    if(next||simple){
      const char *const order[]={"map-permutations","orbit-cycle-word","patch-reverse-shape","patch-reverse-value",
        "color-reverse-index-bound","ring-reverse-cyclic-index","minimal-map-eligible","map-node-face-edge","map-minimal-spoke-node"};
      const char *const lists[]={"to-list-valid","to-list-identity","list-map-length","list-length-natural",
        "list-map-value","list-length-normalized","list-cyclic-index"};
      for(unsigned i=0;i<sizeof(order)/sizeof(*order);++i)(void)four_color_finitary_fact(s,order[i],X,Y);
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    }
    if(simple){
      const char *const geometry[]={"map-closed-carrier","map-face-orbit-step","orbit-equal","map-double-dart","map-spoke-ring-next",
        "ring-reverse-index-involution","map-rlink-ring-from-face-match"};
      for(unsigned i=0;i<sizeof(geometry)/sizeof(*geometry);++i)(void)four_color_finitary_fact(s,geometry[i],X,Y);
      (void)list_truth(s,"list-length-valid",X,Y);
      (void)fun_injective_values(X,X,Y);
      (void)fun_graph_injective(s,X,Y);
    }
    if(band){
      const char *const laws[]={"map-permutations","map-closed-carrier","map-face-orbit-step","orbit-symmetric"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    }
    if(disk){
      const char *const laws[]={"map-spoke-ring-range","map-spoke-ring-band","map-minimal-spoke-node","map-disk-node-least",
        "map-disk-node-closed","minimal-map-eligible","map-node-inverse-normalized","map-node-face-edge","map-closed-carrier",
        "map-face-orbit-step","map-permutations","orbit-predecessor","orbit-equal","orbit-self","map-edge-face-distinct"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    }
    if(chordless){
      const char *const laws[]={"map-spoke-ring-range","map-spoke-ring-simple","map-minimal-spoke-node","map-disk-node-closed",
        "minimal-map-eligible","map-closed-carrier","map-face-orbit-step","map-permutations","orbit-equal","orbit-self",
        "map-edge-face-distinct","map-minimal-node-third-face","map-rlink-ring-next-face","map-rlink-ring-face-unique",
        "map-rlink-ring-from-face-match","replacement-three-rlink-ring","map-snip-edge-region",
        "map-snip-strict-points-nontrivial","map-snip-birkhoff-three"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    }
    if(arity){
      const char *const laws[]={"map-spoke-ring-simple","map-spoke-ring-chordless","map-spoke-disk-interior",
        "minimal-map-eligible","map-rlink-ring-two-positions","map-rlink-ring-successor","map-rlink-ring-face-indices",
        "map-independent-face-classes-colorable","map-closed-carrier","map-edge-face-distinct","orbit-equal",
        "orbit-self","map-permutations","map-snip-strict-points-nontrivial",
        "map-snip-birkhoff-two","map-snip-birkhoff-three","map-snip-birkhoff-four"};
      const char *const words[]={"list-length-normalized","list-length-natural","to-list-valid","list-length-valid"};
      const char *const setsLaws[]={"ordinal-comparison","nat-zero","nat-successor","membership-irreflexive","successor-membership"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      for(unsigned i=0;i<sizeof(words)/sizeof(*words);++i)(void)list_truth(s,words[i],X,Y);
      for(unsigned i=0;i<sizeof(setsLaws)/sizeof(*setsLaws);++i)(void)spoke_set_fact(s,setsLaws[i],X,Y,boolean.True);
    }
    if(count||edgeRim||third){
      const char *const adjacency[]={"minimal-map-eligible","map-closed-carrier","map-face-orbit-step","map-permutations",
        "orbit-equal","orbit-self"};
      for(unsigned i=0;i<sizeof(adjacency)/sizeof(*adjacency);++i)(void)four_color_finitary_fact(s,adjacency[i],X,Y);
      if(third)(void)four_color_finitary_fact(s,"map-minimal-spoke-node",X,Y);
      else{
        const char *const neighbors[]={"map-spoke-ring-simple","map-spoke-ring-chordless","map-spoke-ring-band",
          "map-rlink-ring-next-face","map-double-dart"};
        for(unsigned i=0;i<sizeof(neighbors)/sizeof(*neighbors);++i)(void)four_color_finitary_fact(s,neighbors[i],X,Y);
      }
    }
    if(count){
      const char *const cycle[]={"map-spoke-face-arity","map-rlink-ring-successor","map-rlink-ring-face-unique",
        "map-rlink-ring-face-indices","permutation-inverse","permutation-closed-carrier","structure-cyclic-no-two-cycle"};
      const char *const lists[]={"list-length-normalized","list-length-natural","list-cyclic-index","to-list-valid"};
      const char *const cards[]={"finite-singleton","finite-insert","finite-cardinality","cardinality-singleton"};
      for(unsigned i=0;i<sizeof(cycle)/sizeof(*cycle);++i)(void)four_color_finitary_fact(s,cycle[i],X,Y);
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
      (void)fun_inverse_value(X,Y);(void)fun_inverse_readback(X,Y);
    }
    if(quad){
      const char *const laws[]={"minimal-map-eligible","map-permutations","map-closed-carrier","orbit-equal",
        "map-rlink-ring-from-face-match","replacement-four-rlink-ring","map-rlink-ring-edge-pair","map-disk-node-closed",
        "map-minimal-node-third-face","map-minimal-node-third-adjacent","map-minimal-cubic","map-snip-edge-region",
        "map-snip-strict-points-nontrivial","map-snip-birkhoff-four"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    }
    if(triangle){
      const char *const laws[]={"minimal-map-eligible","map-edge-face-distinct","map-spoke-ring-simple",
        "map-spoke-ring-chordless","map-spoke-face-arity","map-rlink-ring-successor","permutation-inverse",
        "permutation-closed-carrier","map-rlink-ring-successor-orbit","orbit-least","orbit-equal","map-permutations"};
      const char *const lists[]={"to-list-valid","list-length-valid","list-length-natural","list-length-normalized"};
      const char *const cards[]={"finite-subset","finite-upair","finite-insert","finite-cardinality","finite-singleton","cardinality-singleton"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
      for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
      (void)cardinal_bijection_cardinality(s,X,Y,X);(void)cardinal_natural_value(s,X);
    }
    if(maximum){
      const char *const laws[]={"minimal-map-eligible","map-edge-face-distinct","map-spoke-ring-simple","map-spoke-ring-band",
        "map-spoke-ring-range","map-spoke-adjacent-common-count","map-closed-carrier","map-face-orbit-step","map-permutations",
        "orbit-equal","orbit-self","map-minimal-four-cycle-chord","map-spoke-ring-no-face-triangle"};
      const char *const cards[]={"finite-choice-enumeration","finite-subset","finite-image","nat-cardinality-natural"};
      for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
      for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
      (void)spoke_set_fact(s,"ordinal-comparison",X,Y,boolean.True);(void)spoke_set_fact(s,"ordinal-subset-order",X,Y,boolean.True);
      (void)fun_apply_range(X,Y);(void)fun_injective_values(X,X,Y);
    }
  }
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_map_minimal_counterexample(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_graph_apply(s),0,2},
    {require_finite(s),0,1},{require_permutation_on(s),0,2},{require_finite_orbit(s),0,2},
    {require_map_face_orbit(s),0,2},{require_map_spoke(s),0,2},{require_map_spoke_ring(s),0,2},
    {require_orbit_cycle_word(s),0,2},{require_map_face_cycle(s),0,2},{require_list_cycle(s),2,2},
    {require_list_map(s),2,2},{require_is_list(s),0,1},{require_list_length(s),0,1},{require_to_list(s),0,1},
    {require_function_image(s),0,1},{require_injective_function(s),0,1},{require_nat_cardinality(s),0,1},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{require_color_reverse_index(s),0,2},
    {require_natural_successor(s),0,1},{require_map_eligible(s),0,1},{require_map_plain(s),0,1},
    {require_function_graph(s),2,2},
    {require_map_simple_rlink_ring(s),0,2},{require_map_rlink(s),0,2},
    {require_map_face_band(s),0,2},{require_map_face_adjacent(s),0,2},{require_map_clink(s),0,2},
    {require_map_disk_node_region(s),0,2},{require_map_disk_face_interior(s),0,2},{require_map_disk_link(s),0,2},
    {require_inverse(s),0,1},{require_map_bridgeless(s),0,1},{require_select(s),2,2},
    {require_map_chordless_rlink_ring(s),0,2},{require_ring_cyclic_successor(s),0,1},{require_map_planar(s),0,1},
    {require_map_disk_face_exterior(s),0,2},{require_map_nontrivial_ring(s),0,2},{require_list_cons(s),0,2},
    {require_natural(s),0,1},{require_ordinal(s),0,1},{require_map_colorable(s),0,1},
    {require_map_common_neighbor_classes(s),0,2},{require_cardinality(s),0,1},{require_finite(s),0,1},
    {require_choice_enumeration_graph(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(rule.x),valid=logic_and_left(input),rest=logic_and_right(input),result;
  if(inverse)result=spoke_inverse_law(s,valid,rest);
  else if(cubic)result=spoke_index_law(s,valid,logic_and_left(rest),logic_and_right(rest));
  else if(shape){
    SpokeBoundary boundary=spoke_boundary(s,X,Y,valid,rest);
    result=spoke_ring_shape(&boundary,rule.y);
  }else if(range){
    SpokeBoundary boundary=spoke_boundary(s,p0(X),p1(X),valid,logic_and_left(rest));
    result=spoke_range_law(&boundary,Y,logic_and_right(rest));
  }else if(next){
    Theorem tail=logic_and_right(rest);
    SpokeBoundary boundary=spoke_boundary(s,p0(X),p1(X),valid,logic_and_left(tail));
    SpokeOrder order=spoke_order(&boundary,logic_and_left(rest));
    SpokeEntry i,j;
    result=spoke_order_next(&order,Y,logic_and_right(tail),&i,&j);
  }else if(band){
    SpokeBoundary boundary=spoke_boundary(s,p0(X),p1(X),valid,logic_and_left(rest));
    result=spoke_band_law(&boundary,Y,rule.y);
  }else if(disk){
    SpokeBoundary boundary=spoke_boundary(s,X,Y,valid,logic_and_right(rest));
    result=spoke_disk_interior(&boundary,logic_and_left(rest));
  }else if(chordless){
    SpokeBoundary boundary=spoke_boundary(s,X,Y,valid,logic_and_right(rest));
    result=spoke_ring_chordless(&boundary,logic_and_left(rest));
  }else if(arity){
    SpokeBoundary boundary=spoke_boundary(s,X,Y,valid,logic_and_right(rest));
    result=spoke_minimum_arity(&boundary,logic_and_left(rest));
  }else if(count||edgeRim||maximum){
    Theorem base=logic_and_left(input),middle=logic_and_right(base),on=logic_and_right(middle);
    SpokeBoundary boundary=spoke_boundary(s,p0(X),p1(X),logic_and_left(base),logic_and_left(on));
    Theorem minimal=logic_and_left(middle),live=logic_and_right(on);
    if(count)result=spoke_adjacent_common_count(&boundary,Y,minimal,live,rest);
    else if(edgeRim)result=spoke_adjacent_edge_rim(&boundary,Y,minimal,live,rest);
    else result=spoke_common_bound(&boundary,Y,minimal,live,rest,rule.y);
  }else if(third){
    SpokeBoundary boundary=spoke_boundary(s,X,Y,valid,logic_and_right(rest));
    result=spoke_third_adjacent(&boundary,Y,logic_and_left(rest),logic_and_right(rest));
  }else if(quad){
    result=spoke_four_cycle_chord(s,rule.x,rule.y);
  }else if(triangle){
    Theorem tail=logic_and_right(rest);
    SpokeBoundary boundary=spoke_boundary(s,p0(X),p1(X),valid,logic_and_left(tail));
    Symbol on[]={p0(Y),p0(p1(Y)),p1(p1(Y))};
    result=spoke_ring_no_triangle(&boundary,on,logic_and_left(rest),logic_and_right(tail),rule.y);
  }else{
    SpokeBoundary boundary=spoke_boundary(s,X,Y,valid,logic_and_right(rest));
    result=spoke_ring_simple(&boundary,logic_and_left(rest));
  }
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
