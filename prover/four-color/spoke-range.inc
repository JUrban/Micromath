static Theorem spoke_move_point(Symbol set,Theorem member,Theorem equal){
  return rewrite(member,logic_eq_argument(sets.In,equal,set,false));
}

static Theorem spoke_move_set(Symbol point,Theorem member,Theorem equal){
  return rewrite(member,logic_eq_argument(sets.In,equal,point,true));
}

static Symbol spoke_rim(const SpokeBoundary *v){
  return unary(require_function_image(v->s),unary(v->normal,v->ring));
}

static Theorem spoke_boundary_fact(const SpokeBoundary *v,const char *name,Symbol g){
  return apply(fact(v->s,name,v->m,v->x,g),
    bool_implications_conjoin(logic_weaken(g,v->valid),logic_weaken(g,v->anchor)));
}

static Theorem spoke_center_live(const SpokeBoundary *v,Symbol point,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,orbit=require_map_face_orbit(s);
  Theorem carrier=fact(s,"orbit-subset",pair(v->darts,v->face),v->x,g);
  FolFold raw;
  fol_unfold_begin(&raw,orbit);
  carrier=fol_align_conclusion(carrier,set_subset(v->center,v->darts));
  fol_fold_end(&raw);
  Theorem membership=apply(truth(g,set_subset_eliminate(point,v->center,v->darts)),carrier);
  return apply(membership,in);
}

static Theorem spoke_at(const SpokeBoundary *v,Symbol dart,Theorem live){
  Symbol g=get_thm(live)->x;
  return apply(fact(v->s,"map-spoke-inverse",v->m,dart,g),
    bool_implications_conjoin(logic_weaken(g,v->valid),live));
}

typedef struct {Symbol x;Theorem center,value,live,inverse;} SpokePoint;

static SpokePoint spoke_ring_point(const SpokeBoundary *v,Symbol out,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem shape=spoke_boundary_fact(v,"map-spoke-ring-shape",g);
  Theorem range=logic_and_right(logic_and_right(logic_and_right(shape)));
  Theorem raw=spoke_move_set(out,member,range);
  Theorem image=fol_rewrite(raw,set_image_membership(out,v->center,v->mapper));
  Symbol x=fol_witness(get_thm(image)->y,true);
  Theorem found=fol_exists_eliminate(image),center=logic_and_left(found);
  Theorem value=chain(logic_and_right(found),exact(g,fol_value(x,v->mapper)));
  Theorem from=spoke_at(v,x,spoke_center_live(v,x,center));
  Theorem live=spoke_move_point(v->darts,logic_and_left(from),logic_eq_symmetry(value));
  Theorem rotates=logic_and_left(logic_and_right(logic_and_right(from)));
  Theorem inverse=chain(fol_object_congruence(value,term(v->at,ctx_lift(v->node),context.Bvar0)),rotates);
  return (SpokePoint){.x=x,.center=center,.value=value,.live=live,.inverse=inverse};
}

static Theorem spoke_ring_include(const SpokeBoundary *v,Symbol out,Symbol x,Theorem center,Theorem value){
  Symbol g=get_thm(center)->x;
  Theorem shape=spoke_boundary_fact(v,"map-spoke-ring-shape",g);
  Theorem range=logic_and_right(logic_and_right(logic_and_right(shape)));
  Theorem image=set_image_membership(out,v->center,v->mapper);
  Theorem row=chain(value,exact(g,proof_symm(fol_value(x,v->mapper))));
  Theorem witness=fol_exists_intro(get_thm(image)->f,x,bool_implications_conjoin(center,row));
  return spoke_move_set(out,fol_rewrite_reverse(witness,image),logic_eq_symmetry(range));
}

static Theorem spoke_range_law(const SpokeBoundary *v,Symbol out,Theorem live){
  Symbol g=v->g,rotated=term(v->at,v->node,out),rim=spoke_rim(v);
  Symbol from=set_in(out,rim),to=set_in(rotated,v->center);
  Theorem input=logic_assume(both(g,from)),in=logic_and_right(input);
  SpokePoint origin=spoke_ring_point(v,out,in);
  Theorem forward=spoke_move_point(v->center,origin.center,logic_eq_symmetry(origin.inverse));
  Theorem other=logic_assume(both(g,to)),inCenter=logic_and_right(other);
  Theorem inverse=logic_and_right(logic_and_right(logic_and_right(spoke_at(v,out,logic_weaken(get_thm(other)->x,live)))));
  Theorem back=spoke_ring_include(v,out,rotated,inCenter,logic_eq_symmetry(inverse));
  return logic_equivalence(logic_curry(forward),logic_curry(back));
}

static Theorem spoke_step_law(const SpokeBoundary *v,Symbol a,Symbol b, Theorem minimal,Theorem liveA,Theorem liveB,Theorem step){
  DefinitionState *s=v->s;Symbol g=v->g,op=require_map_spoke(s),hole=context.Bvar0;
  Symbol Sa=term(op,v->m,a),Sb=term(op,v->m,b),SSa=term(op,v->m,Sa);
  Theorem eligible=apply(fact(s,"minimal-map-eligible",v->m,Y,g),minimal);
  Theorem geometry=fol_rewrite(eligible,opened(require_map_eligible(s),v->m,v->m));
  Theorem plain=logic_and_left(logic_and_right(logic_and_right(geometry)));
  Theorem commute=apply(fact(s,"map-node-face-edge",v->m,b,g),
    bool_implications_conjoin(bool_implications_conjoin(v->valid,plain),liveB));
  Theorem nodes=fol_object_congruence(step,term(v->at,ctx_lift(v->node),hole));
  Theorem edge=chain(logic_eq_symmetry(commute),nodes);
  Theorem square=apply(fact(s,"map-minimal-spoke-node",v->m,a,g),
    bool_implications_conjoin(v->valid,bool_implications_conjoin(minimal,liveA)));
  Theorem faces=fol_object_congruence(chain(edge,logic_eq_symmetry(logic_and_right(square))),
    term(v->at,ctx_lift(v->face),hole));
  return fol_align_conclusion(chain(exact(g,opened(op,v->m,b)),faces),eq_value(Sb,term(v->at,v->face,SSa)));
}
