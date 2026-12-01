static Symbol spoke_orbit(const SpokeBoundary *v,Symbol point){
  return term(require_map_face_orbit(v->s),v->m,point);
}

static Symbol spoke_face_band(const SpokeBoundary *v){
  return term(require_map_face_band(v->s),v->m,v->ring);
}

static Theorem spoke_band_membership(const SpokeBoundary *v,Symbol point){
  Theorem definition=opened(require_map_face_band(v->s),v->m,v->ring);
  ThmBody raw=view(get_thm(definition)->f,sets.Iunion);
  Theorem change=proof_congruence(sets.In,proof_refl(point),definition);
  return proof_trans(change,set_iunion_membership(point,raw.x,raw.y));
}

static Theorem spoke_face_symmetric(const SpokeBoundary *v,Symbol x,Symbol y,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,op=require_map_face_orbit(s),space=pair(v->darts,v->face);
  Theorem perms=fact(s,"map-permutations",v->m,Y,g);
  Theorem F=logic_and_right(logic_and_right(logic_and_right(perms)));
  FolFold raw;
  fol_unfold_begin(&raw,op);
  Theorem result=apply(fact(s,"orbit-symmetric",space,pair(x,y),g),
    bool_implications_conjoin(logic_and_left(perms),bool_implications_conjoin(F,in)));
  result=fol_align_conclusion(result,set_in(x,spoke_orbit(v,y)));
  fol_fold_end(&raw);
  return result;
}

static Theorem spoke_band_include(const SpokeBoundary *v,Symbol y,Symbol z,Theorem rim,Theorem face){
  Theorem definition=spoke_band_membership(v,y);
  Theorem point=fol_exists_intro(get_thm(definition)->f,z,bool_implications_conjoin(rim,face));
  return fol_rewrite_reverse(point,definition);
}

static Theorem spoke_band_forward(const SpokeBoundary *v,Symbol y,Theorem given,Theorem adjacency){
  DefinitionState *s=v->s;Symbol b=context.Bvar0;
  Symbol op=require_map_face_orbit(s);
  Theorem membership=spoke_band_membership(v,y);
  Theorem origin=fol_rewrite(given,membership);
  Symbol z=fol_witness(get_thm(origin)->y,true);
  Theorem points=fol_exists_eliminate(origin);
  SpokePoint p=spoke_ring_point(v,z,logic_and_left(points));
  Symbol mate=term(v->at,v->edge,p.x);
  Theorem F=fol_object_congruence(p.value,term(op,ctx_lift(v->m),b));
  Theorem same=chain(F,spoke_face_mate(v,p.x,spoke_center_live(v,p.x,p.center)));
  Theorem other=spoke_move_set(y,logic_and_right(points),same);
  Theorem related=spoke_face_symmetric(v,mate,y,other);
  Theorem witness=fol_exists_intro(get_thm(adjacency)->f,p.x,bool_implications_conjoin(p.center,related));
  return fol_rewrite_reverse(witness,adjacency);
}

static Theorem spoke_band_backward(const SpokeBoundary *v,Symbol y,Theorem given,Theorem adjacency){
  DefinitionState *s=v->s;Symbol g=get_thm(given)->x;
  Theorem exists=fol_rewrite(given,adjacency);
  Symbol x=fol_witness(get_thm(exists)->y,true),mate=term(v->at,v->edge,x),z=term(require_map_spoke(s),v->m,x);
  Theorem points=fol_exists_eliminate(exists),center=logic_and_left(points);
  Theorem related=spoke_face_symmetric(v,y,mate,logic_and_right(points));
  Theorem same=spoke_face_mate(v,x,spoke_center_live(v,x,center));
  Theorem face=spoke_move_set(y,related,logic_eq_symmetry(same));
  Theorem rim=spoke_ring_include(v,z,x,center,truth(g,eq_reflexive(z)));
  return spoke_band_include(v,y,z,rim,face);
}

static Theorem spoke_band_law(const SpokeBoundary *v,Symbol y,Symbol goal){
  DefinitionState *s=v->s;Symbol g=v->g,band=spoke_face_band(v);
  Symbol left=set_in(y,band),op=require_map_face_adjacent(s);
  Theorem adjacency=opened(op,v->m,pair(v->x,y));
  Symbol right=get_thm(adjacency)->out;
  Theorem from=logic_and_right(logic_assume(both(g,left))),to=logic_and_right(logic_assume(both(g,right)));
  Theorem forward=spoke_band_forward(v,y,from,adjacency);
  Theorem backward=spoke_band_backward(v,y,to,adjacency);
  return fol_align_conclusion(logic_equivalence(logic_curry(forward),logic_curry(backward)),goal);
}
