typedef struct {
  const SpokeChord *c;
  Symbol x,y,set,source,predicate,mapper;
  Theorem definition;
} CommonFaces;

static CommonFaces spoke_common_faces(const SpokeChord *c,Symbol y){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Theorem def=opened(require_map_common_neighbor_classes(s),v->m,pair(v->x,y));
  ThmBody image=view(get_thm(def)->f,sets.Image),source=view(image.x,require_select(s));
  return (CommonFaces){.c=c,.x=v->x,.y=y,.set=get_thm(def)->out,.source=image.x,
    .predicate=source.y,.mapper=image.y,.definition=def};
}

static Theorem spoke_common_image(const CommonFaces *f,Symbol label){
  Theorem display=proof_congruence(sets.In,proof_refl(label),f->definition);
  return proof_trans(display,set_image_membership(label,f->source,f->mapper));
}

static Theorem spoke_common_point(const CommonFaces *f,Symbol point){
  const SpokeBoundary *v=f->c->v;
  Theorem def=set_select_membership(point,v->darts,f->predicate);
  Theorem body=proof_congruence(boolean.And,proof_refl(set_in(point,v->darts)),fol_evaluate(point,f->predicate));
  return proof_trans(def,body);
}

static Theorem spoke_common_insert(const CommonFaces *f,Symbol label,Symbol dart,Theorem live,Theorem first,Theorem second,Theorem equal){
  Symbol g=get_thm(live)->x;
  Theorem in=fol_rewrite_reverse(bool_implications_conjoin(live,bool_implications_conjoin(first,second)),spoke_common_point(f,dart));
  Theorem value=chain(equal,exact(g,proof_symm(fol_value(dart,f->mapper))));
  Theorem kind=spoke_common_image(f,label);
  Theorem hit=fol_exists_intro(get_thm(kind)->f,dart,bool_implications_conjoin(in,value));
  return fol_rewrite_reverse(hit,kind);
}

typedef struct {
  const SpokeCycle *cycle;
  SpokeNeighbor adjacent;
  Symbol next,previous,clazz[2];
  Theorem chordless,on[2],returns;
} NeighborPair;

static Theorem spoke_common_into_pair(const CommonFaces *f,const NeighborPair *p,Symbol label,Theorem member){
  const SpokeChord *c=f->c;const SpokeBoundary *v=c->v;
  Symbol g=get_thm(member)->x,b=context.Bvar0,d=p->adjacent.dart;
  Theorem image=fol_rewrite(member,spoke_common_image(f,label));
  Symbol x=fol_witness(get_thm(image)->y,true);
  Theorem witness=fol_exists_eliminate(image),where=fol_rewrite(logic_and_left(witness),spoke_common_point(f,x));
  Theorem live=logic_and_left(where),adj=logic_and_right(where),origin=logic_and_right(witness);
  SpokeNeighbor z=spoke_neighbor(c,x,live,logic_and_left(adj));
  Theorem near=spoke_adjacency_move(v,f->y,x,d,z.dart,logic_and_right(adj),
    logic_eq_symmetry(logic_weaken(g,p->adjacent.same)),logic_eq_symmetry(z.same));
  Theorem zOn=fol_align_conclusion(z.on,set_in(z.dart,c->rim)),dOn=logic_weaken(g,p->adjacent.on);
  Theorem order=spoke_chord_rows_at(c,d,z.dart,dOn,zOn,near,p->chordless);
  Theorem value=chain(chain(origin,exact(g,fol_value(x,f->mapper))),logic_eq_symmetry(z.same));
  ThmBody branches=view(get_thm(order)->y,boolean.Or);
  Symbol first=both(g,branches.x),second=both(g,branches.y);
  Theorem pEq=spoke_chord_eq_class(c,logic_eq_symmetry(logic_and_right(logic_assume(first))));
  Theorem left=chain(logic_weaken(first,value),pEq);
  left=logic_or_intro(left,eq_value(label,p->clazz[1]),false);
  Theorem reverse=spoke_cycle_cancel(p->cycle,z.dart,logic_weaken(second,zOn),false);
  Theorem moved=fol_object_congruence(logic_and_right(logic_assume(second)),term(v->at,ctx_lift(p->cycle->inverse),b));
  Theorem qEq=spoke_chord_eq_class(c,chain(logic_eq_symmetry(reverse),moved));
  Theorem right=chain(logic_weaken(second,value),qEq);
  right=logic_or_intro(right,eq_value(label,p->clazz[0]),true);
  Theorem which=logic_or_cases(order,left,right);
  return fol_rewrite_reverse(which,set_upair_membership(label,p->clazz[0],p->clazz[1]));
}

static Theorem spoke_adjacent_successor(const SpokeChord *c,Symbol x,Theorem on,Theorem nextFace){
  const SpokeBoundary *v=c->v;Symbol g=get_thm(on)->x,y=spoke_chord_next(c,x),z=spoke_chord_edge(c,x);
  Theorem live=spoke_chord_live(c,x,on);
  return spoke_adjacency_move(v,x,z,x,y,spoke_adjacency_edge(v,x,live),truth(g,eq_reflexive(spoke_orbit(v,x))),nextFace);
}

static Theorem spoke_common_from_pair(const CommonFaces *f,const NeighborPair *p,Symbol label,Theorem member){
  const SpokeChord *c=f->c;const SpokeBoundary *v=c->v;Symbol g=get_thm(member)->x,d=p->adjacent.dart;
  Theorem options=fol_rewrite(member,set_upair_membership(label,p->clazz[0],p->clazz[1]));
  ThmBody color=view(get_thm(options)->y,boolean.Or);
  Symbol h[]={both(g,color.x),both(g,color.y)},dart[]={p->next,p->previous};
  Theorem take[2];
  for(unsigned i=0;i<2;++i){
    Symbol x=dart[i];Theorem on=logic_weaken(h[i],p->on[i]),live=spoke_chord_live(c,x,on);
    Theorem first=spoke_neighbor_adjacent(c,x,live,on);
    Theorem second;
    if(i==0){
      Theorem root=logic_weaken(h[i],p->adjacent.on),next=logic_and_right(spoke_chord_next_face(c,d,root));
      Theorem adj=spoke_adjacent_successor(c,d,root,next);
      second=spoke_adjacency_move(v,d,x,f->y,x,adj,logic_weaken(h[i],p->adjacent.same),truth(h[i],eq_reflexive(spoke_orbit(v,x))));
    }else {
      Symbol nextX=spoke_chord_next(c,x);
      Theorem next=logic_and_right(spoke_chord_next_face(c,x,on));
      Theorem adj=spoke_adjacent_successor(c,x,on,next);
      Theorem flip=spoke_adjacency_symmetric(c,x,nextX,adj);
      Theorem firstClass=chain(spoke_chord_eq_class(c,logic_weaken(h[i],p->returns)),logic_weaken(h[i],p->adjacent.same));
      second=spoke_adjacency_move(v,nextX,x,f->y,x,flip,firstClass,truth(h[i],eq_reflexive(spoke_orbit(v,x))));
    }
    take[i]=spoke_common_insert(f,label,x,live,first,second,logic_and_right(logic_assume(h[i])));
  }
  return logic_or_cases(options,take[0],take[1]);
}

static Theorem spoke_adjacent_common_count(const SpokeBoundary *v,Symbol y,Theorem minimal,Theorem live,Theorem adjacent){
  DefinitionState *s=v->s;Symbol g=get_thm(live)->x,b=context.Bvar0;
  SpokeChord c=spoke_chord_context(v,minimal);
  SpokeCycle cycle=spoke_cycle(&c);
  SpokeNeighbor r=spoke_neighbor(&c,y,live,adjacent);
  Symbol next=spoke_chord_next(&c,r.dart),prev=spoke_previous(&cycle,r.dart);
  Symbol classes[]={spoke_orbit(v,next),spoke_orbit(v,prev)};
  Theorem a=logic_and_left(spoke_chord_next_face(&c,r.dart,r.on)),z=spoke_previous_member(&cycle,r.dart,r.on);
  Theorem returns=spoke_cycle_cancel(&cycle,r.dart,r.on,true);
  Theorem apart=spoke_cycle_not_two(&cycle,r.dart,r.on,returns);
  Symbol equal=eq_value(classes[0],classes[1]),h=both(g,equal);
  Theorem same=spoke_chord_unique(&c,v->ring,next,prev,c.simple,logic_weaken(h,a),logic_weaken(h,z),
    logic_and_right(logic_assume(h)));
  Theorem faceApart=spoke_chord_negate(equal,spoke_disk_false(same,logic_weaken(h,apart),boolean.False));
  CommonFaces family=spoke_common_faces(&c,y);
  Symbol points=set_upair(classes[0],classes[1]);
  NeighborPair pairFaces={.cycle=&cycle,.adjacent=r,.next=next,.previous=prev,.clazz={classes[0],classes[1]},
    .chordless=spoke_chordless_fact(&c,g),.on={a,z},.returns=returns};
  Symbol aLabel=set_subset_witness(family.set,points),zLabel=set_subset_witness(points,family.set);
  Symbol forward=both(g,set_in(aLabel,family.set)),backward=both(g,set_in(zLabel,points));
  Theorem first=spoke_common_into_pair(&family,&pairFaces,aLabel,logic_and_right(logic_assume(forward)));
  Theorem second=spoke_common_from_pair(&family,&pairFaces,zLabel,logic_and_right(logic_assume(backward)));
  Theorem subset=set_subset_intro(family.set,points,logic_curry(first)),superset=set_subset_intro(points,family.set,logic_curry(second));
  Theorem ext=fol_rewrite(bool_implications_conjoin(subset,superset),set_extensionality(family.set,points));
  Theorem card=fol_object_congruence(ext,unary(require_nat_cardinality(s),b));
  return chain(card,cardinal_distinct_pair_size(s,classes[0],classes[1],faceApart));
}
