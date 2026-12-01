static Symbol spoke_adjacency(const SpokeBoundary *v,Symbol x,Symbol y){
  return term(require_map_face_adjacent(v->s),v->m,pair(x,y));
}

static Theorem spoke_adjacency_witness(const SpokeBoundary *v,Symbol x,Symbol y,Symbol z,Theorem left,Theorem right){
  Theorem def=opened(require_map_face_adjacent(v->s),v->m,pair(x,y));
  Theorem exists=fol_exists_intro(get_thm(def)->f,z,bool_implications_conjoin(left,right));
  return fol_rewrite_reverse(exists,def);
}

static Theorem spoke_adjacency_move(const SpokeBoundary *v,Symbol x,Symbol y,Symbol a,Symbol b,
                                    Theorem adjacent,Theorem first,Theorem second){
  Symbol adj=require_map_face_adjacent(v->s);
  Theorem exists=fol_rewrite(adjacent,opened(adj,v->m,pair(x,y)));
  Symbol z=fol_witness(get_thm(exists)->y,true),ez=term(v->at,v->edge,z);
  Theorem hit=fol_exists_eliminate(exists);
  Theorem left=spoke_move_set(z,logic_and_left(hit),first);
  Theorem right=spoke_move_set(ez,logic_and_right(hit),second);
  return spoke_adjacency_witness(v,a,b,z,left,right);
}

static Theorem spoke_adjacency_edge(const SpokeBoundary *v,Symbol x,Theorem live){
  DefinitionState *s=v->s;Symbol y=term(v->at,v->edge,x);
  SpokeDisk d={.v=v};
  Theorem yLive=spoke_field_live(s,v->m,0,x,live);
  Theorem first=spoke_disk_self(&d,x,live),second=spoke_disk_self(&d,y,yLive);
  return spoke_adjacency_witness(v,x,y,x,first,second);
}

static Theorem spoke_adjacency_symmetric(const SpokeChord *c,Symbol x,Symbol y,Theorem adjacent){
  const SpokeBoundary *v=c->v;Symbol op=require_map_face_adjacent(v->s);
  Theorem exists=fol_rewrite(adjacent,opened(op,v->m,pair(x,y)));
  Symbol z=fol_witness(get_thm(exists)->y,true),edge=spoke_chord_edge(c,z);
  Theorem info=fol_exists_eliminate(exists),first=logic_and_left(info);
  SpokeBoundary source=*v;source.x=x;source.center=spoke_orbit(v,x);
  Theorem live=spoke_center_live(&source,z,first);
  Theorem other=spoke_move_point(source.center,first,logic_eq_symmetry(spoke_chord_edge_return(c,z,live)));
  return fol_align_conclusion(spoke_adjacency_witness(v,y,x,edge,logic_and_right(info),other),spoke_adjacency(v,y,x));
}

static Theorem spoke_adjacency_apart(const SpokeChord *c,Symbol x,Symbol y,Theorem adjacent){
  const SpokeBoundary *v=c->v;
  Symbol g=get_thm(adjacent)->x,fx=spoke_orbit(v,x),fy=spoke_orbit(v,y),test=eq_value(fx,fy),h=both(g,test);
  Theorem shown=fol_rewrite(logic_weaken(h,adjacent),opened(require_map_face_adjacent(v->s),v->m,pair(x,y)));
  Symbol z=fol_witness(get_thm(shown)->y,true),ez=spoke_chord_edge(c,z);
  Theorem witness=fol_exists_eliminate(shown),where=logic_and_left(witness);
  SpokeBoundary face=*v;face.x=x;face.center=fx;
  Theorem live=spoke_center_live(&face,z,where);
  Theorem a=spoke_chord_same(c,x,z,where),b=spoke_chord_same(c,y,ez,logic_and_right(witness));
  Theorem agree=chain(chain(logic_eq_symmetry(a),logic_and_right(logic_assume(h))),b);
  Theorem distinct=spoke_chord_edge_apart(c,z,live);
  return spoke_chord_negate(test,spoke_disk_false(agree,distinct,boolean.False));
}

typedef struct {Symbol dart;Theorem on,same;} SpokeNeighbor;

static SpokeNeighbor spoke_neighbor(const SpokeChord *c,Symbol x,Theorem live,Theorem adjacent){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(live)->x;
  Theorem premise=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,v->anchor),live));
  Theorem band=apply(fact(s,"map-spoke-ring-band",pair(v->m,v->x),x,g),premise);
  Theorem contains=rewrite(adjacent,logic_eq_symmetry(band));
  Theorem exists=fol_rewrite(contains,spoke_band_membership(v,x));
  Symbol y=fol_witness(get_thm(exists)->y,true);
  Theorem where=fol_exists_eliminate(exists),on=logic_and_left(where);
  Theorem same=spoke_chord_same(c,y,x,logic_and_right(where));
  return (SpokeNeighbor){.dart=y,.on=on,.same=same};
}

static Theorem spoke_neighbor_adjacent(const SpokeChord *c,Symbol x,Theorem live,Theorem on){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(live)->x;
  Theorem premise=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,v->anchor),live));
  Theorem band=apply(fact(s,"map-spoke-ring-band",pair(v->m,v->x),x,g),premise);
  SpokeDisk d={.v=v};
  Theorem member=spoke_band_include(v,x,x,on,spoke_disk_self(&d,x,live));
  return rewrite(member,band);
}

static Theorem spoke_chord_rows_at(const SpokeChord *c,Symbol x,Symbol y,Theorem xOn,Theorem yOn,Theorem adjacent,Theorem chordless){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(xOn)->x;
  Theorem df=opened(require_map_chordless_rlink_ring(s),v->m,v->ring);
  Theorem rows=fol_rewrite(logic_weaken(g,chordless),df);
  Theorem row=apply(fol_all_eliminate(rows,pair(x,y)),bool_implications_conjoin(xOn,yOn));
  return apply(row,adjacent);
}

static Theorem spoke_chordless_fact(const SpokeChord *c,Symbol g){
  const SpokeBoundary *v=c->v;
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,c->minimal),logic_weaken(g,v->anchor)));
  return apply(fact(v->s,"map-spoke-ring-chordless",v->m,v->x,g),guard);
}

static Theorem spoke_adjacent_double_dart(const SpokeChord *c,SpokeNeighbor d,Symbol p,Theorem live,Theorem edgeClass){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(edgeClass)->x;
  Theorem on=logic_weaken(g,d.on),dart=spoke_chord_live(c,d.dart,on);
  Theorem equal=bool_implications_conjoin(logic_weaken(g,d.same),edgeClass);
  Theorem input=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,c->minimal),
    bool_implications_conjoin(dart,bool_implications_conjoin(logic_weaken(g,live),equal))));
  Theorem id=apply(fact(s,"map-double-dart",v->m,pair(d.dart,p),g),input);
  return spoke_move_point(c->rim,on,id);
}

static Theorem spoke_adjacent_edge_rim(const SpokeBoundary *v,Symbol y,Theorem minimal,Theorem live,Theorem adjacent){
  DefinitionState *s=v->s;Symbol g=get_thm(live)->x;
  SpokeChord c=spoke_chord_context(v,minimal);
  Symbol e=spoke_chord_edge(&c,y),xclass=spoke_orbit(v,y),eclass=spoke_orbit(v,e);
  Theorem eLive=spoke_field_live(s,v->m,0,y,live),chordless=spoke_chordless_fact(&c,g);
  SpokeNeighbor a=spoke_neighbor(&c,y,live,logic_and_left(adjacent));
  SpokeNeighbor b=spoke_neighbor(&c,e,eLive,logic_and_right(adjacent));
  Theorem around=spoke_adjacency_move(v,y,e,a.dart,b.dart,spoke_adjacency_edge(v,y,live),
    logic_eq_symmetry(a.same),logic_eq_symmetry(b.same));
  Theorem near=spoke_chord_rows_at(&c,a.dart,b.dart,a.on,b.on,around,chordless);
  ThmBody cases=view(get_thm(near)->y,boolean.Or);
  Symbol first=both(g,cases.x),second=both(g,cases.y);
  Theorem nextA=logic_and_right(spoke_chord_next_face(&c,a.dart,logic_weaken(first,a.on)));
  Theorem forward=spoke_chord_eq_class(&c,logic_and_right(logic_assume(first)));
  Theorem edgeA=chain(chain(nextA,forward),logic_weaken(first,b.same));
  edgeA=fol_align_conclusion(edgeA,eq_value(spoke_orbit(v,spoke_chord_edge(&c,a.dart)),eclass));
  Theorem one=spoke_adjacent_double_dart(&c,a,y,live,edgeA);
  one=logic_or_intro(one,set_in(e,c.rim),false);

  Theorem nextB=logic_and_right(spoke_chord_next_face(&c,b.dart,logic_weaken(second,b.on)));
  Theorem backward=spoke_chord_eq_class(&c,logic_and_right(logic_assume(second)));
  Theorem returnEdge=spoke_chord_eq_class(&c,spoke_chord_edge_return(&c,y,logic_weaken(second,live)));
  Theorem edgeB=chain(chain(nextB,backward),logic_weaken(second,a.same));
  edgeB=chain(fol_align_conclusion(edgeB,eq_value(spoke_orbit(v,spoke_chord_edge(&c,b.dart)),xclass)),logic_eq_symmetry(returnEdge));
  Theorem other=spoke_adjacent_double_dart(&c,b,e,eLive,edgeB);
  other=logic_or_intro(other,set_in(y,c.rim),true);
  return logic_or_cases(near,one,other);
}

static Theorem spoke_third_adjacent(const SpokeBoundary *v,Symbol x,Theorem minimal,Theorem live){
  DefinitionState *s=v->s;Symbol g=get_thm(live)->x,op=require_map_spoke(s);
  Symbol b=spoke_node(v,x),c=term(op,v->m,x),ex=term(v->at,v->edge,x),eb=term(v->at,v->edge,b),ec=term(v->at,v->edge,c);
  Theorem eligible=apply(fact(s,"minimal-map-eligible",v->m,Y,g),minimal);
  Theorem geo=fol_rewrite(eligible,opened(require_map_eligible(s),v->m,v->m));
  Theorem plain=logic_and_left(logic_and_right(logic_and_right(geo)));
  SpokeChord context={.v=v,.plain=plain};
  Theorem rotations=spoke_at(v,x,live),cLive=logic_and_left(rotations),bLive=logic_and_left(logic_and_right(rotations));
  Theorem right=logic_and_right(logic_and_right(logic_and_right(rotations)));
  Theorem bFace=chain(logic_eq_symmetry(spoke_face_mate(v,b,bLive)),spoke_chord_eq_class(&context,right));
  Theorem first=spoke_adjacency_move(v,b,eb,b,x,spoke_adjacency_edge(v,b,bLive),
    truth(g,eq_reflexive(spoke_orbit(v,b))),bFace);
  Theorem guard=bool_implications_conjoin(v->valid,bool_implications_conjoin(minimal,live));
  Theorem twice=logic_and_right(apply(fact(s,"map-minimal-spoke-node",v->m,x,g),guard));
  Theorem cFace=chain(logic_eq_symmetry(spoke_face_mate(v,c,cLive)),spoke_chord_eq_class(&context,twice));
  Theorem base=spoke_adjacency_symmetric(&context,c,ec,spoke_adjacency_edge(v,c,cLive));
  Theorem second=spoke_adjacency_move(v,ec,c,b,ex,base,cFace,spoke_face_mate(v,x,live));
  return bool_implications_conjoin(first,second);
}
