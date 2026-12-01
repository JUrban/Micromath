typedef struct {
  const SpokeBoundary *v;
  Symbol data,rim,next;
  Theorem minimal,planar,plain,bridge,simple,bounded;
} SpokeChord;

static Symbol spoke_chord_edge(const SpokeChord *c,Symbol x){
  return term(c->v->at,c->v->edge,x);
}

static Symbol spoke_chord_next(const SpokeChord *c,Symbol x){
  return term(c->v->at,c->next,x);
}

static Theorem spoke_chord_live(const SpokeChord *c,Symbol x,Theorem on){
  const SpokeBoundary *v=c->v;Symbol g=get_thm(on)->x;
  Theorem bound=apply(truth(g,set_subset_eliminate(x,c->rim,v->darts)),logic_weaken(g,c->bounded));
  return apply(bound,on);
}

static Theorem spoke_chord_edge_apart(const SpokeChord *c,Symbol x,Theorem live){
  const SpokeBoundary *v=c->v;Symbol g=get_thm(live)->x;
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,c->bridge),live));
  return apply(fact(v->s,"map-edge-face-distinct",v->m,x,g),guard);
}

static Theorem spoke_chord_edge_return(const SpokeChord *c,Symbol x,Theorem live){
  const SpokeBoundary *v=c->v;Symbol g=get_thm(live)->x;
  Theorem plain=fol_rewrite(logic_weaken(g,c->plain),opened(require_map_plain(v->s),v->m,v->m));
  return logic_and_left(apply(fol_all_eliminate(plain,x),live));
}

static Theorem spoke_chord_next_face(const SpokeChord *c,Symbol x,Theorem on){
  Symbol g=get_thm(on)->x;
  return apply(fact(c->v->s,"map-rlink-ring-next-face",c->data,x,g),bool_implications_conjoin(logic_weaken(g,c->simple),on));
}

static Theorem spoke_chord_same(const SpokeChord *c,Symbol x,Symbol y,Theorem in){
  SpokeBoundary source=*c->v;
  source.x=x;source.center=spoke_orbit(c->v,x);
  return spoke_center_class(&source,y,in);
}

static Theorem spoke_chord_unique(const SpokeChord *c,Symbol ring,Symbol x,Symbol y,Theorem simple,Theorem a,Theorem b,Theorem face){
  const SpokeBoundary *v=c->v;Symbol g=get_thm(a)->x;
  Theorem guard=bool_implications_conjoin(logic_weaken(g,simple),bool_implications_conjoin(a,bool_implications_conjoin(b,face)));
  return apply(fact(v->s,"map-rlink-ring-face-unique",pair(v->m,ring),pair(x,y),g),guard);
}

static Theorem spoke_chord_negate(Symbol condition,Theorem no){
  Theorem law=boolean_equation(term(boolean.Impl,condition,boolean.False),unary(boolean.Not,condition),1,&condition);
  return fol_rewrite(logic_curry(no),law);
}

static Theorem spoke_chord_negate_mapped(Theorem apart,Theorem equal,Symbol fixed,bool first){
  Symbol b=context.Bvar0,body=unary(boolean.Not,first?eq_value(b,ctx_lift(fixed)):eq_value(ctx_lift(fixed),b));
  return rewrite(apart,fol_object_congruence(equal,body));
}

static Theorem spoke_chord_rim_apart(const SpokeChord *c,Symbol x,Theorem on){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol op=require_map_spoke(s),g=get_thm(on)->x,b=context.Bvar0;
  Symbol nx=spoke_node(v,x),sx=term(op,v->m,nx);
  Theorem live=spoke_chord_live(c,x,on),inverse=spoke_at(v,x,live);
  Theorem nLive=logic_and_left(logic_and_right(inverse));
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,v->anchor),live));
  Theorem center=rewrite(on,apply(fact(s,"map-spoke-ring-range",pair(v->m,v->x),x,g),guard));
  Theorem nFace=spoke_center_class(v,nx,center);
  Theorem mate=spoke_face_mate(v,nx,nLive);
  Theorem value=logic_and_right(logic_and_right(logic_and_right(inverse)));
  value=fol_align_conclusion(value,eq_value(sx,x));
  Theorem xFace=fol_object_congruence(value,term(require_map_face_orbit(s),ctx_lift(v->m),b));
  Theorem apart=spoke_chord_edge_apart(c,nx,nLive);
  Theorem change=spoke_chord_negate_mapped(apart,logic_eq_symmetry(nFace),spoke_orbit(v,spoke_chord_edge(c,nx)),true);
  return spoke_chord_negate_mapped(change,chain(logic_eq_symmetry(mate),xFace),v->center,false);
}

typedef struct {
  const SpokeChord *c;
  SpokeBoundary boundary;
  Symbol x,y,nx,ny,dart[3],rim,region,data;
  Theorem xRim,yRim,xLive,yLive,nxLive,live[3],slots[3],face[3],xApartY;
  Theorem simple,size,range,nodeClosed,rimInside;
} SpokeTriangle;

static Theorem spoke_chord_link(const SpokeChord *c,Symbol x,Symbol y,Theorem a,Theorem b,Theorem same){
  const SpokeBoundary *v=c->v;Symbol g=get_thm(a)->x;
  return apply(fact(v->s,"map-rlink-ring-from-face-match",v->m,pair(x,y),g),
    bool_implications_conjoin(a,bool_implications_conjoin(b,same)));
}

static Theorem spoke_chord_eq_class(const SpokeChord *c,Theorem a){
  const SpokeBoundary *v=c->v;
  return fol_object_congruence(a,term(require_map_face_orbit(v->s),ctx_lift(v->m),context.Bvar0));
}

static Theorem spoke_chord_node_face(const SpokeChord *c,Symbol x,Theorem live){
  const SpokeBoundary *v=c->v;
  Theorem values=spoke_at(v,x,live);
  Theorem identity=logic_and_right(logic_and_right(logic_and_right(values)));
  Theorem face=spoke_face_mate(v,spoke_node(v,x),logic_and_left(logic_and_right(values)));
  return chain(logic_eq_symmetry(face),spoke_chord_eq_class(c,identity));
}

static Theorem spoke_triangle_range(const SpokeTriangle *t,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  ThmBody raw=view(get_thm(t->range)->y,equality_axioms.Eq),join=view(raw.y,sets.Union2);
  Theorem asUnion=spoke_move_set(x,member,logic_weaken(g,t->range));
  return fol_rewrite(asUnion,set_union2_membership(x,join.x,join.y));
}

static Theorem spoke_triangle_slot(const SpokeTriangle *t,unsigned i){
  Symbol x=t->dart[i],g=get_thm(t->range)->x,a=t->dart[0],b=t->dart[1],z=t->dart[2];
  Symbol upair=set_upair(a,b),singleton=set_singleton(z);
  Theorem reflexive=truth(g,eq_reflexive(x)),present;
  if(i==2)present=logic_or_intro(fol_rewrite_reverse(reflexive,set_singleton_membership(x,z)),set_in(x,upair),true);
  else {
    Theorem one=logic_or_intro(reflexive,eq_value(x,i==0?b:a),i==1);
    present=logic_or_intro(fol_rewrite_reverse(one,set_upair_membership(x,a,b)),set_in(x,singleton),false);
  }
  Theorem exact=fol_rewrite_reverse(present,set_union2_membership(x,upair,singleton));
  return spoke_move_set(x,exact,logic_eq_symmetry(t->range));
}

static SpokeTriangle spoke_triangle(const SpokeChord *c,Symbol t,Theorem xRim,Theorem yRim,Theorem adjacent){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(xRim)->x,x=p0(t),y=p1(t),nx=spoke_node(v,x),ny=spoke_node(v,y);
  Theorem xLive=spoke_chord_live(c,x,xRim),yLive=spoke_chord_live(c,y,yRim);
  Theorem xAt=spoke_at(v,x,xLive),yAt=spoke_at(v,y,yLive);
  Theorem nxLive=logic_and_left(logic_and_right(xAt)),nyLive=logic_and_left(logic_and_right(yAt));
  Theorem adj=fol_rewrite(adjacent,opened(require_map_face_adjacent(s),v->m,t));
  Symbol z=fol_witness(get_thm(adj)->y,true),edge=spoke_chord_edge(c,z),w=spoke_chord_edge(c,nx);
  Theorem found=fol_exists_eliminate(adj),local=logic_and_left(found),opposed=logic_and_right(found);
  SpokeBoundary source=*v;source.x=x;source.center=spoke_orbit(v,x);
  Theorem zLive=spoke_center_live(&source,z,local);
  Theorem vLive=spoke_field_live(s,v->m,0,z,zLive),wLive=spoke_field_live(s,v->m,0,nx,nxLive);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,v->anchor),yLive));
  Theorem on=rewrite(yRim,apply(fact(s,"map-spoke-ring-range",pair(v->m,v->x),y,g),guard));
  Theorem face0=logic_eq_symmetry(spoke_center_class(v,ny,on));
  Theorem face1=logic_eq_symmetry(spoke_chord_same(c,y,edge,opposed)),face2=spoke_chord_node_face(c,x,xLive);
  Symbol Fx=spoke_orbit(v,x),Fy=spoke_orbit(v,y),Fe=spoke_orbit(v,edge),Fu=spoke_orbit(v,ny);
  Theorem from=spoke_chord_same(c,x,z,local);
  Theorem distinct=spoke_chord_edge_apart(c,z,zLive);
  distinct=spoke_chord_negate_mapped(distinct,logic_eq_symmetry(from),Fe,true);
  distinct=spoke_chord_negate_mapped(distinct,face1,Fx,false);
  Theorem yApart=spoke_chord_rim_apart(c,y,yRim),xApart=spoke_chord_rim_apart(c,x,xRim);
  Theorem d01=spoke_chord_negate_mapped(yApart,logic_eq_symmetry(face0),Fy,true);
  d01=spoke_chord_negate_mapped(d01,logic_eq_symmetry(face1),Fu,false);
  Theorem d02=spoke_chord_negate_mapped(xApart,logic_eq_symmetry(face0),Fx,true);
  d02=spoke_chord_negate_mapped(d02,logic_eq_symmetry(face2),Fu,false);
  Theorem d12=fol_rewrite(distinct,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(Fx,Fy)));
  d12=spoke_chord_negate_mapped(d12,logic_eq_symmetry(face1),Fx,true);
  d12=spoke_chord_negate_mapped(d12,logic_eq_symmetry(face2),Fe,false);

  Theorem same01=chain(spoke_chord_node_face(c,y,yLive),logic_eq_symmetry(face1));
  Theorem zw=chain(logic_eq_symmetry(from),logic_eq_symmetry(face2));
  Theorem same12=chain(spoke_chord_eq_class(c,spoke_chord_edge_return(c,z,zLive)),zw);
  Theorem xGuard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,v->anchor),xLive));
  Theorem nxCenter=rewrite(xRim,apply(fact(s,"map-spoke-ring-range",pair(v->m,v->x),x,g),xGuard));
  Theorem nxClass=logic_eq_symmetry(spoke_center_class(v,nx,nxCenter));
  Theorem same20=chain(chain(spoke_chord_eq_class(c,spoke_chord_edge_return(c,nx,nxLive)),nxClass),logic_eq_symmetry(face0));
  Theorem links=bool_implications_conjoin(spoke_chord_link(c,ny,edge,nyLive,vLive,same01),
    bool_implications_conjoin(spoke_chord_link(c,edge,w,vLive,wLive,same12),spoke_chord_link(c,w,ny,wLive,nyLive,same20)));
  Theorem lives=bool_implications_conjoin(nyLive,bool_implications_conjoin(vLive,wLive));
  Theorem different=bool_implications_conjoin(d01,bool_implications_conjoin(d02,d12));
  Theorem simple=apply(fact(s,"replacement-three-rlink-ring",v->m,pair(ny,pair(edge,w)),g),
    bool_implications_conjoin(lives,bool_implications_conjoin(different,links)));
  Symbol cons=require_list_cons(s),word=term(cons,ny,term(cons,edge,term(cons,w,boolean.False)));
  SpokeTriangle tri={.c=c,.boundary=*v,.x=x,.y=y,.nx=nx,.ny=ny,.dart={ny,edge,w},.xRim=xRim,.yRim=yRim,
    .xLive=xLive,.yLive=yLive,.nxLive=nxLive,.live={nyLive,vLive,wLive},.face={face0,face1,face2},
    .xApartY=distinct,.simple=logic_and_left(simple),.size=logic_and_left(logic_and_right(simple)),
    .range=logic_and_right(logic_and_right(simple))};
  tri.boundary.ring=word;tri.rim=spoke_rim(&tri.boundary);tri.data=pair(v->m,word);
  tri.region=term(require_map_disk_node_region(s),v->m,word);
  for(unsigned i=0;i<3;++i)tri.slots[i]=spoke_triangle_slot(&tri,i);
  Theorem simpleDef=fol_rewrite(tri.simple,opened(require_map_simple_rlink_ring(s),v->m,word));
  Theorem closure=apply(fact(s,"map-disk-node-closed",tri.data,Y,g),bool_implications_conjoin(logic_weaken(g,v->valid),logic_and_left(simpleDef)));
  tri.rimInside=logic_and_left(closure);tri.nodeClosed=logic_and_left(logic_and_right(closure));
  return tri;
}

static Theorem spoke_triangle_exclude_face(const SpokeTriangle *t,Theorem relation,Theorem at,Theorem apart){
  const SpokeChord *c=t->c;
  Symbol g=get_thm(at)->x;
  Theorem equal=chain(logic_eq_symmetry(logic_weaken(g,relation)),spoke_chord_eq_class(c,at));
  return spoke_disk_false(equal,logic_weaken(g,apart),boolean.False);
}

static Theorem spoke_triangle_off_band(const SpokeTriangle *t,Symbol y,const Theorem apart[3]){
  const SpokeChord *c=t->c;
  Symbol g=get_thm(t->simple)->x,band=set_in(y,spoke_face_band(&t->boundary)),h=both(g,band);
  Theorem no=spoke_band_membership(&t->boundary,y);
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),no);
  Symbol z=fol_witness(get_thm(exists)->y,true);
  Theorem found=fol_exists_eliminate(exists);
  Theorem same=spoke_chord_same(c,z,y,logic_and_right(found));
  Theorem choose=spoke_triangle_range(t,z,logic_and_left(found));
  ThmBody options=view(get_thm(choose)->y,boolean.Or);
  Symbol a=both(h,options.x),b=both(h,options.y);
  Theorem firstTwo=fol_rewrite(logic_and_right(logic_assume(a)),set_upair_membership(z,t->dart[0],t->dart[1]));
  ThmBody tests=view(get_thm(firstTwo)->y,boolean.Or);
  Symbol branch[]={both(a,tests.x),both(a,tests.y)};
  Theorem noFace[2];
  for(unsigned i=0;i<2;++i){
    Theorem samePoint=logic_and_right(logic_assume(branch[i]));
    noFace[i]=spoke_triangle_exclude_face(t,same,samePoint,apart[i]);
  }
  Theorem left=logic_or_cases(firstTwo,noFace[0],noFace[1]);
  Theorem last=fol_rewrite(logic_and_right(logic_assume(b)),set_singleton_membership(z,t->dart[2]));
  Theorem right=spoke_triangle_exclude_face(t,same,last,apart[2]);
  return spoke_chord_negate(band,logic_or_cases(choose,left,right));
}

static Theorem spoke_chord_reject_neighbor(Theorem equal,Theorem chord,bool backwards){
  ThmBody options=view(view(get_thm(chord)->y,boolean.Not).x,boolean.Or);
  Theorem match=fol_align_conclusion(equal,backwards?options.y:options.x);
  Theorem adjacent=logic_or_intro(match,backwards?options.x:options.y,backwards);
  return spoke_disk_false(adjacent,chord,boolean.False);
}

static Theorem spoke_triangle_node_inside(const SpokeTriangle *t,Symbol y,Theorem in){
  const SpokeBoundary *v=t->c->v;
  Symbol g=get_thm(in)->x;
  Theorem closed=fol_rewrite(logic_weaken(g,t->nodeClosed),opened(require_closed_under(v->s),t->region,v->node));
  return apply(fol_all_eliminate(closed,y),in);
}

static Theorem spoke_triangle_interior(const SpokeTriangle *t,Theorem chord,Symbol *witness){
  const SpokeChord *c=t->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(chord)->x,w=t->dart[2],z=spoke_node(v,w),u=t->x;
  *witness=z;
  Symbol op=require_map_spoke(s),sz=term(op,v->m,z);
  Theorem values=spoke_at(v,w,t->live[2]);
  Theorem live=logic_and_left(logic_and_right(values));
  Theorem zS=logic_and_right(logic_and_right(logic_and_right(values)));
  Theorem in=apply(apply(truth(g,set_subset_eliminate(w,t->rim,t->region)),t->rimInside),t->slots[2]);
  Theorem reached=spoke_triangle_node_inside(t,w,in);
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,c->minimal),t->live[2]));
  Theorem third=apply(fact(s,"map-minimal-node-third-face",v->m,w,g),guard);
  Theorem edge=spoke_chord_edge_return(c,t->nx,t->nxLive);
  Theorem nClass=spoke_chord_eq_class(c,edge);
  Theorem rimGuard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,v->anchor),t->xLive));
  Theorem nxCenter=rewrite(t->xRim,apply(fact(s,"map-spoke-ring-range",pair(v->m,v->x),u,g),rimGuard));
  Theorem nxFace=logic_eq_symmetry(spoke_center_class(v,t->nx,nxCenter));
  Theorem wEdge=chain(chain(nClass,nxFace),logic_eq_symmetry(t->face[0]));
  Symbol Fz=spoke_orbit(v,z);
  Theorem apart[3];
  apart[0]=spoke_chord_negate_mapped(logic_and_right(third),wEdge,Fz,false);
  apart[2]=logic_and_left(third);

  SpokeDisk d={.v=v,.op=op,.minimal=logic_weaken(g,c->minimal)};
  Theorem square=logic_eq_symmetry(logic_and_left(spoke_disk_minimal(&d,w,t->live[2])));
  Theorem reduced=fol_object_congruence(edge,term(v->at,ctx_lift(v->face),context.Bvar0));
  Theorem expanded=chain(exact(g,opened(op,v->m,w)),reduced);
  Theorem after=spoke_disk_center_closed(&d,t->nx,nxCenter);
  Theorem zCenter=spoke_move_point(v->center,after,logic_eq_symmetry(chain(square,expanded)));
  Theorem zRim=rewrite(zCenter,logic_eq_symmetry(spoke_disk_range(&d,z,live)));
  Theorem next=spoke_chord_next_face(c,z,zRim),nextRim=logic_and_left(next);
  Theorem mate=spoke_face_mate(v,z,live);
  Theorem nextFace=chain(chain(logic_eq_symmetry(logic_and_right(next)),logic_eq_symmetry(mate)),
    chain(spoke_chord_eq_class(c,fol_align_conclusion(zS,eq_value(sz,w))),t->face[2]));
  Symbol nextZ=spoke_chord_next(c,z);
  Theorem leads=spoke_chord_unique(c,v->ring,nextZ,u,c->simple,nextRim,t->xRim,nextFace);
  Symbol coincide=eq_value(Fz,spoke_orbit(v,t->dart[1])),h=both(g,coincide);
  Theorem assume=logic_and_right(logic_assume(h));
  Theorem same=chain(assume,logic_weaken(h,t->face[1]));
  Theorem samePoint=spoke_chord_unique(c,v->ring,z,t->y,c->simple,logic_weaken(h,zRim),logic_weaken(h,t->yRim),same);
  Theorem changed=fol_object_congruence(samePoint,term(v->at,ctx_lift(c->next),context.Bvar0));
  Theorem neighbor=chain(logic_eq_symmetry(changed),logic_weaken(h,leads));
  apart[1]=spoke_chord_negate(coincide,spoke_chord_reject_neighbor(neighbor,logic_weaken(h,chord),true));

  Theorem off=spoke_triangle_off_band(t,z,apart);
  SpokeDisk triangle={.v=&t->boundary};
  return fol_rewrite_reverse(bool_implications_conjoin(reached,off),spoke_disk_strict_membership(&triangle,z));
}

static Theorem spoke_triangle_nx_off_rim(const SpokeTriangle *t,Theorem nxFace){
  const SpokeChord *c=t->c;const SpokeBoundary *v=c->v;
  Symbol g=get_thm(nxFace)->x,member=set_in(t->nx,t->rim),h=both(g,member);
  Theorem same=chain(logic_weaken(h,nxFace),logic_eq_symmetry(logic_weaken(h,t->face[0])));
  Theorem point=spoke_chord_unique(c,t->boundary.ring,t->nx,t->ny,t->simple,logic_and_right(logic_assume(h)),
    logic_weaken(h,t->slots[0]),same);
  Symbol op=require_map_spoke(v->s);
  Theorem move=fol_object_congruence(point,term(op,ctx_lift(v->m),context.Bvar0));
  Theorem left=spoke_at(v,t->x,logic_weaken(h,t->xLive)),right=spoke_at(v,t->y,logic_weaken(h,t->yLive));
  Theorem cancelX=logic_and_right(logic_and_right(logic_and_right(left)));
  Theorem cancelY=logic_and_right(logic_and_right(logic_and_right(right)));
  Theorem cancel=chain(chain(logic_eq_symmetry(cancelX),move),cancelY);
  Theorem impossible=spoke_disk_false(spoke_chord_eq_class(c,cancel),logic_weaken(h,t->xApartY),boolean.False);
  return spoke_chord_negate(member,impossible);
}

static Theorem spoke_triangle_outside(const SpokeTriangle *t,Symbol y,Theorem returns,Theorem nxFace){
  const SpokeChord *c=t->c;const SpokeBoundary *v=c->v;
  Symbol g=get_thm(returns)->x,test=set_in(y,t->region),h=both(g,test);
  Theorem yIn=logic_and_right(logic_assume(h));
  Theorem xIn=spoke_move_point(t->region,spoke_triangle_node_inside(t,y,yIn),logic_weaken(h,returns));
  Theorem nxIn=spoke_triangle_node_inside(t,t->x,xIn);
  Theorem geom=bool_implications_conjoin(logic_weaken(h,v->valid),bool_implications_conjoin(logic_weaken(h,c->planar),
    bool_implications_conjoin(logic_weaken(h,c->plain),logic_weaken(h,t->simple))));
  Theorem edge=apply(fact(v->s,"map-snip-edge-region",t->data,t->nx,h),bool_implications_conjoin(geom,logic_weaken(h,t->nxLive)));
  Theorem alternatives=rewrite(nxIn,edge);
  ThmBody options=view(get_thm(alternatives)->y,boolean.Or);
  Symbol a=both(h,options.x),b=both(h,options.y);
  Theorem rim=spoke_triangle_nx_off_rim(t,nxFace);
  Theorem first=spoke_disk_false(logic_and_right(logic_assume(a)),logic_weaken(a,rim),boolean.False);
  Theorem misses=logic_and_right(logic_and_right(logic_assume(b)));
  Theorem second=spoke_disk_false(logic_weaken(b,t->slots[2]),misses,boolean.False);
  return spoke_chord_negate(test,logic_or_cases(alternatives,first,second));
}

static Theorem spoke_triangle_exterior_membership(const SpokeTriangle *t,Symbol y){
  const SpokeBoundary *v=t->c->v;
  return spoke_disk_zone_membership(&t->boundary,require_map_disk_face_exterior(v->s),y);
}

static Theorem spoke_chord_reverse_apart(Symbol first,Symbol second,Theorem apart){
  return fol_rewrite(apart,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(first,second)));
}

static Theorem spoke_triangle_exterior(const SpokeTriangle *t,Theorem chord,Symbol *witness){
  const SpokeChord *c=t->c;const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(chord)->x,x=t->x,z=term(require_map_spoke(s),v->m,x),nextX=spoke_chord_next(c,x);
  Symbol Fx=spoke_orbit(v,x),Fz=spoke_orbit(v,z),Fnext=spoke_orbit(v,nextX);
  *witness=z;
  Theorem values=spoke_at(v,x,t->xLive),live=logic_and_left(values);
  Theorem returns=logic_and_left(logic_and_right(logic_and_right(values)));
  Theorem next=spoke_chord_next_face(c,x,t->xRim),nextRim=logic_and_left(next);
  Theorem mate=spoke_face_mate(v,x,t->xLive);
  Theorem nextFace=chain(mate,logic_and_right(next));
  Theorem rGuard=bool_implications_conjoin(logic_weaken(g,v->valid),bool_implications_conjoin(logic_weaken(g,v->anchor),t->xLive));
  Theorem nxCenter=rewrite(t->xRim,apply(fact(s,"map-spoke-ring-range",pair(v->m,v->x),x,g),rGuard));
  Theorem nxFace=logic_eq_symmetry(spoke_center_class(v,t->nx,nxCenter));
  Theorem outside=spoke_triangle_outside(t,z,returns,nxFace);
  Theorem apart[3],apartCenter=spoke_chord_rim_apart(c,nextX,nextRim);
  Theorem fromCenter=spoke_chord_reverse_apart(v->center,Fnext,apartCenter);
  fromCenter=spoke_chord_negate_mapped(fromCenter,logic_eq_symmetry(nextFace),v->center,true);
  apart[0]=spoke_chord_negate_mapped(fromCenter,logic_eq_symmetry(t->face[0]),Fz,false);
  Theorem apartEdge=spoke_chord_edge_apart(c,x,t->xLive);
  Theorem fromEdge=spoke_chord_reverse_apart(Fx,spoke_orbit(v,spoke_chord_edge(c,x)),apartEdge);
  fromEdge=spoke_chord_negate_mapped(fromEdge,logic_eq_symmetry(mate),Fx,true);
  apart[2]=spoke_chord_negate_mapped(fromEdge,logic_eq_symmetry(t->face[2]),Fz,false);
  Symbol coincide=eq_value(Fz,spoke_orbit(v,t->dart[1])),h=both(g,coincide);
  Theorem assume=logic_and_right(logic_assume(h));
  Theorem pairFaces=chain(chain(logic_eq_symmetry(logic_weaken(h,nextFace)),assume),logic_weaken(h,t->face[1]));
  Theorem neighbor=spoke_chord_unique(c,v->ring,nextX,t->y,c->simple,logic_weaken(h,nextRim),logic_weaken(h,t->yRim),pairFaces);
  apart[1]=spoke_chord_negate(coincide,spoke_chord_reject_neighbor(neighbor,logic_weaken(h,chord),false));
  Theorem offBand=spoke_triangle_off_band(t,z,apart);
  Theorem parts=bool_implications_conjoin(live,bool_implications_conjoin(outside,offBand));
  return fol_rewrite_reverse(parts,spoke_triangle_exterior_membership(t,z));
}

static Theorem spoke_chordless_rows(const SpokeChord *c,Symbol all){
  const SpokeBoundary *v=c->v;DefinitionState *s=v->s;
  Symbol t=fol_witness(all,false),g=v->g;
  ThmBody row=view(get_thm(fol_evaluate(t,fol_body(all,false)))->f,boolean.Impl);
  ThmBody step=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,step.x),bad=unary(boolean.Not,step.y),local=both(k,bad);
  Theorem rim=logic_extract(local,row.x),adjacent=logic_extract(local,step.x),chord=logic_and_right(logic_assume(local));
  SpokeTriangle triangle=spoke_triangle(c,t,logic_and_left(rim),logic_and_right(rim),adjacent);
  Symbol x,y;
  Theorem inside=spoke_triangle_interior(&triangle,chord,&x);
  Theorem outside=spoke_triangle_exterior(&triangle,chord,&y);
  Theorem nontrivial=apply(fact(s,"map-snip-strict-points-nontrivial",triangle.data,pair(x,y),local),
    bool_implications_conjoin(inside,outside));
  Theorem small=bool_implications_conjoin(logic_weaken(local,v->valid),bool_implications_conjoin(logic_weaken(local,c->minimal),
    bool_implications_conjoin(triangle.simple,triangle.size)));
  Theorem birkhoff=apply(fact(s,"map-snip-birkhoff-three",triangle.data,Y,local),small);
  Theorem impossible=spoke_disk_false(nontrivial,birkhoff,boolean.False);
  Theorem law=boolean_equation(term(boolean.Impl,bad,boolean.False),step.y,1,&step.y);
  Theorem good=fol_rewrite(logic_curry(impossible),law);
  return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(good,step.y))));
}

static SpokeChord spoke_chord_context(const SpokeBoundary *v,Theorem minimal){
  DefinitionState *s=v->s;Symbol g=v->g;
  Theorem guard=bool_implications_conjoin(v->valid,bool_implications_conjoin(minimal,v->anchor));
  Theorem simple=apply(fact(s,"map-spoke-ring-simple",v->m,v->x,g),guard);
  Theorem described=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->ring));
  Theorem eligible=apply(fact(s,"minimal-map-eligible",v->m,Y,g),minimal);
  Theorem geometry=fol_rewrite(eligible,opened(require_map_eligible(s),v->m,v->m)),tail=logic_and_right(geometry);
  return (SpokeChord){.v=v,.data=pair(v->m,v->ring),.rim=spoke_rim(v),.next=unary(require_ring_cyclic_successor(s),v->ring),
    .minimal=minimal,.planar=logic_and_left(geometry),.bridge=logic_and_left(tail),
    .plain=logic_and_left(logic_and_right(tail)),.simple=simple,.bounded=logic_and_left(described)};
}

static Theorem spoke_ring_chordless(const SpokeBoundary *v,Theorem minimal){
  DefinitionState *s=v->s;
  SpokeChord c=spoke_chord_context(v,minimal);
  Theorem def=opened(require_map_chordless_rlink_ring(s),v->m,v->ring);
  return fol_rewrite_reverse(spoke_chordless_rows(&c,get_thm(def)->f),def);
}
