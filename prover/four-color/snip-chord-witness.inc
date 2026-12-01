typedef struct {
  const DiskRegion *parent;
  ChordRegion region;
  SnipFaceSpace face;
  Symbol edge;
  Theorem base,simple,bridgeless,rows;
} SnipChordWitness;

static Theorem snip_counterexample_row(Theorem rejected,Symbol universal,Symbol point){
  Symbol g=get_thm(rejected)->x,body=get_thm(fol_evaluate(point,fol_body(universal,false)))->f;
  Symbol h=both(g,body);
  Theorem wouldHold=fol_all_intro(universal,logic_and_right(logic_assume(h)));
  Theorem impossible=logic_contradiction(wouldHold,logic_weaken(h,rejected),boolean.False);
  return chord_negate_case(body,impossible);
}

static Theorem snip_chord_disk_contact(const SnipChordWitness *c,Symbol site,Symbol point,Theorem on,Theorem member){
  const DiskRegion *v=c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,face=require_map_face_orbit(s),orbit=term(face,v->m,site);
  Theorem inside=disk_bounded_member(site,v->rim,v->region,c->region.rimInside,on);
  Theorem base=logic_weaken(g,c->base),others=logic_and_right(base);
  Theorem guard=bool_implications_conjoin(logic_and_left(base),bool_implications_conjoin(logic_and_left(others),
    bool_implications_conjoin(logic_and_right(others),inside)));
  Theorem proof=apply(fact(s,"map-snip-disk-face-exact",v->data,site,g),guard);
  Theorem joined=move_set(point,member,proof);
  return fol_rewrite(joined,set_intersection_membership(point,orbit,v->region));
}

static Theorem snip_chord_same_face(const SnipChordWitness *c,Symbol site,Symbol point,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem in=move_set(point,member,exact(g,snip_face_view(&c->face,site)));
  Theorem equals=snip_face_same(&c->face,site,point,in);
  Theorem exactFace=chain(exact(g,snip_face_view(&c->face,site)),equals);
  return logic_eq_symmetry(chain(exactFace,exact(g,proof_symm(snip_face_view(&c->face,point)))));
}

static Theorem snip_chord_cut_rows(const SnipChordWitness *c,Symbol z,Theorem inside){
  Symbol g=get_thm(inside)->x;
  Theorem result=apply(fol_all_eliminate(logic_weaken(g,c->rows),z),inside);
  return logic_and_right(result);
}

static Theorem snip_chord_rim_value(const SnipChordWitness *c,Symbol x,Theorem on){
  const DiskRegion *v=c->parent;
  Theorem inside=disk_bounded_member(x,v->rim,v->region,c->region.rimInside,on);
  return apply(logic_and_left(snip_chord_cut_rows(c,x,inside)),on);
}

static Theorem snip_chord_rim_unique(const SnipChordWitness *c,Symbol x,Symbol y,Theorem first,Theorem second,Theorem same){
  const DiskRegion *v=c->parent;
  Symbol g=get_thm(first)->x;
  Theorem guard=bool_implications_conjoin(logic_weaken(g,c->simple),bool_implications_conjoin(first,
    bool_implications_conjoin(second,same)));
  return apply(fact(v->s,"map-rlink-ring-face-unique",v->data,pair(x,y),g),guard);
}

static Theorem snip_chord_no_rim(const SnipChordWitness *c,Symbol z,Symbol x,Symbol y,Theorem inX,Theorem inY,
                                Theorem faceX,Theorem faceY,Theorem missed){
  const DiskRegion *v=c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(missed)->x,test=set_in(z,v->rim),h=both(g,test),w=term(v->at,c->edge,z);
  Theorem on=logic_and_right(logic_assume(h));
  Theorem isX=snip_chord_rim_unique(c,z,x,on,logic_weaken(h,inX),logic_weaken(h,faceX));
  Theorem special=snip_chord_rim_value(c,z,on);
  Theorem next=apply(fact(s,"map-rlink-ring-next-face",v->data,z,h),bool_implications_conjoin(logic_weaken(h,c->simple),on));
  Theorem mate=move_point(v->rim,logic_and_left(next),logic_eq_symmetry(special));
  Theorem isY=snip_chord_rim_unique(c,w,y,mate,logic_weaken(h,inY),logic_weaken(h,faceY));
  Theorem read=fol_object_congruence(isX,term(v->at,ctx_lift(c->edge),context.Bvar0));
  Theorem pair=chain(logic_eq_symmetry(isY),read);
  ThmBody alternatives=view(view(get_thm(missed)->y,boolean.Not).x,boolean.Or);
  Theorem fits=logic_or_intro(fol_align_conclusion(pair,alternatives.x),alternatives.y,false);
  Theorem no=fol_align_conclusion(logic_weaken(h,missed),neg(get_thm(fits)->y));
  return chord_negate_case(test,logic_contradiction(fits,no,boolean.False));
}

static Theorem snip_chord_distinct_faces(const SnipChordWitness *c,Symbol z,Symbol x,Symbol y,Theorem live,
                                         Theorem sameX,Theorem reachesY){
  const DiskRegion *v=c->parent;DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,b=context.Bvar0,e=term(v->at,v->edge,z),test=eq_value(x,y),h=both(g,test);
  Symbol orbit=require_map_face_orbit(s),bridge=require_map_bridgeless(s);
  Theorem transport=fol_object_congruence(logic_eq_symmetry(logic_and_right(logic_assume(h))),term(orbit,ctx_lift(v->m),b));
  Theorem face=chain(transport,logic_eq_symmetry(logic_weaken(h,sameX)));
  Theorem member=move_set(e,logic_weaken(h,reachesY),face);
  Theorem all=fol_rewrite(logic_weaken(h,c->bridgeless),opened(bridge,v->m,v->m));
  Theorem impossible=apply(fol_all_eliminate(all,z),logic_weaken(h,live));
  Theorem asWritten=proof_congruence(sets.In,proof_refl(e),snip_face_view(&c->face,z));
  Theorem exactOrbit=fol_rewrite(member,asWritten);
  Theorem denied=fol_align_conclusion(impossible,neg(get_thm(exactOrbit)->y));
  return chord_negate_case(test,logic_contradiction(exactOrbit,denied,boolean.False));
}

static Theorem snip_chord_witness(const DiskRegion *v,Theorem inputs,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(inputs)->x,b=context.Bvar0,m=v->m,r=v->r;
  Symbol disk=term(require_map_snip_disk(s),m,r),edge=unary(require_map_edge(s),disk);
  Symbol successor=unary(require_ring_cyclic_successor(s),r),chordless=require_map_chordless_edge_boundary(s);
  Theorem valid=logic_and_left(inputs),tail=logic_and_right(inputs),planar=logic_and_left(tail);
  Theorem local=logic_and_right(tail),bridgeless=logic_and_left(local),end=logic_and_right(local);
  Theorem simple=logic_and_left(end),missing=logic_and_right(end);
  Theorem base=bool_implications_conjoin(valid,bool_implications_conjoin(planar,simple));
  Theorem cut=apply(fact(s,"map-snip-disk-valid",v->data,Y,g),base);
  SnipChordWitness c={.parent=v,.region=snip_chord_region(v,valid,planar,simple),.face=snip_face_space(v,g),
    .edge=edge,.base=base,.simple=simple,.bridgeless=bridgeless,
    .rows=logic_and_right(logic_and_right(cut))};
  Theorem def=opened(chordless,disk,r);
  Symbol all=get_thm(def)->f,pts=fol_witness(all,false),x=p0(pts),y=p1(pts);
  Theorem negative=fol_rewrite(missing,proof_diagonal_congruence(boolean.Not,def));
  Theorem falseRow=snip_counterexample_row(negative,all,pts);
  Symbol body=view(get_thm(falseRow)->y,boolean.Not).x;
  ThmBody a=view(body,boolean.Impl),d=view(a.y,boolean.Impl);
  Symbol want=both(a.x,both(d.x,neg(d.y)));
  Theorem geometry=fol_rewrite(falseRow,boolean_equation(neg(body),want,3,(Symbol[]){a.x,d.x,d.y}));
  Theorem boundary=logic_and_left(geometry),xRim=logic_and_left(boundary),yRim=logic_and_right(boundary);
  Theorem adjacent=logic_and_left(logic_and_right(geometry)),missed=logic_and_right(logic_and_right(geometry));
  Symbol op=require_map_face_adjacent(s);
  Theorem exists=fol_rewrite(adjacent,opened(op,disk,pts));
  Symbol z=fol_witness(get_thm(exists)->y,true),w=term(v->at,edge,z),e=term(v->at,v->edge,z);
  Theorem supports=fol_exists_eliminate(exists);
  Theorem nearX=snip_chord_disk_contact(&c,x,z,xRim,logic_and_left(supports));
  Theorem nearY=snip_chord_disk_contact(&c,y,w,yRim,logic_and_right(supports));
  Theorem faceX=snip_chord_same_face(&c,x,z,logic_and_left(nearX));
  Theorem faceY=snip_chord_same_face(&c,y,w,logic_and_left(nearY));
  Theorem rimOff=snip_chord_no_rim(&c,z,x,y,xRim,yRim,faceX,faceY,missed);
  Theorem inDisk=logic_and_right(nearX),defCore=disk_edge_member(v,z);
  Theorem evidence=fol_align_conclusion(bool_implications_conjoin(inDisk,rimOff),get_thm(defCore)->f);
  Theorem core=fol_rewrite_reverse(evidence,defCore);
  Theorem sameEdge=apply(logic_and_right(snip_chord_cut_rows(&c,z,inDisk)),rimOff);
  Theorem reachesY=move_point(term(require_map_face_orbit(s),m,y),logic_and_left(nearY),sameEdge);
  Theorem faceE=snip_chord_same_face(&c,y,e,reachesY);
  Theorem live=disk_bounded_member(z,v->region,v->darts,disk_region_subset(v,g),inDisk);
  Theorem edgeLive=disk_bounded_member(w,v->region,v->darts,disk_region_subset(v,g),logic_and_right(nearY));
  edgeLive=move_point(v->darts,edgeLive,sameEdge);
  Theorem different=snip_chord_distinct_faces(&c,z,x,y,live,faceX,reachesY);
  Theorem edgeX=snip_chord_rim_value(&c,x,xRim),edgeY=snip_chord_rim_value(&c,y,yRim);
  Symbol sy=term(v->at,successor,x);
  Symbol bodyX=neg(term(boolean.Or,eq_value(ctx_lift(y),b),eq_value(ctx_lift(x),ctx_lift(term(v->at,edge,y)))));
  Symbol bodyY=neg(term(boolean.Or,eq_value(ctx_lift(y),ctx_lift(sy)),eq_value(ctx_lift(x),b)));
  Theorem notNeighbors=rewrite(rewrite(missed,fol_object_congruence(edgeX,bodyX)),fol_object_congruence(edgeY,bodyY));
  Theorem inner=bool_implications_conjoin(core,bool_implications_conjoin(bool_implications_conjoin(live,edgeLive),
    bool_implications_conjoin(faceX,faceE)));
  Theorem facts=bool_implications_conjoin(xRim,bool_implications_conjoin(yRim,
    bool_implications_conjoin(different,bool_implications_conjoin(notNeighbors,inner))));
  Symbol witness=pair(z,pts),checked=get_thm(fol_evaluate(witness,fol_body(goal,true)))->f;
  return fol_exists_intro(goal,witness,fol_align_conclusion(facts,checked));
}

static Theorem snip_chord_witness_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-disk-node-closed","map-disk-edge-closed","map-snip-disk-valid","map-snip-disk-face-exact",
    "map-permutations","permutation-closed-carrier","orbit-equal","map-rlink-ring-face-unique","map-rlink-ring-next-face"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_bridgeless(s),0,1},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},
    {require_map_simple_rlink_ring(s),0,2},{require_map_chordless_edge_boundary(s),0,2},{require_map_face_adjacent(s),0,2},
    {require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_ring_cyclic_successor(s),0,1},
    {require_closed_under(s),0,2},{require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));v.data=X;
  Theorem result=snip_chord_witness(&v,logic_assume(rule.x),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem snip_rlink_face_match_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-permutations","permutation-closed-carrier","orbit-self"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},{require_map_rlink(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,y=p1(Y),op=require_map_rlink(s);
  DiskRegion v=disk_region(s,X,Y);
  SnipFaceSpace ambient=snip_face_space(&v,g);
  Theorem input=logic_assume(g),matches=logic_and_right(input);
  Theorem found=apply(fact(s,"orbit-self",ambient.space,y,g),logic_and_left(matches));
  Theorem named=move_set(y,found,exact(g,proof_symm(snip_face_view(&ambient,y))));
  Theorem near=move_set(y,named,logic_eq_symmetry(logic_and_right(matches)));
  Theorem shape=opened(op,X,Y);
  Theorem witness=bool_implications_conjoin(logic_and_left(input),near);
  Theorem result=fol_rewrite_reverse(fol_align_conclusion(witness,get_thm(shape)->f),shape);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,fol_align_conclusion(result,rule.y));
}
