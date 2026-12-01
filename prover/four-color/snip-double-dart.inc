typedef struct {
  const DiskRegion *v;
  Symbol a,b;
  Theorem valid,minimal,planar,plain,simple,rim,faceNext,aLive,edgeNotSecond;
} TwoDartRing;

static Theorem two_dart_off_band(const TwoDartRing *c,Symbol z,Theorem differentA,Theorem differentB){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(differentA)->x,band=term(require_map_face_band(s),v->m,v->r);
  Symbol test=set_in(z,band),h=both(g,test),orbit=require_map_face_orbit(s),b=context.Bvar0;
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),snip_band_member(v,z));
  Symbol y=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists);
  Theorem bound=move_set(y,logic_and_left(parts),logic_weaken(h,c->rim));
  Theorem cases=fol_rewrite(bound,set_upair_membership(y,c->a,c->b));
  ThmBody opts=view(get_thm(cases)->y,boolean.Or);
  SnipFaceSpace space=snip_face_space(v,h);
  Symbol option[]={opts.x,opts.y},chosen[]={c->a,c->b};
  Theorem distinct[]={differentA,differentB},branches[2];
  for(unsigned i=0;i<2;++i){
    Symbol k=both(h,option[i]),x=chosen[i];
    Theorem same=logic_and_right(logic_assume(k));
    Theorem cast=fol_object_congruence(same,term(orbit,ctx_lift(v->m),b));
    Theorem member=move_set(z,logic_weaken(k,logic_and_right(parts)),cast);
    Theorem raw=move_set(z,member,exact(k,small_face_view(&space,x)));
    Theorem eq=snip_face_same(&space,x,z,raw);
    Theorem names=chain(chain(exact(k,small_face_view(&space,x)),eq),exact(k,proof_symm(small_face_view(&space,z))));
    Theorem no=logic_weaken(k,distinct[i]);
    Theorem opposite=fol_align_conclusion(logic_eq_symmetry(names),view(get_thm(no)->y,boolean.Not).x);
    branches[i]=logic_contradiction(opposite,no,boolean.False);
  }
  return chord_negate_case(test,logic_or_cases(cases,branches[0],branches[1]));
}

static Theorem two_dart_third_face(const TwoDartRing *c,Symbol x,Theorem live){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x;
  Theorem input=bool_implications_conjoin(c->valid,bool_implications_conjoin(c->minimal,live));
  return apply(fact(s,"map-minimal-node-third-face",v->m,x,g),input);
}

static Theorem two_dart_edge_outside(const TwoDartRing *c,const ChordRegion *region,Theorem aOn,Theorem twice,Theorem notFirst){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(aOn)->x,a=c->a,e=term(v->at,v->edge,a);
  Symbol compares[]={eq_value(e,a),eq_value(e,c->b)},in=term(boolean.Or,compares[0],compares[1]);
  Theorem refute=bool_implications_conjoin(notFirst,c->edgeNotSecond);
  Theorem reject=fol_rewrite(refute,boolean_equation(get_thm(refute)->y,neg(in),2,compares));
  Theorem off=fol_rewrite_reverse(reject,proof_diagonal_congruence(boolean.Not,set_upair_membership(e,a,c->b)));
  off=rewrite(off,fol_object_congruence(logic_eq_symmetry(c->rim),neg(set_in(ctx_lift(e),context.Bvar0))));
  Symbol test=set_in(e,v->region),h=both(g,test);
  Theorem across=snip_chord_edge_step(region,e,logic_and_right(logic_assume(h)),logic_weaken(h,off));
  Theorem neighbor=logic_and_right(across);
  Theorem anchor=fol_object_congruence(logic_eq_symmetry(logic_weaken(h,twice)),set_in(context.Bvar0,ctx_lift(v->rim)));
  Theorem on=fol_align_conclusion(rewrite(logic_weaken(h,aOn),anchor),view(get_thm(neighbor)->y,boolean.Not).x);
  return chord_negate_case(test,logic_contradiction(on,neighbor,boolean.False));
}

static Theorem two_dart_nontrivial(const TwoDartRing *c){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->aLive)->x,x=c->a,e=term(v->at,v->edge,x),b=context.Bvar0;
  Symbol nx=term(v->at,v->node,x),ne=term(v->at,v->node,e),orbit=require_map_face_orbit(s);
  Symbol Fnx=term(orbit,v->m,nx),Fne=term(orbit,v->m,ne);
  ChordRegion disk=snip_chord_region(v,c->valid,c->planar,c->simple);
  Theorem first=fol_rewrite_reverse(logic_or_intro(truth(g,eq_reflexive(x)),eq_value(x,c->b),false),
    set_upair_membership(x,x,c->b));
  Theorem on=move_set(x,first,logic_eq_symmetry(c->rim));
  Theorem in=disk_bounded_member(x,v->rim,v->region,disk.rimInside,on);
  Theorem inside=snip_closed_value(v,v->region,v->node,x,disk.nodeClosed,in);
  Theorem eLive=disk_field_bound(v,0,x,c->aLive),neLive=disk_field_bound(v,1,e,eLive);
  Theorem at=snip_chord_plain_at(v,x,c->plain,c->aLive),twice=logic_and_left(at);
  Theorem behind=two_dart_edge_outside(c,&disk,on,twice,logic_and_right(at));
  Theorem permutations=fact(s,"map-permutations",v->m,Y,g);
  CutPermutation node=cut_permutation(s,v->darts,v->node,logic_and_left(logic_and_right(logic_and_right(permutations))));
  Symbol test=set_in(ne,v->region),h=both(g,test);
  Theorem back=snip_closed_value(v,v->region,v->inverse,ne,disk.inverseClosed,logic_and_right(logic_assume(h)));
  back=move_point(v->region,back,cut_inverse_value(&node,e,logic_weaken(h,eLive),false));
  Theorem outside=chord_negate_case(test,logic_contradiction(back,logic_weaken(h,behind),boolean.False));

  Theorem nodeFaces=two_dart_third_face(c,x,c->aLive);
  Theorem second=rewrite(logic_and_right(nodeFaces),fol_object_congruence(c->faceNext,neg(eq_value(ctx_lift(Fnx),b))));
  Theorem inOff=two_dart_off_band(c,nx,logic_and_left(nodeFaces),second);
  Theorem otherFaces=two_dart_third_face(c,e,eLive);
  Theorem identity=fol_object_congruence(twice,term(orbit,ctx_lift(v->m),b));
  Theorem outFirst=rewrite(logic_and_right(otherFaces),fol_object_congruence(identity,neg(eq_value(ctx_lift(Fne),b))));
  Theorem outSecond=rewrite(logic_and_left(otherFaces),fol_object_congruence(c->faceNext,neg(eq_value(ctx_lift(Fne),b))));
  Theorem outOff=two_dart_off_band(c,ne,outFirst,outSecond);
  Symbol inOp=require_map_disk_face_interior(s),outOp=require_map_disk_face_exterior(s);
  Theorem inStrict=fol_rewrite_reverse(bool_implications_conjoin(inside,inOff),snip_strict_member(v,inOp,nx));
  Theorem outStrict=fol_rewrite_reverse(bool_implications_conjoin(neLive,bool_implications_conjoin(outside,outOff)),
    snip_strict_member(v,outOp,ne));
  return snip_strict_points_nontrivial(v,nx,ne,inStrict,outStrict,logic_and_left(permutations));
}

static Theorem two_dart_rlink(const DiskRegion *v,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem faces){
  Symbol g=get_thm(xIn)->x;
  Theorem data=bool_implications_conjoin(xIn,bool_implications_conjoin(yIn,faces));
  return apply(fact(v->s,"map-rlink-ring-from-face-match",v->m,pair(x,y),g),data);
}

static Theorem snip_double_dart(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,bad=neg(goal),h=both(g,bad),x=p0(Y),y=p1(Y),b=context.Bvar0;
  Symbol edge=unary(require_map_edge(s),X),at=require_graph_apply(s),ex=term(at,edge,x),ey=term(at,edge,y);
  Symbol cons=require_list_cons(s),ring=term(cons,x,term(cons,ey,boolean.False)),orbit=require_map_face_orbit(s);
  DiskRegion v=disk_region(s,X,ring);
  Theorem given=logic_weaken(h,input),tail=logic_and_right(given),darts=logic_and_right(tail);
  Theorem valid=logic_and_left(given),minimal=logic_and_left(tail),xLive=logic_and_left(darts);
  Theorem yLive=logic_and_left(logic_and_right(darts)),faces=logic_and_right(logic_and_right(darts));
  Theorem geometry=apply(fact(s,"minimal-map-eligible",X,Y,h),minimal);
  geometry=fol_rewrite(geometry,opened(require_map_eligible(s),X,X));
  Theorem planar=logic_and_left(geometry),bridge=logic_and_left(logic_and_right(geometry));
  Theorem plain=logic_and_left(logic_and_right(logic_and_right(geometry)));
  Theorem exPath=snip_chord_plain_at(&v,x,plain,xLive),eyPath=snip_chord_plain_at(&v,y,plain,yLive);
  Theorem eyLive=disk_field_bound(&v,0,y,yLive);
  Theorem forward=two_dart_rlink(&v,x,ey,xLive,eyLive,logic_and_right(faces));
  Theorem raw=fol_object_congruence(logic_and_left(eyPath),term(orbit,ctx_lift(X),b));
  Theorem backward=two_dart_rlink(&v,ey,x,eyLive,xLive,chain(raw,logic_eq_symmetry(logic_and_left(faces))));
  Theorem edgeFaces=apply(fact(s,"map-edge-face-distinct",X,x,h),bool_implications_conjoin(valid,bool_implications_conjoin(bridge,xLive)));
  Theorem different=rewrite(edgeFaces,fol_object_congruence(logic_and_right(faces),neg(eq_value(ctx_lift(term(orbit,X,x)),b))));
  Theorem shape=bool_implications_conjoin(xLive,bool_implications_conjoin(eyLive,
    bool_implications_conjoin(different,bool_implications_conjoin(forward,backward))));
  Theorem shortRing=apply(fact(s,"replacement-two-rlink-ring",X,pair(x,ey),h),shape);

  Symbol equal=eq_value(ex,ey),k=both(h,equal);
  Theorem move=fol_object_congruence(logic_and_right(logic_assume(k)),term(at,ctx_lift(edge),b));
  Theorem same=chain(chain(logic_eq_symmetry(logic_weaken(k,logic_and_left(exPath))),move),logic_weaken(k,logic_and_left(eyPath)));
  Theorem no=logic_weaken(k,logic_and_right(logic_assume(h)));
  Theorem notEqual=chord_negate_case(equal,logic_contradiction(fol_align_conclusion(same,goal),no,boolean.False));

  Theorem simple=logic_and_left(shortRing),info=logic_and_right(shortRing);
  TwoDartRing w={.v=&v,.a=x,.b=ey,.valid=valid,.minimal=minimal,.planar=planar,.plain=plain,.simple=simple,
    .rim=logic_and_right(info),.faceNext=logic_and_right(faces),.aLive=xLive,.edgeNotSecond=notEqual};
  Theorem nontrivial=two_dart_nontrivial(&w);
  Theorem candidate=bool_implications_conjoin(valid,bool_implications_conjoin(minimal,bool_implications_conjoin(simple,logic_and_left(info))));
  Theorem excluded=apply(fact(s,"map-snip-birkhoff-two",v.data,Y,h),candidate);
  Theorem wrong=logic_contradiction(fol_align_conclusion(nontrivial,view(get_thm(excluded)->y,boolean.Not).x),excluded,boolean.False);
  return fol_rewrite(logic_curry(wrong),boolean_equation(term(boolean.Impl,bad,boolean.False),goal,1,&goal));
}

static Theorem snip_double_dart_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"minimal-map-eligible","map-edge-face-distinct","map-rlink-ring-from-face-match",
    "replacement-two-rlink-ring","map-closed-carrier","map-minimal-node-third-face","map-disk-node-closed","map-disk-edge-closed",
    "map-permutations","permutation-inverse","permutation-closed-carrier","orbit-equal","map-snip-birkhoff-two"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const cards[]={"finite-subset","finite-image","finite-cardinality","cardinality-singleton","finite-subset-cardinality"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  (void)snip_set_law(s,"nat-zero",X,Y,boolean.True);
  (void)fun_inverse_value(X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_node(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_is_finite_map(s),0,1},
    {require_map_minimal_counterexample(s),0,1},{require_map_eligible(s),0,1},{require_map_planar(s),0,1},{require_map_plain(s),0,1},
    {require_map_bridgeless(s),0,1},{require_map_simple_rlink_ring(s),0,2},{require_map_rlink(s),0,2},{require_list_cons(s),0,2},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},{require_select(s),2,2},
    {require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_disk_face_interior(s),0,2},
    {require_map_disk_face_exterior(s),0,2},{require_map_face_band(s),0,2},{require_map_nontrivial_ring(s),0,2},{sets.Image,2,2},
    {require_to_nat(s),0,1},{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_finite(s),0,1},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_inverse(s),0,1},{require_permutation_on(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem result=fol_align_conclusion(snip_double_dart(s,logic_assume(rule.x),rule.y),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
