static Theorem snip_rlink_interior_from_node(const DiskRegion *v,Symbol edge,Theorem row,
    Theorem off,Theorem inside){
  Symbol g=get_thm(inside)->x;
  Theorem cases=rewrite(inside,logic_weaken(g,row));
  ThmBody split=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(g,split.x),b=both(g,split.y);
  Theorem rule=disk_edge_member(v,edge);
  Symbol goal=get_thm(rule)->out;
  Theorem bad=logic_and_right(logic_assume(a));
  Theorem absent=fol_align_conclusion(logic_weaken(a,off),neg(get_thm(bad)->y));
  Theorem first=logic_contradiction(bad,absent,goal);
  Theorem second=fol_rewrite_reverse(fol_align_conclusion(logic_and_right(logic_assume(b)),get_thm(rule)->f),rule);
  return logic_or_cases(cases,first,fol_align_conclusion(second,goal));
}

static Theorem snip_rlink_node_from_interior(const DiskRegion *v,Symbol x,Symbol edge,Theorem row,Theorem inside){
  Theorem parts=fol_rewrite(inside,disk_edge_member(v,edge));
  Theorem options=logic_or_intro(parts,set_in(x,v->rim),true);
  return rewrite(options,logic_eq_symmetry(logic_weaken(get_thm(inside)->x,row)));
}

static Theorem snip_rlink_side_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-edge-region","map-disk-face-disjoint-contained","map-closed-carrier",
    "map-permutations","permutation-closed-carrier","orbit-self","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  FolOperator ops[]={{require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_function_image(s),0,1},{require_map_rlink(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},{require_map_plain(s),0,1},
    {require_map_planar(s),0,1},{require_map_closed(s),0,2},{require_closed_under(s),0,2},
    {require_select(s),2,2},{require_finite_orbit(s),0,2},{require_permutation_on(s),0,2},
    {require_finite(s),0,1},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Symbol g=rule.x,b=context.Bvar0,x=p0(Y),y=p1(Y),edge=term(v.at,v.edge,x),fo=require_map_face_orbit(s);
  Symbol f=term(fo,v.m,edge),r=term(fo,v.m,y),I=term(require_map_disk_edge_interior(s),v.m,v.r);
  Theorem given=logic_assume(g),base=logic_and_left(given),rest=logic_and_right(given);
  Theorem parts=fol_rewrite(logic_and_left(rest),opened(require_map_rlink(s),v.m,Y));
  Theorem inputs=logic_and_right(rest),off=logic_and_left(inputs),apart=logic_and_right(inputs),live=logic_and_left(parts);
  Theorem bound=apply(fact(s,"map-snip-edge-region",X,x,g),bool_implications_conjoin(base,live));
  Theorem elive=disk_field_bound(&v,0,x,live);
  SnipFaceSpace face=snip_face_space(&v,g);
  Theorem at=logic_and_right(parts);
  Theorem converted=fol_rewrite(at,proof_congruence(sets.In,proof_refl(y),snip_face_view(&face,edge)));
  Theorem same=snip_face_same(&face,edge,y,converted);
  same=chain(chain(exact(g,snip_face_view(&face,edge)),same),exact(g,proof_symm(snip_face_view(&face,y))));
  Theorem self=apply(fact(s,"orbit-self",face.space,edge,g),elive);
  self=fol_rewrite_reverse(self,proof_congruence(sets.In,proof_refl(edge),snip_face_view(&face,edge)));
  Theorem comesBack=move_set(edge,self,same);

  Symbol p=set_in(x,v.region),q=set_in(y,v.region),a=both(g,p),c=both(g,q);
  Theorem eg=snip_rlink_interior_from_node(&v,edge,bound,off,logic_and_right(logic_assume(a)));
  Theorem eNode=logic_and_left(fol_rewrite(eg,disk_edge_member(&v,edge)));
  Theorem eApart=rewrite(logic_weaken(a,apart),fol_object_congruence(logic_eq_symmetry(logic_weaken(a,same)),
    term(sets.Disjoint,b,ctx_lift(v.rim))));
  Theorem eFace=apply(fact(s,"map-disk-face-disjoint-contained",X,edge,a),bool_implications_conjoin(eNode,eApart));
  Theorem yIn=disk_bounded_member(y,f,I,eFace,logic_weaken(a,at));
  Theorem from=logic_and_left(fol_rewrite(yIn,disk_edge_member(&v,y)));
  Theorem forward=logic_curry(fol_align_conclusion(from,q));

  Theorem yFace=apply(fact(s,"map-disk-face-disjoint-contained",X,y,c),
    bool_implications_conjoin(logic_and_right(logic_assume(c)),logic_weaken(c,apart)));
  Theorem eIn=disk_bounded_member(edge,r,I,yFace,logic_weaken(c,comesBack));
  Theorem back=snip_rlink_node_from_interior(&v,x,edge,bound,eIn);
  Theorem backward=logic_curry(fol_align_conclusion(back,p));
  Theorem result=fol_align_conclusion(logic_equivalence(forward,backward),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
