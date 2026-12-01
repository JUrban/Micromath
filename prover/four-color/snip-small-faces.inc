static Theorem small_face_view(const SnipFaceSpace *face,Symbol x){
  FolFold raw;
  fol_unfold_begin(&raw,require_map_face_orbit(face->v->s));
  Theorem result=snip_face_view(face,x);
  fol_fold_end(&raw);
  return result;
}

static Theorem small_edge_face_distinct(const DiskRegion *v,Symbol x,Theorem bridgeless,Theorem live,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,h=both(g,view(goal,boolean.Not).x),e=term(v->at,v->edge,x);
  Theorem point=logic_and_right(logic_assume(h));
  SnipFaceSpace face=snip_face_space(v,h);
  Theorem eLive=disk_field_bound(v,0,x,logic_weaken(h,live));
  Theorem self=apply(fact(s,"orbit-self",face.space,e,h),eLive);
  Theorem own=move_set(e,self,exact(h,proof_symm(small_face_view(&face,e))));
  Theorem partner=move_set(e,own,logic_eq_symmetry(point));
  Symbol closed=require_map_bridgeless(s);
  Theorem plan=fol_rewrite(logic_weaken(h,bridgeless),opened(closed,v->m,v->m));
  Theorem forbidden=apply(fol_all_eliminate(plan,x),logic_weaken(h,live));
  Theorem raw=move_set(e,partner,exact(h,small_face_view(&face,x)));
  Theorem absent=fol_align_conclusion(forbidden,neg(get_thm(raw)->y));
  return chord_negate_case(view(goal,boolean.Not).x,logic_contradiction(raw,absent,boolean.False));
}

static Theorem small_face_step(const SnipFaceSpace *a,Symbol x,Theorem live){
  const DiskRegion *v=a->v;
  Symbol g=get_thm(live)->x,w=term(v->at,v->face,x);
  Theorem from=exact(g,small_face_view(a,x)),to=exact(g,proof_symm(small_face_view(a,w)));
  return chain(chain(from,snip_face_advance(a,x,live)),to);
}

static Theorem small_face_after_next_node(const DiskRegion *v,const SnipFaceSpace *a,const CutPermutation *node,
                                          Symbol x,Theorem valid,Theorem live){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,y=term(v->at,v->node,x),e=term(v->at,v->edge,y),orbit=require_map_face_orbit(s);
  Theorem at=disk_field_bound(v,1,x,live),edge=disk_field_bound(v,0,y,at);
  Theorem inverse=apply(fact(s,"map-node-inverse-normalized",v->m,y,g),bool_implications_conjoin(valid,at));
  Theorem cancel=cut_inverse_value(node,x,live,false);
  Theorem id=chain(logic_eq_symmetry(inverse),cancel);
  Theorem face=fol_object_congruence(id,term(orbit,ctx_lift(v->m),context.Bvar0));
  return chain(small_face_step(a,e,edge),face);
}

static Theorem small_minimal_node_face(const DiskRegion *v,Symbol x,Theorem valid,Theorem minimal,Theorem live){
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,b=context.Bvar0,orbit=require_map_face_orbit(s);
  Symbol N=v->node,y=term(v->at,N,x),z=term(v->at,N,y),e=term(v->at,v->edge,x);
  Theorem yIn=disk_field_bound(v,1,x,live),zIn=disk_field_bound(v,1,y,yIn),eIn=disk_field_bound(v,0,x,live);
  Theorem properties=apply(fact(s,"minimal-map-eligible",v->m,Y,g),minimal);
  Theorem openedProps=fol_rewrite(properties,opened(require_map_eligible(s),v->m,v->m));
  Theorem bridge=logic_and_left(logic_and_right(openedProps));
  Theorem perms=fact(s,"map-permutations",v->m,Y,g),nodePerm=logic_and_left(logic_and_right(logic_and_right(perms)));
  CutPermutation node=cut_permutation(s,v->darts,N,nodePerm);
  SnipFaceSpace face=snip_face_space(v,g);
  Theorem yEdge=apply(fact(s,"map-edge-face-distinct",v->m,y,g),
    bool_implications_conjoin(valid,bool_implications_conjoin(bridge,yIn)));
  Theorem firstMate=small_face_after_next_node(v,&face,&node,x,valid,live);
  Symbol Fy=term(orbit,v->m,y),Fz=term(orbit,v->m,z);
  Theorem left=rewrite(yEdge,fol_object_congruence(firstMate,neg(eq_value(ctx_lift(Fy),b))));

  Theorem cubic=apply(fact(s,"map-minimal-cubic",v->m,x,g),bool_implications_conjoin(minimal,live));
  Theorem third=logic_and_left(logic_and_right(cubic));
  Theorem move=fol_object_congruence(third,term(v->at,ctx_lift(v->inverse),b));
  Theorem cancel=cut_inverse_value(&node,z,zIn,false);
  Theorem known=chain(logic_eq_symmetry(move),cancel);
  Theorem inverse=apply(fact(s,"map-node-inverse-normalized",v->m,x,g),bool_implications_conjoin(valid,live));
  Theorem edgeValue=chain(logic_eq_symmetry(inverse),known);
  Theorem edgeFace=chain(small_face_step(&face,e,eIn),fol_object_congruence(edgeValue,term(orbit,ctx_lift(v->m),b)));

  Theorem zEdge=apply(fact(s,"map-edge-face-distinct",v->m,z,g),
    bool_implications_conjoin(valid,bool_implications_conjoin(bridge,zIn)));
  Theorem nextMate=small_face_after_next_node(v,&face,&node,y,valid,yIn);
  Theorem rest=rewrite(zEdge,fol_object_congruence(nextMate,neg(eq_value(ctx_lift(Fz),b))));
  rest=fol_rewrite(rest,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(Fz,Fy)));
  rest=rewrite(rest,fol_object_congruence(logic_eq_symmetry(edgeFace),neg(eq_value(ctx_lift(Fy),b))));
  return bool_implications_conjoin(left,rest);
}

static Theorem small_node_face_theorem(DefinitionState *s,Symbol target,bool node){
  ScratchMark mark=theory_scratch_mark();
  const char *const base[]={"map-closed-carrier","map-permutations","permutation-closed-carrier","orbit-self"};
  for(unsigned i=0;i<sizeof(base)/sizeof(*base);++i)(void)four_color_finitary_fact(s,base[i],X,Y);
  if(node){
    const char *const laws[]={"minimal-map-eligible","map-edge-face-distinct","map-minimal-cubic","map-node-inverse-normalized",
      "permutation-inverse","orbit-closed","orbit-equal"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)fun_inverse_value(X,Y);
  }
  FolOperator ops[]={{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_is_finite_map(s),0,1},{require_map_minimal_counterexample(s),0,1},{require_map_eligible(s),0,1},
    {require_map_bridgeless(s),0,1},{require_closed_under(s),0,2},{require_map_closed(s),0,2},
    {require_permutation_on(s),0,2},{require_inverse(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x),tail=logic_and_right(given),until=logic_and_left(tail),live=logic_and_right(tail);
  DiskRegion v=disk_region(s,X,Y);
  Theorem result=node?small_minimal_node_face(&v,Y,logic_and_left(given),until,live):
    small_edge_face_distinct(&v,Y,until,live,rule.y);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
