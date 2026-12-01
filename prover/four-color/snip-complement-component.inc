static Theorem perimeter_complement_component_proof(const DiskRegion *v,Symbol area,Theorem given){
  DefinitionState *s=v->s;Symbol g=get_thm(given)->x,b=context.Bvar0,z=boolean.False;
  Symbol w=unary(v->normal,v->r),rev=four_color_patch_require(s,PATCH_REVERSE_LIST),word=unary(rev,w);
  Symbol args=pair(area,v->r),m=term(require_map_perimeter_complement(s),v->m,args);
  DiskRegion rem=disk_region(s,m,word);
  Theorem guard=logic_and_left(given),extra=logic_and_right(given);
  Theorem valid=apply(fact(s,"map-perimeter-complement-valid",v->m,args,g),guard),details=logic_and_right(valid);
  Theorem carrier=logic_and_left(details);
  Theorem cycle=apply(fact(s,"map-perimeter-complement-rim",v->m,args,g),guard);
  Theorem revFacts=fact(s,"patch-reverse-shape",w,Y,g),revTyped=logic_and_left(revFacts);
  Theorem normalEq=apply(list(s,"to-list-identity",word,Y,g),revTyped);
  Theorem revLen=chain(logic_eq_symmetry(list(s,"list-length-normalized",w,Y,g)),logic_eq_symmetry(logic_and_right(revFacts)));
  Theorem positive=move_set(z,logic_and_right(extra),revLen);
  Symbol root=term(v->at,unary(v->normal,word),z),C=term(require_map_component(s),m,root);
  Theorem bound=list(s,"list-length-normalized",word,Y,g);
  Theorem headBound=move_set(z,positive,logic_eq_symmetry(bound));
  Theorem on=list_index_range(s,unary(v->normal,word),z,list(s,"to-list-valid",word,Y,g),headBound);
  Theorem covers=logic_and_left(fol_rewrite(cycle,opened(require_map_node_perimeter(s),m,word)));
  Theorem rootIn=disk_bounded_member(root,rem.rim,rem.darts,covers,on);
  Theorem orbit=apply(fact(s,"map-node-perimeter-orbit",m,word,g),bool_implications_conjoin(cycle,positive));
  Theorem member=apply(fact(s,"map-orbits-in-component",m,root,g),rootIn);
  Theorem move=fol_object_congruence(logic_eq_symmetry(orbit),set_subset(b,ctx_lift(C)));
  Theorem revIn=rewrite(logic_and_left(logic_and_right(member)),move);
  Theorem revRange=chain(fol_object_congruence(normalEq,unary(v->image,b)),fact(s,"patch-reverse-range",w,Y,g));
  Theorem same=chain(revRange,fol_object_congruence(list(s,"to-list-idempotent",v->r,Y,g),unary(v->image,b)));
  Theorem rimC=rewrite(revIn,fol_object_congruence(same,set_subset(b,ctx_lift(C))));
  Symbol strict=set_difference(area,v->rim),D=v->darts;
  Theorem sideBelow=truth(g,set_difference_subset(D,strict));
  sideBelow=rewrite(sideBelow,fol_object_congruence(logic_eq_symmetry(carrier),set_subset(b,ctx_lift(D))));
  Theorem rootOld=disk_bounded_member(root,rem.darts,D,sideBelow,rootIn);
  Theorem compBelow=fact(s,"component-subset",m,root,g);
  RemainderComponentTransport data={.ambient=v,.rem=&rem,.root=root,.component=C,
    .ambientValid=logic_and_left(guard),.rootD=rootIn,.rootAmbient=rootOld,.below=compBelow,.rim=rimC,
    .closed=fact(s,"component-closed",m,root,g),.sideBelow=sideBelow,.carrierEq=carrier,.rows=logic_and_right(details)};
  Theorem cover=snip_remainder_component_cover(&data,logic_and_left(extra));
  Theorem equal=fol_rewrite(bool_implications_conjoin(compBelow,cover),set_extensionality(C,rem.darts));
  return apply(fact(s,"component-family-singleton",m,root,g),bool_implications_conjoin(rootIn,equal));
}

static Theorem perimeter_complement_component(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-perimeter-complement-valid","map-perimeter-complement-rim","map-node-perimeter-orbit",
    "patch-reverse-shape","patch-reverse-range","map-orbits-in-component","component-subset","component-closed",
    "component-closed-complement","map-closed-edge-node","map-connected-component","component-least","component-self","component-family-singleton"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","to-list-identity","to-list-idempotent","list-length-normalized","list-length-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_map_perimeter_complement(s),0,2},{require_is_finite_map(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},{require_map_node(s),0,1},
    {require_map_node_perimeter(s),0,2},{require_map_node_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_closed_under(s),0,2},{require_map_closed(s),0,2},{require_map_component(s),0,2},{require_map_components(s),0,1},
    {require_map_connected(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_injective_function(s),0,1},
    {require_list_length(s),0,1},{require_is_list(s),0,1},{require_function_image(s),0,1},{require_select(s),2,2},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,X,p1(Y));
  Theorem result=fol_align_conclusion(perimeter_complement_component_proof(&v,p0(Y),logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
