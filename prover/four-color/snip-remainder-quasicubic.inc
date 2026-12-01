static Theorem snip_node_closed(const DiskRegion *v,Symbol g){
  Theorem all=fact(v->s,"map-closed-carrier",v->m,Y,g);
  all=fol_rewrite(all,opened(require_map_closed(v->s),v->m,v->darts));
  return logic_and_left(logic_and_right(all));
}

static Theorem snip_remainder_node_orbit(const SnipFieldCount *c,Symbol x,Theorem in,Theorem off){
  const DiskRegion *v=c->v,*r=&c->rem;
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,b=context.Bvar0;
  Theorem bound=truth(g,set_difference_subset(v->darts,v->region));
  Theorem below=truth(g,set_union_inclusion(c->B,v->rim,false));
  Theorem joined=chain(c->remJoin,logic_eq_symmetry(c->sideCarrier[1]));
  Theorem belowRem=rewrite(below,fol_object_congruence(joined,set_subset(ctx_lift(c->B),b)));
  Theorem live=move_set(x,in,logic_eq_symmetry(c->remJoin));
  Theorem choices=fol_rewrite(live,set_union2_membership(x,c->B,v->rim));
  Symbol inBlock=set_in(x,c->B),onRim=set_in(x,v->rim);
  Symbol a=both(g,inBlock),z=both(g,onRim);
  Theorem absent=fol_align_conclusion(logic_weaken(z,off),neg(onRim));
  Theorem impossible=logic_contradiction(logic_and_right(logic_assume(z)),absent,inBlock);
  Theorem interior=logic_or_cases(choices,logic_and_right(logic_assume(a)),impossible);
  Theorem permutation=logic_and_left(logic_and_right(logic_and_right(fact(s,"map-permutations",v->m,Y,g))));
  Theorem stable=cut_complement(s,v->darts,v->node,v->region,c->mapFinite,permutation,c->belowN,c->closedN);
  Theorem rows=snip_count_rows(c,true,SNIP_FIELD_INTERIOR);
  Theorem restricted=snip_count_match_closed(v,c->B,v->node,r->node,stable,rows,false);
  Theorem local=bool_implications_conjoin(rows,interior);
  Theorem oldGuard=bool_implications_conjoin(snip_node_closed(v,g),bool_implications_conjoin(bound,bool_implications_conjoin(stable,local)));
  Theorem old=apply(fact(s,"orbit-closed-agreement",pair(pair(v->darts,v->node),pair(c->B,r->node)),x,g),oldGuard);
  Theorem same=snip_count_identity(c->B,v->at,r->node,g);
  Theorem remGuard=bool_implications_conjoin(snip_node_closed(r,g),bool_implications_conjoin(belowRem,
    bool_implications_conjoin(restricted,bool_implications_conjoin(same,interior))));
  Theorem rem=apply(fact(s,"orbit-closed-agreement",pair(pair(r->darts,r->node),pair(c->B,r->node)),x,g),remGuard);
  Symbol orbit=require_map_node_orbit(s);
  Theorem left=exact(g,opened(orbit,r->m,x)),right=exact(g,proof_symm(opened(orbit,v->m,x)));
  return chain(chain(chain(left,rem),logic_eq_symmetry(old)),right);
}

static Theorem snip_remainder_cubic(const DiskRegion *v,Theorem base,Theorem minimal){
  DefinitionState *s=v->s;Symbol g=get_thm(base)->x,b=context.Bvar0;
  Symbol rev=four_color_patch_require(s,PATCH_REVERSE_LIST),w=unary(v->normal,v->r),boundary=unary(rev,w);
  Symbol m=term(require_map_snip_remainder(s),v->m,v->r);
  Symbol quasi=require_map_quasicubic(s),orbit=require_map_node_orbit(s),card=require_nat_cardinality(s);
  Theorem def=opened(quasi,m,boundary);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem local=logic_and_right(logic_assume(h));
  Theorem shape=apply(fact(s,"map-snip-remainder-valid",v->data,Y,h),logic_weaken(h,base));
  Theorem carrier=logic_and_left(logic_and_right(shape));
  Theorem live=move_set(x,logic_and_left(local),carrier);
  Theorem inside=disk_bounded_member(x,view(get_thm(carrier)->y,equality_axioms.Eq).y,v->darts,
    truth(h,set_difference_subset(v->darts,term(require_map_disk_edge_interior(s),v->m,v->r))),live);
  Theorem normal=apply(list(s,"to-list-identity",boundary,Y,h),logic_and_left(fact(s,"patch-reverse-shape",w,Y,h)));
  Theorem normW=apply(list(s,"to-list-identity",w,Y,h),list(s,"to-list-valid",v->r,Y,h));
  Theorem range=chain(fol_object_congruence(normal,unary(v->image,b)),fact(s,"patch-reverse-range",w,Y,h));
  range=chain(range,fol_object_congruence(normW,unary(v->image,b)));
  Theorem off=rewrite(logic_and_right(local),fol_object_congruence(range,neg(set_in(ctx_lift(x),b))));
  Theorem guard=bool_implications_conjoin(logic_weaken(h,base),bool_implications_conjoin(live,off));
  Theorem same=apply(fact(s,"map-snip-remainder-node-orbit",v->data,x,h),guard);
  Theorem ambient=logic_and_left(apply(fact(s,"map-minimal-cubic",v->m,x,h),bool_implications_conjoin(logic_weaken(h,minimal),inside)));
  Symbol three=view(get_thm(ambient)->y,equality_axioms.Eq).y;
  Theorem named=fol_align_conclusion(ambient,eq_value(unary(card,term(orbit,v->m,x)),three));
  Theorem degree=rewrite(named,fol_object_congruence(logic_eq_symmetry(same),eq_value(unary(card,b),ctx_lift(three))));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(degree,row.y))),def);
}

static Theorem snip_remainder_degree_theorem(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool cubic=!strcmp(name,"map-snip-remainder-quasicubic");
  const char *const orbitLaws[]={"map-snip-disk-valid","map-snip-carrier-partitions","map-disk-node-closed","map-disk-edge-closed",
    "map-permutations","map-closed-carrier","permutation-inverse","permutation-closed-carrier","permutation-closed-complement",
    "map-rlink-ring-successor","orbit-closed-agreement"};
  const char *const cubicLaws[]={"map-snip-remainder-node-orbit","map-minimal-cubic","patch-reverse-shape","patch-reverse-range"};
  if(cubic){
    for(unsigned i=0;i<sizeof(cubicLaws)/sizeof(*cubicLaws);++i)(void)four_color_finitary_fact(s,cubicLaws[i],X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);
    (void)list_truth(s,"to-list-valid",X,Y);
  }else{
    for(unsigned i=0;i<sizeof(orbitLaws)/sizeof(*orbitLaws);++i)(void)four_color_finitary_fact(s,orbitLaws[i],X,Y);
    (void)cardinal_truth(s,"finite-subset",X,Y);
  }
  (void)four_color_finitary_fact(s,"map-snip-remainder-valid",X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_disk_edge_interior(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_function_image(s),0,1},{require_inverse(s),0,1},
    {require_ring_cyclic_successor(s),0,1},{require_finite_orbit(s),0,2},{require_closed_under(s),0,2},{require_map_closed(s),0,2},
    {require_permutation_on(s),0,2},{require_finite(s),0,1},{require_select(s),2,2},{sets.Image,2,2},{sets.Union2,0,2},{sets.Disjoint,0,2},
    {require_map_quasicubic(s),0,2},{require_map_node_orbit(s),0,2},{require_nat_cardinality(s),0,1},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x),base=logic_and_left(given),rest=logic_and_right(given),result;
  if(cubic)result=snip_remainder_cubic(&v,base,rest);
  else{
    SnipFieldCount c=snip_field_count_data(&v,base);
    result=snip_remainder_node_orbit(&c,Y,logic_and_left(rest),logic_and_right(rest));
  }
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
