static Theorem snip_boundary_orbit(const SnipFieldCount *c,Symbol z,Theorem rim,bool remainder){
  const DiskRegion *v=c->v,*map=remainder?&c->rem:&c->disk;
  DefinitionState *s=v->s;
  Symbol g=get_thm(rim)->x,b=context.Bvar0,field=remainder?map->node:map->edge,ring=remainder?c->I:c->G;
  Symbol closed=require_closed_under(s),R=v->rim,op=require_finite_orbit(s);
  Theorem ambient=fol_rewrite(fact(s,"map-closed-carrier",map->m,Y,g),opened(require_map_closed(s),map->m,map->darts));
  Theorem known=remainder?logic_and_left(logic_and_right(ambient)):logic_and_left(ambient);
  Theorem cover=fol_object_congruence(logic_eq_symmetry(c->sideCarrier[remainder]),set_subset(ctx_lift(R),b));
  Theorem below=rewrite(c->rimBound[remainder],cover);
  Theorem rows=snip_count_rows(c,remainder,SNIP_FIELD_SEAM);
  Theorem stable=snip_count_match_closed(v,R,field,ring,c->ringClosed[remainder],rows,true);
  stable=fol_align_conclusion(stable,term(closed,R,field));
  Theorem support=bool_implications_conjoin(stable,bool_implications_conjoin(rows,rim));
  Theorem input=bool_implications_conjoin(known,bool_implications_conjoin(below,support));
  Symbol a=pair(map->darts,field),q=pair(R,ring);
  Theorem reduced=apply(fact(s,"orbit-closed-agreement",pair(a,q),z,g),input);
  if(remainder){
    Theorem invert=apply(fact(s,"orbit-inverse",pair(R,c->G),z,g),bool_implications_conjoin(c->ringFinite,c->ringPerm));
    reduced=chain(reduced,fol_align_conclusion(invert,eq_value(term(op,q,z),term(op,pair(R,c->G),z))));
  }
  Theorem direct=apply(fact(s,"map-rlink-ring-successor-orbit",v->data,z,g),bool_implications_conjoin(c->simple,rim));
  return chain(reduced,direct);
}

static Theorem snip_boundary_orbits_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-disk-valid","map-snip-remainder-valid","map-snip-carrier-partitions",
    "map-disk-node-closed","map-disk-edge-closed","map-permutations","map-closed-carrier","permutation-inverse",
    "permutation-closed-carrier","map-rlink-ring-successor","map-rlink-ring-successor-orbit","orbit-inverse","orbit-closed-agreement"};
  for(unsigned k=0;k<sizeof(laws)/sizeof(*laws);++k)(void)four_color_finitary_fact(s,laws[k],X,Y);
  (void)cardinal_truth(s,"finite-subset",X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_disk_edge_interior(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_inverse(s),0,1},{require_ring_cyclic_successor(s),0,1},
    {require_finite_orbit(s),0,2},{require_closed_under(s),0,2},{require_map_closed(s),0,2},{require_permutation_on(s),0,2},
    {require_finite(s),0,1},{require_select(s),2,2},{sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x),rest=logic_and_right(given),more=logic_and_right(rest);
  Theorem guard=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),logic_and_left(more)));
  SnipFieldCount c=snip_field_count_data(&v,guard);
  Theorem rim=logic_and_right(more);
  Theorem edge=snip_boundary_orbit(&c,Y,rim,false),node=snip_boundary_orbit(&c,Y,rim,true);
  Theorem result=fol_align_conclusion(bool_implications_conjoin(edge,node),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
