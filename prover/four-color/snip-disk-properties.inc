static Theorem snip_disk_node_orbit(const SnipFieldCount *c,Symbol x,Theorem in){
  const DiskRegion *v=c->v,*d=&c->disk;
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,restricted=pair(c->N,d->node);
  Theorem live=move_set(x,in,logic_weaken(g,c->sideCarrier[0]));
  Theorem rows=logic_weaken(g,snip_count_rows(c,false,SNIP_FIELD_KEPT));
  Theorem common=bool_implications_conjoin(logic_weaken(g,c->closedN),bool_implications_conjoin(rows,live));
  Theorem old=bool_implications_conjoin(snip_node_closed(v,g),bool_implications_conjoin(logic_weaken(g,c->belowN),common));
  Theorem compare=apply(fact(s,"orbit-closed-agreement",pair(pair(v->darts,v->node),restricted),x,g),old);
  Symbol orbitOp=require_finite_orbit(s),b=context.Bvar0;
  Theorem resize=fol_object_congruence(logic_weaken(g,c->sideCarrier[0]),term(orbitOp,pair(b,ctx_lift(d->node)),ctx_lift(x)));
  return chain(resize,logic_eq_symmetry(compare));
}

static Theorem snip_disk_precubic(const SnipFieldCount *c,Symbol x,Theorem in,Theorem ambient){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,op=require_map_precubic(s),four=require_four_colors(s);
  Theorem live=move_set(x,in,logic_weaken(g,c->sideCarrier[0]));
  Theorem old=disk_bounded_member(x,c->N,v->darts,c->belowN,live);
  Theorem rows=fol_rewrite(logic_weaken(g,ambient),opened(op,v->m,v->m));
  Theorem local=apply(fol_all_eliminate(rows,x),old);
  Theorem compare=logic_eq_symmetry(snip_disk_node_orbit(c,x,in));
  Symbol card=require_nat_cardinality(s);
  return rewrite(local,fol_object_congruence(compare,set_in(unary(card,b),ctx_lift(four))));
}

static Theorem snip_disk_plain_off_seam(const SnipFieldCount *c,Symbol x,Theorem live,Theorem ambient){
  const DiskRegion *v=c->v,*d=&c->disk;
  DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,b=context.Bvar0,op=require_map_plain(s);
  Symbol ex=term(v->at,v->edge,x),dx=term(v->at,d->edge,x);
  Theorem inside=move_set(x,logic_and_left(live),logic_weaken(g,c->sideCarrier[0]));
  Theorem off=fol_align_conclusion(logic_and_right(live),neg(set_in(x,v->rim)));
  Theorem in=fol_rewrite_reverse(bool_implications_conjoin(inside,off),disk_edge_member(v,x));
  Theorem next=snip_closed_value(v,c->A,v->edge,x,logic_weaken(g,c->closedA),in);
  Theorem rows=logic_weaken(g,snip_count_rows(c,false,SNIP_FIELD_INTERIOR));
  Theorem first=apply(fol_all_eliminate(rows,x),in);
  Theorem second=apply(fol_all_eliminate(rows,ex),next);
  Theorem before=disk_bounded_member(x,c->A,v->darts,c->belowA,in);
  Theorem laws=fol_rewrite(logic_weaken(g,ambient),opened(op,v->m,v->m));
  Theorem old=apply(fol_all_eliminate(laws,x),before);
  Theorem move=fol_object_congruence(logic_eq_symmetry(first),term(v->at,ctx_lift(d->edge),b));
  Theorem twice=chain(chain(move,logic_eq_symmetry(second)),logic_and_left(old));
  Theorem distinct=fol_object_congruence(first,neg(eq_value(b,ctx_lift(x))));
  Theorem notFixed=rewrite(fol_align_conclusion(logic_and_right(old),neg(eq_value(ex,x))),distinct);
  return bool_implications_conjoin(fol_align_conclusion(twice,eq_value(term(v->at,d->edge,dx),x)),notFixed);
}

static Theorem snip_disk_property_theorem(DefinitionState *s,Symbol target,bool degree){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-disk-valid","map-snip-remainder-valid","map-snip-carrier-partitions",
    "map-disk-node-closed","map-disk-edge-closed","map-permutations","map-closed-carrier",
    "permutation-inverse","permutation-closed-carrier","map-rlink-ring-successor","orbit-closed-agreement"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)cardinal_truth(s,"finite-subset",X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_disk_edge_interior(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},
    {require_map_planar(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {require_inverse(s),0,1},{require_ring_cyclic_successor(s),0,1},{require_finite_orbit(s),0,2},{require_closed_under(s),0,2},
    {require_map_closed(s),0,2},{require_permutation_on(s),0,2},{require_finite(s),0,1},{require_select(s),2,2},
    {sets.Image,2,2},{sets.Union2,0,2},{sets.Disjoint,0,2},{require_map_precubic(s),0,1},{require_map_plain(s),0,1},
    {require_nat_cardinality(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x),base=logic_and_left(given),ambient=logic_and_right(given);
  SnipFieldCount c=snip_field_count_data(&v,base);
  Theorem def=degree?opened(require_map_precubic(s),c.disk.m,c.disk.m):0;
  Symbol all=degree?get_thm(def)->f:rule.y,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Theorem live=logic_and_right(logic_assume(both(rule.x,row.x)));
  Theorem value=degree?snip_disk_precubic(&c,x,live,ambient):snip_disk_plain_off_seam(&c,x,live,ambient);
  Theorem result=fol_all_intro(all,logic_curry(fol_align_conclusion(value,row.y)));
  if(degree)result=fol_rewrite_reverse(result,def);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
