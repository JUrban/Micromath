static Theorem cut_remainder_plain(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,op=require_map_plain(s);
  Symbol rem=term(require_map_snip_remainder(s),v->m,v->r),P=unary(op,rem);
  DiskRegion r=disk_region(s,rem,v->r);
  Theorem rest=logic_and_right(given),details=logic_and_right(rest),plain=logic_and_right(details);
  Theorem base=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),logic_and_left(details)));
  Theorem map=apply(fact(s,"map-snip-remainder-valid",v->data,Y,g),base);
  Theorem general=logic_and_right(map),carrier=logic_and_left(general),rows=logic_and_right(general);
  Theorem def=opened(op,rem,rem);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),Ex=term(v->at,r.edge,x),ex=term(v->at,v->edge,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),A=term(require_map_disk_edge_interior(s),v->m,v->r);
  Theorem in=logic_and_right(logic_assume(h)),eq=logic_weaken(h,carrier);
  Theorem retained=move_set(x,in,eq);
  Theorem live=logic_and_left(fol_rewrite(retained,set_difference_membership(x,v->darts,A)));
  Theorem same=logic_and_left(apply(fol_all_eliminate(logic_weaken(h,rows),x),retained));
  Theorem after=disk_field_bound(&r,0,x,in);
  Theorem second=logic_and_left(apply(fol_all_eliminate(logic_weaken(h,rows),Ex),move_set(Ex,after,eq)));
  Theorem drift=fol_object_congruence(same,term(v->at,ctx_lift(v->edge),b));
  Theorem laws=fol_rewrite(logic_weaken(h,plain),opened(op,v->m,v->m));
  Theorem values=apply(fol_all_eliminate(laws,x),live);
  Theorem involution=chain(chain(second,drift),logic_and_left(values));
  Theorem distinct=fol_object_congruence(logic_eq_symmetry(same),neg(eq_value(b,ctx_lift(x))));
  Theorem no=rewrite(fol_align_conclusion(logic_and_right(values),neg(eq_value(ex,x))),distinct);
  Theorem result=fol_all_intro(all,logic_curry(fol_align_conclusion(bool_implications_conjoin(involution,no),row.y)));
  return fol_align_conclusion(fol_rewrite_reverse(result,def),P);
}

static Theorem snip_remainder_plain_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-snip-remainder-valid",X,Y);
  (void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
  FolOperator ops[]={{require_map_snip_remainder(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_plain(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(cut_remainder_plain(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
