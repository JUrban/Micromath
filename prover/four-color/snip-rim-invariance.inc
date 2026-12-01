static Theorem snip_same_rim_omissions(Symbol all,Theorem same){
  Symbol g=get_thm(same)->x,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem input=logic_and_right(logic_assume(h));
  Theorem there=move_set(x,logic_and_left(input),logic_weaken(h,same));
  Theorem absent=fol_align_conclusion(logic_and_right(input),neg(get_thm(there)->y));
  Theorem result=logic_contradiction(there,absent,row.y);
  return fol_all_intro(all,logic_curry(result));
}

static Theorem snip_same_rim_direction(const DiskRegion *p,const DiskRegion *q,Theorem valid,Theorem covered,Theorem same){
  DefinitionState *s=p->s;
  Symbol g=get_thm(valid)->x,b=context.Bvar0;
  Theorem closed=apply(fact(s,"map-disk-node-closed",p->data,Y,g),bool_implications_conjoin(valid,covered));
  Theorem inner=rewrite(logic_and_left(closed),
    fol_object_congruence(same,set_subset(b,ctx_lift(p->region))));
  Theorem nest=fact(s,"map-disk-node-nesting",pair(p->m,pair(p->r,q->r)),Y,g);
  ThmBody input=view(get_thm(nest)->y,boolean.Impl),a=view(input.x,boolean.And),c=view(a.y,boolean.And);
  Symbol all=view(c.y,boolean.And).y;
  Theorem off=snip_same_rim_omissions(all,same);
  Theorem guard=bool_implications_conjoin(valid,bool_implications_conjoin(covered,bool_implications_conjoin(inner,off)));
  return apply(nest,guard);
}

static Theorem snip_same_rim_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-disk-node-closed",X,Y);
  (void)four_color_finitary_fact(s,"map-disk-node-nesting",X,Y);
  FolOperator ops[]={{require_map_disk_node_region(s),0,2},{require_map_darts(s),0,1},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_is_finite_map(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol m=p0(X),b=context.Bvar0;
  DiskRegion p=disk_region(s,m,p0(p1(X))),q=disk_region(s,m,p1(p1(X)));
  Theorem input=logic_assume(rule.x),valid=logic_and_left(input),rest=logic_and_right(input);
  Theorem bound=logic_and_left(rest),same=logic_and_right(rest);
  Theorem qBound=rewrite(bound,fol_object_congruence(same,set_subset(b,ctx_lift(p.darts))));
  Theorem into=snip_same_rim_direction(&q,&p,valid,qBound,logic_eq_symmetry(same));
  Theorem back=snip_same_rim_direction(&p,&q,valid,bound,same);
  Theorem both=bool_implications_conjoin(into,back);
  Theorem result=fol_align_conclusion(fol_rewrite(both,set_extensionality(p.region,q.region)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
