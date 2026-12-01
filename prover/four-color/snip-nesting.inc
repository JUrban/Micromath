typedef struct {
  const DiskRegion *outer,*inner;
  Theorem outerRim,innerRim,valid,excluded;
} DiskNesting;

static Theorem snip_nesting_seeds(const DiskNesting *c,Symbol all){
  const DiskRegion *p=c->outer,*q=c->inner;
  DefinitionState *s=p->s;
  Symbol g=get_thm(c->valid)->x,x=fol_witness(all,false),inverse=term(q->at,q->inverse,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem given=logic_and_right(logic_assume(h));
  Theorem hit=disk_bounded_member(x,q->rim,p->region,c->innerRim,given);
  Theorem live=disk_bounded_member(x,p->region,p->darts,disk_region_subset(p,h),hit);
  Theorem law=apply(fact(s,"map-disk-node-closed",p->data,Y,h),
    bool_implications_conjoin(logic_weaken(h,c->valid),logic_weaken(h,c->outerRim)));
  Symbol close=require_closed_under(s);
  Theorem rowSet=fol_rewrite(logic_and_right(logic_and_right(law)),opened(close,p->region,p->inverse));
  Theorem outer=apply(fol_all_eliminate(rowSet,x),hit);
  Theorem seedInput=bool_implications_conjoin(logic_weaken(h,c->valid),bool_implications_conjoin(given,live));
  Theorem inner=apply(fact(s,"map-disk-seed",q->data,x,h),seedInput);
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(outer,inner),
    set_intersection_membership(inverse,p->region,q->region));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem snip_nesting_step(const DiskNesting *c,Symbol all){
  const DiskRegion *p=c->outer,*q=c->inner;
  DefinitionState *s=p->s;
  Symbol g=get_thm(c->valid)->x,z=fol_witness(all,false),x=p0(z),y=p1(z),diskLink=require_map_disk_link(s);
  Symbol clinkOp=require_map_clink(s),arguments=pair(x,y);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl),link=view(row.y,boolean.Impl);
  Symbol h=both(both(g,row.x),link.x);
  Theorem reaches=logic_extract(h,row.x),steps=logic_and_right(logic_assume(h));
  Theorem on=fol_rewrite(logic_and_left(reaches),set_intersection_membership(x,p->region,q->region));
  Theorem ambient=logic_and_right(reaches);
  Theorem pairStep=fol_rewrite(steps,opened(diskLink,q->data,z));
  Theorem offInner=logic_and_left(pairStep),clink=logic_and_right(pairStep);
  FolFold raw;
  fol_unfold_begin(&raw,clinkOp);
  clink=fol_rewrite(clink,fol_equal(get_thm(clink)->y,term(clinkOp,p->m,arguments)));
  fol_fold_end(&raw);
  Symbol onOuter=set_in(x,p->rim),caseGuard=both(h,onOuter);
  Theorem wouldBe=bool_implications_conjoin(logic_and_right(logic_assume(caseGuard)),logic_weaken(caseGuard,offInner));
  Theorem away=apply(fol_all_eliminate(logic_weaken(caseGuard,c->excluded),x),wouldBe);
  Theorem present=logic_weaken(caseGuard,logic_and_right(on));
  Theorem impossible=logic_contradiction(present,fol_align_conclusion(away,neg(get_thm(present)->y)),boolean.False);
  Theorem negated=fol_rewrite(logic_curry(impossible),
    boolean_equation(term(boolean.Impl,onOuter,boolean.False),neg(onOuter),1,&onOuter));
  Theorem outerStep=fol_rewrite_reverse(bool_implications_conjoin(negated,clink),opened(diskLink,p->data,arguments));
  Theorem innerStep=fol_rewrite_reverse(bool_implications_conjoin(offInner,clink),opened(diskLink,q->data,arguments));
  Theorem outerFacts=bool_implications_conjoin(logic_and_left(on),bool_implications_conjoin(ambient,outerStep));
  Theorem innerFacts=bool_implications_conjoin(logic_and_right(on),bool_implications_conjoin(ambient,innerStep));
  Theorem outer=apply(fact(s,"map-disk-step",p->data,z,h),outerFacts);
  Theorem inner=apply(fact(s,"map-disk-step",q->data,z,h),innerFacts);
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(outer,inner),set_intersection_membership(y,p->region,q->region));
  return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(result,link.y))));
}

static Theorem snip_nesting_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-disk-node-closed","map-disk-seed","map-disk-step","map-disk-node-least"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  FolOperator ops[]={{require_map_disk_node_region(s),0,2},{require_map_disk_link(s),0,2},{require_map_clink(s),0,2},
    {require_graph_apply(s),0,2},{require_map_darts(s),0,1},{require_map_node(s),0,1},{require_inverse(s),0,1},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_is_finite_map(s),0,1},
    {require_select(s),2,2},{require_intersection(s),0,2},{require_closed_under(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,m=p0(X);
  DiskRegion p=disk_region(s,m,p0(p1(X))),q=disk_region(s,m,p1(p1(X)));
  Symbol common=set_intersect2(p.region,q.region);
  Theorem given=logic_assume(g),base=logic_and_right(given),bothRims=logic_and_right(base);
  DiskNesting c={.outer=&p,.inner=&q,.valid=logic_and_left(given),.outerRim=logic_and_left(base),
    .innerRim=logic_and_left(bothRims),.excluded=logic_and_right(bothRims)};
  Theorem least=fact(s,"map-disk-node-least",q.data,common,g);
  ThmBody premises=view(view(get_thm(least)->y,boolean.Impl).x,boolean.And);
  Theorem seeds=snip_nesting_seeds(&c,premises.x),steps=snip_nesting_step(&c,premises.y);
  Theorem inside=apply(least,bool_implications_conjoin(seeds,steps));
  Symbol x=set_subset_witness(q.region,p.region),h=both(g,set_in(x,q.region));
  Theorem at=disk_bounded_member(x,q.region,common,inside,logic_and_right(logic_assume(h)));
  Theorem outer=logic_and_left(fol_rewrite(at,set_intersection_membership(x,p.region,q.region)));
  Theorem result=set_subset_intro(q.region,p.region,logic_curry(fol_align_conclusion(outer,set_in(x,p.region))));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
