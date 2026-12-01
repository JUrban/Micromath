static Theorem snip_birkhoff_child_contradiction(const BirkhoffContext *v,Symbol child,const char *name,
                                                 Theorem simple,Theorem nontrivial,Theorem length){
  DefinitionState *s=v->ring->s;
  Symbol h=get_thm(length)->x,m=v->ring->m;
  Theorem geometry=bool_implications_conjoin(logic_weaken(h,v->valid),bool_implications_conjoin(logic_weaken(h,v->minimal),
    bool_implications_conjoin(logic_weaken(h,simple),length)));
  Theorem forbidden=apply(fact(s,name,pair(m,child),Y,h),geometry);
  Theorem actual=fol_align_conclusion(logic_weaken(h,nontrivial),view(get_thm(forbidden)->y,boolean.Not).x);
  return logic_contradiction(actual,forbidden,boolean.False);
}

static Theorem snip_birkhoff_no_chord(const BirkhoffContext *v,Theorem simple,Theorem proper,Theorem size,Theorem nontrivial){
  const DiskRegion *r=v->ring;DefinitionState *s=r->s;
  Symbol g=get_thm(simple)->x,m=r->m,disk=term(require_map_snip_disk(s),m,r->r);
  Symbol test=term(require_map_chordless_edge_boundary(s),disk,r->r),bad=neg(test),h=both(g,bad);
  Theorem plan=bool_implications_conjoin(v->planar,bool_implications_conjoin(v->plain,
    bool_implications_conjoin(v->bridge,v->connected)));
  Theorem ambient=logic_weaken(h,bool_implications_conjoin(v->valid,plan));
  Theorem side=bool_implications_conjoin(simple,bool_implications_conjoin(proper,bool_implications_conjoin(size,nontrivial)));
  Theorem args=bool_implications_conjoin(ambient,bool_implications_conjoin(logic_weaken(h,side),logic_and_right(logic_assume(h))));
  const char *law=v->length==4?"replacement-four-chord-shortens":"replacement-five-chord-shortens";
  Theorem exists=apply(fact(s,law,r->data,v->threshold,h),args);
  Symbol child=fol_witness(get_thm(exists)->y,true);
  Theorem details=fol_exists_eliminate(exists),simpleChild=logic_and_left(details),rest=logic_and_right(details);
  Theorem nontrivialChild=logic_and_left(rest),length=logic_and_right(rest),impossible;
  if(v->length==4){
    impossible=snip_birkhoff_child_contradiction(v,child,"map-snip-birkhoff-three",simpleChild,nontrivialChild,length);
  }else{
    ThmBody smaller=view(get_thm(length)->y,boolean.Or);
    Theorem a=logic_and_right(logic_assume(both(h,smaller.x))),b=logic_and_right(logic_assume(both(h,smaller.y)));
    Theorem p=snip_birkhoff_child_contradiction(v,child,"map-snip-birkhoff-three",simpleChild,nontrivialChild,a);
    Theorem q=snip_birkhoff_child_contradiction(v,child,"map-snip-birkhoff-four",simpleChild,nontrivialChild,b);
    impossible=logic_or_cases(length,p,q);
  }
  Theorem refutation=logic_curry(impossible);
  return fol_rewrite(refutation,boolean_equation(term(boolean.Impl,bad,boolean.False),test,1,&test));
}

static Theorem snip_birkhoff_full(const DiskRegion *r,Theorem given,Symbol test,unsigned n){
  DefinitionState *s=r->s;Symbol g=get_thm(given)->x,h=both(g,test),m=r->m;
  Theorem input=logic_weaken(h,given),valid=logic_and_left(input),tail=logic_and_right(input);
  Theorem minimal=logic_and_left(tail),ring=logic_and_right(tail),simple=logic_and_left(ring),size=logic_and_right(ring);
  Theorem nontrivial=logic_and_right(logic_assume(h));
  Theorem eligible=apply(fact(s,"minimal-map-eligible",m,Y,h),minimal);
  Theorem properties=fol_rewrite(eligible,opened(require_map_eligible(s),m,m));
  Theorem more=logic_and_right(properties),plain=logic_and_left(logic_and_right(more));
  Theorem connected=logic_and_right(apply(fact(s,"map-minimal-connected",m,Y,h),minimal));
  Symbol threshold=n==5?boolean.True:boolean.False;
  BirkhoffContext v={.ring=r,.valid=valid,.planar=logic_and_left(properties),.plain=plain,.bridge=logic_and_left(more),
    .connected=connected,.minimal=minimal,.threshold=threshold,.length=n};
  Theorem proper=snip_birkhoff_proper(&v,simple,nontrivial);
  Theorem first=snip_birkhoff_no_chord(&v,simple,proper,size,nontrivial);
  Theorem topology=bool_implications_conjoin(plain,bool_implications_conjoin(connected,bool_implications_conjoin(simple,proper)));
  Theorem reflect=bool_implications_conjoin(valid,bool_implications_conjoin(v.planar,topology));
  Theorem reverse=apply(fact(s,"map-snip-reverse-nontrivial",r->data,threshold,h),reflect);
  Theorem qNontrivial=rewrite(nontrivial,logic_eq_symmetry(reverse));
  Theorem qSimple=apply(fact(s,"map-rlink-ring-reverse",r->data,Y,h),bool_implications_conjoin(plain,simple));
  Symbol q=term(require_map_mirror_ring(s),m,r->r);
  Theorem length=logic_and_right(fact(s,"ring-mirror-shape",m,r->r,h));
  Theorem qSize=chain(chain(list(s,"list-length-normalized",q,Y,h),length),size);
  DiskRegion other=disk_region(s,m,q);
  v.ring=&other;
  Theorem qProper=snip_birkhoff_proper(&v,qSimple,qNontrivial);
  Theorem second=snip_birkhoff_no_chord(&v,qSimple,qProper,qSize,qNontrivial);
  Theorem bothDisks=bool_implications_conjoin(first,second);
  Theorem cut=bool_implications_conjoin(simple,bool_implications_conjoin(size,bothDisks));
  Theorem guard=bool_implications_conjoin(valid,bool_implications_conjoin(minimal,cut));
  const char *name=n==4?"map-snip-birkhoff-four-chordless":"map-snip-birkhoff-five-chordless";
  Theorem excluded=apply(fact(s,name,r->data,Y,h),guard);
  Theorem actual=fol_align_conclusion(nontrivial,view(get_thm(excluded)->y,boolean.Not).x);
  return chord_negate_case(test,logic_contradiction(actual,excluded,boolean.False));
}

static Theorem snip_birkhoff_full_theorem(DefinitionState *s,Symbol target,unsigned n){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"minimal-map-eligible","map-minimal-connected","map-snip-nontrivial-proper",
    "map-snip-reverse-nontrivial","map-rlink-ring-reverse","ring-mirror-shape","map-snip-birkhoff-three"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)four_color_finitary_fact(s,n==4?"replacement-four-chord-shortens":"replacement-five-chord-shortens",X,Y);
  (void)four_color_finitary_fact(s,n==4?"map-snip-birkhoff-four-chordless":"map-snip-birkhoff-five-chordless",X,Y);
  if(n==5)(void)four_color_finitary_fact(s,"map-snip-birkhoff-four",X,Y);
  (void)list_truth(s,"list-length-normalized",X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_minimal_counterexample(s),0,1},
    {require_map_eligible(s),0,1},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_connected(s),0,1},
    {require_map_bridgeless(s),0,1},{require_map_plain(s),0,1},{require_map_simple_rlink_ring(s),0,2},
    {require_map_proper_ring(s),0,2},{require_map_nontrivial_ring(s),0,2},{require_map_chordless_edge_boundary(s),0,2},
    {require_map_mirror_ring(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion ring=disk_region(s,p0(X),p1(X));ring.data=X;
  Theorem result=snip_birkhoff_full(&ring,logic_assume(rule.x),view(rule.y,boolean.Not).x,n);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
