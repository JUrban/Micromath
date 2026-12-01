typedef struct {
  const DiskRegion *v;
  Symbol edgeInside,exterior,remainder;
  Theorem nodeBound,rimInside,edgeBelow,edgeDisjoint,outsideDisjoint,diskUnion,remUnion;
} CutCarriers;

static Theorem cut_remainder_cover(const CutCarriers *c,Theorem rimAmbient){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(rimAmbient)->x,A=c->edgeInside,N=v->region,D=v->darts,R=v->rim,B=c->exterior;
  Symbol target=set_union2(B,R),x=set_subset_witness(c->remainder,target),h=both(g,set_in(x,c->remainder));
  Theorem member=fol_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(x,D,A));
  Symbol rim=set_in(x,R),on=both(h,rim),off=both(h,neg(rim));
  Theorem left=snip_join_member(x,B,R,logic_and_right(logic_assume(on)),true);
  Theorem no=logic_and_right(logic_assume(off));
  Symbol inN=set_in(x,N),local=both(off,inN);
  Theorem edgeForm=disk_edge_member(v,x);
  Theorem parts=bool_implications_conjoin(logic_and_right(logic_assume(local)),logic_weaken(local,no));
  Theorem then=fol_rewrite_reverse(fol_align_conclusion(parts,get_thm(edgeForm)->f),edgeForm);
  Theorem absent=interval_nonmembership(inN,then,logic_weaken(local,logic_and_right(member)));
  Theorem right=snip_join_member(x,B,R,snip_difference_member(x,D,N,logic_weaken(off,logic_and_left(member)),absent),false);
  Theorem cases=truth(h,proof_symm(bool_or_complement(rim)));
  Theorem upper=set_subset_intro(c->remainder,target,logic_curry(logic_or_cases(cases,left,right)));

  Theorem keep=apply(truth(g,set_difference_antitone(A,N,D)),c->edgeBelow);
  Symbol y=set_subset_witness(R,c->remainder),k=both(g,set_in(y,R));
  Theorem live=logic_and_right(logic_assume(k));
  Theorem in=disk_bounded_member(y,R,D,rimAmbient,live);
  Theorem disjoint=fol_rewrite(logic_weaken(k,c->edgeDisjoint),set_disjoint_symmetric(A,R));
  Theorem away=set_disjoint_member(R,A,y,disjoint,live);
  Theorem into=snip_difference_member(y,D,A,in,away);
  Theorem lower=set_subset_intro(R,c->remainder,logic_curry(into));
  Theorem joined=apply(truth(g,set_union_subset(B,R,c->remainder)),bool_implications_conjoin(keep,lower));
  return fol_rewrite(bool_implications_conjoin(joined,upper),set_extensionality(target,c->remainder));
}

static CutCarriers cut_carriers(const DiskRegion *v,Theorem valid,Theorem simple){
  DefinitionState *s=v->s;
  Symbol g=get_thm(valid)->x,N=v->region,D=v->darts,R=v->rim;
  Symbol edgeInterior=require_map_disk_edge_interior(s),A=term(edgeInterior,v->m,v->r),b=context.Bvar0;
  Symbol B=set_difference(D,N),remainder=set_difference(D,A),raw=set_difference(N,R);
  Theorem all=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
  Theorem rimAmbient=logic_and_left(all);
  Theorem bounds=apply(fact(s,"map-disk-node-closed",v->data,Y,g),bool_implications_conjoin(valid,rimAmbient));
  Theorem rimInside=logic_and_left(bounds),nodeBound=disk_region_subset(v,g);
  Theorem definition=opened(edgeInterior,v->m,v->r);
  definition=proof_trans(definition,fol_equal(get_thm(definition)->f,raw));
  Theorem named=exact(g,proof_symm(definition));
  Theorem edgeBelow=rewrite(truth(g,set_difference_subset(N,R)),fol_object_congruence(named,set_subset(b,ctx_lift(N))));
  Theorem disjoint=truth(g,set_disjoint_difference(R,N));
  disjoint=fol_rewrite(disjoint,set_disjoint_symmetric(R,raw));
  Theorem edgeDisjoint=rewrite(disjoint,fol_object_congruence(named,set_disjoint(b,ctx_lift(R))));
  Theorem away=fol_rewrite(truth(g,set_disjoint_difference(N,D)),set_disjoint_symmetric(N,B));
  Theorem outDisjoint=apply(truth(g,set_disjoint_subset(B,N,R)),bool_implications_conjoin(away,rimInside));
  Theorem join=proof_trans(set_lattice_commutative(true,raw,R),set_union_difference(R,N));
  Theorem first=fol_object_congruence(logic_eq_symmetry(named),set_union2(b,ctx_lift(R)));
  Theorem unioned=chain(chain(first,exact(g,join)),cut_compose(rimInside,set_lattice_selected(true,R,N)));
  CutCarriers c={v,A,B,remainder,nodeBound,rimInside,edgeBelow,edgeDisjoint,outDisjoint,unioned,0};
  c.remUnion=cut_remainder_cover(&c,rimAmbient);
  return c;
}

static Theorem snip_carrier_partitions(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-disk-node-closed",X,Y);
  FolOperator ops[]={{require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_map_darts(s),0,1},{require_function_image(s),0,1},
    {require_to_list(s),0,1},{require_is_finite_map(s),0,1},{require_select(s),2,2},{sets.Disjoint,0,2},{sets.Union2,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem input=logic_assume(rule.x);
  CutCarriers c=cut_carriers(&v,logic_and_left(input),logic_and_right(input));
  Theorem data=bool_implications_conjoin(c.diskUnion,bool_implications_conjoin(c.remUnion,bool_implications_conjoin(c.edgeDisjoint,c.outsideDisjoint)));
  Theorem result=fol_align_conclusion(data,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
