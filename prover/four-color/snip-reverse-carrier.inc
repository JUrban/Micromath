static Theorem snip_double_difference(Symbol D,Symbol N,Theorem below){
  Symbol g=get_thm(below)->x,right=set_difference(D,N),left=set_difference(D,right);
  Symbol a=set_subset_witness(left,N),h=both(g,set_in(a,left)),test=set_in(a,N);
  Symbol yes=both(h,test),no=both(h,neg(test));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),set_difference_membership(a,D,right));
  Theorem forbidden=snip_difference_member(a,D,N,logic_weaken(no,logic_and_left(parts)),logic_and_right(logic_assume(no)));
  Theorem impossible=logic_contradiction(forbidden,logic_weaken(no,logic_and_right(parts)),test);
  Theorem choice=truth(h,proof_symm(bool_or_complement(test)));
  Theorem into=set_subset_intro(left,N,logic_curry(logic_or_cases(choice,logic_and_right(logic_assume(yes)),impossible)));
  Symbol x=set_subset_witness(N,left),k=both(g,set_in(x,N)),hit=set_in(x,right),j=both(k,hit);
  Theorem in=logic_and_right(logic_assume(k)),bound=disk_bounded_member(x,N,D,below,in);
  Theorem double_=fol_rewrite(logic_and_right(logic_assume(j)),set_difference_membership(x,D,N));
  Theorem absent=interval_nonmembership(hit,logic_weaken(j,in),logic_and_right(double_));
  Theorem member=snip_difference_member(x,D,right,bound,absent);
  Theorem back=set_subset_intro(N,left,logic_curry(member));
  return fol_rewrite(bool_implications_conjoin(into,back),set_extensionality(left,N));
}

typedef struct {
  Theorem valid,planar,plain,connected,simple,proper;
} ReverseGeometry;

static ReverseGeometry reverse_geometry(Theorem inputs){
  Theorem rest=logic_and_right(inputs),shape=logic_and_right(rest),more=logic_and_right(shape),end=logic_and_right(more);
  return (ReverseGeometry){logic_and_left(inputs),logic_and_left(rest),logic_and_left(shape),
    logic_and_left(more),logic_and_left(end),logic_and_right(end)};
}

static Theorem reverse_geometry_side(ReverseGeometry geometry,Theorem simple){
  return bool_implications_conjoin(geometry.valid,bool_implications_conjoin(geometry.planar,simple));
}

static Theorem snip_reverse_carrier(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;Symbol g=get_thm(given)->x,b=context.Bvar0,D=v->darts,N=v->region;
  Symbol q=term(require_map_mirror_ring(s),v->m,v->r);
  DiskRegion other=disk_region(s,v->m,q);
  Symbol R1=other.rim;
  ReverseGeometry base=reverse_geometry(given);
  Theorem opposite=apply(fact(s,"map-rlink-ring-reverse",v->data,Y,g),bool_implications_conjoin(base.plain,base.simple));
  Theorem shape=apply(fact(s,"map-snip-reverse-cut",v->data,Y,g),given);
  Theorem pieces=apply(fact(s,"map-snip-carrier-partitions",other.data,Y,g),bool_implications_conjoin(base.valid,opposite));
  Theorem build=apply(fact(s,"map-snip-remainder-valid",other.data,Y,g),reverse_geometry_side(base,opposite));
  Theorem carrier=logic_and_left(logic_and_right(build)),join=logic_and_left(logic_and_right(pieces));
  Theorem transport=fol_object_congruence(shape,set_difference(ctx_lift(D),b));
  Theorem reflect=chain(transport,snip_double_difference(D,N,disk_region_subset(v,g)));
  Theorem move=fol_object_congruence(reflect,set_union2(b,ctx_lift(R1)));
  Theorem whole=chain(chain(carrier,logic_eq_symmetry(join)),move);

  Theorem rim=logic_and_left(fol_rewrite(opposite,opened(require_map_simple_rlink_ring(s),v->m,q)));
  Theorem cover=apply(fact(s,"map-disk-node-closed",other.data,Y,g),bool_implications_conjoin(base.valid,rim));
  Theorem space=rewrite(logic_and_left(cover),fol_object_congruence(shape,set_subset(ctx_lift(R1),b)));
  Symbol S=set_difference(D,N);
  Theorem d=truth(g,set_disjoint_difference(N,D));
  Theorem separated=apply(truth(g,set_disjoint_subset(N,S,R1)),bool_implications_conjoin(d,space));
  return bool_implications_conjoin(whole,separated);
}

static Theorem snip_reverse_carrier_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"map-rlink-ring-reverse","map-snip-reverse-cut","map-snip-carrier-partitions",
    "map-snip-remainder-valid","map-disk-node-closed"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  FolOperator ops[]={{require_map_snip_remainder(s),0,2},{require_map_mirror_ring(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_disk_edge_interior(s),0,2},{require_map_proper_ring(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_plain(s),0,1},{require_map_connected(s),0,1},
    {require_map_darts(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},{require_select(s),2,2},
    {sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(snip_reverse_carrier(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
