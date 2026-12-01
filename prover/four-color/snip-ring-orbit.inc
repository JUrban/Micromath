static Theorem snip_set_law(DefinitionState *s,const char *name,Symbol x,Symbol y,Symbol g){
  const SetTheoryChallenge *c=set_theory_challenge(name);
  Theorem law=proof_equation(require_set_theory_theorem(s,c));
  Theorem def=opened(definition_require(s,&c->recipe),X,Y);
  return truth(g,proof_template_instantiate(proof_trans(law,def),x,y));
}

static Theorem snip_ring_start(const DiskRegion *v,Symbol point,Theorem member){
  DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,w=unary(v->normal,v->r),n=unary(v->len,w),i;
  Theorem found=list_range_witness(s,v->r,point,member,&i);
  Theorem length=logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g));
  Theorem inside=move_set(i,logic_and_left(found),length);
  Theorem live=set_member_nonempty(n,i,inside);
  Theorem natural=list(s,"list-length-natural",w,Y,g);
  Theorem ord=logic_and_left(fol_rewrite(natural,opened(require_natural(s),n,n)));
  Theorem zero=apply(snip_set_law(s,"ordinal-zero-order",n,Y,g),ord);
  return rewrite(live,logic_eq_symmetry(zero));
}

static Theorem rlink_successor_orbit(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-rlink-ring-successor","permutation-closed-carrier","orbit-list-cycle-range","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"list-length-normalized","list-image-finite","list-length-natural"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)snip_set_law(s,"ordinal-zero-order",X,Y,boolean.True);
  FolOperator ops[]={{require_map_simple_rlink_ring(s),0,2},{require_ring_cyclic_successor(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_permutation_on(s),0,2},{require_injective_function(s),0,1},{require_finite(s),0,1},{require_finite_orbit(s),0,2},
    {require_natural(s),0,1},{require_natural_successor(s),0,1},{require_ordinal(s),0,1},{require_closed_under(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Symbol g=rule.x,w=unary(v.normal,v.r),h=term(v.at,w,boolean.False);
  Symbol successor=unary(require_ring_cyclic_successor(s),v.r),space=pair(v.rim,successor);
  Theorem given=logic_assume(g),member=logic_and_right(given);
  Theorem sameRing=apply(fact(s,"map-rlink-ring-successor",v.data,Y,g),logic_and_left(given));
  Theorem rest=logic_and_right(sameRing),perm=logic_and_left(rest),steps=logic_and_right(rest);
  Theorem closed=apply(fact(s,"permutation-closed-carrier",v.rim,successor,g),perm);
  Theorem zero=snip_ring_start(&v,Y,member),self=truth(g,set_subset_reflexive(v.rim));
  Theorem support=apply(fact(s,"orbit-list-cycle-range",space,v.r,g),bool_implications_conjoin(
    closed,bool_implications_conjoin(zero,bool_implications_conjoin(self,steps))));
  Theorem inHead=move_set(Y,member,support);
  Theorem finite=list(s,"list-image-finite",v.r,Y,g);
  Theorem same=apply(fact(s,"orbit-equal",space,pair(h,Y),g),bool_implications_conjoin(finite,bool_implications_conjoin(perm,inHead)));
  Theorem result=fol_align_conclusion(logic_eq_symmetry(chain(support,same)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
