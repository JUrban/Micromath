static Theorem snip_component_in_family(const DiskRegion *v,Symbol x,Theorem in){
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,op=require_map_component(s),comp=term(op,v->m,x);
  Symbol families=require_map_components(s),body=term(op,ctx_lift(v->m),context.Bvar0);
  Theorem image=snip_image_include(v->darts,body,comp,x,in,truth(g,eq_reflexive(comp)));
  Theorem definition=proof_congruence(sets.In,proof_refl(comp),opened(families,v->m,v->m));
  return fol_rewrite_reverse(image,definition);
}

static Theorem snip_connected_family_bound(const DiskRegion *v,Theorem connected){
  DefinitionState *s=v->s;
  Symbol g=get_thm(connected)->x,b=context.Bvar0,z=boolean.False,one=boolean.True;
  Symbol set=unary(require_map_components(s),v->m),cast=require_nat_cardinality(s),n=unary(cast,set);
  Symbol op=require_map_connected(s);
  Theorem small=fol_rewrite(connected,opened(op,v->m,v->m));
  small=fol_align_conclusion(small,set_in(n,set_upair(z,one)));
  Theorem cases=fol_rewrite(small,set_upair_membership(n,z,one));
  ThmBody branch=view(get_thm(cases)->y,boolean.Or);
  Symbol h[]={both(g,branch.x),both(g,branch.y)},card=unary(require_cardinality(s),set);
  Theorem finite=fact(s,"component-family-finite",v->m,Y,g);
  Theorem conversion=apply(truth(g,cardinal_truth(s,"finite-cardinality",set,Y)),finite);
  Theorem proof[2];
  for(unsigned i=0;i<2;++i){
    Theorem eq=chain(logic_eq_symmetry(logic_weaken(h[i],conversion)),logic_and_right(logic_assume(h[i])));
    Theorem valid=truth(h[i],i?set_subset_reflexive(one):set_empty_subset(one));
    Theorem adjust=fol_object_congruence(logic_eq_symmetry(eq),set_subset(b,ctx_lift(one)));
    proof[i]=fol_align_conclusion(rewrite(valid,adjust),set_subset(card,one));
  }
  return logic_or_cases(cases,proof[0],proof[1]);
}

static Theorem snip_connected_component(const DiskRegion *v,Symbol root,Theorem input){
  DefinitionState *s=v->s;
  Symbol g=get_thm(input)->x,op=require_map_component(s),region=term(op,v->m,root);
  Symbol a=set_subset_witness(v->darts,region),h=both(g,set_in(a,v->darts)),other=term(op,v->m,a);
  Theorem bounded=snip_connected_family_bound(v,logic_and_left(input));
  Theorem rootMember=logic_weaken(h,logic_and_right(input)),aMember=logic_and_right(logic_assume(h));
  Theorem families=bool_implications_conjoin(snip_component_in_family(v,a,aMember),snip_component_in_family(v,root,rootMember));
  Theorem premise=bool_implications_conjoin(logic_weaken(h,bounded),families);
  Symbol set=unary(require_map_components(s),v->m);
  Theorem equal=cut_compose(premise,cardinal_subsingleton_members(s,set,other,region));
  Theorem in=apply(fact(s,"component-self",v->m,a,h),aMember);
  Theorem reaches=move_set(a,in,equal);
  Theorem upper=fact(s,"component-subset",v->m,root,g),lower=set_subset_intro(v->darts,region,logic_curry(reaches));
  return fol_rewrite(bool_implications_conjoin(upper,lower),set_extensionality(region,v->darts));
}

static Theorem map_connected_component_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"component-subset","component-self","component-family-finite"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  (void)cardinal_truth(s,"finite-cardinality",X,Y);
  (void)cardinal_subsingleton_members(s,X,X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_connected(s),0,1},{require_map_component(s),0,2},{require_map_components(s),0,1},
    {require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_finite(s),0,1},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,X,boolean.False);
  Theorem result=fol_align_conclusion(snip_connected_component(&v,Y,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
