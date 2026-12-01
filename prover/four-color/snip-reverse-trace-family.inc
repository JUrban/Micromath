static Symbol snip_reverse_perimeter(const DiskRegion *v){
  DefinitionState *s=v->s;
  Symbol q=term(require_map_mirror_ring(s),v->m,v->r);
  return unary(four_color_patch_require(s,PATCH_REVERSE_LIST),unary(v->normal,q));
}

static Theorem snip_reverse_trace_length(const DiskRegion *v,Symbol g){
  DefinitionState *s=v->s;Symbol boundary=snip_reverse_perimeter(v);
  Theorem rotate=fact(s,"ring-rotate-back-shape",boundary,Y,g);
  Theorem reverse=fact(s,"map-snip-reverse-boundary",v->data,Y,g);
  Theorem normal=list(s,"list-length-normalized",v->r,Y,g);
  return chain(chain(logic_and_right(rotate),logic_and_left(logic_and_right(reverse))),normal);
}

static Theorem snip_trace_selection(DefinitionState *s,Theorem def,Symbol t){
  ThmBody selected=view(get_thm(def)->f,require_select(s));
  Theorem member=proof_congruence(sets.In,proof_refl(t),def);
  Theorem selection=set_select_membership(t,selected.x,selected.y);
  Theorem evaluation=proof_congruence(boolean.And,proof_refl(set_in(t,selected.x)),fol_evaluate(t,selected.y));
  return proof_trans(proof_trans(member,selection),evaluation);
}

static Theorem snip_reverse_family_inclusion(const DiskRegion *v,const Theorem definitions[2],Theorem base,Theorem length,bool swap){
  DefinitionState *s=v->s;Symbol g=get_thm(base)->x,b=context.Bvar0,space=require_trace_space(s);
  Symbol old=get_thm(definitions[swap])->out,fresh=get_thm(definitions[!swap])->out;
  Symbol t=set_subset_witness(old,fresh),h=both(g,set_in(t,old));
  Theorem input=fol_rewrite(logic_and_right(logic_assume(h)),snip_trace_selection(s,definitions[swap],t));
  Theorem sizes=logic_weaken(h,swap?length:logic_eq_symmetry(length));
  Theorem aligned=move_set(t,logic_and_left(input),fol_object_congruence(sizes,unary(space,b)));
  Theorem cotrace=apply(fact(s,"map-snip-reverse-cotrace",v->data,t,h),logic_weaken(h,base));
  Theorem realizes=rewrite(logic_and_right(input),swap?logic_eq_symmetry(cotrace):cotrace);
  Theorem selected=fol_rewrite_reverse(bool_implications_conjoin(aligned,realizes),snip_trace_selection(s,definitions[!swap],t));
  return set_subset_intro(old,fresh,logic_curry(selected));
}

static Theorem snip_reverse_trace_family_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-snip-reverse-cotrace",X,Y);
  (void)four_color_finitary_fact(s,"map-snip-reverse-boundary",X,Y);
  (void)four_color_finitary_fact(s,"ring-rotate-back-shape",X,Y);
  (void)list_truth(s,"list-length-normalized",X,Y);
  (void)set_select_membership(X,Y,X);
  FolOperator ops[]={{require_map_trace_family(s),0,2},{require_map_trace_realized(s),0,2},{require_trace_space(s),0,1},
    {require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_mirror_ring(s),0,2},
    {require_ring_rotate_back(s),0,1},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_select(s),2,2},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Symbol q=term(require_map_mirror_ring(s),v.m,v.r),back=unary(require_ring_rotate_back(s),snip_reverse_perimeter(&v));
  Symbol disk=term(require_map_snip_disk(s),v.m,v.r),rem=term(require_map_snip_remainder(s),v.m,q);
  Symbol family=require_map_trace_family(s);
  Theorem defs[]={opened(family,disk,v.r),opened(family,rem,back)};
  Theorem given=logic_assume(rule.x),length=snip_reverse_trace_length(&v,rule.x);
  Theorem forward=snip_reverse_family_inclusion(&v,defs,given,length,false);
  Theorem reverse=snip_reverse_family_inclusion(&v,defs,given,length,true);
  Theorem eq=fol_rewrite(bool_implications_conjoin(forward,reverse),set_extensionality(get_thm(defs[0])->out,get_thm(defs[1])->out));
  Theorem result=fol_align_conclusion(eq,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
