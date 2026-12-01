typedef struct {
  const DiskRegion *disk;
  SnipFaceSpace faces;
  Symbol op,face,area,label,classes,count;
  Theorem ordinary,ordinal;
} StrictFaceCount;

static Theorem strict_count_class(const StrictFaceCount *v,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x,face=term(v->face,v->disk->m,x);
  return snip_image_include(v->area,v->label,face,x,member,truth(g,eq_reflexive(face)));
}

static Theorem strict_count_zero(const StrictFaceCount *v,Theorem denied){
  const DiskRegion *d=v->disk;DefinitionState *s=d->s;
  Symbol g=get_thm(denied)->x,z=boolean.False,test=eq_value(v->area,z),h=both(g,neg(test));
  Symbol x=set_nonempty_witness(v->area),face=term(v->face,d->m,x),b=context.Bvar0;
  Theorem member=apply(truth(h,set_nonempty_member(v->area)),logic_and_right(logic_assume(h)));
  Theorem cls=strict_count_class(v,x,member),zeroOrder=apply(snip_set_law(s,"ordinal-zero-order",v->count,Y,h),logic_weaken(h,v->ordinal));
  Theorem zero=rewrite(logic_weaken(h,denied),fol_object_congruence(zeroOrder,neg(b)));
  zero=fol_rewrite(zero,boolean_equation(neg(neg(eq_value(v->count,z))),eq_value(v->count,z),1,&(Symbol){eq_value(v->count,z)}));
  Theorem standard=chain(logic_eq_symmetry(logic_weaken(h,v->ordinary)),zero);
  Theorem empty=apply(truth(h,cardinal_zero_empty(s,v->classes)),standard);
  Theorem impossible=fol_rewrite(move_set(face,cls,empty),set_empty(face));
  Theorem doubleNegated=chord_negate_case(neg(test),impossible);
  return fol_rewrite(doubleNegated,boolean_equation(neg(neg(test)),test,1,&test));
}

static Theorem strict_count_one_bound(const StrictFaceCount *v,Theorem denied){
  DefinitionState *s=v->disk->s;Symbol g=get_thm(denied)->x,n=v->count,one=boolean.True,b=context.Bvar0;
  Theorem natural=truth(g,four_color_ordinal_literal_natural(s,1));
  Theorem ordinal=logic_and_left(fol_rewrite(natural,opened(require_natural(s),one,one)));
  Theorem typed=bool_implications_conjoin(logic_weaken(g,v->ordinal),ordinal);
  Theorem compare=apply(snip_set_law(s,"ordinal-comparison",n,one,g),typed);
  ThmBody cases=view(get_thm(compare)->y,boolean.Or),rest=view(cases.y,boolean.Or);
  Symbol a=both(g,cases.x),q=both(g,cases.y),e=both(q,rest.x),gt=both(q,rest.y),goal=term(boolean.Or,cases.x,rest.x);
  Theorem first=logic_or_intro(logic_and_right(logic_assume(a)),rest.x,false);
  Theorem same=logic_or_intro(logic_and_right(logic_assume(e)),cases.x,true);
  Theorem deniedHere=fol_align_conclusion(logic_weaken(gt,denied),neg(rest.y));
  Theorem wrong=logic_contradiction(logic_and_right(logic_assume(gt)),deniedHere,goal);
  Theorem alternatives=logic_or_cases(compare,first,logic_or_cases(logic_and_right(logic_assume(q)),same,wrong));
  Theorem order=apply(snip_set_law(s,"ordinal-subset-order",n,one,g),typed);
  Theorem bound=rewrite(alternatives,logic_eq_symmetry(order));
  return rewrite(bound,fol_object_congruence(logic_weaken(g,v->ordinary),set_subset(b,ctx_lift(one))));
}

static Theorem strict_count_face(const StrictFaceCount *v,Symbol x,Theorem member,Theorem bound){
  const DiskRegion *d=v->disk;DefinitionState *s=d->s;
  Symbol g=get_thm(member)->x,F=term(v->face,d->m,x),b=context.Bvar0;
  Symbol y=set_subset_witness(v->area,F),h=both(g,set_in(y,v->area)),Fy=term(v->face,d->m,y);
  Theorem yIn=logic_and_right(logic_assume(h));
  Theorem labels=bool_implications_conjoin(logic_weaken(h,bound),bool_implications_conjoin(strict_count_class(v,y,yIn),
    strict_count_class(v,x,logic_weaken(h,member))));
  Theorem equal=apply(truth(h,cardinal_subsingleton_members(s,v->classes,Fy,F)),labels);
  Theorem near=logic_and_left(fol_rewrite(yIn,snip_strict_member(d,v->op,y)));
  Theorem live=logic_and_left(fol_rewrite(near,disk_membership(d,y)));
  Theorem own=apply(fact(s,"orbit-self",v->faces.space,y,h),live);
  Theorem fy=exact(h,proof_symm(snip_face_view(&v->faces,y)));
  Theorem onX=move_set(y,own,chain(fy,equal));
  Theorem contained=set_subset_intro(v->area,F,logic_curry(onX));

  Symbol z=set_subset_witness(F,v->area),j=both(g,set_in(z,F));
  Theorem zIn=logic_and_right(logic_assume(j));
  Theorem chosen=fol_rewrite(logic_weaken(j,member),snip_strict_member(d,v->op,x));
  Theorem apart=rewrite(logic_and_right(chosen),fact(s,"map-face-band-complement",d->data,x,j));
  Theorem disk=apply(fact(s,"map-disk-face-disjoint-contained",d->data,x,j),bool_implications_conjoin(logic_and_left(chosen),apart));
  Symbol edge=term(require_map_disk_edge_interior(s),d->m,d->r);
  Theorem at=disk_bounded_member(z,F,edge,disk,zIn);
  Theorem on=logic_and_left(fol_rewrite(at,disk_edge_member(d,z)));
  Theorem raw=move_set(z,zIn,exact(j,snip_face_view(&v->faces,x)));
  Theorem same=chain(chain(exact(j,snip_face_view(&v->faces,x)),snip_face_same(&v->faces,x,z,raw)),
    exact(j,proof_symm(snip_face_view(&v->faces,z))));
  Theorem change=fol_object_congruence(same,set_disjoint(b,ctx_lift(d->rim)));
  Theorem noBand=rewrite(rewrite(apart,change),logic_eq_symmetry(fact(s,"map-face-band-complement",d->data,z,j)));
  Theorem strict=fol_rewrite_reverse(bool_implications_conjoin(on,noBand),snip_strict_member(d,v->op,z));
  Theorem includes=set_subset_intro(F,v->area,logic_curry(strict));
  return fol_rewrite(bool_implications_conjoin(contained,includes),set_extensionality(v->area,F));
}

static Theorem strict_count_one(const StrictFaceCount *v,Theorem denied,Symbol goal){
  Symbol g=get_thm(denied)->x,x=set_nonempty_witness(v->area),test=eq_value(v->area,boolean.False);
  ThmBody choice=view(goal,boolean.Or);
  Symbol a=both(g,test),b=both(g,neg(test));
  Theorem split=truth(g,boolean_tautology(term(boolean.Or,test,neg(test)),1,&test));
  Theorem empty=fol_align_conclusion(logic_or_intro(logic_and_right(logic_assume(a)),choice.y,false),goal);
  Theorem member=apply(truth(b,set_nonempty_member(v->area)),logic_and_right(logic_assume(b)));
  Theorem bound=strict_count_one_bound(v,logic_weaken(b,denied));
  Theorem eq=strict_count_face(v,x,member,bound);
  Theorem whole=fol_exists_intro(choice.y,x,eq);
  Theorem single=fol_align_conclusion(logic_or_intro(whole,choice.x,true),goal);
  return logic_or_cases(split,empty,single);
}

static Theorem snip_small_strict_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"map-permutations","permutation-closed-carrier","orbit-self","orbit-equal",
    "map-face-band-complement","map-disk-face-disjoint-contained"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const cards[]={"finite-subset","finite-image","finite-cardinality","nat-cardinality-natural"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  const char *const orders[]={"ordinal-zero-order","ordinal-subset-order","ordinal-comparison"};
  for(unsigned i=0;i<sizeof(orders)/sizeof(*orders);++i)(void)snip_set_law(s,orders[i],X,Y,boolean.True);
  (void)four_color_ordinal_literal_natural(s,1);
  (void)cardinal_subsingleton_members(s,X,X,Y);(void)cardinal_zero_empty(s,X);
  Symbol op=require_map_disk_face_interior(s),face=require_map_face_orbit(s),n=require_natural(s);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{op,0,2},{face,0,2},{require_map_face_band(s),0,2},
    {require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_darts(s),0,1},
    {require_map_face(s),0,1},{require_finite_orbit(s),0,2},{require_select(s),2,2},{require_finite(s),0,1},
    {require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},{n,0,1},{require_ordinal(s),0,1},
    {require_function_image(s),0,1},{require_to_list(s),0,1},{require_permutation_on(s),0,2},{sets.Image,2,2},
    {sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl),rows=view(law.y,boolean.And);
  ThmBody zero=view(rows.x,boolean.Impl),one=view(rows.y,boolean.Impl);
  DiskRegion d=disk_region(s,p0(X),p1(X));
  Symbol g=law.x,m=d.m,b=context.Bvar0,area=term(op,m,d.r),label=term(face,ctx_lift(m),b);
  Symbol classes=set_image(area,label),count=unary(require_nat_cardinality(s),classes);
  Theorem def=opened(op,m,d.r);ThmBody select=view(get_thm(def)->f,require_select(s));
  Theorem support=fol_rewrite_reverse(truth(g,set_select_subset(select.x,select.y)),proof_congruence(sets.Subset,def,proof_refl(d.region)));
  SnipFaceSpace fs=snip_face_space(&d,g);
  Theorem sub=apply(truth(g,cardinal_truth(s,"finite-subset",d.region,d.darts)),bool_implications_conjoin(fs.finite,disk_region_subset(&d,g)));
  Theorem finite=apply(truth(g,cardinal_truth(s,"finite-subset",area,d.region)),bool_implications_conjoin(sub,support));
  Theorem image=apply(truth(g,cardinal_truth(s,"finite-image",area,label)),finite);
  Theorem ordinary=apply(truth(g,cardinal_truth(s,"finite-cardinality",classes,Y)),image);
  Theorem natural=truth(g,cardinal_truth(s,"nat-cardinality-natural",classes,Y));
  Theorem ordinal=logic_and_left(fol_rewrite(natural,opened(n,count,count)));
  StrictFaceCount v={.disk=&d,.faces=fs,.op=op,.face=face,.area=area,.label=label,.classes=classes,.count=count,
    .ordinary=ordinary,.ordinal=ordinal};
  Theorem first=strict_count_zero(&v,logic_and_right(logic_assume(both(g,zero.x))));
  Theorem second=strict_count_one(&v,logic_and_right(logic_assume(both(g,one.x))),one.y);
  Theorem result=fol_align_conclusion(bool_implications_conjoin(logic_curry(first),logic_curry(second)),law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
