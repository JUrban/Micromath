static Theorem snip_chord_band_point(const DiskRegion *v,Symbol witness,Symbol point,Theorem on,Theorem face){
  Theorem member=snip_band_member(v,point);
  Theorem present=fol_exists_intro(get_thm(member)->f,witness,bool_implications_conjoin(on,face));
  return fol_rewrite_reverse(present,member);
}

static Theorem snip_chord_band_contained(const DiskRegion *parent,const DiskRegion *child,Theorem inputs){
  DefinitionState *s=parent->s;
  Symbol g=get_thm(inputs)->x,x=p0(Y),z=p1(Y),band=require_map_face_band(s);
  Symbol A=term(band,parent->m,child->r),B=term(band,parent->m,parent->r);
  Symbol y=set_subset_witness(A,B),h=both(g,set_in(y,A)),t;
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),snip_band_member(child,y));
  t=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists),given=logic_weaken(h,inputs);
  Symbol singleton=set_singleton(x),big=set_union2(parent->rim,singleton);
  Theorem super=disk_bounded_member(t,child->rim,big,logic_and_left(given),logic_and_left(parts));
  Theorem cases=fol_rewrite(super,set_union2_membership(t,parent->rim,singleton));
  Symbol on=both(h,set_in(t,parent->rim)),added=both(h,set_in(t,singleton)),b=context.Bvar0;
  Theorem first=snip_chord_band_point(parent,t,y,logic_and_right(logic_assume(on)),logic_weaken(on,logic_and_right(parts)));
  Theorem one=fol_rewrite(logic_and_right(logic_assume(added)),set_singleton_membership(t,x));
  Theorem face=fol_object_congruence(one,term(require_map_face_orbit(s),ctx_lift(parent->m),b));
  Theorem additional=logic_weaken(added,logic_and_right(given));
  Theorem wrapped=move_set(y,logic_weaken(added,logic_and_right(parts)),chain(face,logic_and_right(additional)));
  Theorem second=snip_chord_band_point(parent,z,y,logic_and_left(additional),wrapped);
  return set_subset_intro(A,B,logic_curry(logic_or_cases(cases,first,second)));
}

static Theorem snip_strict_area_bounded(const DiskRegion *v,Symbol op,Symbol g){
  DefinitionState *s=v->s;Symbol b=context.Bvar0;
  Theorem def=opened(op,v->m,v->r);
  ThmBody shape=view(get_thm(def)->f,require_select(s));
  Theorem base=truth(g,set_select_subset(shape.x,shape.y));
  base=rewrite(base,fol_object_congruence(exact(g,proof_symm(def)),set_subset(b,ctx_lift(shape.x))));
  if(op==require_map_disk_face_interior(s))
    base=cut_subset_chain(get_thm(def)->out,v->region,v->darts,base,disk_region_subset(v,g));
  return base;
}

static Theorem snip_strict_face_count_nonzero(const DiskRegion *v,Symbol op,Symbol point,Theorem member,Theorem dartsFinite){
  DefinitionState *s=v->s;Symbol g=get_thm(member)->x,b=context.Bvar0,zero=boolean.False,one=boolean.True;
  Symbol area=term(op,v->m,v->r),face=require_map_face_orbit(s),card=require_nat_cardinality(s);
  Symbol body=term(face,ctx_lift(v->m),b),orbit=term(face,v->m,point),image=set_image(area,body),oneFace=set_singleton(orbit);
  Theorem bounded=snip_strict_area_bounded(v,op,g);
  Theorem guard=bool_implications_conjoin(dartsFinite,bounded);
  Theorem finite=apply(truth(g,cardinal_truth(s,"finite-subset",area,v->darts)),guard);
  Theorem imageFinite=apply(truth(g,cardinal_truth(s,"finite-image",area,body)),finite);
  Theorem hit=snip_image_include(area,body,orbit,point,member,truth(g,eq_reflexive(orbit)));
  Theorem subset=cut_compose(hit,set_singleton_subset_member(orbit,image));
  Theorem orders=apply(truth(g,cardinal_truth(s,"finite-subset-cardinality",oneFace,image)),
    bool_implications_conjoin(imageFinite,subset));
  Symbol ordinary=require_cardinality(s);
  Theorem single=truth(g,cardinal_truth(s,"cardinality-singleton",orbit,Y));
  Theorem cardinal=apply(truth(g,cardinal_truth(s,"finite-cardinality",image,Y)),imageFinite);
  Theorem subsetSize=fol_object_congruence(single,set_subset(b,ctx_lift(unary(ordinary,image))));
  Theorem moved=rewrite(orders,subsetSize);
  moved=rewrite(moved,fol_object_congruence(logic_eq_symmetry(cardinal),set_subset(ctx_lift(one),b)));
  Theorem present=fol_rewrite_reverse(truth(g,eq_reflexive(zero)),set_singleton_membership(zero,zero));
  present=move_set(zero,present,exact(g,proof_symm(set_truth())));
  return disk_bounded_member(zero,one,unary(card,image),moved,present);
}

static Theorem snip_chord_subset_excludes(Symbol z,Symbol small,Symbol large,Theorem subset,Theorem absent){
  Symbol g=get_thm(absent)->x,test=set_in(z,small),h=both(g,test);
  Theorem cover=disk_bounded_member(z,small,large,subset,logic_and_right(logic_assume(h)));
  return chord_negate_case(test,logic_contradiction(cover,logic_weaken(h,absent),boolean.False));
}

static Theorem snip_strict_points_nontrivial(const DiskRegion *child,Symbol in,Symbol out,Theorem inZone,Theorem outZone,
                                           Theorem finite){
  DefinitionState *s=child->s;Symbol g=get_thm(inZone)->x,zero=boolean.False;
  Symbol inside=require_map_disk_face_interior(s),outside=require_map_disk_face_exterior(s);
  Theorem first=snip_strict_face_count_nonzero(child,inside,in,inZone,finite);
  Theorem second=snip_strict_face_count_nonzero(child,outside,out,outZone,finite);
  const DefinitionChallenge *c=arithmetic_challenge("to-nat-identity");
  Theorem eq=proof_trans(proof_equation(require_arithmetic_theorem(s,c)),opened(definition_require(s,&c->recipe),X,Y));
  Theorem fixed=apply(truth(g,proof_template_instantiate(eq,zero,zero)),snip_set_law(s,"nat-zero",X,Y,g));
  Theorem reshape=logic_eq_symmetry(fixed);
  Symbol sizeA=view(get_thm(first)->y,sets.In).y,sizeB=view(get_thm(second)->y,sets.In).y;
  first=move_point(sizeA,first,reshape);
  second=move_point(sizeB,second,reshape);
  Theorem law=opened(require_map_nontrivial_ring(s),child->data,zero);
  Theorem proof=bool_implications_conjoin(first,second);
  return fol_rewrite_reverse(fol_align_conclusion(proof,get_thm(law)->f),law);
}

static Theorem snip_chord_face_transfer(DefinitionState *s,Theorem input,Symbol goal){
  Symbol g=get_thm(input)->x,m=p0(X),sides=p1(X),children=p1(sides);
  DiskRegion parent=disk_region(s,m,p0(sides)),child[]={disk_region(s,m,p0(children)),disk_region(s,m,p1(children))};
  Theorem tail=logic_and_right(input),partition=logic_and_left(tail);
  Theorem other=logic_and_right(tail),bandContain=logic_and_left(other),nontrivial=logic_and_right(other);
  Theorem maps=fact(s,"map-permutations",m,Y,g),finite=logic_and_left(maps);
  Symbol inside=require_map_disk_face_interior(s),outside=require_map_disk_face_exterior(s),band=require_map_face_band(s);
  Symbol a=term(inside,m,parent.r),b=term(outside,m,parent.r);
  Theorem counts=fol_rewrite(nontrivial,opened(require_map_nontrivial_ring(s),parent.data,Y));
  Theorem inParent=snip_nontrivial_area(&parent,a,logic_and_left(counts));
  Theorem outParent=snip_nontrivial_area(&parent,b,logic_and_right(counts));
  Symbol in=set_nonempty_witness(a),out=set_nonempty_witness(b),bigBand=term(band,m,parent.r);
  Theorem oldIn=fol_rewrite(inParent,snip_strict_member(&parent,inside,in));
  Theorem oldOut=fol_rewrite(outParent,snip_strict_member(&parent,outside,out));
  Theorem live=disk_bounded_member(in,parent.region,parent.darts,disk_region_subset(&parent,g),logic_and_left(oldIn));
  Theorem from=apply(fol_all_eliminate(partition,in),live);
  Theorem choices=apply(logic_and_left(logic_and_left(from)),logic_and_left(oldIn));
  Theorem exterior=apply(fol_all_eliminate(partition,out),logic_and_left(oldOut));
  Theorem offParent=logic_and_left(logic_and_right(oldOut));
  Theorem outOfBand=logic_and_right(logic_and_right(oldOut));
  ThmBody opts=view(get_thm(choices)->y,boolean.Or),conclusion=view(goal,boolean.Or);
  Symbol options[]={opts.x,opts.y},results[]={conclusion.x,conclusion.y};
  Theorem branches[2];
  for(unsigned i=0;i<2;++i){
    const DiskRegion *side=&child[i];
    Symbol h=both(g,options[i]),smallBand=term(band,m,side->r);
    Theorem subset=i?logic_and_right(bandContain):logic_and_left(bandContain);
    Theorem outSmall=snip_chord_subset_excludes(out,smallBand,bigBand,subset,outOfBand);
    Theorem inSmall=snip_chord_subset_excludes(in,smallBand,bigBand,subset,logic_and_right(oldIn));
    Symbol outRegion=set_in(out,side->region),test=both(g,outRegion);
    ThmBody unionPart=view(get_thm(logic_and_right(logic_and_left(exterior)))->y,boolean.Impl);
    ThmBody members=view(unionPart.x,boolean.Or);
    Theorem member=logic_or_intro(logic_and_right(logic_assume(test)),i?members.x:members.y,i!=0);
    Theorem conflict=apply(logic_weaken(test,logic_and_right(logic_and_left(exterior))),member);
    FolFold alias;
    fol_unfold_begin(&alias,four_color_patch_require(s,PATCH_AMBIENT));
    Theorem denied=fol_align_conclusion(logic_weaken(test,offParent),neg(get_thm(conflict)->y));
    fol_fold_end(&alias);
    Theorem absent=chord_negate_case(outRegion,logic_contradiction(conflict,denied,boolean.False));
    Theorem ext=bool_implications_conjoin(logic_and_left(oldOut),bool_implications_conjoin(absent,outSmall));
    ext=fol_rewrite_reverse(ext,snip_strict_member(side,outside,out));
    Theorem intData=bool_implications_conjoin(logic_and_right(logic_assume(h)),logic_weaken(h,inSmall));
    intData=fol_rewrite_reverse(intData,snip_strict_member(side,inside,in));
    Theorem nonempty=snip_strict_points_nontrivial(side,in,out,intData,logic_weaken(h,ext),logic_weaken(h,finite));
    branches[i]=logic_or_intro(fol_align_conclusion(nonempty,results[i]),results[1-i],i!=0);
  }
  return logic_or_cases(choices,branches[0],branches[1]);
}

static Theorem snip_chord_faces_theorem(DefinitionState *s,Symbol target,const char *name){
  ScratchMark mark=theory_scratch_mark();
  bool band=!strcmp(name,"map-snip-chord-band-contained"),points=!strcmp(name,"map-snip-strict-points-nontrivial");
  if(!band){
    const char *const cards[]={"finite-empty","finite-subset","finite-image","finite-cardinality","cardinality-empty",
      "cardinality-singleton","finite-subset-cardinality"};
    for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
    (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
    (void)four_color_finitary_fact(s,"map-permutations",X,Y);
    (void)snip_set_law(s,"nat-zero",X,Y,boolean.True);
  }
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_disk_node_region(s),0,2},
    {require_map_disk_face_interior(s),0,2},{require_map_disk_face_exterior(s),0,2},{require_map_face_band(s),0,2},
    {require_map_face_orbit(s),0,2},{require_map_nontrivial_ring(s),0,2},{require_is_finite_map(s),0,1},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_select(s),2,2},{sets.Image,2,2},
    {require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_finite(s),0,1},{require_to_nat(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(rule.x),result;
  if(band){
    DiskRegion parent=disk_region(s,p0(X),p0(p1(X))),child=disk_region(s,p0(X),p1(p1(X)));
    result=snip_chord_band_contained(&parent,&child,input);
  }else if(points){
    DiskRegion v=disk_region(s,p0(X),p1(X));
    Theorem carrier=fact(s,"map-permutations",v.m,Y,rule.x);
    result=snip_strict_points_nontrivial(&v,p0(Y),p1(Y),logic_and_left(input),logic_and_right(input),logic_and_left(carrier));
  }else{
    result=snip_chord_face_transfer(s,input,rule.y);
  }
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
