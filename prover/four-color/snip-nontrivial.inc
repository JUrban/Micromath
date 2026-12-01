static Theorem snip_cardinal_zero(DefinitionState *s,Symbol g){
  Symbol zero=boolean.False;
  Theorem finite=truth(g,cardinal_truth(s,"finite-empty",X,Y));
  Theorem ordinary=apply(truth(g,cardinal_truth(s,"finite-cardinality",zero,Y)),finite);
  return chain(ordinary,truth(g,cardinal_truth(s,"cardinality-empty",X,Y)));
}

static Theorem snip_nontrivial_area(const DiskRegion *v,Symbol area,Theorem count){
  DefinitionState *s=v->s;
  Symbol zero=boolean.False,g=get_thm(count)->x,b=context.Bvar0,op=require_map_face_orbit(s),card=require_nat_cardinality(s);
  Symbol body=term(op,ctx_lift(v->m),b),test=eq_value(area,zero),h=both(g,test);
  Symbol cast=set_image(b,term(op,ctx_lift(ctx_lift(v->m)),b));
  Theorem images=fol_object_congruence(logic_and_right(logic_assume(h)),cast);
  images=fol_align_conclusion(images,eq_value(set_image(area,body),set_image(zero,body)));
  Theorem equal=chain(images,exact(h,set_image_empty(body)));
  Theorem sizes=chain(fol_object_congruence(equal,unary(card,b)),snip_cardinal_zero(s,h));
  Symbol threshold=view(get_thm(count)->y,sets.In).x;
  Theorem impossible=move_set(threshold,logic_weaken(h,count),sizes);
  impossible=fol_rewrite(impossible,set_empty(threshold));
  Theorem negation=boolean_equation(term(boolean.Impl,test,zero),neg(test),1,&test);
  Theorem nonempty=fol_rewrite(logic_curry(impossible),negation);
  return cut_compose(nonempty,set_nonempty_member(area));
}

static Theorem snip_nontrivial_darts(const DiskRegion *v,Symbol data,Theorem input){
  DefinitionState *s=v->s;
  Symbol in=term(require_map_disk_face_interior(s),v->m,v->r),out=term(require_map_disk_face_exterior(s),v->m,v->r);
  Theorem sizes=fol_rewrite(input,opened(require_map_nontrivial_ring(s),data,Y));
  return bool_implications_conjoin(snip_nontrivial_area(v,in,logic_and_left(sizes)),
    snip_nontrivial_area(v,out,logic_and_right(sizes)));
}

static Theorem snip_nontrivial_sides_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const cards[]={"finite-empty","finite-cardinality","cardinality-empty"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  FolOperator ops[]={{require_map_nontrivial_ring(s),0,2},{require_map_face_orbit(s),0,2},
    {require_map_disk_face_interior(s),0,2},{require_map_disk_face_exterior(s),0,2},
    {require_nat_cardinality(s),0,1},{require_to_nat(s),0,1},{require_cardinality(s),0,1},
    {require_finite(s),0,1},{sets.Image,2,2},{require_map_darts(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem sides=snip_nontrivial_darts(&v,X,logic_assume(law.x)),parts[2]={logic_and_left(sides),logic_and_right(sides)};
  for(unsigned i=0;i<2;++i){
    ThmBody row=view(get_thm(parts[i])->y,sets.In);
    parts[i]=set_member_nonempty(row.y,row.x,parts[i]);
  }
  Theorem result=fol_align_conclusion(bool_implications_conjoin(parts[0],parts[1]),law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem snip_nontrivial_size_one(const DiskRegion *v,Theorem simple,Theorem bridge,Theorem index,
                                       Theorem one,Symbol conclusion){
  DefinitionState *s=v->s;
  Symbol zero=boolean.False,g=get_thm(one)->x,b=context.Bvar0,word=unary(v->normal,v->r),n=unary(v->len,word);
  Symbol z=term(v->at,word,zero),ez=term(v->at,v->edge,z);
  Symbol suc=require_natural_successor(s),step=unary(suc,zero);
  Theorem natural=snip_set_law(s,"nat-zero",X,Y,g);
  const DefinitionChallenge *c=arithmetic_challenge("to-nat-identity");
  Theorem fixed=proof_trans(proof_equation(require_arithmetic_theorem(s,c)),
    opened(definition_require(s,&c->recipe),X,Y));
  fixed=apply(truth(g,proof_template_instantiate(fixed,zero,zero)),natural);
  Theorem succ0=chain(exact(g,opened(suc,zero,zero)),fol_object_congruence(fixed,unary(require_successor(s),b)));
  Theorem value=chain(succ0,exact(g,arithmetic_successor_zero(s)));
  Theorem wrap=chain(value,logic_eq_symmetry(one));
  Theorem cycle=four_color_walkup_choose(eq_value(step,n),zero,step,true,wrap);
  Theorem rows=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),logic_weaken(g,simple));
  Theorem at=apply(fol_all_eliminate(logic_and_right(logic_and_right(rows)),zero),logic_weaken(g,index));
  Theorem fixedRoot=chain(at,fol_object_congruence(cycle,term(v->at,ctx_lift(word),b)));
  Theorem rim=list_index_range(s,word,zero,list(s,"to-list-valid",v->r,Y,g),logic_weaken(g,index));
  Theorem bounds=logic_and_left(fol_rewrite(logic_weaken(g,simple),opened(require_map_simple_rlink_ring(s),v->m,v->r)));
  Theorem live=disk_bounded_member(z,v->rim,v->darts,bounds,rim);
  Theorem next=apply(fact(s,"map-rlink-ring-next-face",v->data,z,g),
    bool_implications_conjoin(logic_weaken(g,simple),rim));
  Symbol orbit=require_map_face_orbit(s);
  Theorem orbitEq=chain(logic_and_right(next),fol_object_congruence(fixedRoot,term(orbit,ctx_lift(v->m),b)));
  Theorem edgeIn=disk_field_bound(v,0,z,live);
  SnipFaceSpace face=snip_face_space(v,g);
  Theorem own=apply(fact(s,"orbit-self",face.space,ez,g),edgeIn);
  Theorem display=exact(g,proof_symm(snip_face_view(&face,ez)));
  Theorem bad=move_set(ez,own,chain(display,orbitEq));
  Symbol op=require_map_bridgeless(s);
  Theorem bridgeless=fol_rewrite(logic_weaken(g,bridge),opened(op,v->m,v->m));
  Theorem not=apply(fol_all_eliminate(bridgeless,z),live);
  Theorem original=exact(g,snip_face_view(&face,z));
  Theorem raw=move_set(ez,bad,original);
  return logic_contradiction(raw,fol_align_conclusion(not,neg(get_thm(raw)->y)),conclusion);
}

static Theorem snip_nontrivial_two_positions(const DiskRegion *v,Theorem index,Theorem simple,Theorem bridge){
  DefinitionState *s=v->s;
  Symbol g=get_thm(index)->x,zero=boolean.False,one=boolean.True,w=unary(v->normal,v->r),n=unary(v->len,w);
  Symbol goal=set_in(one,n);
  Theorem number=list(s,"list-length-natural",w,Y,g);
  Theorem oneN=apply(snip_set_law(s,"nat-successor",zero,zero,g),snip_set_law(s,"nat-zero",X,Y,g));
  oneN=fol_rewrite(oneN,proof_diagonal_congruence(require_natural(s),arithmetic_successor_zero(s)));
  Theorem a=logic_and_left(fol_rewrite(number,opened(require_natural(s),n,n)));
  Theorem b=logic_and_left(fol_rewrite(oneN,opened(require_natural(s),one,one)));
  Theorem cases=apply(snip_set_law(s,"ordinal-comparison",n,one,g),bool_implications_conjoin(a,b));
  ThmBody row=view(get_thm(cases)->y,boolean.Or);
  Symbol small=both(g,row.x),large=both(g,row.y);
  Theorem only=proof_trans(proof_congruence(sets.In,proof_refl(n),set_truth()),set_singleton_membership(n,zero));
  Theorem impossible=fol_rewrite(logic_and_right(logic_assume(small)),only);
  Theorem empty=move_set(zero,logic_weaken(small,index),impossible);
  empty=fol_rewrite(empty,set_empty(zero));
  Theorem no=truth(small,proof_symm(bool_evaluate(neg(zero))));
  Theorem first=logic_contradiction(empty,no,goal);

  ThmBody choice=view(row.y,boolean.Or);
  Symbol equal=both(large,choice.x),greater=both(large,choice.y);
  Theorem second=snip_nontrivial_size_one(v,simple,bridge,index,logic_and_right(logic_assume(equal)),goal);
  Theorem third=logic_and_right(logic_assume(greater));
  Theorem rest=logic_or_cases(logic_and_right(logic_assume(large)),second,third);
  return logic_or_cases(cases,first,rest);
}

static Theorem snip_pair_disk_closed(const SnipFieldCount *cut,Symbol z,Theorem pairEq,Theorem twice){
  const DiskRegion *v=cut->v;DefinitionState *s=v->s;
  Symbol g=get_thm(pairEq)->x,op=require_closed_under(s),ez=term(v->at,v->edge,z);
  Theorem def=opened(op,v->region,v->edge);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),ex=term(v->at,v->edge,x),b=context.Bvar0;
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),first=both(h,set_in(x,cut->A)),second=both(h,set_in(x,v->rim));
  Theorem start=move_set(x,logic_and_right(logic_assume(h)),logic_eq_symmetry(logic_weaken(h,cut->diskJoin)));
  Theorem split=fol_rewrite(start,set_union2_membership(x,cut->A,v->rim));
  Theorem inside=snip_closed_value(v,cut->A,v->edge,x,cut->closedA,logic_and_right(logic_assume(first)));
  Theorem a=logic_and_left(fol_rewrite(inside,disk_edge_member(v,ex)));

  Theorem support=move_set(x,logic_and_right(logic_assume(second)),logic_weaken(second,pairEq));
  Theorem select=fol_rewrite(support,set_upair_membership(x,z,ez));
  ThmBody branches=view(get_thm(select)->y,boolean.Or);
  Symbol f=both(second,branches.x),k=both(second,branches.y);
  Theorem firstValue=fol_object_congruence(logic_and_right(logic_assume(f)),term(v->at,ctx_lift(v->edge),b));
  Theorem secondValue=fol_object_congruence(logic_and_right(logic_assume(k)),term(v->at,ctx_lift(v->edge),b));
  secondValue=chain(secondValue,logic_weaken(k,twice));
  Theorem fRow=logic_or_intro(firstValue,eq_value(ex,z),true);
  Theorem kRow=logic_or_intro(secondValue,eq_value(ex,ez),false);
  Theorem inPair=fol_rewrite_reverse(logic_or_cases(select,fRow,kRow),set_upair_membership(ex,z,ez));
  Theorem inRing=move_set(ex,inPair,logic_eq_symmetry(logic_weaken(second,pairEq)));
  Theorem next=disk_bounded_member(ex,v->rim,v->region,cut->rimBound[0],inRing);
  Theorem yes=logic_or_cases(split,a,next);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(yes,row.y))),def);
}

static Theorem snip_nontrivial_proper(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,op=require_map_proper_ring(s);
  Theorem base=logic_and_left(given),rest=logic_and_right(given),plain=logic_and_left(rest);
  rest=logic_and_right(rest);
  Theorem bridge=logic_and_left(rest),connected=logic_and_left(logic_and_right(rest)),nontrivial=logic_and_right(logic_and_right(rest));
  Theorem points=snip_nontrivial_darts(v,X,nontrivial);
  Symbol inOp=require_map_disk_face_interior(s),outOp=require_map_disk_face_exterior(s);
  Symbol in=term(inOp,v->m,v->r),out=term(outOp,v->m,v->r);
  Symbol i=set_nonempty_witness(in),o=set_nonempty_witness(out);
  Theorem seed=logic_and_left(fol_rewrite(logic_and_left(points),snip_strict_member(v,inOp,i)));
  Theorem exists=logic_and_right(fol_rewrite(seed,disk_membership(v,i)));
  Symbol args=fol_witness(get_thm(exists)->y,true),root=p0(args);
  Theorem rim=logic_and_left(fol_exists_eliminate(exists));
  Theorem zero=snip_ring_start(v,root,rim);
  Theorem simple=logic_and_right(logic_and_right(base));
  Theorem enough=snip_nontrivial_two_positions(v,zero,simple,bridge);

  SnipFieldCount cut=snip_field_count_data(v,base);
  Theorem def=opened(op,v->m,v->r);
  Symbol all=view(get_thm(def)->f,boolean.And).y,z=fol_witness(all,false),e=term(v->at,v->edge,z),b=context.Bvar0;
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol test=eq_value(v->rim,set_upair(z,e)),k=both(g,row.x),h=both(k,test);
  Theorem onRim=fol_align_conclusion(logic_weaken(h,logic_and_right(logic_assume(k))),set_in(z,v->rim));
  Theorem zN=disk_bounded_member(z,v->rim,v->region,cut.rimBound[0],onRim);
  Theorem zD=disk_bounded_member(z,v->region,v->darts,cut.belowN,zN);
  Theorem plainRows=fol_rewrite(logic_weaken(h,plain),opened(require_map_plain(s),v->m,v->m));
  Theorem twice=logic_and_left(apply(fol_all_eliminate(plainRows,z),zD));
  Theorem edge=snip_pair_disk_closed(&cut,z,logic_and_right(logic_assume(h)),twice);
  Theorem closed=apply(fact(s,"map-closed-edge-node",v->m,v->region,h),
    bool_implications_conjoin(logic_weaken(h,logic_and_left(base)),bool_implications_conjoin(logic_weaken(h,cut.belowN),
      bool_implications_conjoin(edge,logic_weaken(h,cut.closedN)))));
  Theorem least=apply(fact(s,"component-least",v->m,pair(z,v->region),h),
    bool_implications_conjoin(logic_weaken(h,cut.belowN),bool_implications_conjoin(zN,closed)));
  Theorem component=apply(fact(s,"map-connected-component",v->m,z,h),bool_implications_conjoin(logic_weaken(h,connected),zD));
  Theorem whole=rewrite(least,fol_object_congruence(component,set_subset(b,ctx_lift(v->region))));
  Theorem exterior=fol_rewrite(logic_weaken(h,logic_and_right(points)),snip_strict_member(v,outOp,o));
  Theorem inside=disk_bounded_member(o,v->darts,v->region,whole,logic_and_left(exterior));
  Theorem apart=interval_nonmembership(test,inside,logic_and_left(logic_and_right(exterior)));
  Theorem notPair=fol_all_intro(all,logic_curry(fol_align_conclusion(apart,row.y)));
  return fol_rewrite_reverse(bool_implications_conjoin(enough,notPair),def);
}

static Theorem snip_nontrivial_theorem(DefinitionState *s,Symbol target,bool positions){
  ScratchMark mark=theory_scratch_mark();
  const char *const positionLaws[]={"map-rlink-ring-successor","map-rlink-ring-next-face",
    "map-permutations","map-closed-carrier","permutation-closed-carrier","orbit-self"};
  for(unsigned i=0;i<sizeof(positionLaws)/sizeof(*positionLaws);++i)(void)four_color_finitary_fact(s,positionLaws[i],X,Y);
  if(!positions){
    const char *const facts[]={"map-snip-disk-valid","map-snip-remainder-valid","map-snip-carrier-partitions",
      "map-disk-node-closed","map-disk-edge-closed","permutation-inverse","component-least","map-closed-edge-node","map-connected-component"};
    const char *const card[]={"finite-empty","finite-cardinality","cardinality-empty","finite-subset"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
    for(unsigned i=0;i<sizeof(card)/sizeof(*card);++i)(void)cardinal_truth(s,card[i],X,Y);
  }
  const char *const setsLaws[]={"nat-zero","nat-successor","ordinal-zero-order","ordinal-comparison"};
  for(unsigned i=0;i<sizeof(setsLaws)/sizeof(*setsLaws);++i)(void)snip_set_law(s,setsLaws[i],X,Y,boolean.True);
  const char *const listLaws[]={"list-length-normalized","list-length-natural","to-list-valid"};
  for(unsigned i=0;i<sizeof(listLaws)/sizeof(*listLaws);++i)(void)list_truth(s,listLaws[i],X,Y);
  (void)arithmetic_successor_zero(s);
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  FolOperator ops[]={{require_map_face_band(s),0,2},{require_map_face_orbit(s),0,2},{require_map_disk_face_interior(s),0,2},
    {require_map_disk_face_exterior(s),0,2},{require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},
    {require_map_proper_ring(s),0,2},{require_map_nontrivial_ring(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_is_finite_map(s),0,1},
    {require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_map_bridgeless(s),0,1},{require_map_closed(s),0,2},
    {require_map_component(s),0,2},{require_map_connected(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},
    {require_is_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_inverse(s),0,1},{require_finite_orbit(s),0,2},{require_natural(s),0,1},{require_ordinal(s),0,1},
    {require_finite(s),0,1},{require_cardinality(s),0,1},{require_nat_cardinality(s),0,1},{require_to_nat(s),0,1},
    {require_natural_successor(s),0,1},{require_ring_cyclic_successor(s),0,1},{require_closed_under(s),0,2},
    {require_permutation_on(s),0,2},{require_select(s),2,2},{sets.Image,2,2},{sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x),result;
  if(positions){
    Theorem fields=logic_and_right(given);
    result=snip_nontrivial_two_positions(&v,logic_and_right(fields),logic_and_left(fields),logic_and_left(given));
  }else result=snip_nontrivial_proper(&v,given);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
