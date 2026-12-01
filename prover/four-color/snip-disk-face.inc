static Theorem disk_face_advance(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,x=Y,y=term(v->at,v->face,x),p=pair(x,y);
  Theorem inside=logic_and_left(given),off=logic_and_right(given);
  Theorem all=fol_rewrite(inside,disk_membership(v,x));
  Theorem live=disk_field_bound(v,2,x,logic_and_left(all));
  Theorem clue=opened(require_map_clink(s),v->m,p);
  ThmBody ways=view(get_thm(clue)->f,boolean.Or);
  Theorem same=truth(g,eq_reflexive(y));
  Theorem link=fol_rewrite_reverse(logic_or_intro(fol_align_conclusion(same,ways.y),ways.x,true),clue);
  Theorem def=opened(require_map_disk_link(s),v->data,p);
  Theorem disk=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(off,link),get_thm(def)->f),def);
  Theorem input=bool_implications_conjoin(inside,bool_implications_conjoin(live,disk));
  return apply(fact(s,"map-disk-step",v->data,p,g),input);
}

static Theorem disk_face_segment_contained(const DiskRegion *v,Theorem given,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,w=unary(v->normal,v->r),n=unary(v->len,w),i=Y;
  Symbol next=unary(require_natural_successor(s),i),j=ite(eq_value(next,n),boolean.False,next);
  Symbol z=term(v->at,w,i),y=term(v->at,w,j),path=require_finite_orbit_path(s);
  Theorem valid=logic_and_left(given),rest=logic_and_right(given),simple=logic_and_left(rest),index=logic_and_right(rest);
  Theorem segment=apply(fact(s,"map-disk-contour-segment",v->data,i,g),given);
  Symbol q=fol_witness(get_thm(segment)->y,true),image=unary(v->image,unary(v->normal,q));
  Theorem witness=fol_exists_eliminate(segment),found=logic_and_left(witness),touch=logic_and_right(witness);
  SimpleWord word=simple_read(path,found);
  Theorem normal=list(s,"to-list-valid",v->r,Y,g);
  Theorem rim=list_index_range(s,w,i,normal,index);
  Theorem shape=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
  Theorem in=disk_bounded_member(z,v->rim,v->darts,logic_and_left(shape),rim);
  Theorem seed=apply(fact(s,"map-disk-seed",v->data,z,g),
    bool_implications_conjoin(valid,bool_implications_conjoin(rim,in)));
  FollowContour c={.v=v,.word=q,.area=v->region,.end=y,.image=image,.disk=true,.path=word,.touches=touch};
  Theorem cover=contour_path_cover(&c,seed);
  return fol_exists_intro(goal,q,bool_implications_conjoin(found,bool_implications_conjoin(touch,cover)));
}

static Theorem disk_face_safe_set(const DiskRegion *v,Symbol orbit,Symbol inside,Theorem closedFace,Theorem disjoint){
  DefinitionState *s=v->s;
  Symbol g=get_thm(disjoint)->x;
  Theorem def=opened(require_closed_under(s),inside,v->face);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),next=term(v->at,v->face,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=fol_rewrite(fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,inside)),
    set_intersection_membership(x,orbit,v->region));
  Theorem away=set_disjoint_member(orbit,v->rim,x,logic_weaken(h,disjoint),logic_and_left(in));
  Theorem face=snip_closed_value(v,orbit,v->face,x,closedFace,logic_and_left(in));
  Theorem disk=apply(fact(s,"map-disk-face-advance",v->data,x,h),bool_implications_conjoin(logic_and_right(in),away));
  Theorem sides=set_intersection_membership(next,orbit,v->region);
  Theorem combined=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(face,disk),get_thm(sides)->f),sides);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(combined,row.y))),def);
}

static Theorem disk_face_disjoint(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,x=Y,b=context.Bvar0,orbit=term(require_map_face_orbit(s),v->m,x);
  Symbol inside=set_intersect2(orbit,v->region),op=require_map_disk_edge_interior(s),region=term(op,v->m,v->r);
  SnipFaceSpace a=snip_face_space(v,g);
  Theorem shape=snip_face_view(&a,x),named=exact(g,proof_symm(shape));
  Theorem intersects=logic_and_left(given),disjoint=fol_align_conclusion(logic_and_right(given),set_disjoint(orbit,v->rim));
  Theorem support=fact(s,"orbit-subset",a.space,x,g);
  support=rewrite(support,fol_object_congruence(named,set_subset(b,ctx_lift(v->darts))));
  Theorem closed=apply(fact(s,"orbit-closed",a.space,x,g),a.closed);
  closed=rewrite(closed,fol_object_congruence(named,term(require_closed_under(s),b,ctx_lift(v->face))));
  Theorem live=logic_and_left(fol_rewrite(intersects,disk_membership(v,x)));
  Theorem self=move_set(x,apply(fact(s,"orbit-self",a.space,x,g),live),named);
  Theorem join=set_intersection_membership(x,orbit,v->region);
  Theorem anchored=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(self,intersects),get_thm(join)->f),join);

  Symbol p=set_subset_witness(inside,v->darts),local=both(g,set_in(p,inside));
  Theorem pin=fol_rewrite(logic_and_right(logic_assume(local)),set_intersection_membership(p,orbit,v->region));
  Theorem bounded=disk_bounded_member(p,orbit,v->darts,support,logic_and_left(pin));
  Theorem subset=set_subset_intro(inside,v->darts,logic_curry(bounded));
  Theorem propagation=disk_face_safe_set(v,orbit,inside,closed,disjoint);
  Theorem least=apply(fact(s,"orbit-least",a.space,pair(x,inside),g),
    bool_implications_conjoin(subset,bool_implications_conjoin(anchored,propagation)));
  least=rewrite(least,fol_object_congruence(named,set_subset(b,ctx_lift(inside))));

  Symbol z=set_subset_witness(orbit,region),h=both(g,set_in(z,orbit));
  Theorem zIn=logic_and_right(logic_assume(h));
  Theorem member=disk_bounded_member(z,orbit,inside,least,zIn);
  Theorem parts=fol_rewrite(member,set_intersection_membership(z,orbit,v->region));
  Theorem away=set_disjoint_member(orbit,v->rim,z,logic_weaken(h,disjoint),zIn);
  Theorem definition=opened(op,v->m,v->r);
  ThmBody select=view(get_thm(definition)->f,require_select(s));
  Theorem change=proof_congruence(sets.In,proof_refl(z),definition);
  Theorem test=set_select_membership(z,select.x,select.y);
  Theorem evaluated=proof_congruence(boolean.And,proof_refl(set_in(z,select.x)),fol_evaluate(z,select.y));
  Theorem form=proof_trans(proof_trans(change,test),evaluated);
  Theorem finish=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(logic_and_right(parts),away),get_thm(form)->f),form);
  return set_subset_intro(orbit,region,logic_curry(finish));
}

static Theorem snip_disk_face(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool segment=!strcmp(name,"map-disk-face-segment-contained");
  bool safe=!strcmp(name,"map-disk-face-disjoint-contained");
  if(segment){
    const char *const laws[]={"map-disk-face-advance","map-disk-contour-segment","map-disk-seed"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    const char *const lists[]={"list-simple-path-closed-range","to-list-valid","list-length-valid"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  }else if(safe){
    const char *const laws[]={"map-disk-face-advance","map-permutations","permutation-closed-carrier",
      "orbit-subset","orbit-self","orbit-closed","orbit-least"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  }else{
    (void)four_color_finitary_fact(s,"map-closed-carrier",X,Y);
    (void)four_color_finitary_fact(s,"map-disk-step",X,Y);
  }
  FolOperator ops[]={{require_map_disk_node_region(s),0,2},{require_map_disk_link(s),0,2},{require_map_clink(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_closed_under(s),0,2},{require_map_closed(s),0,2},{require_select(s),2,2},
    {require_finite_orbit_path(s),0,2},{require_map_face_orbit(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_natural_successor(s),0,1},{require_is_list(s),0,1},{require_inverse(s),0,1},
    {require_injective_function(s),0,1},{require_list_last_or(s),0,2},{require_list_path(s),2,2},
    {require_finite_orbit(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_intersection(s),0,2},
    {require_permutation_on(s),0,2},{require_finite(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x);
  Theorem result;
  if(segment)result=disk_face_segment_contained(&v,given,rule.y);
  else if(safe)result=disk_face_disjoint(&v,given);
  else result=disk_face_advance(&v,given);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
