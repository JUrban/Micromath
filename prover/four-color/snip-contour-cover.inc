typedef struct {
  const DiskRegion *v;
  Symbol cycle,ringStep,area,w,n;
  Theorem valid,simple,closed,ringClosed,ringRows;
} ContourCover;

static Theorem contour_ring_closure(const ContourCover *c){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(c->simple)->x,closed=require_closed_under(s);
  Theorem definition=opened(closed,c->area,c->ringStep);
  Symbol all=get_thm(definition)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),y=term(v->at,c->ringStep,x),i;
  Theorem member=logic_and_right(logic_assume(h));
  Theorem parts=fol_rewrite(fol_align_conclusion(member,set_in(x,c->area)),set_intersection_membership(x,v->rim,c->cycle));
  Theorem found=list_range_witness(s,v->r,x,logic_and_left(parts),&i);
  Theorem len=logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,h));
  Theorem index=move_set(i,logic_and_left(found),len);
  Theorem known=move_point(c->cycle,logic_and_right(parts),logic_and_right(found));
  Theorem details=bool_implications_conjoin(index,bool_implications_conjoin(logic_weaken(h,c->closed),known));
  Theorem premise=bool_implications_conjoin(logic_weaken(h,c->valid),bool_implications_conjoin(logic_weaken(h,c->simple),details));
  Theorem along=apply(fact(s,"map-disk-contour-ring-forward",v->data,pair(c->cycle,i),h),premise);
  Theorem rule=apply(fol_all_eliminate(logic_weaken(h,c->ringRows),i),index);
  Theorem equal=fol_object_congruence(logic_and_right(found),term(v->at,ctx_lift(c->ringStep),context.Bvar0));
  Theorem reached=move_point(c->cycle,along,logic_eq_symmetry(chain(equal,rule)));
  Theorem onRing=snip_closed_value(v,v->rim,c->ringStep,x,c->ringClosed,logic_and_left(parts));
  Theorem intersection=set_intersection_membership(y,v->rim,c->cycle);
  Theorem result=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(onRing,reached),
    get_thm(intersection)->f),intersection);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y))),definition);
}

static Theorem contour_intersection_subset(const ContourCover *c,Symbol to,bool second){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(c->simple)->x,x=set_subset_witness(c->area,to),h=both(g,set_in(x,c->area));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(x,v->rim,c->cycle));
  Theorem member=second?logic_and_right(parts):logic_and_left(parts);
  return set_subset_intro(c->area,to,logic_curry(member));
}

static Theorem contour_rim_cover(const ContourCover *c,Theorem seed,Symbol i,Theorem index){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(seed)->x,next=unary(require_natural_successor(s),i),j=ite(eq_value(next,c->n),boolean.False,next);
  Symbol y=term(v->at,c->w,j);
  Theorem detail=bool_implications_conjoin(index,bool_implications_conjoin(c->closed,seed));
  Theorem input=bool_implications_conjoin(c->valid,bool_implications_conjoin(c->simple,detail));
  Theorem anchor=apply(fact(s,"map-disk-contour-seed-forward",v->data,pair(c->cycle,i),g),input);
  Theorem bound=apply(list(s,"list-cyclic-index",c->w,i,g),index);
  Theorem rim=list_index_range(s,c->w,j,list(s,"to-list-valid",v->r,Y,g),bound);
  Theorem membership=set_intersection_membership(y,v->rim,c->cycle);
  Theorem at=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(rim,anchor),get_thm(membership)->f),membership);

  Theorem first=contour_intersection_subset(c,v->rim,false),second=contour_intersection_subset(c,c->cycle,true);
  Theorem close=contour_ring_closure(c);
  Symbol space=pair(v->rim,c->ringStep),o=term(require_finite_orbit(s),space,y);
  Theorem total=apply(fact(s,"map-rlink-ring-successor-orbit",v->data,y,g),bool_implications_conjoin(c->simple,rim));
  Theorem below=apply(fact(s,"orbit-least",space,pair(y,c->area),g),bool_implications_conjoin(first,bool_implications_conjoin(at,close)));
  Theorem out=apply(truth(g,set_subset_transitive(o,c->area,c->cycle)),bool_implications_conjoin(below,second));
  return rewrite(out,fol_object_congruence(total,set_subset(context.Bvar0,ctx_lift(c->cycle))));
}

static Theorem contour_cover(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-disk-contour-values","map-disk-contour-ring-forward","map-disk-contour-seed-forward",
    "map-rlink-ring-successor","map-rlink-ring-successor-orbit","orbit-closed","orbit-self","orbit-subset","orbit-least",
    "permutation-closed-carrier","map-closed-carrier","map-node-inverse-normalized"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"list-length-normalized","to-list-valid","list-cyclic-index","list-length-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_map_disk_contour(s),0,2},{require_map_disk_contour_step(s),0,2},
    {require_finite_orbit(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_map_node(s),0,1},{require_map_face(s),0,1},{require_inverse(s),0,1},{require_graph_apply(s),0,2},
    {require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},{require_ring_cyclic_successor(s),0,1},
    {require_closed_under(s),0,2},{require_map_closed(s),0,2},{require_permutation_on(s),0,2},
    {require_is_finite_map(s),0,1},{require_natural_successor(s),0,1},{require_is_list(s),0,1},
    {require_injective_function(s),0,1},{require_intersection(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Symbol g=rule.x,w=unary(v.normal,v.r),n=unary(v.len,w),step=term(require_map_disk_contour_step(s),v.m,v.r);
  Symbol cycle=term(require_map_disk_contour(s),v.data,Y),root=term(v.at,v.inverse,Y),space=pair(v.darts,step);
  Symbol b=context.Bvar0,ringStep=unary(require_ring_cyclic_successor(s),v.r),i;
  Theorem given=logic_assume(g),tail=logic_and_right(given);
  Theorem valid=logic_and_left(given),simple=logic_and_left(tail),rim=logic_and_right(tail);
  Theorem bound=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v.m,v.r));
  Theorem onDarts=disk_bounded_member(Y,v.rim,v.darts,logic_and_left(bound),rim);
  Theorem closure=logic_and_left(apply(fact(s,"map-disk-contour-values",v.data,Y,g),valid));
  Theorem circleShape=opened(require_map_disk_contour(s),v.data,Y);
  circleShape=proof_trans(circleShape,fol_equal(get_thm(circleShape)->f,term(require_finite_orbit(s),space,root)));
  Theorem normalize=exact(g,proof_symm(circleShape));
  Theorem closed=apply(fact(s,"orbit-closed",space,root,g),closure);
  closed=rewrite(closed,fol_object_congruence(normalize,term(require_closed_under(s),b,ctx_lift(step))));
  Theorem subset=fact(s,"orbit-subset",space,root,g);
  subset=rewrite(subset,fol_object_congruence(normalize,set_subset(b,ctx_lift(v.darts))));
  Theorem rootLive=disk_inverse_bound(&v,Y,valid,onDarts);
  Theorem seed=apply(fact(s,"orbit-self",space,root,g),rootLive);
  seed=move_set(root,seed,normalize);

  Theorem ring=apply(fact(s,"map-rlink-ring-successor",v.data,Y,g),simple);
  Theorem ringInfo=logic_and_right(ring);
  Theorem ringClosed=apply(fact(s,"permutation-closed-carrier",v.rim,ringStep,g),logic_and_left(ringInfo));
  ContourCover c={&v,cycle,ringStep,set_intersect2(v.rim,cycle),w,n,valid,simple,closed,ringClosed,logic_and_right(ringInfo)};
  Theorem start=list_range_witness(s,v.r,Y,rim,&i);
  Theorem in=move_set(i,logic_and_left(start),logic_eq_symmetry(list(s,"list-length-normalized",v.r,Y,g)));
  Theorem newSeed=move_point(cycle,seed,fol_object_congruence(logic_and_right(start),term(v.at,ctx_lift(v.inverse),b)));
  Theorem cover=contour_rim_cover(&c,newSeed,i,in);
  Theorem result=fol_align_conclusion(bool_implications_conjoin(subset,bool_implications_conjoin(closed,cover)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
