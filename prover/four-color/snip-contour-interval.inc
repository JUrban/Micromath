typedef struct {
  const DiskRegion *v;
  SnipFaceSpace face;
  Symbol k,z,y,witness,range,faceOrbit,outside,allowed,successor,ring;
  Theorem valid,simple,ambient,values,successorAtSeed,seedInSegment,outsideClosed,zRim,yRim,permutation,ringRows,segment;
} FaceInterval;

static Theorem interval_union(const FaceInterval *a,Symbol x,Theorem member,bool right){
  Symbol other=set_in(x,right?a->outside:a->range);
  Theorem rule=set_union2_membership(x,a->outside,a->range);
  return fol_rewrite_reverse(fol_align_conclusion(logic_or_intro(member,other,right),get_thm(rule)->f),rule);
}

static Theorem interval_nonmembership(Symbol test,Theorem on,Theorem off){
  Theorem contradicted=logic_contradiction(on,fol_align_conclusion(off,neg(get_thm(on)->y)),boolean.False);
  return fol_rewrite(logic_curry(contradicted),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem interval_head(const DiskRegion *v,Symbol w,Symbol x,SimpleWord word){
  DefinitionState *s=v->s;
  Symbol g=get_thm(word.head)->x,zero=boolean.False,q=unary(v->normal,w),range=unary(v->image,q);
  Theorem length=logic_eq_symmetry(list(s,"list-length-normalized",w,Y,g));
  Theorem bound=move_set(zero,word.nonempty,length);
  Theorem head=list_index_range(s,q,zero,list(s,"to-list-valid",w,Y,g),bound);
  return fol_align_conclusion(move_point(range,head,word.head),set_in(x,range));
}

static Theorem interval_face_same(const FaceInterval *a,Symbol x,Symbol y,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem at=fol_rewrite(member,proof_congruence(sets.In,proof_refl(y),snip_face_view(&a->face,x)));
  Theorem equal=snip_face_same(&a->face,x,y,at);
  return chain(chain(exact(g,snip_face_view(&a->face,x)),equal),exact(g,proof_symm(snip_face_view(&a->face,y))));
}

static Theorem interval_ring_step(const FaceInterval *a,Symbol x,Theorem live,Theorem rim){
  const DiskRegion *v=a->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(rim)->x,kx=term(v->at,a->k,x),n=unary(v->len,a->ring),i;
  Symbol hits=set_in(kx,a->faceOrbit),on=both(g,hits),off=both(g,neg(hits));
  Theorem inDarts=snip_closed_value(v,v->darts,a->k,x,a->ambient,live);
  Theorem outside=set_difference_membership(kx,v->darts,a->faceOrbit);
  Theorem misses=bool_implications_conjoin(logic_weaken(off,inDarts),logic_and_right(logic_assume(off)));
  Theorem staysOut=interval_union(a,kx,fol_rewrite_reverse(fol_align_conclusion(misses,get_thm(outside)->f),outside),false);

  Theorem found=list_range_witness(s,v->r,x,logic_weaken(on,rim),&i);
  Theorem length=logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,on));
  Theorem bound=move_set(i,logic_and_left(found),length),dart=logic_and_right(found);
  Symbol next=unary(require_natural_successor(s),i),j=ite(eq_value(next,n),boolean.False,next);
  Symbol from=term(v->at,a->ring,i),end=term(v->at,a->ring,j),path=require_finite_orbit_path(s);
  Symbol root=term(v->at,v->inverse,from),orbit=require_map_face_orbit(s),space=term(orbit,v->m,end);
  Theorem piece=apply(fact(s,"map-disk-contour-segment",v->data,i,on),
    bool_implications_conjoin(logic_weaken(on,a->valid),bool_implications_conjoin(logic_weaken(on,a->simple),bound)));
  Symbol w=fol_witness(get_thm(piece)->y,true),range=unary(v->image,unary(v->normal,w));
  SimpleWord pathWord=simple_read(path,logic_and_left(fol_exists_eliminate(piece)));
  Theorem head=interval_head(v,w,root,pathWord);
  Theorem face=disk_bounded_member(root,range,space,pathWord.cover,head);
  Theorem values=apply(fol_all_eliminate(logic_weaken(on,a->values),x),logic_weaken(on,live));
  Theorem step=apply(logic_and_left(values),logic_weaken(on,rim));
  Theorem rootEq=fol_object_congruence(dart,term(v->at,ctx_lift(v->inverse),context.Bvar0));
  Theorem land=move_point(space,face,logic_eq_symmetry(chain(step,rootEq)));
  Theorem first=interval_face_same(a,end,kx,land);
  Theorem other=interval_face_same(a,a->y,kx,logic_and_right(logic_assume(on)));
  Theorem coincide=chain(first,logic_eq_symmetry(other));
  Theorem nextBound=apply(list(s,"list-cyclic-index",a->ring,i,on),bound);
  Theorem endRim=list_index_range(s,a->ring,j,list(s,"to-list-valid",v->r,Y,on),nextBound);
  Theorem endpointData=bool_implications_conjoin(endRim,bool_implications_conjoin(logic_weaken(on,a->yRim),coincide));
  Theorem endEq=apply(fact(s,"map-rlink-ring-face-unique",v->data,pair(end,a->y),on),
    bool_implications_conjoin(logic_weaken(on,a->simple),endpointData));
  Theorem route=apply(fol_all_eliminate(logic_weaken(on,a->ringRows),i),bound);
  Theorem relabel=fol_object_congruence(dart,term(v->at,ctx_lift(a->successor),context.Bvar0));
  Theorem nextEq=chain(chain(chain(relabel,route),endEq),logic_eq_symmetry(logic_weaken(on,a->successorAtSeed)));
  Theorem same=snip_permutation_cancel(s,a->successor,v->rim,x,a->z,a->permutation,
    logic_weaken(on,rim),logic_weaken(on,a->zRim),nextEq);
  Theorem rootCast=fol_object_congruence(same,term(v->at,ctx_lift(v->inverse),context.Bvar0));
  Theorem selected=chain(step,rootCast);
  Theorem staysIn=interval_union(a,kx,move_point(a->range,logic_weaken(on,a->seedInSegment),logic_eq_symmetry(selected)),true);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(hits))),staysIn,staysOut);
}

static Theorem interval_face_step(const FaceInterval *a,Symbol x,Theorem live,Theorem allowed,Theorem offRim){
  const DiskRegion *v=a->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(offRim)->x,fx=term(v->at,v->face,x);
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,a->values),x),live);
  Theorem value=apply(logic_and_right(row),offRim);
  Theorem forms=fol_rewrite(allowed,set_union2_membership(x,a->outside,a->range));
  Symbol leave=both(g,set_in(x,a->outside)),stay=both(g,set_in(x,a->range));
  Theorem first=snip_closed_value(v,a->outside,v->face,x,a->outsideClosed,logic_and_right(logic_assume(leave)));
  Theorem out=interval_union(a,fx,first,false);
  Theorem in=logic_and_right(logic_assume(stay));
  Symbol test=eq_value(x,a->y),h=both(stay,test);
  Theorem rim=move_point(v->rim,logic_weaken(h,a->yRim),logic_eq_symmetry(logic_and_right(logic_assume(h))));
  Theorem before=interval_nonmembership(test,rim,logic_weaken(h,offRim));
  Theorem after=apply(fact(s,"orbit-simple-path-step",pair(a->faceOrbit,v->face),pair(a->witness,x),stay),
    bool_implications_conjoin(logic_weaken(stay,a->segment),bool_implications_conjoin(in,before)));
  Theorem inside=interval_union(a,fx,after,true);
  Theorem result=logic_or_cases(forms,out,inside);
  return move_point(a->allowed,result,logic_eq_symmetry(value));
}

static Theorem interval_closed(const FaceInterval *a,Theorem subset){
  const DiskRegion *v=a->v;
  Symbol g=get_thm(subset)->x;
  Theorem def=opened(require_closed_under(v->s),a->allowed,a->k);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),test=set_in(x,v->rim);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),on=both(h,test),off=both(h,neg(test));
  Theorem member=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,a->allowed));
  Theorem live=disk_bounded_member(x,a->allowed,v->darts,subset,member);
  Theorem left=interval_ring_step(a,x,logic_weaken(on,live),logic_and_right(logic_assume(on)));
  Theorem right=interval_face_step(a,x,logic_weaken(off,live),logic_weaken(off,member),logic_and_right(logic_assume(off)));
  Theorem cases=logic_or_cases(truth(h,proof_symm(bool_or_complement(test))),fol_align_conclusion(left,row.y),fol_align_conclusion(right,row.y));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(cases)),def);
}

static Theorem interval_conclusion(const FaceInterval *a,Symbol cycle,Theorem cover){
  const DiskRegion *v=a->v;
  Symbol g=get_thm(cover)->x,source=set_intersect2(cycle,a->faceOrbit);
  Symbol x=set_subset_witness(source,a->range),h=both(g,set_in(x,source));
  Theorem data=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(x,cycle,a->faceOrbit));
  Theorem in=disk_bounded_member(x,cycle,a->allowed,cover,logic_and_left(data));
  Theorem choices=fol_rewrite(in,set_union2_membership(x,a->outside,a->range));
  Symbol no=both(h,set_in(x,a->outside)),yes=both(h,set_in(x,a->range));
  Theorem off=fol_rewrite(logic_and_right(logic_assume(no)),set_difference_membership(x,v->darts,a->faceOrbit));
  Theorem bad=logic_contradiction(logic_weaken(no,logic_and_right(data)),logic_and_right(off),set_in(x,a->range));
  Theorem result=logic_or_cases(choices,bad,logic_and_right(logic_assume(yes)));
  return set_subset_intro(source,a->range,logic_curry(result));
}

static Theorem contour_interval(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,w=unary(v->normal,v->r),n=unary(v->len,w),i=p0(Y),p=p1(Y);
  Symbol step=unary(require_natural_successor(s),i),j=ite(eq_value(step,n),boolean.False,step);
  Symbol z=term(v->at,w,i),y=term(v->at,w,j),k=term(require_map_disk_contour_step(s),v->m,v->r);
  Symbol root=term(v->at,v->inverse,z),cycle=term(require_map_disk_contour(s),v->data,z),space=pair(v->darts,k);
  Symbol faceOrbit=term(require_map_face_orbit(s),v->m,y),range=unary(v->image,unary(v->normal,p));
  Symbol outside=set_difference(v->darts,faceOrbit),allowed=set_union2(outside,range),data=pair(root,pair(y,p));
  SnipFaceSpace face=snip_face_space(v,g);
  Theorem valid=logic_and_left(given),tail=logic_and_right(given),simple=logic_and_left(tail);
  Theorem payload=logic_and_right(tail),index=logic_and_left(payload),segment=logic_and_right(payload);
  SimpleWord selected=simple_read(require_finite_orbit_path(s),segment);
  Theorem faceBelow=fact(s,"orbit-subset",face.space,y,g);
  Theorem expose=exact(g,proof_symm(snip_face_view(&face,y)));
  faceBelow=rewrite(faceBelow,fol_object_congruence(expose,set_subset(b,ctx_lift(v->darts))));
  Theorem exactClosed=apply(fact(s,"orbit-closed",face.space,y,g),face.closed);
  exactClosed=rewrite(exactClosed,fol_object_congruence(expose,term(require_closed_under(s),b,ctx_lift(v->face))));
  Theorem particles=bool_implications_conjoin(face.finite,bool_implications_conjoin(face.permutation,bool_implications_conjoin(faceBelow,exactClosed)));
  Theorem outsideClosed=apply(fact(s,"permutation-closed-complement",face.space,faceOrbit,g),particles);
  Theorem rangeBelow=apply(truth(g,set_subset_transitive(range,faceOrbit,v->darts)),bool_implications_conjoin(selected.cover,faceBelow));
  Theorem allowedBelow=apply(truth(g,set_union_subset(outside,range,v->darts)),
    bool_implications_conjoin(truth(g,set_difference_subset(v->darts,faceOrbit)),rangeBelow));
  Theorem every=apply(fact(s,"map-disk-contour-values",v->data,Y,g),valid);
  Theorem order=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),simple);
  Theorem props=logic_and_right(order),rows=logic_and_right(props);
  Symbol successor=unary(require_ring_cyclic_successor(s),v->r);
  Theorem yIndex=apply(list(s,"list-cyclic-index",w,i,g),index),typed=list(s,"to-list-valid",v->r,Y,g);
  Theorem yRim=list_index_range(s,w,j,typed,yIndex),zRim=list_index_range(s,w,i,typed,index);
  Theorem initial=interval_head(v,p,root,selected),route=apply(fol_all_eliminate(rows,i),index);
  FaceInterval a={.v=v,.face=face,.k=k,.z=z,.y=y,.witness=data,.range=range,.faceOrbit=faceOrbit,
    .outside=outside,.allowed=allowed,.successor=successor,.ring=w,.valid=valid,.simple=simple,
    .ambient=logic_and_left(every),.values=logic_and_right(every),.successorAtSeed=route,.seedInSegment=initial,
    .outsideClosed=outsideClosed,.zRim=zRim,.yRim=yRim,.permutation=logic_and_left(props),.ringRows=rows,.segment=segment};
  Theorem belongs=interval_union(&a,root,initial,true),closed=interval_closed(&a,allowedBelow);
  Theorem minimal=apply(fact(s,"orbit-least",space,pair(root,allowed),g),
    bool_implications_conjoin(allowedBelow,bool_implications_conjoin(belongs,closed)));
  Theorem unfold=opened(require_map_disk_contour(s),v->data,z);
  Symbol raw=term(require_finite_orbit(s),space,root);
  unfold=proof_trans(unfold,fol_equal(get_thm(unfold)->f,raw));
  Theorem cover=rewrite(minimal,fol_object_congruence(exact(g,proof_symm(unfold)),set_subset(b,ctx_lift(allowed))));
  return interval_conclusion(&a,cycle,cover);
}

static Theorem disk_contour_face_interval(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-disk-contour-values","map-disk-contour-segment","map-rlink-ring-successor",
    "map-rlink-ring-face-unique","map-permutations","permutation-closed-carrier","permutation-closed-complement",
    "orbit-simple-path-step","orbit-equal","orbit-closed","orbit-subset","orbit-least"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"list-length-normalized","to-list-valid","list-cyclic-index","list-length-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_injective_values(X,X,Y);
  FolOperator ops[]={{require_map_disk_contour(s),0,2},{require_map_disk_contour_step(s),0,2},
    {require_finite_orbit(s),0,2},{require_finite_orbit_path(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_map_darts(s),0,1},{require_map_face(s),0,1},{require_map_node(s),0,1},{require_inverse(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_closed_under(s),0,2},{require_permutation_on(s),0,2},{require_finite(s),0,1},{require_is_finite_map(s),0,1},
    {require_natural_successor(s),0,1},{require_ring_cyclic_successor(s),0,1},{require_map_face_orbit(s),0,2},
    {require_is_list(s),0,1},{require_injective_function(s),0,1},{require_list_last_or(s),0,2},{require_list_path(s),2,2},
    {require_select(s),2,2},{require_intersection(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(contour_interval(&v,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
