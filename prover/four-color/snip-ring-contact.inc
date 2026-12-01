typedef struct {
  const DiskRegion *v;
  SnipFaceSpace face;
  ContourExterior exterior;
  Symbol x,edge,after,z,y,root,range,orbit,pathData;
  Theorem valid,simple,xDisk,xOff,xLive,zRim,zLive,edgeLive,afterLive,edgeToAfter;
  Theorem segment,segmentTouch,segmentDisk,orbitBound,insideInterval,afterFace,rootFace;
} RingContact;

static Theorem disk_edge_member(const DiskRegion *v,Symbol x){
  DefinitionState *s=v->s;
  Theorem def=opened(require_map_disk_edge_interior(s),v->m,v->r);
  ThmBody select=view(get_thm(def)->f,require_select(s));
  Theorem shape=proof_congruence(sets.In,proof_refl(x),def);
  Theorem set=set_select_membership(x,select.x,select.y);
  Theorem test=proof_congruence(boolean.And,proof_refl(set_in(x,select.x)),fol_evaluate(x,select.y));
  return proof_trans(proof_trans(shape,set),test);
}

static Theorem contact_safe(const RingContact *c,Theorem hit){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(hit)->x,test=set_in(c->edge,v->rim),h=both(g,test);
  Theorem member=logic_and_left(hit);
  Theorem data=bool_implications_conjoin(logic_weaken(h,member),logic_and_right(logic_assume(h)));
  Theorem reaches=apply(fol_all_eliminate(logic_weaken(h,c->segmentTouch),c->edge),data);
  Theorem away=interval_nonmembership(test,reaches,logic_weaken(h,logic_and_right(hit)));
  Theorem disk=disk_bounded_member(c->edge,c->range,v->region,c->segmentDisk,member);
  Theorem def=disk_edge_member(v,c->edge);
  return fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(disk,away),get_thm(def)->f),def);
}

static Theorem contact_distinct_roots(const RingContact *c,Symbol g){
  const DiskRegion *v=c->v;
  Symbol test=eq_value(c->after,c->root),h=both(g,test),b=context.Bvar0;
  Theorem pivot=logic_and_right(logic_assume(h));
  Theorem x=disk_inverse_return(v,c->x,c->valid,logic_weaken(h,c->xLive));
  Theorem z=disk_inverse_return(v,c->z,c->valid,logic_weaken(h,c->zLive));
  Theorem image=fol_object_congruence(pivot,term(v->at,ctx_lift(v->node),b));
  Theorem same=chain(chain(logic_eq_symmetry(x),image),z);
  Theorem atRim=move_point(v->rim,logic_weaken(h,c->zRim),logic_eq_symmetry(same));
  return interval_nonmembership(test,atRim,logic_weaken(h,c->xOff));
}

static Theorem contact_outside_segment(const RingContact *c,Theorem notSafe,Theorem distinct){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(notSafe)->x,test=set_in(c->after,c->range),h=both(g,test),b=context.Bvar0;
  Theorem eq=logic_eq_symmetry(logic_weaken(h,c->edgeToAfter));
  Theorem in=move_point(c->range,logic_and_right(logic_assume(h)),eq);
  Theorem off=fol_object_congruence(eq,neg(eq_value(b,ctx_lift(c->root))));
  off=rewrite(logic_weaken(h,distinct),off);
  Theorem row=bool_implications_conjoin(logic_weaken(h,c->edgeLive),bool_implications_conjoin(in,off));
  Theorem input=bool_implications_conjoin(logic_weaken(h,c->face.permutation),bool_implications_conjoin(
    logic_weaken(h,c->orbitBound),bool_implications_conjoin(logic_weaken(h,c->segment),row)));
  Theorem back=apply(fact(s,"orbit-simple-path-backward",c->face.space,
    pair(c->orbit,pair(c->pathData,c->edge)),h),input);
  return interval_nonmembership(test,back,logic_weaken(h,notSafe));
}

static Theorem contact_off_contour(const RingContact *c,Theorem outside){
  Symbol g=get_thm(outside)->x,test=set_in(c->after,c->exterior.contour),h=both(g,test);
  Symbol meet=set_intersect2(c->exterior.contour,c->orbit);
  Theorem set=set_intersection_membership(c->after,c->exterior.contour,c->orbit);
  Theorem input=bool_implications_conjoin(logic_and_right(logic_assume(h)),logic_weaken(h,c->afterFace));
  Theorem part=fol_rewrite_reverse(fol_align_conclusion(input,get_thm(set)->f),set);
  Theorem there=disk_bounded_member(c->after,meet,c->range,c->insideInterval,part);
  return interval_nonmembership(test,there,logic_weaken(h,outside));
}

static Theorem contact_exterior_start(const RingContact *c,Theorem off){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(off)->x,C=c->exterior.contour,ext=c->exterior.reached;
  Symbol together=set_union2(C,ext);
  Theorem guards=bool_implications_conjoin(logic_weaken(g,c->valid),
    bool_implications_conjoin(logic_weaken(g,c->simple),logic_weaken(g,c->zRim)));
  Theorem cover=apply(fact(s,"map-disk-contour-node-exit",v->data,c->z,g),guards);
  Theorem xIn=disk_bounded_member(c->x,v->region,together,cover,logic_weaken(g,c->xDisk));
  Theorem choices=fol_rewrite(xIn,set_union2_membership(c->x,C,ext));
  Symbol on=both(g,set_in(c->x,C)),ex=both(g,set_in(c->x,ext));
  Theorem outside=snip_difference_member(c->after,v->darts,C,logic_weaken(g,c->afterLive),off);
  Theorem back=disk_inverse_return(v,c->x,c->valid,logic_weaken(g,c->xLive));
  Theorem xOn=logic_and_right(logic_assume(on));
  Theorem node=move_point(C,xOn,logic_eq_symmetry(logic_weaken(on,back)));
  Theorem seed=apply(fact(s,"map-contour-exterior-seed",pair(v->m,C),c->after,on),
    bool_implications_conjoin(logic_weaken(on,outside),node));
  Theorem def=opened(require_map_clink(s),v->m,pair(c->x,c->after));
  ThmBody ways=view(get_thm(def)->f,boolean.Or);
  Theorem first=logic_or_intro(fol_align_conclusion(logic_weaken(ex,back),ways.x),ways.y,false);
  Theorem link=fol_rewrite_reverse(first,def);
  Theorem walk=apply(fact(s,"map-contour-exterior-step",pair(v->m,C),pair(c->x,c->after),ex),
    bool_implications_conjoin(logic_and_right(logic_assume(ex)),bool_implications_conjoin(logic_weaken(ex,outside),link)));
  return logic_or_cases(choices,seed,walk);
}

static Theorem contact_return_support(const RingContact *c,Symbol range,Theorem face,Theorem approach){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(approach)->x,C=c->exterior.contour,A=c->exterior.area;
  Symbol stop=set_singleton(c->root),allowed=set_union2(A,stop),complement=set_difference(v->darts,c->range);
  Symbol before=set_union2(complement,stop),x=set_subset_witness(range,allowed);
  Symbol h=both(g,set_in(x,range)),left=both(h,set_in(x,complement)),right=both(h,set_in(x,stop));
  Theorem in=logic_and_right(logic_assume(h));
  Theorem maybe=disk_bounded_member(x,range,before,approach,in);
  Theorem choices=fol_rewrite(maybe,set_union2_membership(x,complement,stop));
  Theorem endpoint=snip_join_member(x,A,stop,logic_and_right(logic_assume(right)),true);
  Theorem outside=fol_rewrite(logic_and_right(logic_assume(left)),set_difference_membership(x,v->darts,c->range));
  Theorem inFace=disk_bounded_member(x,range,c->orbit,face,logic_weaken(left,in));
  Symbol test=set_in(x,C),j=both(left,test),meet=set_intersect2(C,c->orbit);
  Theorem inBoth=bool_implications_conjoin(logic_and_right(logic_assume(j)),logic_weaken(j,inFace));
  Theorem intersection=set_intersection_membership(x,C,c->orbit);
  inBoth=fol_rewrite_reverse(fol_align_conclusion(inBoth,get_thm(intersection)->f),intersection);
  Theorem bad=disk_bounded_member(x,meet,c->range,c->insideInterval,inBoth);
  Theorem absent=interval_nonmembership(test,bad,logic_weaken(j,logic_and_right(outside)));
  Theorem at=snip_difference_member(x,v->darts,C,logic_and_left(outside),absent);
  Theorem onward=snip_join_member(x,A,stop,at,false);
  return set_subset_intro(range,allowed,logic_curry(logic_or_cases(choices,onward,endpoint)));
}

static Theorem contact_return(const RingContact *c,Theorem notSafe){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(notSafe)->x,b=context.Bvar0,path=require_finite_orbit_path(s);
  Theorem distinct=contact_distinct_roots(c,g);
  Theorem away=contact_outside_segment(c,notSafe,distinct);
  Theorem off=contact_off_contour(c,away);
  Theorem entry=contact_exterior_start(c,off);

  Theorem def=snip_face_view(&c->face,c->y);
  Theorem endFace=fol_rewrite(logic_weaken(g,c->afterFace),proof_congruence(sets.In,proof_refl(c->after),def));
  Theorem orbit=snip_face_same(&c->face,c->y,c->after,endFace);
  Theorem viewFace=chain(exact(g,def),orbit);
  Theorem in=move_set(c->root,logic_weaken(g,c->rootFace),viewFace);
  Theorem given=bool_implications_conjoin(logic_weaken(g,c->face.closed),bool_implications_conjoin(logic_weaken(g,c->afterLive),in));
  Theorem some=apply(fact(s,"orbit-simple-path-in-orbit",c->face.space,pair(c->after,c->root),g),given);
  Symbol q=fol_witness(get_thm(some)->y,true),data=pair(c->after,pair(c->root,q));
  Symbol range=unary(v->image,unary(v->normal,q));
  Theorem found=logic_and_left(fol_exists_eliminate(some));
  Symbol adjust=term(path,pair(b,ctx_lift(v->face)),ctx_lift(data));
  Theorem route=rewrite(found,fol_object_congruence(logic_eq_symmetry(viewFace),adjust));
  SimpleWord word=simple_read(path,route);
  Theorem approachInput=bool_implications_conjoin(logic_weaken(g,c->face.permutation),bool_implications_conjoin(
    logic_weaken(g,c->orbitBound),bool_implications_conjoin(logic_weaken(g,c->segment),bool_implications_conjoin(route,away))));
  Symbol request=pair(c->orbit,pair(c->pathData,pair(c->after,q)));
  Theorem before=apply(fact(s,"orbit-simple-path-approach",c->face.space,request,g),approachInput);
  Theorem permitted=contact_return_support(c,range,word.cover,before);
  Theorem endDifferent=fol_rewrite(distinct,proof_diagonal_congruence(boolean.Not,eq_symmetric_values(c->after,c->root)));
  Theorem exterior=bool_implications_conjoin(entry,endDifferent);
  Theorem body=bool_implications_conjoin(route,bool_implications_conjoin(permitted,exterior));
  return apply(fact(s,"map-contour-exterior-face-return",pair(v->m,c->exterior.contour),pair(c->orbit,data),g),body);
}

static Theorem disk_ring_contact(const DiskRegion *v,Theorem given,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,x=p0(Y),i=p1(Y),w=unary(v->normal,v->r),n=unary(v->len,w);
  Symbol next=unary(require_natural_successor(s),i),j=ite(eq_value(next,n),boolean.False,next);
  Symbol z=term(v->at,w,i),y=term(v->at,w,j),edge=term(v->at,v->edge,x),after=term(v->at,v->inverse,x);
  Symbol root=term(v->at,v->inverse,z),C=term(require_map_disk_contour(s),v->data,z);
  Symbol faceOrbit=term(require_map_face_orbit(s),v->m,y),path=require_finite_orbit_path(s),b=context.Bvar0;
  SnipFaceSpace face=snip_face_space(v,g);
  Theorem valid=logic_and_left(given),rest=logic_and_right(given),simple=logic_and_left(rest);
  Theorem properties=logic_and_right(rest),position=logic_and_right(properties),index=logic_and_left(position);
  Theorem edgeDefinition=disk_edge_member(v,x);
  Theorem edgeInside=fol_rewrite(fol_align_conclusion(logic_and_left(properties),get_thm(edgeDefinition)->out),edgeDefinition);
  Theorem xDisk=logic_and_left(edgeInside),xOff=logic_and_right(edgeInside);
  Theorem xLive=logic_and_left(fol_rewrite(xDisk,disk_membership(v,x)));
  Theorem liveProof=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
  Theorem zRim=list_index_range(s,w,i,list(s,"to-list-valid",v->r,Y,g),index);
  Theorem zLive=disk_bounded_member(z,v->rim,v->darts,logic_and_left(liveProof),zRim);
  Theorem edgeLive=disk_field_bound(v,0,x,xLive),afterLive=disk_inverse_bound(v,x,valid,xLive);
  Theorem inverse=apply(fact(s,"map-node-inverse-normalized",v->m,x,g),bool_implications_conjoin(valid,xLive));
  Theorem toAfter=logic_eq_symmetry(inverse);

  Theorem hit=logic_and_right(position);
  hit=fol_rewrite(hit,proof_congruence(sets.In,proof_refl(y),snip_face_view(&face,edge)));
  Theorem destination=snip_face_same(&face,edge,y,hit);
  Theorem same=chain(logic_eq_symmetry(snip_face_advance(&face,edge,edgeLive)),destination);
  Theorem nextIn=apply(fact(s,"orbit-self",face.space,term(v->at,v->face,edge),g),disk_field_bound(v,2,edge,edgeLive));
  Theorem onFace=chain(same,exact(g,proof_symm(snip_face_view(&face,y))));
  Theorem afterFace=move_point(faceOrbit,move_set(term(v->at,v->face,edge),nextIn,onFace),toAfter);
  Theorem domain=fact(s,"orbit-subset",face.space,y,g),asNamed=exact(g,proof_symm(snip_face_view(&face,y)));
  Theorem orbitBound=rewrite(domain,fol_object_congruence(asNamed,set_subset(b,ctx_lift(v->darts))));

  Theorem premise=bool_implications_conjoin(valid,bool_implications_conjoin(simple,index));
  Theorem segment=apply(fact(s,"map-disk-face-segment-contained",v->data,i,g),premise);
  Symbol p=fol_witness(get_thm(segment)->y,true),range=unary(v->image,unary(v->normal,p)),data=pair(root,pair(y,p));
  Theorem found=fol_exists_eliminate(segment),seg=logic_and_left(found),suffix=logic_and_right(found);
  SimpleWord piece=simple_read(path,seg);
  Theorem head=interval_head(v,p,root,piece);
  Theorem rootFace=disk_bounded_member(root,range,faceOrbit,piece.cover,head);
  Theorem intervals=bool_implications_conjoin(valid,bool_implications_conjoin(simple,bool_implications_conjoin(index,seg)));
  Theorem part=apply(fact(s,"map-disk-contour-face-interval",v->data,pair(i,p),g),intervals);
  RingContact c={.v=v,.face=face,.exterior=contour_exterior(v,C),.x=x,.edge=edge,.after=after,.z=z,.y=y,.root=root,
    .range=range,.orbit=faceOrbit,.pathData=data,.valid=valid,.simple=simple,.xDisk=xDisk,.xOff=xOff,.xLive=xLive,
    .zRim=zRim,.zLive=zLive,.edgeLive=edgeLive,.afterLive=afterLive,.edgeToAfter=toAfter,
    .segment=seg,.segmentTouch=logic_and_left(suffix),.segmentDisk=logic_and_right(suffix),.orbitBound=orbitBound,
    .insideInterval=part,.afterFace=afterFace,.rootFace=rootFace};
  Symbol test=both(set_in(edge,range),neg(eq_value(edge,y))),yes=both(g,test),no=both(g,neg(test));
  ThmBody sides=view(goal,boolean.Or);
  Theorem inside=fol_align_conclusion(contact_safe(&c,logic_and_right(logic_assume(yes))),sides.x);
  Theorem returns=fol_align_conclusion(contact_return(&c,logic_and_right(logic_assume(no))),sides.y);
  Theorem alternatives=truth(g,proof_symm(bool_or_complement(test)));
  return logic_or_cases(alternatives,logic_or_intro(inside,sides.y,false),logic_or_intro(returns,sides.x,true));
}

static Theorem snip_ring_contact(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-permutations","permutation-closed-carrier","map-closed-carrier","map-node-inverse-normalized",
    "map-rotation-products","orbit-equal","orbit-subset","orbit-self","orbit-closed","orbit-simple-path-in-orbit",
    "orbit-simple-path-backward","orbit-simple-path-approach","map-disk-face-segment-contained","map-disk-contour-face-interval",
    "map-disk-contour-node-exit","map-contour-exterior-seed","map-contour-exterior-step","map-contour-exterior-face-return"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","list-length-valid","list-length-normalized"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},
    {require_map_disk_contour(s),0,2},{require_map_disk_link(s),0,2},{require_map_contour_exterior_reach(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_inverse(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},
    {require_function_image(s),0,1},{require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_map_clink(s),0,2},
    {require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_finite_orbit_path(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},{require_natural_successor(s),0,1},
    {require_is_list(s),0,1},{require_injective_function(s),0,1},{require_list_path(s),2,2},{require_list_last_or(s),0,2},
    {require_permutation_on(s),0,2},{require_finite(s),0,1},{require_intersection(s),0,2},{require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(disk_ring_contact(&v,logic_assume(rule.x),rule.y),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
