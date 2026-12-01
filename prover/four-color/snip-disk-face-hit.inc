typedef struct {
  const DiskRegion *v;
  Symbol face,rawOrbit,word,range,end;
  Theorem guard,inside,closed,touches;
  SimpleWord path;
} SnipDiskFacePath;

static Theorem disk_face_ring_rows(const DiskRegion *v,Symbol w,Symbol x,Symbol y,SnipFaceSpace face,
                                   Theorem simple,Theorem yRim,Theorem yIn,Theorem pathCover){
  DefinitionState *s=v->s;
  Symbol g=get_thm(simple)->x,b=context.Bvar0,range=unary(v->image,unary(v->normal,w));
  Symbol op=require_map_face_orbit(s),space=term(face.orbit,face.space,x);
  Symbol all=quant_all_implies(both(set_in(b,ctx_lift(range)),set_in(b,ctx_lift(v->rim))),eq_value(b,ctx_lift(y)));
  Symbol a=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(a,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem given=logic_and_right(logic_assume(h));
  Theorem point=disk_bounded_member(a,range,space,pathCover,logic_and_left(given));
  Theorem ax=snip_face_same(&face,x,a,point),yx=snip_face_same(&face,x,y,logic_weaken(h,yIn));
  Theorem same=chain(chain(exact(h,snip_face_view(&face,a)),chain(logic_eq_symmetry(ax),yx)),
    exact(h,proof_symm(snip_face_view(&face,y))));
  same=fol_align_conclusion(same,eq_value(term(op,v->m,a),term(op,v->m,y)));
  Theorem more=bool_implications_conjoin(logic_and_right(given),bool_implications_conjoin(logic_weaken(h,yRim),same));
  Theorem proof=apply(fact(s,"map-rlink-ring-face-unique",v->data,pair(a,y),h),
    bool_implications_conjoin(logic_weaken(h,simple),more));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(proof,row.y)));
}

static Theorem disk_face_path_steps(const SnipDiskFacePath *c,Symbol all){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(c->guard)->x,id=fol_witness(all,false),x=p0(id),y=p1(id);
  ThmBody row=view(get_thm(fol_evaluate(id,fol_body(all,false)))->f,boolean.Impl),last=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,last.x);
  Theorem parts=logic_extract(k,row.x),more=logic_and_right(logic_and_right(parts));
  Theorem onPath=logic_and_left(parts),inside=logic_and_left(more),prior=logic_and_right(more);
  FollowContour contour={.v=v,.word=c->word,.end=c->end,.image=c->range,.path=c->path,.touches=c->touches};
  Theorem away=contour_off_ring(&contour,x,onPath,prior);
  Theorem in=disk_bounded_member(x,c->rawOrbit,v->region,c->inside,inside);
  Theorem guard=logic_weaken(k,c->guard),rest=logic_and_right(guard);
  Theorem input=bool_implications_conjoin(logic_and_left(guard),bool_implications_conjoin(logic_and_left(rest),
    bool_implications_conjoin(logic_and_right(rest),in)));
  Theorem transport=apply(fact(s,"map-snip-disk-face-transport",v->data,x,k),input);
  Theorem same=apply(logic_and_right(transport),away);
  Theorem forward=snip_closed_value(v,c->rawOrbit,c->face,x,c->closed,inside);
  Theorem link=fol_align_conclusion(logic_and_right(logic_assume(k)),eq_value(term(v->at,v->face,x),y));
  Theorem there=move_point(c->rawOrbit,forward,chain(same,link));
  return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(there,last.y))));
}

static Theorem disk_face_path_end(const SnipDiskFacePath *c,Theorem start){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(start)->x,b=context.Bvar0,zero=boolean.False,w=c->word;
  Symbol predicate=eq_value(term(v->at,ctx_lift(v->face),p0(b)),p1(b));
  Theorem induction=list(s,"list-simple-path-closed-range",pair(w,c->rawOrbit),predicate,g);
  ThmBody rule=view(view(get_thm(induction)->y,boolean.Impl).x,boolean.And);
  Symbol rows=view(view(rule.y,boolean.And).y,boolean.And).y;
  Theorem head=move_point(c->rawOrbit,start,logic_eq_symmetry(c->path.head));
  Theorem support=bool_implications_conjoin(c->path.unique,bool_implications_conjoin(c->path.path,
    bool_implications_conjoin(head,disk_face_path_steps(c,rows))));
  Theorem cover=apply(induction,support);
  Theorem more=set_member_nonempty(unary(v->len,w),zero,c->path.nonempty);
  Theorem last=apply(list(s,"list-last-or-member",w,zero,g),more);
  Theorem end=move_point(c->range,last,c->path.end);
  return disk_bounded_member(c->end,c->range,c->rawOrbit,cover,end);
}

static Theorem cut_disk_face_ring_hit(const DiskRegion *v,Symbol x,Symbol y,Theorem given){
  DefinitionState *s=v->s;Symbol g=get_thm(given)->x,b=context.Bvar0;
  Symbol disk=term(require_map_snip_disk(s),v->m,v->r),D=unary(require_map_darts(s),disk),F=unary(require_map_face(s),disk);
  Symbol orbit=require_finite_orbit(s),raw=term(orbit,pair(D,F),x);
  Theorem more=logic_and_right(given),tail=logic_and_right(more),args=logic_and_right(tail),other=logic_and_right(args);
  Theorem simple=logic_and_left(tail),xIn=logic_and_left(args),yRim=logic_and_left(other),yIn=logic_and_right(other);
  Theorem base=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(more),simple));
  Theorem map=apply(fact(s,"map-snip-disk-valid",v->data,Y,g),base),carrier=logic_and_left(logic_and_right(map));
  Theorem close=fol_rewrite(fact(s,"map-closed-carrier",disk,Y,g),opened(require_map_closed(s),disk,D));
  Theorem faceClosed=logic_and_right(logic_and_right(close));
  Theorem nodeBound=disk_region_subset(v,g),oldIn=disk_bounded_member(x,v->region,v->darts,nodeBound,xIn);
  SnipFaceSpace ambient=snip_face_space(v,g);
  Theorem yRaw=move_set(y,yIn,exact(g,snip_face_view(&ambient,x)));
  Theorem input=bool_implications_conjoin(ambient.closed,bool_implications_conjoin(oldIn,yRaw));
  Theorem between=apply(fact(s,"orbit-simple-path-in-orbit",ambient.space,pair(x,y),g),input);
  Symbol w=fol_witness(get_thm(between)->y,true),range=unary(v->image,unary(v->normal,w));
  Theorem exists=fol_exists_eliminate(between);
  SimpleWord path=simple_read(require_finite_orbit_path(s),logic_and_left(exists));
  Symbol space=pair(D,F);
  Theorem start=apply(fact(s,"orbit-self",space,x,g),move_set(x,xIn,logic_eq_symmetry(carrier)));
  Theorem closed=apply(fact(s,"orbit-closed",space,x,g),faceClosed);
  Theorem subset=fact(s,"orbit-subset",space,x,g);
  Theorem inside=rewrite(subset,fol_object_congruence(carrier,set_subset(ctx_lift(raw),b)));
  Theorem rows=disk_face_ring_rows(v,w,x,y,ambient,simple,yRim,yRaw,path.cover);
  SnipDiskFacePath c={.v=v,.face=F,.rawOrbit=raw,.word=w,.range=range,.end=y,
    .guard=base,.inside=inside,.closed=closed,.touches=rows,.path=path};
  Theorem arrived=disk_face_path_end(&c,start);
  Symbol named=require_map_face_orbit(s);
  Theorem shape=opened(named,disk,x);
  shape=proof_trans(shape,fol_equal(get_thm(shape)->f,raw));
  return move_set(y,arrived,exact(g,proof_symm(shape)));
}

static Theorem snip_disk_ring_hit_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-disk-valid","map-snip-disk-face-transport","map-closed-carrier","map-permutations",
    "permutation-closed-carrier","orbit-self","orbit-equal","orbit-closed","orbit-subset","orbit-simple-path-in-orbit",
    "map-rlink-ring-face-unique"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"list-simple-path-closed-range","list-last-or-member"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_disk_node_region(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit_path(s),0,2},
    {require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {require_list_path(s),2,2},{require_list_length(s),0,1},{require_list_last_or(s),0,2},{require_is_list(s),0,1},
    {require_injective_function(s),0,1},{require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(cut_disk_face_ring_hit(&v,p0(Y),p1(Y),logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
