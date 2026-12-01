typedef struct {
  const DiskRegion *v;
  Symbol word,area,end,graph,image;
  bool disk;
  SimpleWord path;
  Theorem ambient,touches,next,closed;
} FollowContour;

static Theorem snip_closed_value(const DiskRegion *v,Symbol area,Symbol graph,Symbol x,Theorem closed,Theorem in){
  Theorem def=opened(require_closed_under(v->s),area,graph);
  Theorem rows=fol_rewrite(logic_weaken(get_thm(in)->x,closed),def);
  return apply(fol_all_eliminate(rows,x),in);
}

static Theorem contour_advance(const FollowContour *c,Symbol a,Theorem ambient,Theorem here,Theorem rim,bool onRing){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(here)->x;
  Theorem data=apply(fol_all_eliminate(logic_weaken(g,c->next),a),ambient);
  Theorem value=apply(onRing?logic_and_left(data):logic_and_right(data),rim);
  Theorem in=snip_closed_value(v,c->area,c->graph,a,c->closed,here);
  return move_point(c->area,in,value);
}

static Theorem contour_off_ring(const FollowContour *c,Symbol x,Theorem onPath,Theorem beforeLast){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(beforeLast)->x,test=set_in(x,v->rim),h=both(g,test);
  Theorem row=fol_all_eliminate(logic_weaken(h,c->touches),x);
  Theorem touch=apply(row,bool_implications_conjoin(logic_weaken(h,onPath),logic_and_right(logic_assume(h))));
  Theorem equal=chain(touch,logic_eq_symmetry(logic_weaken(h,c->path.end)));
  Theorem wrong=logic_contradiction(equal,fol_align_conclusion(logic_weaken(h,beforeLast),neg(get_thm(equal)->y)),boolean.False);
  return fol_rewrite(logic_curry(wrong),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem contour_path_step(const FollowContour *c,Symbol all){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(c->path.path)->x,p=fol_witness(all,false),a=p0(p),b=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl),step=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,step.x);
  Theorem inputs=logic_extract(k,row.x),rest=logic_and_right(logic_and_right(inputs));
  Theorem onPath=logic_and_left(inputs),here=logic_and_left(rest),beforeLast=logic_and_right(rest);
  Theorem absent=contour_off_ring(c,a,onPath,beforeLast);
  Theorem next;
  if(c->disk)next=apply(fact(v->s,"map-disk-face-advance",v->data,a,k),bool_implications_conjoin(here,absent));
  else{
    Theorem live=disk_bounded_member(a,c->image,v->darts,c->ambient,onPath);
    next=contour_advance(c,a,live,here,absent,false);
  }
  Theorem link=fol_align_conclusion(logic_and_right(logic_assume(k)),eq_value(term(v->at,v->face,a),b));
  Theorem reached=move_point(c->area,next,link);
  return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(reached,step.y))));
}

static Theorem contour_path_cover(const FollowContour *c,Theorem root){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(root)->x,b=context.Bvar0,z=boolean.False,w=c->word;
  Symbol body=eq_value(term(v->at,ctx_lift(v->face),p0(b)),p1(b)),head=term(v->at,unary(v->normal,w),z);
  Theorem walk=list(s,"list-simple-path-closed-range",pair(w,c->area),body,g);
  ThmBody guard=view(view(get_thm(walk)->y,boolean.Impl).x,boolean.And);
  ThmBody rest=view(view(guard.y,boolean.And).y,boolean.And);
  Theorem start=move_point(c->area,root,logic_eq_symmetry(c->path.head));
  start=fol_align_conclusion(start,set_in(head,c->area));
  Theorem rows=contour_path_step(c,rest.y);
  Theorem input=bool_implications_conjoin(c->path.unique,bool_implications_conjoin(c->path.path,
    bool_implications_conjoin(start,rows)));
  return apply(walk,input);
}

static Theorem contour_end(const FollowContour *c,Theorem root){
  const DiskRegion *v=c->v;
  DefinitionState *s=v->s;
  Symbol g=get_thm(root)->x,z=boolean.False,w=c->word;
  Theorem cover=contour_path_cover(c,root);
  Theorem nonempty=set_member_nonempty(unary(v->len,w),z,c->path.nonempty);
  Theorem last=apply(list(s,"list-last-or-member",w,z,g),nonempty);
  last=move_point(c->image,last,c->path.end);
  return disk_bounded_member(c->end,c->image,c->area,cover,last);
}

static Theorem contour_ring_forward(const DiskRegion *v,Theorem given,bool seed){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,area=p0(Y),i=p1(Y),w=unary(v->normal,v->r),n=unary(v->len,w);
  Symbol next=unary(require_natural_successor(s),i),j=ite(eq_value(next,n),boolean.False,next);
  Symbol z=term(v->at,w,i),y=term(v->at,w,j),K=term(require_map_disk_contour_step(s),v->m,v->r);
  Symbol path=require_finite_orbit_path(s),endOrbit=term(require_map_face_orbit(s),v->m,y);
  Theorem valid=logic_and_left(given),details=logic_and_right(given),simple=logic_and_left(details);
  Theorem position=logic_and_right(details),iIn=logic_and_left(position),rule=logic_and_right(position);
  Theorem segment=apply(fact(s,"map-disk-contour-segment",v->data,i,g),
    bool_implications_conjoin(valid,bool_implications_conjoin(simple,iIn)));
  Symbol q=fol_witness(get_thm(segment)->y,true),image=unary(v->image,unary(v->normal,q));
  Theorem witness=fol_exists_eliminate(segment);
  SimpleWord pathWord=simple_read(path,logic_and_left(witness));
  SnipFaceSpace faces=snip_face_space(v,g);
  Theorem subset=fact(s,"orbit-subset",faces.space,y,g);
  Theorem cast=fol_object_congruence(exact(g,proof_symm(snip_face_view(&faces,y))),set_subset(context.Bvar0,ctx_lift(v->darts)));
  subset=rewrite(subset,cast);
  Theorem cover=apply(truth(g,set_subset_transitive(image,endOrbit,v->darts)),bool_implications_conjoin(pathWord.cover,subset));
  Theorem step=apply(fact(s,"map-disk-contour-values",v->data,Y,g),valid);
  FollowContour c={.v=v,.word=q,.area=area,.end=y,.graph=K,.image=image,.path=pathWord,.ambient=cover,
    .touches=logic_and_right(witness),.next=logic_and_right(step),.closed=logic_and_left(rule)};
  Theorem root=logic_and_right(rule);
  if(!seed){
    Theorem typed=list(s,"to-list-valid",v->r,Y,g);
    Theorem rim=list_index_range(s,w,i,typed,iIn);
    Theorem shape=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
    Theorem ambient=disk_bounded_member(z,v->rim,v->darts,logic_and_left(shape),rim);
    root=contour_advance(&c,z,ambient,root,rim,true);
  }
  return contour_end(&c,root);
}

static Theorem disk_contour_ring_forward(DefinitionState *s,Symbol target,bool seed){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-disk-contour-values","map-disk-contour-segment","map-permutations",
    "permutation-closed-carrier","orbit-subset"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","list-length-valid","list-last-or-member","list-simple-path-closed-range"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_finite_orbit_path(s),0,2},{require_finite_orbit(s),0,2},{require_map_face_orbit(s),0,2},
    {require_map_darts(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_inverse(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_closed_under(s),0,2},{require_permutation_on(s),0,2},{require_finite(s),0,1},
    {require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},{require_natural_successor(s),0,1},
    {require_is_list(s),0,1},{require_list_last_or(s),0,2},{require_list_path(s),2,2},
    {require_injective_function(s),0,1},{require_map_disk_contour_step(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(contour_ring_forward(&v,logic_assume(rule.x),seed),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
