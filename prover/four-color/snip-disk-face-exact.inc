typedef struct {
  const DiskRegion *v;
  SnipFaceSpace ambient,disk;
  Symbol root,parent,fiber,area;
  Theorem guard,rootIn,carrier,upper,inside;
} SnipDiskFace;

static Theorem disk_face_hit(const SnipDiskFace *c,Symbol x,Symbol y,Theorem in,Theorem rim,Theorem parent){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x;
  Theorem core=logic_weaken(g,c->guard),tail=logic_and_right(core);
  Theorem args=bool_implications_conjoin(in,bool_implications_conjoin(rim,parent));
  Theorem input=bool_implications_conjoin(logic_and_left(core),
    bool_implications_conjoin(logic_and_left(tail),bool_implications_conjoin(logic_and_right(tail),args)));
  return apply(fact(s,"map-snip-disk-face-ring-hit",v->data,pair(x,y),g),input);
}

static Theorem disk_face_ring_reverse(const SnipDiskFace *c,Symbol z,Theorem zIn,Theorem ambientZ,Theorem some){
  const DiskRegion *v=c->v,*disk=c->disk.v;DefinitionState *s=v->s;
  Symbol g=get_thm(some)->x,root=c->root,y=fol_witness(get_thm(some)->y,true);
  Symbol raw=term(c->ambient.orbit,c->ambient.space,root),orbit=require_map_face_orbit(s);
  Theorem hit=fol_exists_eliminate(some),parentY=logic_and_left(hit),rim=logic_and_right(hit);
  Theorem oldZ=move_set(z,ambientZ,exact(g,snip_face_view(&c->ambient,root)));
  oldZ=fol_align_conclusion(oldZ,set_in(z,raw));
  Theorem oldEq=snip_face_same(&c->ambient,root,z,oldZ);
  Theorem parent=chain(chain(exact(g,snip_face_view(&c->ambient,root)),oldEq),exact(g,proof_symm(snip_face_view(&c->ambient,z))));
  Theorem nextY=move_set(y,parentY,parent);
  Theorem first=disk_face_hit(c,root,y,logic_weaken(g,c->rootIn),rim,parentY);
  Theorem second=disk_face_hit(c,z,y,zIn,rim,nextY);
  Theorem orig=move_set(y,first,exact(g,snip_face_view(&c->disk,root)));
  Theorem other=move_set(y,second,exact(g,snip_face_view(&c->disk,z)));
  Theorem bothR=snip_face_same(&c->disk,root,y,orig),bothZ=snip_face_same(&c->disk,z,y,other);
  Theorem same=chain(bothZ,logic_eq_symmetry(bothR));
  Theorem zD=move_set(z,zIn,logic_eq_symmetry(logic_weaken(g,c->carrier)));
  Theorem self=apply(fact(s,"orbit-self",c->disk.space,z,g),zD);
  Theorem result=move_set(z,self,chain(same,exact(g,proof_symm(snip_face_view(&c->disk,root)))));
  return fol_align_conclusion(result,set_in(z,term(orbit,disk->m,root)));
}

static Theorem disk_face_no_ring_closed(const SnipDiskFace *c,Theorem disjoint){
  const DiskRegion *v=c->v,*disk=c->disk.v;DefinitionState *s=v->s;
  Symbol g=get_thm(disjoint)->x,op=require_closed_under(s),b=context.Bvar0;
  Theorem def=opened(op,c->fiber,v->face);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=logic_and_right(logic_assume(h));
  Theorem old=disk_bounded_member(x,c->fiber,c->parent,c->upper,in);
  Theorem away=set_disjoint_member(c->parent,v->rim,x,logic_weaken(h,disjoint),old);
  Theorem inside=disk_bounded_member(x,c->fiber,v->region,c->inside,in);
  Theorem core=logic_weaken(h,c->guard),tail=logic_and_right(core);
  Theorem args=bool_implications_conjoin(logic_and_left(core),bool_implications_conjoin(logic_and_left(tail),
    bool_implications_conjoin(logic_and_right(tail),inside)));
  Theorem law=apply(fact(s,"map-snip-disk-face-transport",v->data,x,h),args);
  Theorem same=apply(logic_and_right(law),away);
  Theorem close=apply(fact(s,"orbit-closed",c->disk.space,c->root,h),logic_weaken(h,c->disk.closed));
  Theorem back=exact(h,proof_symm(snip_face_view(&c->disk,c->root)));
  Theorem closed=rewrite(close,fol_object_congruence(back,term(op,b,ctx_lift(disk->face))));
  Theorem obtained=snip_closed_value(v,c->fiber,disk->face,x,closed,in);
  Theorem result=move_point(c->fiber,obtained,same);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y))),def);
}

static Theorem disk_face_no_ring_reverse(const SnipDiskFace *c,Symbol z,Theorem member,Theorem absent){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(absent)->x,b=context.Bvar0,root=c->root;
  Theorem disjoint=contact_disjoint(c->parent,v->rim,absent);
  Theorem closed=disk_face_no_ring_closed(c,disjoint);
  Theorem self=apply(fact(s,"orbit-self",c->disk.space,root,g),move_set(root,logic_weaken(g,c->rootIn),
    logic_eq_symmetry(logic_weaken(g,c->carrier))));
  Theorem seed=move_set(root,self,exact(g,proof_symm(snip_face_view(&c->disk,root))));
  Theorem up=cut_subset_chain(c->fiber,v->region,v->darts,logic_weaken(g,c->inside),disk_region_subset(v,g));
  Theorem least=apply(fact(s,"orbit-least",c->ambient.space,pair(root,c->fiber),g),
    bool_implications_conjoin(up,bool_implications_conjoin(seed,closed)));
  Theorem parent=rewrite(least,fol_object_congruence(exact(g,proof_symm(snip_face_view(&c->ambient,root))),
    set_subset(b,ctx_lift(c->fiber))));
  return disk_bounded_member(z,c->parent,c->fiber,parent,member);
}

static Theorem disk_face_common_reverse(const SnipDiskFace *c){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(c->guard)->x,b=context.Bvar0,z=set_subset_witness(c->area,c->fiber),h=both(g,set_in(z,c->area));
  Symbol meet=quant_exists_and(set_in(b,ctx_lift(c->parent)),set_in(b,ctx_lift(v->rim)));
  Symbol yes=both(h,meet),no=both(h,neg(meet));
  Theorem in=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,c->parent,v->region));
  Theorem first=disk_face_ring_reverse(c,z,logic_weaken(yes,logic_and_right(in)),logic_weaken(yes,logic_and_left(in)),
    logic_and_right(logic_assume(yes)));
  Theorem second=disk_face_no_ring_reverse(c,z,logic_weaken(no,logic_and_left(in)),logic_and_right(logic_assume(no)));
  Theorem cases=logic_or_cases(truth(h,proof_symm(bool_or_complement(meet))),first,second);
  return set_subset_intro(c->area,c->fiber,logic_curry(cases));
}

static Theorem disk_face_common_forward(const SnipDiskFace *c){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(c->guard)->x,z=set_subset_witness(c->fiber,c->area),h=both(g,set_in(z,c->fiber));
  Theorem in=logic_and_right(logic_assume(h));
  Theorem a=disk_bounded_member(z,c->fiber,c->parent,c->upper,in);
  Theorem n=disk_bounded_member(z,c->fiber,v->region,c->inside,in);
  Theorem rule=set_intersection_membership(z,c->parent,v->region);
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(a,n),rule);
  return set_subset_intro(c->fiber,c->area,logic_curry(result));
}

static Theorem cut_disk_face_exact(const DiskRegion *v,Symbol x,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,map=term(require_map_snip_disk(s),v->m,v->r),op=require_map_face_orbit(s);
  Symbol old=term(op,v->m,x),side=term(op,map,x);
  Theorem more=logic_and_right(given),tail=logic_and_right(more);
  Theorem guard=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(more),logic_and_left(tail)));
  Theorem state=apply(fact(s,"map-snip-disk-valid",v->data,Y,g),guard),carrier=logic_and_left(logic_and_right(state));
  DiskRegion disk=disk_region(s,map,v->r);
  SnipFaceSpace parent=snip_face_space(v,g),small=snip_face_space(&disk,g);
  Theorem below=fact(s,"orbit-subset",small.space,x,g);
  Theorem named=fol_object_congruence(exact(g,proof_symm(snip_face_view(&small,x))),set_subset(b,ctx_lift(disk.darts)));
  Theorem inside=rewrite(rewrite(below,named),fol_object_congruence(carrier,set_subset(ctx_lift(side),b)));
  Theorem upper=apply(fact(s,"map-snip-disk-face-orbit",v->data,x,g),given);
  SnipDiskFace c={.v=v,.ambient=parent,.disk=small,.root=x,.parent=old,.fiber=side,.area=set_intersect2(old,v->region),
    .guard=guard,.rootIn=logic_and_right(tail),.carrier=carrier,.upper=upper,.inside=inside};
  Theorem forward=disk_face_common_forward(&c),reverse=disk_face_common_reverse(&c);
  return fol_rewrite(bool_implications_conjoin(forward,reverse),set_extensionality(c.fiber,c.area));
}

static Theorem snip_disk_face_exact_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"map-snip-disk-valid","map-snip-disk-face-orbit","map-snip-disk-face-ring-hit","map-snip-disk-face-transport",
    "map-permutations","permutation-closed-carrier","orbit-equal","orbit-self","orbit-closed","orbit-subset","orbit-least"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_disk_node_region(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_function_image(s),0,1},{require_intersection(s),0,2},
    {require_closed_under(s),0,2},{require_select(s),2,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(cut_disk_face_exact(&v,Y,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
