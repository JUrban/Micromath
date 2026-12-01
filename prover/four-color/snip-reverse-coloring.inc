static Symbol reverse_clamped(const DiskRegion *v,Symbol k,Symbol x){
  return unary(require_to_four_color(v->s),term(v->at,k,x));
}

static Theorem reverse_color_faces(const DiskRegion *v,Symbol k,Symbol a,Symbol b,Theorem coloring,Theorem in,Theorem member){
  Symbol g=get_thm(in)->x;
  Theorem args=bool_implications_conjoin(logic_weaken(g,coloring),bool_implications_conjoin(in,member));
  return apply(fact(v->s,"map-coloring-face-orbit",pair(v->m,k),pair(a,b),g),args);
}

static Theorem reverse_face_step(const DiskRegion *v,Symbol x,Theorem in){
  DefinitionState *s=v->s;Symbol g=get_thm(in)->x,y=term(v->at,v->face,x);
  SnipFaceSpace a=snip_face_space(v,g);
  Symbol orbit=term(a.orbit,a.space,x);
  Theorem self=apply(fact(s,"orbit-self",a.space,x,g),in);
  Theorem closed=apply(fact(s,"orbit-closed",a.space,x,g),a.closed);
  Theorem moved=snip_closed_value(v,orbit,v->face,x,closed,self);
  return move_set(y,moved,exact(g,proof_symm(snip_face_view(&a,x))));
}

static Theorem reverse_color_pull_law(const ReverseSides *c,Symbol x,Symbol y,Theorem xIn,Theorem yIn){
  const DiskRegion *v=c->v;Symbol g=get_thm(xIn)->x;
  Theorem args=bool_implications_conjoin(logic_weaken(g,c->base),bool_implications_conjoin(xIn,yIn));
  return apply(fact(v->s,"map-snip-reverse-face-pull",v->data,pair(x,y),g),args);
}

static Theorem reverse_color_edge_read(const ReverseSides *c,Symbol x,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem inJ=move_set(x,in,logic_weaken(g,c->remCarrier));
  return logic_and_left(apply(fol_all_eliminate(logic_weaken(g,c->remRows),x),inJ));
}

static Theorem reverse_rep_fixed(const ReverseSides *c,Symbol x,Theorem xN){
  const DiskRegion *v=c->v;
  Theorem live=disk_bounded_member(x,v->region,c->rem.darts,c->diskInRem,xN);
  Theorem all=reverse_side_representative(c,x,live);
  return apply(logic_and_left(logic_and_right(all)),xN);
}

static Theorem reverse_edge_representative(const ReverseSides *c,Symbol x,Theorem xN,Theorem xIn){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;Symbol g=get_thm(xN)->x;
  Theorem value=reverse_color_edge_read(c,x,xIn);
  Theorem moved=fol_object_congruence(value,term(c->representative,ctx_lift(v->data),context.Bvar0));
  Theorem input=bool_implications_conjoin(logic_weaken(g,c->base),xN);
  return chain(moved,apply(fact(s,"map-snip-reverse-pull-edge",v->data,x,g),input));
}

static Theorem reverse_extended_read(const ReverseSides *c,Symbol k,Symbol x,Theorem member){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(member)->x,b=context.Bvar0,clamp=require_to_four_color(s);
  Symbol op=require_map_snip_reverse_extend_coloring(s),rep=term(c->representative,v->data,x);
  Symbol k1=term(op,v->data,k),target=reverse_clamped(v,k,rep);
  Theorem def=opened(op,v->data,k),graph=graph_body_value(s,get_thm(def)->f,x,member);
  Theorem entry=exact(g,proof_congruence(v->at,def,proof_refl(x)));
  Theorem value=chain(entry,graph);
  value=fol_align_conclusion(value,eq_value(term(v->at,k1,x),target));
  Theorem applyClamp=fol_object_congruence(value,unary(clamp,b));
  Theorem typed=truth(g,four_color_member(s,term(v->at,k,rep)));
  Theorem fixed=cut_compose(typed,four_color_normalization_identity(clamp,target));
  return chain(applyClamp,fixed);
}

static Theorem reverse_extend_face(const ReverseSides *c,Symbol k,Theorem coloring,Symbol x,Theorem in){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(in)->x,y=term(v->at,c->rem.face,x);
  Symbol a=term(c->representative,v->data,x),b=term(c->representative,v->data,y);
  Theorem yIn=disk_field_bound(&c->rem,2,x,in),member=reverse_face_step(&c->rem,x,in);
  Theorem pull=rewrite(member,reverse_color_pull_law(c,x,y,in,yIn));
  Theorem values=reverse_side_representative(c,x,in);
  Theorem aIn=move_set(a,logic_and_left(logic_and_left(values)),logic_eq_symmetry(logic_weaken(g,c->diskCarrier)));
  Theorem colors=reverse_color_faces(&c->disk,k,a,b,coloring,aIn,pull);
  Theorem first=reverse_extended_read(c,k,y,yIn),second=reverse_extended_read(c,k,x,in);
  return chain(chain(first,colors),logic_eq_symmetry(second));
}

static Theorem reverse_extend_edge_inside(const ReverseSides *c,Symbol k,Theorem coloring,Symbol x,Theorem xN){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(xN)->x,b=context.Bvar0,clamp=require_to_four_color(v->s),y=term(v->at,c->rem.edge,x);
  Symbol edge=term(v->at,c->disk.edge,x);
  Theorem in=disk_bounded_member(x,v->region,c->rem.darts,c->diskInRem,xN);
  Theorem after=disk_field_bound(&c->rem,0,x,in);
  Theorem first=reverse_extended_read(c,k,y,after),second=reverse_extended_read(c,k,x,in);
  Symbol body=unary(clamp,term(v->at,ctx_lift(k),b));
  Theorem newEdge=chain(first,fol_object_congruence(reverse_edge_representative(c,x,xN,in),body));
  Theorem newHere=chain(second,fol_object_congruence(reverse_rep_fixed(c,x,xN),body));
  Theorem xD=move_set(x,xN,logic_eq_symmetry(logic_weaken(g,c->diskCarrier)));
  Theorem distinct=logic_and_right(snip_color_row(&c->disk,k,x,coloring,xD));
  Theorem compare=logic_eq_congruence(equality_axioms.Eq,newEdge,newHere);
  Theorem rewriteBoth=fol_object_congruence(logic_eq_symmetry(compare),neg(b));
  return rewrite(fol_align_conclusion(distinct,neg(eq_value(reverse_clamped(v,k,edge),reverse_clamped(v,k,x)))),rewriteBoth);
}

static Theorem reverse_extend_edge_outside(const ReverseSides *c,const ReverseCut *seam,Symbol k,Symbol k1,Theorem coloring,
                                          Symbol x,Theorem xIn,Theorem xR){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(xIn)->x,b=context.Bvar0,y=term(v->at,v->edge,x),e=term(v->at,c->rem.edge,x);
  Theorem yR=reverse_cut_edge_rim(seam,1,x,xR);
  ReverseGeometry base=reverse_geometry(logic_weaken(g,c->base));
  Theorem closed=apply(fact(s,"map-disk-node-closed",v->data,Y,g),bool_implications_conjoin(base.valid,logic_weaken(g,seam->rimBelow[0])));
  Theorem yN=disk_bounded_member(y,v->rim,v->region,logic_and_left(closed),yR);
  Theorem eRead=reverse_color_edge_read(c,x,xIn);
  Theorem yIn=disk_bounded_member(y,v->region,c->rem.darts,c->diskInRem,yN);
  Theorem xLive=disk_bounded_member(x,c->rem.darts,v->darts,c->remBelow,xIn);
  Theorem twice=reverse_cut_edge_twice(seam,x,xLive);
  Theorem eyRead=chain(reverse_color_edge_read(c,y,yIn),twice);
  Theorem different=reverse_extend_edge_inside(c,k,coloring,y,yN);
  Symbol body=unary(require_to_four_color(s),term(v->at,ctx_lift(k1),b));
  Theorem first=fol_object_congruence(eyRead,body),second=fol_object_congruence(logic_eq_symmetry(eRead),body);
  Theorem cast=fol_object_congruence(logic_eq_congruence(equality_axioms.Eq,first,second),neg(b));
  Theorem order=rewrite(different,cast);
  Theorem flip=proof_diagonal_congruence(boolean.Not,eq_symmetric_values(reverse_clamped(v,k1,x),reverse_clamped(v,k1,e)));
  return fol_rewrite(order,flip);
}

static Theorem reverse_extend_edge(const ReverseSides *c,const ReverseCut *seam,Symbol k,Symbol k1,Theorem coloring,Symbol x,Theorem in){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(in)->x,N=v->region,R=c->R;
  Theorem facts=move_set(x,in,logic_weaken(g,c->cover));
  Theorem cases=fol_rewrite(facts,set_union2_membership(x,N,R));
  Symbol left=both(g,set_in(x,N)),right=both(g,set_in(x,R));
  Theorem first=reverse_extend_edge_inside(c,k,coloring,x,logic_and_right(logic_assume(left)));
  Theorem second=reverse_extend_edge_outside(c,seam,k,k1,coloring,x,logic_weaken(right,in),logic_and_right(logic_assume(right)));
  return logic_or_cases(cases,first,second);
}

static Theorem reverse_restrict_face(const ReverseSides *c,Symbol k,Theorem coloring,Symbol x,Theorem in){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,F=require_map_face_orbit(s),y=term(v->at,c->disk.face,x);
  Theorem yIn=disk_field_bound(&c->disk,2,x,in);
  Theorem xN=move_set(x,in,logic_weaken(g,c->diskCarrier)),yN=move_set(y,yIn,logic_weaken(g,c->diskCarrier));
  Theorem xRem=disk_bounded_member(x,v->region,c->rem.darts,c->diskInRem,xN);
  Theorem yRem=disk_bounded_member(y,v->region,c->rem.darts,c->diskInRem,yN);
  Theorem src=logic_eq_symmetry(reverse_rep_fixed(c,x,xN)),dst=logic_eq_symmetry(reverse_rep_fixed(c,y,yN));
  Theorem diskIn=reverse_face_step(&c->disk,x,in);
  Theorem moved=move_point(term(F,c->disk.m,x),diskIn,dst);
  Symbol repY=term(c->representative,v->data,y);
  moved=move_set(repY,moved,fol_object_congruence(src,term(F,ctx_lift(c->disk.m),b)));
  Theorem remIn=rewrite(moved,logic_eq_symmetry(reverse_color_pull_law(c,x,y,xRem,yRem)));
  return reverse_color_faces(&c->rem,k,x,y,coloring,xRem,remIn);
}

static Theorem reverse_restrict_edge(const ReverseSides *c,Symbol k,Theorem coloring,Symbol x,Theorem in){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,F=require_map_face_orbit(s);
  Symbol y=term(v->at,c->disk.edge,x),e=term(v->at,c->rem.edge,x),py=term(c->representative,v->data,y);
  Theorem yIn=disk_field_bound(&c->disk,0,x,in);
  Theorem xN=move_set(x,in,logic_weaken(g,c->diskCarrier)),yN=move_set(y,yIn,logic_weaken(g,c->diskCarrier));
  Theorem xr=disk_bounded_member(x,v->region,c->rem.darts,c->diskInRem,xN);
  Theorem yr=disk_bounded_member(y,v->region,c->rem.darts,c->diskInRem,yN);
  Theorem er=disk_field_bound(&c->rem,0,x,xr);
  SnipFaceSpace space=snip_face_space(&c->disk,g);
  Theorem raw=apply(fact(s,"orbit-self",space.space,y,g),yIn);
  Theorem self=move_set(y,raw,exact(g,proof_symm(snip_face_view(&space,y))));
  Theorem repE=reverse_edge_representative(c,x,xN,xr),repY=reverse_rep_fixed(c,y,yN);
  Theorem yp=move_point(term(F,c->disk.m,y),self,logic_eq_symmetry(repY));
  Theorem face=fol_object_congruence(logic_eq_symmetry(repE),term(F,ctx_lift(c->disk.m),b));
  Theorem card=move_set(py,yp,face);
  Theorem orbit=rewrite(card,logic_eq_symmetry(reverse_color_pull_law(c,e,y,er,yr)));
  Theorem same=reverse_color_faces(&c->rem,k,e,y,coloring,er,orbit);
  Theorem distinct=logic_and_right(snip_color_row(&c->rem,k,x,coloring,xr));
  Theorem move=fol_object_congruence(logic_eq_symmetry(same),neg(eq_value(b,ctx_lift(reverse_clamped(v,k,x)))));
  return rewrite(distinct,move);
}

static Theorem snip_reverse_color_transport(const ReverseSides *c,Symbol k,Theorem coloring,bool extension){
  const DiskRegion *v=c->v,*dst=extension?&c->rem:&c->disk;
  DefinitionState *s=v->s;
  Symbol g=get_thm(coloring)->x,k1=extension?term(require_map_snip_reverse_extend_coloring(s),v->data,k):k;
  Theorem def=opened(require_map_coloring(s),dst->m,k1);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=logic_and_right(logic_assume(h)),face,edge;
  if(extension){
    ReverseCut seam=reverse_seam_data(v,c->base);
    face=reverse_extend_face(c,k,coloring,x,in);
    edge=reverse_extend_edge(c,&seam,k,k1,coloring,x,in);
  }else{
    face=reverse_restrict_face(c,k,coloring,x,in);
    edge=reverse_restrict_edge(c,k,coloring,x,in);
  }
  Theorem result=fol_all_intro(all,logic_curry(fol_align_conclusion(bool_implications_conjoin(face,edge),row.y)));
  return fol_rewrite_reverse(result,def);
}

static Theorem snip_reverse_color_theorem(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool extension=!strcmp(name,"map-snip-reverse-extend-coloring");
  const char *const facts[]={"map-snip-disk-valid","map-snip-remainder-valid","map-rlink-ring-reverse","map-snip-reverse-carrier",
    "map-snip-reverse-representative","map-snip-reverse-pull-edge","map-snip-reverse-face-pull","map-coloring-face-orbit",
    "map-permutations","map-closed-carrier","permutation-closed-carrier","orbit-self","orbit-closed"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  if(extension){
    const char *const extra[]={"ring-mirror-shape","ring-mirror-range","map-disk-node-closed"};
    for(unsigned i=0;i<sizeof(extra)/sizeof(*extra);++i)(void)four_color_finitary_fact(s,extra[i],X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);
    (void)fun_graph_value(s,X,Y,X);
    (void)four_color_member(s,X);
  }
  FolOperator ops[]={{require_map_mirror_ring(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_snip_disk(s),0,2},
    {require_map_snip_reverse_representative(s),0,2},{require_map_snip_reverse_extend_coloring(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},{require_map_coloring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_map_connected(s),0,1},
    {require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_map_node(s),0,1},{require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2},{require_to_four_color(s),0,1},{require_closed_under(s),0,2},
    {require_map_closed(s),0,2},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_function_image(s),0,1},{require_select(s),2,2},
    {sets.Union2,0,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem args=logic_assume(rule.x);
  ReverseSides data=reverse_sides(&v,logic_and_left(args));
  Theorem result=fol_align_conclusion(snip_reverse_color_transport(&data,Y,logic_and_right(args),extension),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
