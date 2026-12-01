typedef struct {
  const DiskRegion *v;
  Symbol D,J,N,G,x,z,face;
  Theorem valid,simple,rows,live,preimageIn,faceNode,faceIn,sideEq,nodePerm,ringPerm,blocks;
} SnipRemainderFace;

static Theorem cut_remainder_room(const SnipRemainderFace *c,Symbol x,Theorem member,Theorem offRim){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(member)->x,B=set_difference(v->darts,v->region),off=set_in(x,B);
  Theorem bothSides=move_set(x,member,logic_eq_symmetry(logic_weaken(g,c->blocks)));
  Theorem cases=fol_rewrite(bothSides,set_union2_membership(x,B,v->rim));
  Symbol interior=both(g,off),rim=both(g,set_in(x,v->rim));
  Theorem impossible=logic_contradiction(logic_and_right(logic_assume(rim)),logic_weaken(rim,offRim),off);
  return logic_or_cases(cases,logic_and_right(logic_assume(interior)),impossible);
}

static Theorem cut_remainder_face_cancel(const SnipRemainderFace *c,Symbol y,Theorem in,Theorem value){
  const DiskRegion *v=c->v;Symbol g=get_thm(in)->x;
  Theorem inD=move_set(y,in,logic_eq_symmetry(logic_weaken(g,c->sideEq)));
  Theorem e=chain(logic_weaken(g,c->faceNode),logic_eq_symmetry(value));
  return snip_permutation_cancel(v->s,c->N,c->D,c->face,y,c->nodePerm,
    logic_weaken(g,c->faceIn),inD,e);
}

static Theorem cut_remainder_face_on(const SnipRemainderFace *c,Theorem onRim){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(onRim)->x,y=term(v->at,c->G,c->z),B=set_difference(v->darts,v->region);
  Theorem closed=apply(fact(s,"permutation-closed-carrier",v->rim,c->G,g),logic_weaken(g,c->ringPerm));
  Theorem yRim=snip_closed_value(v,v->rim,c->G,c->z,closed,onRim);
  Theorem subset=truth(g,set_union_inclusion(B,v->rim,true));
  subset=rewrite(subset,fol_object_congruence(logic_weaken(g,c->blocks),set_subset(ctx_lift(v->rim),context.Bvar0)));
  Theorem yIn=disk_bounded_member(y,v->rim,c->J,subset,yRim);
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,c->rows),y),yIn);
  Theorem value=apply(logic_and_left(logic_and_right(row)),yRim);
  CutPermutation step=cut_permutation(s,v->rim,c->G,logic_weaken(g,c->ringPerm));
  value=chain(value,cut_inverse_value(&step,c->z,onRim,false));
  return cut_remainder_face_cancel(c,y,yIn,value);
}

static Theorem cut_remainder_face_off(const SnipRemainderFace *c,Theorem away){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(away)->x,y=term(v->at,v->face,c->x),B=set_difference(v->darts,v->region),b=context.Bvar0;
  Theorem source=cut_remainder_room(c,c->z,logic_weaken(g,c->preimageIn),away);
  Theorem outside=logic_and_right(fol_rewrite(source,set_difference_membership(c->z,v->darts,v->region)));
  Theorem yD=disk_field_bound(v,2,c->x,logic_weaken(g,c->live));
  Theorem ambient=apply(fact(s,"map-node-face-inverse-edge",v->m,c->x,g),
    bool_implications_conjoin(logic_weaken(g,c->valid),logic_weaken(g,c->live)));
  Theorem rimAmbient=logic_and_left(fol_rewrite(logic_weaken(g,c->simple),opened(require_map_simple_rlink_ring(s),v->m,v->r)));
  Theorem node=apply(fact(s,"map-disk-node-closed",v->data,Y,g),bool_implications_conjoin(logic_weaken(g,c->valid),rimAmbient));
  Symbol test=set_in(y,v->region),h=both(g,test);
  Theorem yIn=logic_and_right(logic_assume(h));
  Theorem ny=snip_closed_value(v,v->region,v->node,y,logic_and_left(logic_and_right(node)),yIn);
  Theorem nz=move_point(v->region,ny,logic_weaken(h,ambient));
  Theorem yOut=interval_nonmembership(test,nz,logic_weaken(h,outside));
  Theorem all=snip_difference_member(y,v->darts,v->region,yD,yOut);
  Theorem subset=truth(g,set_union_inclusion(B,v->rim,false));
  subset=rewrite(subset,fol_object_congruence(logic_weaken(g,c->blocks),set_subset(ctx_lift(B),b)));
  Theorem yJ=disk_bounded_member(y,B,c->J,subset,all);

  Symbol on=set_in(y,v->rim),k=both(g,on);
  Theorem bad=disk_bounded_member(y,v->rim,v->region,logic_and_left(node),logic_and_right(logic_assume(k)));
  Theorem noRim=interval_nonmembership(on,bad,logic_weaken(k,yOut));
  Theorem row=apply(fol_all_eliminate(logic_weaken(g,c->rows),y),yJ);
  Theorem value=chain(apply(logic_and_right(logic_and_right(row)),noRim),ambient);
  return cut_remainder_face_cancel(c,y,yJ,value);
}

static SnipRemainderFace cut_remainder_face(const DiskRegion *v,Symbol x,Theorem guard,Theorem in){
  DefinitionState *s=v->s;
  Symbol g=get_thm(in)->x,rem=term(require_map_snip_remainder(s),v->m,v->r),D=unary(require_map_darts(s),rem);
  Symbol A=term(require_map_disk_edge_interior(s),v->m,v->r),J=set_difference(v->darts,A);
  Symbol F=unary(require_map_face(s),rem),N=unary(require_map_node(s),rem);
  Symbol G=unary(require_ring_cyclic_successor(s),v->r);
  Symbol z=term(v->at,unary(require_inverse(s),v->edge),x),f=term(v->at,F,x);
  Theorem valid=logic_and_left(guard),simple=logic_and_right(logic_and_right(guard));
  Theorem maps=apply(fact(s,"map-snip-remainder-valid",v->data,Y,g),guard);
  Theorem fields=logic_and_right(maps),validRem=logic_and_left(maps),remEq=logic_and_left(fields),rows=logic_and_right(fields);
  Theorem parts=apply(fact(s,"map-snip-carrier-partitions",v->data,Y,g),bool_implications_conjoin(valid,simple));
  Theorem closure=apply(fact(s,"map-disk-edge-closed",v->data,Y,g),guard);
  Theorem ePerm=logic_and_left(logic_and_right(fact(s,"map-permutations",v->m,Y,g)));
  CutPermutation e=cut_permutation(s,v->darts,v->edge,ePerm);
  Theorem xInfo=fol_rewrite(in,set_difference_membership(x,v->darts,A)),xDart=logic_and_left(xInfo);
  Theorem zDart=snip_closed_value(v,v->darts,e.inv,x,e.inverseClosed,xDart);
  Theorem back=cut_inverse_value(&e,x,xDart,true);
  Symbol test=set_in(z,A),h=both(g,test);
  Theorem ex=snip_closed_value(v,A,v->edge,z,closure,logic_and_right(logic_assume(h)));
  Theorem backIn=move_point(A,ex,logic_weaken(h,back));
  Theorem zOut=interval_nonmembership(test,backIn,logic_weaken(h,logic_and_right(xInfo)));
  Theorem zIn=snip_difference_member(z,v->darts,A,zDart,zOut);
  Theorem zRem=move_set(z,zIn,logic_eq_symmetry(remEq));
  Theorem fixed=logic_and_left(apply(fol_all_eliminate(rows,z),zIn));
  Theorem ez=chain(fixed,back);
  Theorem product=apply(fact(s,"map-rotation-products",rem,z,g),bool_implications_conjoin(validRem,zRem));
  Symbol body=term(v->at,ctx_lift(N),term(v->at,ctx_lift(F),context.Bvar0));
  Theorem nf=chain(logic_eq_symmetry(fol_object_congruence(ez,body)),logic_and_left(product));
  nf=fol_align_conclusion(nf,eq_value(term(v->at,N,f),z));
  DiskRegion side=disk_region(s,rem,v->r);
  Theorem fx=disk_field_bound(&side,2,x,move_set(x,in,logic_eq_symmetry(remEq)));
  Theorem nPerm=logic_and_left(logic_and_right(logic_and_right(fact(s,"map-permutations",rem,Y,g))));
  Theorem ring=logic_and_right(apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),simple));
  return (SnipRemainderFace){.v=v,.D=D,.J=J,.N=N,.G=G,.x=x,.z=z,.face=f,
    .valid=valid,.simple=simple,.rows=rows,.live=xDart,.preimageIn=zIn,.faceNode=nf,.faceIn=fx,
    .sideEq=remEq,.nodePerm=nPerm,.ringPerm=logic_and_left(ring),.blocks=logic_and_left(logic_and_right(parts))};
}

static Theorem cut_remainder_face_values(const SnipRemainderFace *c){
  Symbol g=get_thm(c->preimageIn)->x,test=set_in(c->z,c->v->rim),on=both(g,test),off=both(g,neg(test));
  Theorem a=cut_remainder_face_on(c,logic_and_right(logic_assume(on)));
  Theorem b=cut_remainder_face_off(c,logic_and_right(logic_assume(off)));
  return bool_implications_conjoin(c->preimageIn,bool_implications_conjoin(logic_curry(a),logic_curry(b)));
}

static Theorem snip_remainder_faces(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-remainder-valid","map-snip-carrier-partitions","map-disk-edge-closed",
    "map-permutations","permutation-inverse","permutation-closed-carrier","map-rotation-products",
    "map-closed-carrier","map-rlink-ring-successor","map-node-face-inverse-edge","map-disk-node-closed"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  (void)fun_inverse_value(X,Y);
  (void)fun_inverse_readback(X,Y);
  (void)fun_injective_values(X,X,Y);
  FolOperator ops[]={{require_map_snip_remainder(s),0,2},{require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_inverse(s),0,1},
    {require_ring_cyclic_successor(s),0,1},{require_to_list(s),0,1},{require_function_image(s),0,1},{require_map_closed(s),0,2},
    {require_closed_under(s),0,2},{require_permutation_on(s),0,2},{require_injective_function(s),0,1},{require_select(s),2,2},
    {sets.Union2,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x),rest=logic_and_right(given),last=logic_and_right(rest);
  Theorem guard=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(rest),logic_and_left(last)));
  SnipRemainderFace c=cut_remainder_face(&v,Y,guard,logic_and_right(last));
  Theorem result=fol_align_conclusion(cut_remainder_face_values(&c),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
