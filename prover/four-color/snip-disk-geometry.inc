typedef struct {
  const DiskRegion *v;
  CutPermutation edge,node;
  SnipFaceSpace face;
  Symbol disk,D,nodeDisk,faceDisk,core;
  Theorem valid,simple,validDisk,diskEq,diskRows,diskFaceClosed;
  Theorem diskBound,rimBound,ringSuccessor,coreInverseClosed;
} SnipDiskGeometry;

static Theorem snip_disk_field_bound(const SnipDiskGeometry *c,Symbol f,Symbol x,Theorem member,Theorem closed){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(member)->x;
  Theorem in=move_set(x,member,logic_eq_symmetry(logic_weaken(g,c->diskEq)));
  Theorem result=snip_closed_value(v,c->D,f,x,closed,in);
  return move_set(term(v->at,f,x),result,logic_weaken(g,c->diskEq));
}

static Theorem disk_face_at_preimage(const SnipDiskGeometry *c,Symbol x,Symbol z,Theorem xIn,Theorem zIn,Theorem e){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(e)->x,b=context.Bvar0,fx=term(v->at,c->faceDisk,x);
  Theorem bound=move_set(z,zIn,logic_eq_symmetry(logic_weaken(g,c->diskEq)));
  Theorem prod=apply(fact(s,"map-rotation-products",c->disk,z,g),bool_implications_conjoin(logic_weaken(g,c->validDisk),bound));
  Symbol body=term(v->at,ctx_lift(c->nodeDisk),term(v->at,ctx_lift(c->faceDisk),b));
  Theorem r=chain(logic_eq_symmetry(fol_object_congruence(e,body)),logic_and_left(prod));
  Theorem fIn=snip_disk_field_bound(c,c->faceDisk,x,xIn,c->diskFaceClosed);
  Theorem bothFields=apply(fol_all_eliminate(logic_weaken(g,c->diskRows),fx),fIn);
  Theorem old=chain(logic_eq_symmetry(logic_and_left(bothFields)),r);
  Theorem transport=fol_object_congruence(old,term(v->at,ctx_lift(v->inverse),b));
  Theorem fLive=disk_bounded_member(fx,v->region,v->darts,c->diskBound,fIn);
  return chain(logic_eq_symmetry(cut_inverse_value(&c->node,fx,fLive,false)),transport);
}

static Theorem disk_face_rim(const SnipDiskGeometry *c,Symbol x,Theorem xIn,Theorem rim){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(rim)->x,w=unary(v->normal,v->r),n=unary(v->len,w),j,b=context.Bvar0;
  Theorem point=list_range_witness(s,v->r,x,rim,&j);
  Theorem jIn=move_set(j,logic_and_left(point),logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g)));
  Theorem previous=apply(fact(s,"ring-cyclic-inverse",w,j,g),jIn);
  Symbol rev=require_color_reverse_index(s),successor=require_natural_successor(s),r=term(rev,n,j),sr=unary(successor,r);
  Symbol i=term(rev,n,ite(eq_value(sr,n),boolean.False,sr)),z=term(v->at,w,i),si=unary(successor,i);
  Symbol k=ite(eq_value(si,n),boolean.False,si),end=term(v->at,w,k),root=term(v->at,v->inverse,z);
  Theorem iIn=logic_and_left(previous),exactAt=logic_and_left(logic_and_right(previous));
  Theorem endpoint=chain(fol_object_congruence(exactAt,term(v->at,ctx_lift(w),b)),logic_eq_symmetry(logic_and_right(point)));
  Theorem zRim=list_index_range(s,w,i,list(s,"to-list-valid",v->r,Y,g),iIn);
  Theorem zIn=disk_bounded_member(z,v->rim,v->region,c->rimBound,zRim);
  Theorem values=apply(fol_all_eliminate(logic_weaken(g,c->diskRows),z),zIn);
  Theorem eG=apply(logic_and_left(logic_and_right(values)),zRim);
  Theorem step=apply(fol_all_eliminate(logic_weaken(g,c->ringSuccessor),i),iIn);
  Theorem e=chain(chain(eG,step),endpoint);
  Theorem face=disk_face_at_preimage(c,x,z,logic_weaken(g,xIn),zIn,e);

  Theorem input=bool_implications_conjoin(logic_weaken(g,c->valid),bool_implications_conjoin(logic_weaken(g,c->simple),iIn));
  Theorem segment=apply(fact(s,"map-disk-contour-segment",v->data,i,g),input);
  Symbol p=fol_witness(get_thm(segment)->y,true),range=contour_word_image(v,p);
  SimpleWord path=simple_read(require_finite_orbit_path(s),logic_and_left(fol_exists_eliminate(segment)));
  Theorem head=interval_head(v,p,root,path);
  Symbol orbitOp=require_map_face_orbit(s),of=term(orbitOp,v->m,end);
  Theorem source=disk_bounded_member(root,range,of,path.cover,head);
  Theorem change=fol_object_congruence(endpoint,term(orbitOp,ctx_lift(v->m),b));
  Theorem in=move_set(root,source,change);
  return move_point(term(orbitOp,v->m,x),in,logic_eq_symmetry(face));
}

static Theorem disk_face_off_rim(const SnipDiskGeometry *c,Symbol x,Theorem xIn,Theorem offRim){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(offRim)->x,b=context.Bvar0,z=term(v->at,c->edge.inv,x),fx=term(v->at,v->face,x);
  Theorem def=disk_edge_member(v,x);
  Theorem a=fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(xIn,offRim),get_thm(def)->f),def);
  Theorem prev=snip_closed_value(v,c->core,c->edge.inv,x,c->coreInverseClosed,a);
  Theorem parts=fol_rewrite(prev,disk_edge_member(v,z));
  Theorem zIn=logic_and_left(parts),zOff=logic_and_right(parts);
  Theorem values=apply(fol_all_eliminate(logic_weaken(g,c->diskRows),z),zIn);
  Theorem edge=apply(logic_and_right(logic_and_right(values)),zOff);
  Theorem live=disk_bounded_member(x,v->region,v->darts,c->diskBound,xIn);
  Theorem e=chain(edge,cut_inverse_value(&c->edge,x,live,true));
  Theorem dface=disk_face_at_preimage(c,x,z,xIn,zIn,e);
  Theorem base=apply(fact(s,"map-node-face-inverse-edge",v->m,x,g),
    bool_implications_conjoin(logic_weaken(g,c->valid),live));
  Theorem cast=fol_object_congruence(base,term(v->at,ctx_lift(v->inverse),b));
  Theorem fIn=disk_field_bound(v,2,x,live);
  Theorem f=chain(logic_eq_symmetry(cut_inverse_value(&c->node,fx,fIn,false)),cast);
  Theorem same=chain(dface,logic_eq_symmetry(f));

  Symbol q=term(c->face.orbit,c->face.space,x),parent=term(require_map_face_orbit(s),v->m,x);
  Theorem self=apply(fact(s,"orbit-self",c->face.space,x,g),live);
  Theorem closed=apply(fact(s,"orbit-closed",c->face.space,x,g),logic_weaken(g,c->face.closed));
  Theorem member=snip_closed_value(v,q,v->face,x,closed,self);
  member=move_set(fx,member,exact(g,proof_symm(snip_face_view(&c->face,x))));
  member=move_point(parent,member,logic_eq_symmetry(same));
  return bool_implications_conjoin(member,same);
}

static SnipDiskGeometry snip_disk_geometry(const DiskRegion *v,Theorem assumptions){
  DefinitionState *s=v->s;Symbol g=get_thm(assumptions)->x,b=context.Bvar0;
  Symbol disk=term(require_map_snip_disk(s),v->m,v->r),D=unary(require_map_darts(s),disk);
  Symbol node=unary(require_map_node(s),disk),face=unary(require_map_face(s),disk);
  Symbol coreOp=require_map_disk_edge_interior(s),core=term(coreOp,v->m,v->r);
  Theorem valid=logic_and_left(assumptions),simple=logic_and_right(logic_and_right(assumptions));
  Theorem data=apply(fact(s,"map-snip-disk-valid",v->data,Y,g),assumptions);
  Theorem fields=logic_and_right(data);
  Theorem closed=fol_rewrite(fact(s,"map-closed-carrier",disk,Y,g),opened(require_map_closed(s),disk,D));
  Theorem map=fact(s,"map-permutations",v->m,Y,g),perms=logic_and_right(map),edge=logic_and_left(perms);
  Theorem nodePerm=logic_and_left(logic_and_right(perms));
  Theorem rim=logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r)));
  Theorem nodeClosed=apply(fact(s,"map-disk-node-closed",v->data,Y,g),bool_implications_conjoin(valid,rim));
  Theorem diskBound=disk_region_subset(v,g);
  Theorem def=exact(g,proof_symm(opened(coreOp,v->m,v->r)));
  Theorem coreBelow=rewrite(truth(g,set_difference_subset(v->region,v->rim)),
    fol_object_congruence(def,set_subset(b,ctx_lift(v->region))));
  Theorem coreBound=cut_subset_chain(core,v->region,v->darts,coreBelow,diskBound);
  Theorem edgeClosed=apply(fact(s,"map-disk-edge-closed",v->data,Y,g),assumptions);
  Theorem inverseInput=bool_implications_conjoin(logic_and_left(map),
    bool_implications_conjoin(edge,bool_implications_conjoin(coreBound,edgeClosed)));
  Theorem inverseClosed=apply(fact(s,"permutation-closed-inverse",pair(v->darts,v->edge),core,g),inverseInput);
  Theorem rule=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),simple);
  return (SnipDiskGeometry){.v=v,.edge=cut_permutation(s,v->darts,v->edge,edge),
    .node=cut_permutation(s,v->darts,v->node,nodePerm),.face=snip_face_space(v,g),
    .disk=disk,.D=D,.nodeDisk=node,.faceDisk=face,.core=core,.valid=valid,.simple=simple,
    .validDisk=logic_and_left(data),.diskEq=logic_and_left(fields),.diskRows=logic_and_right(fields),
    .diskFaceClosed=logic_and_right(logic_and_right(closed)),.diskBound=diskBound,.rimBound=logic_and_left(nodeClosed),
    .ringSuccessor=logic_and_right(logic_and_right(rule)),.coreInverseClosed=inverseClosed};
}

static Theorem disk_face_transport(const DiskRegion *v,Symbol x,Theorem given,Symbol goal){
  Symbol g=get_thm(given)->x;
  Theorem valid=logic_and_left(given),parts=logic_and_right(given),last=logic_and_right(parts);
  Theorem side=bool_implications_conjoin(valid,bool_implications_conjoin(logic_and_left(parts),logic_and_left(last)));
  SnipDiskGeometry c=snip_disk_geometry(v,side);
  Theorem in=logic_and_right(last);
  Symbol test=set_in(x,v->rim),on=both(g,test),off=both(g,neg(test));
  Theorem rim=disk_face_rim(&c,x,logic_weaken(on,in),logic_and_right(logic_assume(on)));
  Theorem core=disk_face_off_rim(&c,x,logic_weaken(off,in),logic_and_right(logic_assume(off)));
  Symbol member=view(goal,boolean.And).x;
  Theorem value=logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),
    fol_align_conclusion(rim,member),fol_align_conclusion(logic_and_left(core),member));
  return bool_implications_conjoin(value,logic_curry(logic_and_right(core)));
}

static Theorem snip_disk_face_geometry(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-disk-valid","map-closed-carrier","map-permutations","map-disk-node-closed",
    "map-disk-edge-closed","permutation-inverse","permutation-closed-carrier","permutation-closed-inverse",
    "map-rotation-products","map-node-face-inverse-edge","map-rlink-ring-successor","ring-cyclic-inverse",
    "map-disk-contour-segment","orbit-self","orbit-closed"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"list-length-normalized","to-list-valid","list-length-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_inverse_value(X,Y);
  (void)fun_inverse_readback(X,Y);
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_inverse(s),0,1},{require_finite_orbit(s),0,2},{require_finite_orbit_path(s),0,2},
    {require_map_face_orbit(s),0,2},{require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_select(s),2,2},
    {require_permutation_on(s),0,2},{require_injective_function(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_function_image(s),0,1},{require_list_path(s),2,2},{require_list_length(s),0,1},{require_list_last_or(s),0,2},
    {require_color_reverse_index(s),0,2},{require_natural_successor(s),0,1},{require_ring_cyclic_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(disk_face_transport(&v,Y,logic_assume(rule.x),rule.y),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
