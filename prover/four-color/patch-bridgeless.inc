static Theorem patch_bridge_step_member(const PatchFaces *c,unsigned role,Symbol x,Theorem live){
  const Patch *p=c->p;
  Symbol g=get_thm(live)->x,area=patch_face_class(c,role,x);
  return patch_face_step(c,area,c->graph[role],x,patch_face_closed(c,role,x,g),patch_face_self(c,role,x,live));
}

static Theorem patch_bridge_no(Symbol predicate,Theorem clash){
  return fol_rewrite(logic_curry(clash),boolean_equation(term(boolean.Impl,predicate,boolean.False),neg(predicate),1,&predicate));
}

static Theorem patch_bridge_remainder_pull(const PatchFaces *c,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem member){
  const Patch *p=c->p;Symbol g=get_thm(member)->x,b=context.Bvar0,at=p->at,h=c->rem.graph;
  Symbol X0=term(at,h,x),Y0=term(at,h,y),A=patch_face_class(c,PATCH_AMBIENT_ROLE,X0),S=patch_face_class(c,PATCH_REMAINDER_ROLE,x),J=p->remImage;
  Theorem img=four_color_patch_image_member(p,&c->rem,y,yIn);
  Theorem meet=fol_rewrite_reverse(bool_implications_conjoin(member,img),set_intersection_membership(Y0,A,J));
  Theorem law=four_color_patch_fact(p,"patch-remainder-face-orbit",x,xIn);
  Theorem set=member_set(meet,law,Y0);
  Symbol z;
  Theorem data=patch_face_image_take(S,c->rem.body,Y0,set,&z);
  Theorem zIn=subset_at(S,c->rem.carrier,z,patch_face_subset(c,PATCH_REMAINDER_ROLE,x,g),logic_and_left(data));
  Theorem same=four_color_patch_cancel_values(p,h,c->rem.injection,c->rem.domain,y,z,yIn,zIn,logic_and_right(data));
  Theorem change=fol_object_congruence(logic_eq_symmetry(same),set_in(b,ctx_lift(S)));
  return rewrite(logic_and_left(data),change);
}

static Theorem patch_bridge_disk_push(const PatchFaces *c,Symbol x,Symbol y,Theorem xIn,Theorem member){
  const Patch *p=c->p;Symbol a=term(p->at,c->disk.graph,x),b=term(p->at,c->disk.graph,y);
  Theorem named=patch_face_display(c,PATCH_DISK_ROLE,x,y,member,false);
  Theorem target=four_color_patch_fact(p,"patch-disk-face-orbit",pair(x,y),bool_implications_conjoin(xIn,named));
  return patch_face_display(c,PATCH_AMBIENT_ROLE,a,b,target,true);
}

static Theorem patch_bridge_remainder_push(const PatchFaces *c,Symbol x,Symbol y,Theorem xIn,Theorem member){
  const Patch *p=c->p;Symbol g=get_thm(member)->x,a=term(p->at,c->rem.graph,x),b=term(p->at,c->rem.graph,y);
  Symbol A=patch_face_class(c,PATCH_AMBIENT_ROLE,a),S=patch_face_class(c,PATCH_REMAINDER_ROLE,x);
  Theorem law=four_color_patch_fact(p,"patch-remainder-face-orbit",x,xIn);
  Theorem image=patch_face_image_put(S,c->rem.body,b,y,member,truth(g,eq_reflexive(b)));
  Theorem meet=member_set(image,logic_eq_symmetry(law),b);
  return logic_and_left(fol_rewrite(meet,set_intersection_membership(b,A,p->remImage)));
}

static Theorem patch_disk_bridge_push(const PatchFaces *c,Symbol x,Symbol ex,Theorem live,Theorem bridge){
  const Patch *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,at=p->at,h=c->disk.graph,a=term(at,h,x),e=unary(require_map_edge(s),p->ambientMap);
  Symbol y=term(at,e,a),f=term(at,c->graph[0],y),u=term(at,c->graph[1],ex),hu=term(at,h,u);
  Symbol K=patch_face_class(c,PATCH_AMBIENT_ROLE,a);
  Theorem ax=four_color_patch_into_ambient(p,&c->disk,PATCH_DISK_SIDE,x,live);
  MapStructure disk=four_color_patch_map(p,c->disk.map,PATCH_DISK_ROLE);
  MapStructure ambient=four_color_patch_map(p,p->ambientMap,PATCH_AMBIENT_ROLE);
  Theorem exIn=four_color_patch_permutation_value(p,&disk.edge,x,live);
  Theorem yIn=four_color_patch_permutation_value(p,&ambient.edge,a,ax);
  Theorem uIn=patch_face_step(c,c->disk.carrier,c->graph[1],ex,c->closed[1],exIn);
  Theorem huIn=four_color_patch_into_ambient(p,&c->disk,PATCH_DISK_SIDE,u,uIn);
  Theorem n=four_color_patch_permutation_value(p,&ambient.face,y,yIn);
  Theorem xLink=patch_face_step(c,patch_face_class(c,PATCH_DISK_ROLE,x),c->graph[1],ex,patch_face_closed(c,PATCH_DISK_ROLE,x,g),bridge);
  Theorem ambientLink=patch_bridge_disk_push(c,x,u,live,xLink);

  Theorem dRotation=apply(patch_face_fact(c,"map-rotation-products",c->disk.map,x,g),bool_implications_conjoin(logic_weaken(g,disk.valid),live));
  Theorem aRotation=apply(patch_face_fact(c,"map-rotation-products",p->ambientMap,a,g),bool_implications_conjoin(logic_weaken(g,ambient.valid),ax));
  Theorem rule=apply(fol_all_eliminate(logic_weaken(g,p->nodePreserved[PATCH_DISK_SIDE]),u),uIn);
  Theorem read=change_entry(at,h,logic_and_left(dRotation),term(at,disk.node.graph,u),x);
  Symbol node=ambient.node.graph;
  Theorem step=chain(logic_eq_symmetry(rule),read);
  Theorem eValues=chain(step,logic_eq_symmetry(logic_and_left(aRotation)));
  Theorem eq=four_color_patch_cancel_values(p,node,ambient.node.injective,ambient.node.domain,hu,f,huIn,n,eValues);
  Theorem hit=rewrite(ambientLink,fol_object_congruence(eq,set_in(context.Bvar0,ctx_lift(K))));
  Theorem yFace=patch_face_same(c,PATCH_AMBIENT_ROLE,y,f,patch_bridge_step_member(c,PATCH_AMBIENT_ROLE,y,yIn));
  Theorem xFace=patch_face_same(c,PATCH_AMBIENT_ROLE,a,f,hit);
  Theorem same=chain(yFace,logic_eq_symmetry(xFace));
  return member_set(patch_face_self(c,PATCH_AMBIENT_ROLE,y,yIn),same,y);
}

static Theorem patch_side_bridgeless(const PatchFaces *c,Theorem ambient,bool rem){
  const Patch *p=c->p;DefinitionState *s=p->s;
  unsigned role=rem?PATCH_REMAINDER_ROLE:PATCH_DISK_ROLE;
  const PatchSide *a=rem?&c->rem:&c->disk;
  Symbol g=p->g,op=require_map_bridgeless(s),E=unary(require_map_edge(s),p->ambientMap);
  Theorem def=opened(op,a->map,a->map);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),e=unary(require_map_edge(s),a->map),u=term(p->at,e,x);
  Symbol A=patch_face_class(c,role,x),h=term(p->at,a->graph,x),v=term(p->at,E,h);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x),test=set_in(u,A),k=both(local,test);
  Theorem live=fol_align_conclusion(logic_extract(k,row.x),set_in(x,a->carrier)),clash=logic_and_right(logic_assume(k));
  Theorem liveA=four_color_patch_into_ambient(p,a,rem,x,live);
  Theorem no=apply(fol_all_eliminate(logic_weaken(k,ambient),h),liveA);
  Theorem bad;
  if(rem){
    Theorem use=patch_bridge_remainder_push(c,x,u,live,clash);
    Theorem move=apply(fol_all_eliminate(logic_weaken(k,p->edgePreserved[PATCH_REMAINDER_SIDE]),x),live);
    bad=rewrite(use,fol_object_congruence(move,set_in(context.Bvar0,ctx_lift(patch_face_class(c,PATCH_AMBIENT_ROLE,h)))));
  }else bad=patch_disk_bridge_push(c,x,u,live,clash);
  Theorem proof=logic_contradiction(bad,fol_align_conclusion(no,neg(set_in(v,patch_face_class(c,PATCH_AMBIENT_ROLE,h)))),boolean.False);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(patch_bridge_no(test,proof),row.y))),def);
}

static Theorem patch_bridge_image_cancel(const PatchFaces *c,Symbol x,Symbol y,Theorem yIn,Theorem image){
  const Patch *p=c->p;Symbol g=get_thm(yIn)->x,b=context.Bvar0,at=p->at,h=c->disk.graph;
  Symbol S=patch_face_class(c,PATCH_DISK_ROLE,x),Y0=term(at,h,y),z;
  Theorem data=patch_face_image_take(S,c->disk.body,Y0,image,&z);
  Theorem zIn=subset_at(S,c->disk.carrier,z,patch_face_subset(c,PATCH_DISK_ROLE,x,g),logic_and_left(data));
  Theorem same=four_color_patch_cancel_values(p,h,c->disk.injection,c->disk.domain,y,z,yIn,zIn,logic_and_right(data));
  return rewrite(logic_and_left(data),fol_object_congruence(logic_eq_symmetry(same),set_in(b,ctx_lift(S))));
}

typedef struct {
  Symbol point;
  Theorem seam,live,face,tagged,other;
} PatchBoundaryFace;

static PatchBoundaryFace patch_bridge_boundary_face(const PatchFaces *c,Symbol x,Theorem live,Theorem some){
  const Patch *p=c->p;
  Symbol z=fol_witness(get_thm(some)->y,true);
  Theorem witness=fol_exists_eliminate(some),on=logic_and_right(witness);
  Theorem in=subset_at(c->disk.range,c->disk.carrier,z,logic_and_left(c->disk.cycle),on);
  Theorem tagged=patch_bridge_disk_push(c,x,z,live,logic_and_left(witness));
  Theorem other=patch_seam_in_other(p,&c->disk,PATCH_DISK_SIDE,z,in,on,true);
  return (PatchBoundaryFace){.point=z,.seam=on,.live=in,.face=logic_and_left(witness),.tagged=tagged,.other=other};
}

static Theorem patch_node_pair_bridge(const PatchFaces *c,Symbol x,Theorem live,Theorem same,Theorem bridgeless){
  const Patch *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,at=p->at,m=c->rem.map,E=unary(require_map_edge(s),m),N=unary(require_map_node(s),m);
  Symbol y=term(at,N,x),ey=term(at,E,y),fy=term(at,c->graph[2],ey);
  MapStructure rem=four_color_patch_map(p,m,PATCH_REMAINDER_ROLE);
  Theorem yIn=four_color_patch_permutation_value(p,&rem.node,x,live);
  Theorem eIn=four_color_patch_permutation_value(p,&rem.edge,y,yIn);
  Theorem products=apply(patch_face_fact(c,"map-rotation-products",m,x,g),bool_implications_conjoin(logic_weaken(g,rem.valid),live));
  Theorem cancel=logic_and_left(logic_and_right(products));
  Theorem step=patch_bridge_step_member(c,PATCH_REMAINDER_ROLE,ey,eIn);
  Theorem sameF=patch_face_same(c,PATCH_REMAINDER_ROLE,ey,fy,step);
  Theorem transport=fol_object_congruence(cancel,term(c->orbit,ctx_lift(c->space[2]),context.Bvar0));
  Theorem toX=chain(sameF,transport);
  Theorem xy=patch_face_same(c,PATCH_REMAINDER_ROLE,x,y,same);
  Theorem join=chain(toX,xy);
  Theorem conflict=member_set(patch_face_self(c,PATCH_REMAINDER_ROLE,ey,eIn),join,ey);
  Theorem no=apply(fol_all_eliminate(logic_weaken(g,bridgeless),y),yIn);
  return logic_contradiction(conflict,fol_align_conclusion(no,neg(get_thm(conflict)->y)),boolean.False);
}

static Theorem patch_adjacent_seam_contradiction(const PatchFaces *c,const PatchBoundaryFace *a,const PatchBoundaryFace *b,
                                                Theorem adjacent,Theorem ambient,Theorem bridgeless){
  const Patch *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(adjacent)->x,at=p->at,h=c->disk.graph,j=c->rem.graph;
  Symbol z=a->point,w=b->point,E=unary(require_map_edge(s),c->disk.map),N=unary(require_map_node(s),c->rem.map),x;
  Symbol hw=term(at,h,w),ez=term(at,E,z);
  Theorem in=four_color_patch_preimage(p,&c->rem,hw,logic_weaken(g,b->other),&x);
  Theorem xIn=logic_and_left(in),xRead=logic_and_right(in);
  Theorem equality=change_entry(at,h,adjacent,w,ez);
  Theorem match=chain(logic_eq_symmetry(equality),logic_eq_symmetry(xRead));
  Theorem guard=bool_implications_conjoin(logic_weaken(g,a->live),xIn);
  Theorem law=four_color_patch_fact(p,"patch-seam",pair(z,x),guard);
  Theorem tags=rewrite(match,law);
  Symbol y=term(at,N,x),Jx=term(at,j,x),Jy=term(at,j,y),space=patch_face_class(c,PATCH_AMBIENT_ROLE,Jx);
  Symbol root=patch_face_class(c,PATCH_AMBIENT_ROLE,hw);
  Theorem other=fol_object_congruence(tags,set_in(context.Bvar0,ctx_lift(root)));
  Theorem from=rewrite(ambient,other);
  Theorem image=fol_object_congruence(logic_eq_symmetry(xRead),term(c->orbit,ctx_lift(c->space[0]),context.Bvar0));
  Theorem member=fol_align_conclusion(member_set(from,image,Jy),set_in(Jy,space));
  MapStructure rem=four_color_patch_map(p,c->rem.map,PATCH_REMAINDER_ROLE);
  Theorem yIn=four_color_patch_permutation_value(p,&rem.node,x,xIn);
  Theorem together=patch_bridge_remainder_pull(c,x,y,xIn,yIn,member);
  return patch_node_pair_bridge(c,x,xIn,together,bridgeless);
}

static Theorem patch_bridge_faces_adjacent(const PatchFaces *c,Symbol x,Symbol y,Theorem xIn,Theorem yIn,
                                          const PatchBoundaryFace *a,const PatchBoundaryFace *b,Theorem same,Theorem chord,Theorem bridgeless){
  const Patch *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(same)->x,at=p->at,pre=a->point,post=b->point,h=c->disk.graph;
  Symbol A=term(at,h,x),B=term(at,h,y),u=term(at,h,pre),v=term(at,h,post);
  Theorem together=patch_face_same(c,PATCH_AMBIENT_ROLE,A,B,same);
  Theorem aFace=patch_face_same(c,PATCH_AMBIENT_ROLE,A,u,a->tagged);
  Theorem bFace=patch_face_same(c,PATCH_AMBIENT_ROLE,B,v,b->tagged);
  Theorem uv=chain(chain(logic_eq_symmetry(aFace),together),bFace);
  Theorem uIn=four_color_patch_into_ambient(p,&c->disk,PATCH_DISK_SIDE,pre,a->live);
  Theorem vIn=four_color_patch_into_ambient(p,&c->disk,PATCH_DISK_SIDE,post,b->live);
  Theorem prev=member_set(patch_face_self(c,PATCH_AMBIENT_ROLE,u,uIn),uv,u);
  Theorem next=member_set(patch_face_self(c,PATCH_AMBIENT_ROLE,v,vIn),logic_eq_symmetry(uv),v);
  Theorem xEq=patch_face_same(c,PATCH_DISK_ROLE,x,pre,a->face);
  Theorem yEq=patch_face_same(c,PATCH_DISK_ROLE,y,post,b->face);
  Theorem xAt=member_set(patch_face_self(c,PATCH_DISK_ROLE,x,xIn),xEq,x);
  Theorem yAt=member_set(patch_face_self(c,PATCH_DISK_ROLE,y,yIn),yEq,y);
  Symbol agree=require_map_face_adjacent(s);
  Theorem def=opened(agree,c->disk.map,pair(pre,post));
  Theorem left=patch_face_display(c,PATCH_DISK_ROLE,pre,x,xAt,false);
  Theorem right=patch_face_display(c,PATCH_DISK_ROLE,post,y,yAt,false);
  Theorem pairExists=fol_exists_intro(get_thm(def)->f,x,bool_implications_conjoin(left,right));
  Theorem adjacency=fol_rewrite_reverse(pairExists,def);
  Theorem restriction=apply(fol_all_eliminate(logic_weaken(g,chord),pair(pre,post)),bool_implications_conjoin(a->seam,b->seam));
  Theorem choices=apply(restriction,adjacency);
  ThmBody pick=view(get_thm(choices)->y,boolean.Or);
  Symbol one=both(g,pick.x),two=both(g,pick.y);
  Theorem first=patch_adjacent_seam_contradiction(c,a,b,logic_and_right(logic_assume(one)),logic_weaken(one,prev),bridgeless);
  Theorem second=patch_adjacent_seam_contradiction(c,b,a,logic_and_right(logic_assume(two)),logic_weaken(two,next),bridgeless);
  return logic_or_cases(choices,first,second);
}

static Theorem patch_bridge_disk_faces(const PatchFaces *c,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem bridge,
                                       Theorem disk,Theorem rem,Theorem chord){
  const Patch *p=c->p;Symbol g=get_thm(xIn)->x,b=context.Bvar0,h=c->disk.graph;
  Symbol A=term(p->at,h,x),B=term(p->at,h,y),R=c->disk.range,J=p->remImage;
  Symbol dx=patch_face_class(c,PATCH_DISK_ROLE,x),dy=patch_face_class(c,PATCH_DISK_ROLE,y);
  Symbol tests[2]={quant_exists_and(set_in(b,ctx_lift(dx)),set_in(b,ctx_lift(R))),quant_exists_and(set_in(b,ctx_lift(dy)),set_in(b,ctx_lift(R)))};
  Symbol first=both(g,tests[0]),second=both(g,neg(tests[0]));
  Theorem off=patch_count_seam_absent(dx,R,logic_and_right(logic_assume(second)));
  Theorem shape=four_color_patch_fact(p,"patch-disk-face-interior",x,bool_implications_conjoin(logic_weaken(second,xIn),off));
  Theorem image=member_set(logic_weaken(second,bridge),logic_and_left(shape),B);
  Theorem conflict=patch_bridge_image_cancel(c,x,y,logic_weaken(second,yIn),image);
  Theorem bound=apply(fol_all_eliminate(logic_weaken(second,disk),x),logic_weaken(second,xIn));
  Theorem no=logic_contradiction(conflict,fol_align_conclusion(bound,neg(get_thm(conflict)->y)),boolean.False);

  Symbol yes=both(first,tests[1]),bad=both(first,neg(tests[1]));
  PatchBoundaryFace a=patch_bridge_boundary_face(c,x,logic_weaken(yes,xIn),logic_extract(yes,tests[0]));
  PatchBoundaryFace w=patch_bridge_boundary_face(c,y,logic_weaken(yes,yIn),logic_and_right(logic_assume(yes)));
  Theorem two=patch_bridge_faces_adjacent(c,x,y,logic_weaken(yes,xIn),logic_weaken(yes,yIn),&a,&w,logic_weaken(yes,bridge),chord,rem);
  PatchBoundaryFace exists=patch_bridge_boundary_face(c,x,logic_weaken(bad,xIn),logic_extract(bad,tests[0]));
  Theorem disjoint=patch_count_seam_absent(dy,R,logic_and_right(logic_assume(bad)));
  Theorem rule=four_color_patch_fact(p,"patch-disk-face-interior",y,bool_implications_conjoin(logic_weaken(bad,yIn),disjoint));
  Theorem eq=patch_face_same(c,PATCH_AMBIENT_ROLE,A,B,logic_weaken(bad,bridge));
  Symbol marker=term(p->at,h,exists.point),Y0=patch_face_class(c,PATCH_AMBIENT_ROLE,B);
  Theorem member=member_set(exists.tagged,eq,marker);
  Theorem imageDef=opened(require_function_image(p->s),c->rem.graph,c->rem.graph);
  Theorem apart=fol_rewrite(logic_and_right(rule),proof_congruence(sets.Disjoint,proof_refl(Y0),imageDef));
  Theorem outside=set_disjoint_member(Y0,J,marker,apart,member);
  Theorem clashed=logic_contradiction(exists.other,fol_align_conclusion(outside,neg(get_thm(exists.other)->y)),boolean.False);
  Theorem cases=logic_or_cases(truth(first,proof_symm(bool_or_complement(tests[1]))),two,clashed);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(tests[0]))),cases,no);
}

static Theorem patch_bridge_ambient_case(const PatchFaces *c,Symbol z,Theorem in,Theorem hit,Theorem known,Theorem disk,Theorem rem,Theorem chord,bool remainder){
  const Patch *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(in)->x,b=context.Bvar0,at=p->at,E=unary(require_map_edge(s),p->ambientMap);
  Symbol A=patch_face_class(c,PATCH_AMBIENT_ROLE,z),v=term(at,E,z),x;
  const PatchSide *side=remainder?&c->rem:&c->disk;
  unsigned role=remainder?PATCH_REMAINDER_ROLE:PATCH_DISK_ROLE;
  Theorem selected=known,other=0;
  if(!remainder){
    Theorem cover=apply(patch_face_fact(c,"patch-cover-overlap",X,Y,g),logic_weaken(g,p->valid));
    Theorem all=member_set(in,logic_eq_symmetry(logic_and_left(cover)),z);
    Theorem branches=fol_rewrite(all,set_union2_membership(z,p->diskImage,p->remImage));
    Symbol left=set_in(z,p->diskImage),right=set_in(z,p->remImage);
    Symbol a=both(g,left),h=both(g,right);
    Theorem bad=logic_contradiction(logic_and_right(logic_assume(h)),logic_weaken(h,known),left);
    selected=logic_or_cases(branches,logic_and_right(logic_assume(a)),bad);
  }
  Theorem read=four_color_patch_preimage(p,side,z,selected,&x);
  Theorem live=logic_and_left(read),tag=logic_and_right(read);
  Symbol hx=term(at,side->graph,x);
  if(!remainder){
    Theorem absent=rewrite(known,fol_object_congruence(logic_eq_symmetry(tag),neg(set_in(b,ctx_lift(p->remImage)))));
    Theorem seam=four_color_patch_fact(p,"patch-disk-seam",x,live);
    seam=fol_align_conclusion(seam,eq_value(set_in(hx,p->remImage),set_in(x,side->range)));
    other=rewrite(absent,negate_eq(seam));
  }
  Symbol source=unary(require_map_edge(s),side->map),y=term(at,source,x),hy=term(at,side->graph,y);
  MapStructure structure=four_color_patch_map(p,side->map,role);
  Theorem yIn=four_color_patch_permutation_value(p,&structure.edge,x,live);
  Theorem preserve=fol_all_eliminate(logic_weaken(g,p->edgePreserved[remainder]),x);
  Theorem facts=remainder?live:bool_implications_conjoin(live,other);
  Theorem value=apply(preserve,facts);
  Theorem alignment=fol_object_congruence(tag,term(at,ctx_lift(E),b));
  Theorem image=chain(value,alignment);
  Theorem P=fol_object_congruence(logic_eq_symmetry(image),set_in(b,ctx_lift(A)));
  Theorem Q=fol_object_congruence(logic_eq_symmetry(tag),term(c->orbit,ctx_lift(c->space[0]),b));
  Theorem target=member_set(rewrite(fol_align_conclusion(hit,set_in(v,A)),P),Q,hy);
  if(!remainder)return patch_bridge_disk_faces(c,x,y,live,yIn,target,disk,rem,chord);
  Theorem local=patch_bridge_remainder_pull(c,x,y,live,yIn,target);
  Theorem forbids=apply(fol_all_eliminate(logic_weaken(g,rem),x),live);
  return logic_contradiction(local,fol_align_conclusion(forbids,neg(get_thm(local)->y)),boolean.False);
}

static Theorem patch_bridge_ambient(const PatchFaces *c,Theorem disk,Theorem rem,Theorem chord){
  const Patch *p=c->p;DefinitionState *s=p->s;Symbol g=p->g,m=p->ambientMap,at=p->at,E=unary(require_map_edge(s),m);
  Theorem def=opened(require_map_bridgeless(s),m,m);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false),y=term(at,E,z),A=patch_face_class(c,PATCH_AMBIENT_ROLE,z);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),test=set_in(y,A),k=both(h,test),case_=set_in(z,p->remImage);
  Symbol on=both(k,case_),off=both(k,neg(case_));
  Theorem in=logic_and_right(logic_assume(h)),hit=logic_and_right(logic_assume(k));
  Theorem first=patch_bridge_ambient_case(c,z,logic_weaken(on,in),logic_weaken(on,hit),logic_and_right(logic_assume(on)),disk,rem,chord,true);
  Theorem second=patch_bridge_ambient_case(c,z,logic_weaken(off,in),logic_weaken(off,hit),logic_and_right(logic_assume(off)),disk,rem,chord,false);
  Theorem clash=logic_or_cases(truth(k,proof_symm(bool_or_complement(case_))),first,second);
  Theorem closed=fol_all_intro(all,logic_curry(fol_align_conclusion(patch_bridge_no(test,clash),row.y)));
  return fol_rewrite_reverse(closed,def);
}

static Theorem patch_bridgeless_theorem(DefinitionState *s,const char *name,Symbol statement){
  bool fromSides=!strcmp(name,"patch-bridgeless-from-sides");
  const char *const common[]={"map-permutations","permutation-closed-carrier","map-rotation-products",
    "patch-disk-face-orbit","patch-remainder-face-orbit","orbit-closed","orbit-equal","orbit-subset","orbit-self"};
  for(unsigned i=0;i<sizeof(common)/sizeof(*common);++i)(void)four_color_finitary_fact(s,common[i],X,Y);
  if(fromSides){
    const char *const laws[]={"patch-disk-face-interior","patch-disk-seam","patch-cover-overlap","patch-seam"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)fun_inverse_readback(X,Y);
  }
  (void)fun_apply_range(X,Y);(void)fun_injective_values(X,Y,X);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},
    {require_list_map(s),2,2},{require_list_length(s),0,1},{require_is_list(s),0,1},{require_select(s),2,2},
    {require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},{require_permutation_on(s),0,2},
    {four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),0,1},{four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY),0,1},
    {require_closed_under(s),0,2},{require_finite_orbit(s),0,2},{require_map_face_orbit(s),0,2},{sets.Disjoint,0,2},
    {require_map_bridgeless(s),0,1},{require_map_chordless_edge_boundary(s),0,2},{require_map_face_adjacent(s),0,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x),input=logic_and_right(given);
  Patch p=four_color_patch_data(s,logic_and_left(given));
  PatchFaces c=patch_faces(&p);
  Symbol op=require_map_bridgeless(s);
  Theorem result;
  if(fromSides){
    Theorem tail=logic_and_right(input);
    Theorem disk=fol_rewrite(logic_and_left(input),opened(op,c.disk.map,c.disk.map));
    Theorem rem=fol_rewrite(logic_and_left(tail),opened(op,c.rem.map,c.rem.map));
    Theorem chord=fol_rewrite(logic_and_right(tail),opened(require_map_chordless_edge_boundary(s),c.disk.map,c.disk.word));
    result=patch_bridge_ambient(&c,disk,rem,chord);
  }else{
    Theorem local=fol_rewrite(input,opened(op,p.ambientMap,p.ambientMap));
    Theorem disk=patch_side_bridgeless(&c,local,false),rem=patch_side_bridgeless(&c,local,true);
    result=bool_implications_conjoin(disk,rem);
  }
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return result;
}
