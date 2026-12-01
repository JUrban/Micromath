typedef struct {
  const PatchFaces *c;
  Symbol root,side,image;
  Theorem apart;
} PatchInteriorFace;

static Theorem patch_interior_face_closed(const PatchInteriorFace *v){
  const PatchFaces *c=v->c;const Patch *p=c->p;Symbol g=p->g,b=context.Bvar0,F=c->graph[0],f=c->graph[1];
  Theorem def=opened(c->closedOp,v->image,F);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false),x;
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem point=patch_face_image_take(v->side,c->disk.body,z,logic_and_right(logic_assume(h)),&x);
  Symbol hx=term(p->at,c->disk.graph,x),y=term(p->at,f,x),D=c->carrier[1];
  Theorem xIn=subset_at(v->side,D,x,patch_face_subset(c,PATCH_DISK_ROLE,v->root,h),logic_and_left(point));
  Theorem away=set_disjoint_member(v->side,c->disk.range,x,logic_weaken(h,v->apart),logic_and_left(point));
  Theorem step=four_color_patch_fact(p,"patch-disk-face-off-boundary",x,bool_implications_conjoin(xIn,away));
  Theorem next=patch_face_step(c,v->side,f,x,patch_face_closed(c,PATCH_DISK_ROLE,v->root,h),logic_and_left(point));
  Symbol q=term(p->at,F,hx);
  Theorem inside=patch_face_image_put(v->side,c->disk.body,q,y,next,logic_eq_symmetry(step));
  Symbol move=set_in(term(p->at,ctx_lift(F),b),ctx_lift(v->image));
  Theorem proof=rewrite(inside,fol_object_congruence(logic_eq_symmetry(logic_and_right(point)),move));
  Theorem result=fol_all_intro(all,logic_curry(fol_align_conclusion(proof,row.y)));
  return fol_rewrite_reverse(result,def);
}

static Theorem patch_interior_face_apart(const PatchInteriorFace *v){
  const PatchFaces *c=v->c;const Patch *p=c->p;Symbol b=context.Bvar0,g=p->g;
  Theorem def=set_disjoint_definition(v->image,p->remImage);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false),x;
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),D=c->carrier[1],J=p->remImage;
  Theorem member=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(z,v->image));
  Theorem point=patch_face_image_take(v->side,c->disk.body,z,member,&x);
  Theorem xIn=subset_at(v->side,D,x,patch_face_subset(c,PATCH_DISK_ROLE,v->root,h),logic_and_left(point));
  Theorem off=set_disjoint_member(v->side,c->disk.range,x,logic_weaken(h,v->apart),logic_and_left(point));
  Theorem seam=four_color_patch_fact(p,"patch-disk-seam",x,xIn);
  Theorem next=rewrite(off,negate_eq(logic_eq_symmetry(seam)));
  Theorem no=rewrite(next,fol_object_congruence(logic_eq_symmetry(logic_and_right(point)),neg(set_in(b,ctx_lift(J)))));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(no,row.y))),def);
}

static Theorem patch_disk_face_interior(const PatchFaces *c,Theorem live,Theorem apart){
  const Patch *p=c->p;Symbol g=get_thm(live)->x,b=context.Bvar0;
  Symbol x=Y,a=term(p->at,c->disk.graph,x),A=c->carrier[0];
  Symbol side=patch_face_class(c,PATCH_DISK_ROLE,x),ambient=patch_face_class(c,PATCH_AMBIENT_ROLE,a);
  Symbol image=set_image(side,c->disk.body);
  apart=fol_align_conclusion(apart,set_disjoint(side,c->disk.range));
  PatchInteriorFace v={.c=c,.root=x,.side=side,.image=image,.apart=apart};
  Theorem bound=patch_face_subset(c,PATCH_DISK_ROLE,x,g);
  Theorem below=patch_face_image_bound(c,&c->disk,PATCH_DISK_SIDE,side,A,bound);
  Theorem own=patch_face_self(c,PATCH_DISK_ROLE,x,live);
  Theorem self=patch_face_image_put(side,c->disk.body,a,x,own,truth(g,eq_reflexive(a)));
  Theorem closed=patch_interior_face_closed(&v);
  Theorem cover=patch_face_least(c,PATCH_AMBIENT_ROLE,a,image,below,closed,self);
  Symbol z=set_subset_witness(image,ambient),u,h=both(g,set_in(z,image));
  Theorem source=patch_face_image_take(side,c->disk.body,z,logic_and_right(logic_assume(h)),&u);
  Theorem together=patch_face_display(c,PATCH_DISK_ROLE,x,u,logic_and_left(source),false);
  Theorem input=bool_implications_conjoin(logic_weaken(h,live),together);
  Theorem out=four_color_patch_fact(p,"patch-disk-face-orbit",pair(x,u),input);
  Symbol w=term(p->at,c->disk.graph,u);
  Theorem raw=patch_face_display(c,PATCH_AMBIENT_ROLE,a,w,out,true);
  Theorem lifted=fol_object_congruence(logic_eq_symmetry(logic_and_right(source)),set_in(b,ctx_lift(ambient)));
  Theorem small=set_subset_intro(image,ambient,logic_curry(rewrite(raw,lifted)));
  Theorem equality=fol_rewrite(bool_implications_conjoin(cover,small),set_extensionality(ambient,image));
  Theorem disjoint=patch_interior_face_apart(&v);
  Theorem swap=fol_object_congruence(logic_eq_symmetry(equality),set_disjoint(b,ctx_lift(p->remImage)));
  return bool_implications_conjoin(equality,rewrite(disjoint,swap));
}
