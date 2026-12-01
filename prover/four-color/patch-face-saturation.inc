typedef struct {
  const PatchFaces *face;
  Symbol class,remImage,attached,diskImage,combined,body;
  Theorem shape,closed,below;
} PatchFaceSaturation;

static Theorem patch_face_image_take(Symbol carrier,Symbol body,Symbol y,Theorem in,Symbol *x){
  Symbol g=get_thm(in)->x;
  Theorem exists=fol_rewrite(in,set_image_membership(y,carrier,body));
  *x=fol_witness(get_thm(exists)->y,true);
  Theorem point=fol_exists_eliminate(exists);
  Theorem evaluated=truth(g,eq_introduce(fol_value(*x,body)));
  return bool_implications_conjoin(logic_and_left(point),chain(logic_and_right(point),evaluated));
}

static Theorem patch_face_image_put(Symbol carrier,Symbol body,Symbol y,Symbol x,Theorem in,Theorem equal){
  Symbol g=get_thm(in)->x;
  Theorem rule=set_image_membership(y,carrier,body);
  Theorem evaluated=truth(g,eq_introduce(proof_symm(fol_value(x,body))));
  Theorem exists=fol_exists_intro(get_thm(rule)->f,x,bool_implications_conjoin(in,chain(equal,evaluated)));
  return fol_rewrite_reverse(exists,rule);
}

static Theorem patch_saturation_attach_unpack(const PatchFaceSaturation *v,Symbol u,Theorem in){
  Theorem opening=proof_congruence(sets.In,proof_refl(u),v->shape);
  Theorem raw=fol_rewrite(in,opening);
  return fol_rewrite(raw,patch_fibre_membership(v->face->carrier[1],v->body,u));
}

static Theorem patch_saturation_attach_put(const PatchFaceSaturation *v,Symbol u,Symbol z,
                                           Theorem live,Theorem seam,Theorem inRem,Theorem inFace){
  const PatchFaces *c=v->face;
  Symbol raw=get_thm(v->shape)->f;
  Theorem choose=patch_fibre_membership(c->carrier[1],v->body,u);
  Symbol formula=view(get_thm(choose)->f,boolean.And).y;
  Theorem data=bool_implications_conjoin(seam,bool_implications_conjoin(inRem,inFace));
  Theorem local=fol_exists_intro(formula,z,data);
  Theorem entry=patch_fibre_member(c->carrier[1],v->body,u,live,local);
  Theorem cast=proof_congruence(sets.In,proof_refl(u),v->shape);
  return fol_rewrite_reverse(fol_align_conclusion(entry,set_in(u,raw)),cast);
}

static Theorem patch_saturation_attach_step(const PatchFaceSaturation *v,Symbol u,Theorem in){
  const PatchFaces *c=v->face;const Patch *p=c->p;
  Symbol g=get_thm(in)->x,f=c->graph[1],next=term(p->at,f,u),D=c->carrier[1];
  Theorem info=patch_saturation_attach_unpack(v,u,in),inside=logic_and_right(info);
  Symbol z=fol_witness(get_thm(inside)->y,true);
  Theorem root=fol_exists_eliminate(inside),seam=logic_and_left(root),pair=logic_and_right(root);
  Theorem live=patch_face_step(c,D,f,u,c->closed[1],logic_and_left(info));
  Theorem typed=patch_face_display(c,PATCH_DISK_ROLE,z,u,logic_and_right(pair),true);
  Symbol orbit=patch_face_class(c,PATCH_DISK_ROLE,z);
  Theorem output=patch_face_step(c,orbit,f,u,patch_face_closed(c,PATCH_DISK_ROLE,z,g),typed);
  Theorem display=patch_face_display(c,PATCH_DISK_ROLE,z,next,output,false);
  return patch_saturation_attach_put(v,next,z,live,seam,logic_and_left(pair),display);
}

static Theorem patch_saturation_attach_seam(const PatchFaceSaturation *v,Symbol u,Theorem in,Theorem seam){
  const PatchFaces *c=v->face;const Patch *p=c->p;
  Symbol b=context.Bvar0;
  Theorem info=patch_saturation_attach_unpack(v,u,in),inside=logic_and_right(info);
  Symbol z=fol_witness(get_thm(inside)->y,true);
  Theorem root=fol_exists_eliminate(inside),rim=logic_and_left(root),parts=logic_and_right(root);
  Theorem guard=bool_implications_conjoin(rim,bool_implications_conjoin(seam,logic_and_right(parts)));
  Theorem same=four_color_patch_fact(p,"patch-disk-face-simple",pair(z,u),guard);
  Theorem shift=fol_object_congruence(same,set_in(term(p->at,ctx_lift(c->disk.graph),b),ctx_lift(v->remImage)));
  return rewrite(logic_and_left(parts),shift);
}

static Theorem patch_saturation_union_put(const PatchFaceSaturation *v,Symbol z,Theorem in,bool disk){
  Symbol other=set_in(z,disk?v->remImage:v->diskImage);
  Theorem joined=logic_or_intro(in,other,disk);
  return fol_rewrite_reverse(fol_align_conclusion(joined,get_thm(set_union2_membership(z,v->remImage,v->diskImage))->f),
    set_union2_membership(z,v->remImage,v->diskImage));
}

static Theorem patch_saturation_remainder_step(const PatchFaceSaturation *v,Symbol z,Theorem in){
  const PatchFaces *c=v->face;const Patch *p=c->p;
  Symbol g=get_thm(in)->x,b=context.Bvar0,at=p->at,j=c->rem.graph,h=c->disk.graph;
  Symbol f=c->graph[2],F=c->graph[0],x;
  Theorem pre=patch_face_image_take(v->class,c->rem.body,z,in,&x);
  Symbol y=term(at,f,x),a=term(at,j,x),out=term(at,F,a);
  Theorem xC=logic_and_left(pre),tag=logic_and_right(pre);
  Theorem live=subset_at(v->class,c->carrier[2],x,v->below,xC);
  Theorem yIn=patch_face_step(c,c->carrier[2],f,x,c->closed[2],live);
  Theorem yC=patch_face_step(c,v->class,f,x,v->closed,xC);
  Symbol test=set_in(y,c->rem.range),on=both(g,test),off=both(g,neg(test));

  Theorem no=logic_and_right(logic_assume(off));
  Theorem step=four_color_patch_fact(p,"patch-remainder-face-off-boundary",x,bool_implications_conjoin(logic_weaken(off,live),no));
  Theorem point=patch_face_image_put(v->class,c->rem.body,out,y,logic_weaken(off,yC),logic_eq_symmetry(step));
  Theorem first=patch_saturation_union_put(v,out,point,false);

  Theorem yes=logic_and_right(logic_assume(on));
  PatchSeamPoint u=patch_face_disk_seam(c,y,logic_weaken(on,yIn),yes);
  Theorem mix=patch_face_mixed_read(c,x,logic_weaken(on,live),&u);
  Symbol Fd=c->graph[1],t=term(at,Fd,u.point),w=term(at,h,u.point);
  Theorem inRem=patch_face_image_put(v->class,c->rem.body,w,y,logic_weaken(on,yC),u.tag);
  Theorem tIn=patch_face_step(c,c->carrier[1],Fd,u.point,c->closed[1],u.typed);
  Symbol orbit=patch_face_class(c,PATCH_DISK_ROLE,u.point);
  Theorem self=patch_face_self(c,PATCH_DISK_ROLE,u.point,u.typed);
  Theorem tOn=patch_face_step(c,orbit,Fd,u.point,patch_face_closed(c,PATCH_DISK_ROLE,u.point,on),self);
  Theorem disp=patch_face_display(c,PATCH_DISK_ROLE,u.point,t,tOn,false);
  Theorem attach=patch_saturation_attach_put(v,t,u.point,tIn,u.seam,inRem,disp);
  Theorem im=patch_face_image_put(v->attached,c->disk.body,out,t,attach,logic_eq_symmetry(mix));
  Theorem second=patch_saturation_union_put(v,out,im,true);

  Theorem result=logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),second,first);
  Symbol transport=set_in(term(at,ctx_lift(F),b),ctx_lift(v->combined));
  return rewrite(result,fol_object_congruence(logic_eq_symmetry(tag),transport));
}

static Theorem patch_saturation_disk_step(const PatchFaceSaturation *v,Symbol z,Theorem in){
  const PatchFaces *c=v->face;const Patch *p=c->p;
  Symbol g=get_thm(in)->x,b=context.Bvar0,at=p->at,h=c->disk.graph,u;
  Theorem pre=patch_face_image_take(v->attached,c->disk.body,z,in,&u);
  Symbol a=term(at,h,u),f=c->graph[1],F=c->graph[0],out=term(at,F,a),test=set_in(u,c->disk.range);
  Symbol on=both(g,test),off=both(g,neg(test));
  Theorem attached=logic_and_left(pre),tag=logic_and_right(pre);
  Theorem known=patch_saturation_attach_seam(v,u,logic_weaken(on,attached),logic_and_right(logic_assume(on)));
  Theorem first=patch_saturation_remainder_step(v,a,known);

  Theorem local=logic_weaken(off,attached);
  Theorem live=logic_and_left(patch_saturation_attach_unpack(v,u,local));
  Theorem next=patch_saturation_attach_step(v,u,local);
  Theorem outEq=four_color_patch_fact(p,"patch-disk-face-off-boundary",u,bool_implications_conjoin(live,logic_and_right(logic_assume(off))));
  Theorem member=patch_face_image_put(v->attached,c->disk.body,out,term(at,f,u),next,logic_eq_symmetry(outEq));
  Theorem second=patch_saturation_union_put(v,out,member,true);
  Theorem result=logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),first,second);
  Symbol transport=set_in(term(at,ctx_lift(F),b),ctx_lift(v->combined));
  return rewrite(result,fol_object_congruence(logic_eq_symmetry(tag),transport));
}

static Theorem patch_saturation_closed(const PatchFaceSaturation *v){
  const Patch *p=v->face->p;Symbol g=p->g;
  Theorem def=opened(v->face->closedOp,v->combined,v->face->graph[0]);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),inRem=set_in(z,v->remImage),inDisk=set_in(z,v->diskImage);
  Symbol a=both(h,inRem),b=both(h,inDisk);
  Theorem member=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(z,v->combined));
  Theorem cases=fol_rewrite(member,set_union2_membership(z,v->remImage,v->diskImage));
  Theorem fromRem=patch_saturation_remainder_step(v,z,logic_and_right(logic_assume(a)));
  Theorem fromDisk=patch_saturation_disk_step(v,z,logic_and_right(logic_assume(b)));
  Theorem apply=logic_or_cases(cases,fromRem,fromDisk);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(apply,row.y))),def);
}

static Theorem patch_face_image_bound(const PatchFaces *c,const PatchSide *side,unsigned kind,Symbol source,Symbol target,Theorem subset){
  const Patch *p=c->p;
  Symbol g=get_thm(subset)->x,b=context.Bvar0,image=set_image(source,side->body),z=set_subset_witness(image,target),x;
  Symbol h=both(g,set_in(z,image));
  Theorem point=patch_face_image_take(source,side->body,z,logic_and_right(logic_assume(h)),&x);
  Theorem live=subset_at(source,side->carrier,x,subset,logic_and_left(point));
  Theorem member=kind<2?four_color_patch_into_ambient(p,side,kind,x,live):four_color_patch_image_member(p,side,x,live);
  Theorem move=fol_object_congruence(logic_eq_symmetry(logic_and_right(point)),set_in(b,ctx_lift(target)));
  return set_subset_intro(image,target,logic_curry(rewrite(member,move)));
}

static PatchFaceSaturation patch_saturation_data(const PatchFaces *c,Symbol root){
  const Patch *p=c->p;DefinitionState *s=p->s;Symbol g=p->g;
  Symbol face=patch_face_class(c,PATCH_REMAINDER_ROLE,root);
  Symbol select=require_patch_disk_faces_at_remainder_face(s);
  Symbol attached=term(select,X,face),i=set_image(face,c->rem.body),j=set_image(attached,c->disk.body);
  Theorem shape=opened(select,X,face);
  ThmBody def=view(get_thm(shape)->f,require_select(s));
  Theorem below=patch_face_subset(c,PATCH_REMAINDER_ROLE,root,g);
  Theorem close=patch_face_closed(c,PATCH_REMAINDER_ROLE,root,g);
  return (PatchFaceSaturation){.face=c,.class=face,.remImage=i,.attached=attached,.diskImage=j,.combined=set_union2(i,j),
    .body=def.y,.shape=shape,.closed=close,.below=below};
}

static Theorem patch_saturation_subset(const PatchFaceSaturation *v){
  const PatchFaces *c=v->face;const Patch *p=c->p;
  Symbol g=p->g,b=context.Bvar0,A=c->carrier[0],D=c->carrier[1];
  Theorem part=truth(g,set_select_subset(D,v->body));
  Theorem named=truth(g,eq_introduce(proof_symm(v->shape)));
  Theorem bound=rewrite(part,fol_object_congruence(named,set_subset(b,ctx_lift(D))));
  Theorem disk=patch_face_image_bound(c,&c->disk,PATCH_DISK_SIDE,v->attached,A,bound);
  Theorem rem=patch_face_image_bound(c,&c->rem,PATCH_REMAINDER_SIDE,v->class,A,v->below);
  return apply(truth(g,set_union_subset(v->remImage,v->diskImage,A)),bool_implications_conjoin(rem,disk));
}

static Theorem patch_saturation_disk_intersect(const PatchFaceSaturation *v,Symbol z,Theorem image,Theorem rem){
  const PatchFaces *c=v->face;const Patch *p=c->p;Symbol b=context.Bvar0,u;
  Theorem point=patch_face_image_take(v->attached,c->disk.body,z,image,&u);
  Theorem info=patch_saturation_attach_unpack(v,u,logic_and_left(point));
  Theorem move=fol_object_congruence(logic_and_right(point),set_in(b,ctx_lift(p->remImage)));
  Theorem y=rewrite(rem,move);
  Theorem atSeam=patch_seam_in_other(p,&c->disk,PATCH_DISK_SIDE,u,logic_and_left(info),y,false);
  Theorem here=patch_saturation_attach_seam(v,u,logic_and_left(point),atSeam);
  Theorem back=fol_object_congruence(logic_eq_symmetry(logic_and_right(point)),set_in(b,ctx_lift(v->remImage)));
  return rewrite(here,back);
}

static Theorem patch_remainder_face_orbit_from_ambient(const PatchFaceSaturation *v,Symbol x,Theorem live){
  const PatchFaces *c=v->face;const Patch *p=c->p;DefinitionState *s=p->s;Symbol g=get_thm(live)->x;
  Symbol a=term(p->at,c->rem.graph,x),ambient=patch_face_class(c,PATCH_AMBIENT_ROLE,a);
  Symbol meet=term(require_intersection(s),ambient,p->remImage),z=set_subset_witness(meet,v->remImage);
  Theorem own=patch_face_self(c,PATCH_REMAINDER_ROLE,x,live);
  Theorem point=patch_face_image_put(v->class,c->rem.body,a,x,own,truth(g,eq_reflexive(a)));
  Theorem member=patch_saturation_union_put(v,a,point,false);
  Theorem closure=patch_saturation_closed(v);
  Theorem cover=patch_face_least(c,PATCH_AMBIENT_ROLE,a,v->combined,patch_saturation_subset(v),closure,member);
  Symbol h=both(g,set_in(z,meet)),diskImage=set_in(z,v->diskImage);
  Theorem in=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,ambient,p->remImage));
  Theorem together=subset_at(ambient,v->combined,z,cover,logic_and_left(in));
  Theorem cases=fol_rewrite(together,set_union2_membership(z,v->remImage,v->diskImage));
  Symbol first=both(h,set_in(z,v->remImage)),second=both(h,diskImage);
  Theorem other=patch_saturation_disk_intersect(v,z,logic_and_right(logic_assume(second)),logic_weaken(second,logic_and_right(in)));
  Theorem goal=logic_or_cases(cases,logic_and_right(logic_assume(first)),other);
  return set_subset_intro(meet,v->remImage,logic_curry(goal));
}

static Theorem patch_remainder_face_orbit_into_ambient(const PatchFaceSaturation *v,Symbol x,Theorem live){
  const PatchFaces *c=v->face;const Patch *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(live)->x,b=context.Bvar0,h=c->rem.graph,a=term(p->at,h,x),D=c->carrier[2];
  Symbol A=patch_face_class(c,PATCH_AMBIENT_ROLE,a),meet=term(require_intersection(s),A,p->remImage);
  Symbol body=set_in(term(p->at,ctx_lift(h),b),ctx_lift(A)),preimage=set_select(D,body);
  Theorem point=four_color_patch_into_ambient(p,&c->rem,PATCH_REMAINDER_SIDE,x,live);
  Theorem at=patch_face_self(c,PATCH_AMBIENT_ROLE,a,point);
  Theorem in=patch_fibre_member(D,body,x,live,at);
  Theorem closed=patch_face_preimage_closed(c,a,body,true);
  Theorem reach=patch_face_least(c,PATCH_REMAINDER_ROLE,x,preimage,truth(g,set_select_subset(D,body)),closed,in);
  Symbol z=set_subset_witness(v->remImage,meet),u;
  Symbol k=both(g,set_in(z,v->remImage));
  Theorem origin=patch_face_image_take(v->class,c->rem.body,z,logic_and_right(logic_assume(k)),&u);
  Theorem inside=subset_at(v->class,preimage,u,reach,logic_and_left(origin));
  Theorem data=fol_rewrite(inside,patch_fibre_membership(D,body,u));
  Theorem old=four_color_patch_image_member(p,&c->rem,u,logic_and_left(data));
  Theorem tag=logic_eq_symmetry(logic_and_right(origin));
  Theorem amb=rewrite(logic_and_right(data),fol_object_congruence(tag,set_in(b,ctx_lift(A))));
  Theorem r=rewrite(old,fol_object_congruence(tag,set_in(b,ctx_lift(p->remImage))));
  Theorem out=fol_rewrite_reverse(bool_implications_conjoin(amb,r),set_intersection_membership(z,A,p->remImage));
  return set_subset_intro(v->remImage,meet,logic_curry(out));
}

static Theorem patch_remainder_face_orbit(const PatchFaces *c,Theorem live){
  const Patch *p=c->p;DefinitionState *s=p->s;
  Symbol x=Y,a=term(p->at,c->rem.graph,x),ambient=patch_face_class(c,PATCH_AMBIENT_ROLE,a);
  Symbol meet=term(require_intersection(s),ambient,p->remImage);
  PatchFaceSaturation data=patch_saturation_data(c,x);
  Theorem left=patch_remainder_face_orbit_from_ambient(&data,x,live);
  Theorem right=patch_remainder_face_orbit_into_ambient(&data,x,live);
  return fol_rewrite(bool_implications_conjoin(left,right),set_extensionality(meet,data.remImage));
}
