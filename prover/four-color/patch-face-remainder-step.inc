typedef struct {
  Symbol point;
  Theorem typed,seam,tag;
} PatchSeamPoint;

static Theorem patch_seam_in_other(const Patch *p,const PatchSide *side,unsigned kind,Symbol x,Theorem live,Theorem property,bool toOther){
  Symbol g=get_thm(live)->x;
  Symbol y=term(p->at,side->graph,x),image=kind?p->diskImage:p->remImage;
  const char *name=kind?"patch-remainder-seam":"patch-disk-seam";
  Theorem rule=four_color_patch_fact(p,name,x,live);
  Theorem law=fol_align_conclusion(rule,eq_value(set_in(y,image),set_in(x,side->range)));
  if(toOther)law=logic_eq_symmetry(law);
  return rewrite(logic_weaken(g,property),law);
}

static PatchSeamPoint patch_face_disk_seam(const PatchFaces *c,Symbol x,Theorem live,Theorem seam){
  const Patch *p=c->p;Symbol b=context.Bvar0,z,out=term(p->at,c->rem.graph,x);
  Theorem other=patch_seam_in_other(p,&c->rem,PATCH_REMAINDER_SIDE,x,live,seam,true);
  Theorem read=four_color_patch_preimage(p,&c->disk,out,other,&z);
  Theorem own=four_color_patch_image_member(p,&c->rem,x,live);
  Theorem tag=logic_and_right(read),typed=logic_and_left(read);
  Theorem cover=rewrite(own,fol_object_congruence(logic_eq_symmetry(tag),set_in(b,ctx_lift(p->remImage))));
  Theorem diskRim=patch_seam_in_other(p,&c->disk,PATCH_DISK_SIDE,z,typed,cover,false);
  return (PatchSeamPoint){.point=z,.typed=typed,.seam=diskRim,.tag=tag};
}

static Theorem patch_face_mixed_read(const PatchFaces *c,Symbol x,Theorem live,const PatchSeamPoint *match){
  const Patch *p=c->p;
  Theorem guard=bool_implications_conjoin(match->typed,live);
  Theorem formula=four_color_patch_fact(p,"patch-mixed-face",pair(match->point,x),guard);
  return rewrite(match->tag,logic_eq_symmetry(formula));
}

static Theorem patch_remainder_face_one(const PatchFaces *c,Symbol x,Theorem live){
  const Patch *p=c->p;
  Symbol g=get_thm(live)->x,b=context.Bvar0,at=p->at,j=c->rem.graph,f=c->graph[2],F=c->graph[0];
  Symbol y=term(at,f,x),a=term(at,j,x),target=term(at,j,y),q=term(at,F,a);
  Symbol ambient=patch_face_class(c,PATCH_AMBIENT_ROLE,a),test=set_in(y,c->rem.range);
  Symbol on=both(g,test),off=both(g,neg(test));
  Theorem yIn=patch_face_step(c,c->carrier[2],f,x,c->closed[2],live);
  Theorem aIn=four_color_patch_into_ambient(p,&c->rem,PATCH_REMAINDER_SIDE,x,live);
  Theorem own=patch_face_self(c,PATCH_AMBIENT_ROLE,a,aIn);
  Theorem next=patch_face_step(c,ambient,F,a,patch_face_closed(c,PATCH_AMBIENT_ROLE,a,g),own);

  Theorem first=four_color_patch_fact(p,"patch-remainder-face-off-boundary",x,bool_implications_conjoin(
    logic_weaken(off,live),logic_and_right(logic_assume(off))));
  Theorem beyond=fol_object_congruence(logic_eq_symmetry(first),set_in(b,ctx_lift(ambient)));
  Theorem direct=rewrite(logic_weaken(off,next),beyond);

  PatchSeamPoint z=patch_face_disk_seam(c,y,logic_weaken(on,yIn),logic_and_right(logic_assume(on)));
  Theorem into=patch_face_mixed_read(c,x,logic_weaken(on,live),&z);
  Symbol r=term(at,c->disk.graph,z.point),w=term(at,c->disk.graph,term(at,c->graph[1],z.point));
  Theorem sr=four_color_patch_fact(p,"patch-disk-face-step-orbit",z.point,z.typed);
  Theorem known=patch_face_display(c,PATCH_AMBIENT_ROLE,r,w,sr,true);
  Theorem stepOrbit=patch_face_same(c,PATCH_AMBIENT_ROLE,r,w,known);
  Theorem aimed=fol_object_congruence(into,term(c->orbit,ctx_lift(c->space[0]),b));
  Theorem wA=chain(stepOrbit,aimed);
  Theorem same=patch_face_same(c,PATCH_AMBIENT_ROLE,a,q,logic_weaken(on,next));
  Theorem align=chain(wA,logic_eq_symmetry(same));
  Theorem rIn=four_color_patch_into_ambient(p,&c->disk,PATCH_DISK_SIDE,z.point,z.typed);
  Theorem self=patch_face_self(c,PATCH_AMBIENT_ROLE,r,rIn);
  Theorem remains=member_set(self,align,r);
  Theorem member=rewrite(remains,fol_object_congruence(z.tag,set_in(b,ctx_lift(ambient))));
  Theorem resolved=logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),member,direct);
  return fol_align_conclusion(resolved,set_in(target,ambient));
}
