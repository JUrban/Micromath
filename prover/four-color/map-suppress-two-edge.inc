/* At a survivor the second branch of the coupled Walkup edge formula can
 * fire only at the original node successor of the cut dart. */
static Theorem no_edge_face_hit(const EdgeCut *cut,Symbol y,Theorem member,
                                Theorem successor,Theorem apart){
  const MapView *m=&cut->before;
  Symbol g=get_thm(member)->x,fe=step(m,FACE,step(m,EDGE,y)),z=cut->cut;
  Symbol test=eq_value(fe,z),h=both(g,test);
  Theorem equal=logic_and_right(logic_assume(h));
  Theorem node=fol_object_congruence(equal,field_body(m,NODE));
  Theorem old=logic_eq_symmetry(logic_and_left(rotations(m,y,logic_weaken(h,member))));
  Theorem same=chain(chain(old,node),logic_weaken(h,successor));
  return reject(test,contradict(same,logic_weaken(h,apart),boolean.False));
}

static Theorem plain_back(const Suppression *v,Symbol y,Theorem member,Theorem equal){
  const MapView *m=&v->cut[0].before;Symbol g=get_thm(equal)->x;
  Theorem twice=logic_and_left(plain_at(v,y,logic_weaken(g,member)));
  return chain(logic_eq_symmetry(twice),fol_object_congruence(equal,field_body(m,EDGE)));
}

static Theorem edge_from_partner(const Suppression *v,Symbol x,Theorem root,Theorem equal){
  const MapView *m=&v->cut[0].before;Symbol g=get_thm(equal)->x;
  Theorem twice=logic_and_left(plain_at(v,x,logic_weaken(g,root)));
  return chain(fol_object_congruence(equal,field_body(m,EDGE)),twice);
}

static Theorem edge_z_after_first(const Suppression *v,Theorem firstZ,Theorem notFixed){
  const EdgeCut *a=&v->cut[0];const MapView *m=&a->before;
  Symbol g=get_thm(firstZ)->x,z=v->z,x=v->x,ez=step(m,EDGE,z),fe=step(m,FACE,ez);
  Theorem values=select_field(cut_values(a,z,firstZ),EDGE);
  Theorem zOld=logic_and_left(read_member(a,z,firstZ));
  Theorem exIn=closed_step(m,EDGE,z,zOld),feIn=closed_step(m,FACE,ez,exIn);
  Theorem nfe=logic_and_left(rotations(m,z,zOld));
  Theorem equal=chain(nfe,truth(g,eq_reflexive(step(m,NODE,x))));
  Theorem feIsX=cancel(m,NODE,fe,x,feIn,a->oldMember,equal);
  return choose_value(choose_value(values,false,notFixed),true,feIsX);
}

static Theorem edge_partner_inequality(const Suppression *v,Theorem xIn,Theorem zIn){
  const MapView *m=&v->cut[0].before;Symbol x=v->x,z=v->z;
  Symbol test=eq_value(step(m,EDGE,z),step(m,EDGE,x)),h=both(v->g,test);
  Theorem equal=logic_and_right(logic_assume(h));
  Theorem same=cancel(m,EDGE,z,x,zIn,xIn,equal);
  return reject(test,contradict(same,logic_weaken(h,v->distinct),boolean.False));
}

static Theorem second_cut_branch(const EdgeCut *cut,Symbol y,Theorem live,Theorem edgeNotFixed,Theorem noHit){
  Theorem row=select_field(cut_values(cut,y,live),EDGE);
  return choose_value(choose_value(row,false,edgeNotFixed),false,noHit);
}

static Theorem suppress_edge(const Suppression *v,Symbol y,Theorem live){
  const EdgeCut *a=&v->cut[0],*b=&v->cut[1];const MapView *m=&a->before,*mid=&a->after;
  Symbol g=get_thm(live)->x,x=v->x,z=v->z,q=step(m,EDGE,x),r=step(m,EDGE,z);
  Symbol ey=step(m,EDGE,y);
  Theorem typed=read_member(b,y,live),first=logic_and_left(typed),awayZ=logic_and_right(typed);
  Theorem old=read_member(a,y,first),yIn=logic_and_left(old),awayX=logic_and_right(old);
  Theorem zIn=logic_and_left(read_member(a,z,logic_weaken(g,b->oldMember)));
  Theorem root=logic_weaken(g,a->oldMember),xNotFixed=logic_and_right(plain_at(v,x,root));
  Theorem zNotFixed=logic_and_right(plain_at(v,z,zIn));
  Theorem n0x=truth(g,eq_reflexive(z));
  Theorem nz=choose_value(select_field(cut_values(a,z,logic_weaken(g,b->oldMember)),NODE),true,logic_weaken(g,v->nz));
  Theorem firstHit=no_edge_face_hit(a,y,yIn,n0x,awayZ),secondHit=no_edge_face_hit(b,y,first,nz,awayZ);
  Theorem e1z=edge_z_after_first(v,logic_weaken(g,b->oldMember),xNotFixed);
  Theorem row=second_cut_branch(a,y,first,xNotFixed,firstHit);
  Theorem full=select_field(cut_values(b,y,live),EDGE);
  Symbol qTest=eq_value(y,q),rTest=eq_value(y,r),tail=ite(rTest,q,ey);
  Symbol yes=both(g,qTest),no=both(g,neg(qTest));
  Theorem isQ=logic_and_right(logic_assume(yes)),notQ=logic_and_right(logic_assume(no));
  Theorem e1q=choose_value(row,true,edge_from_partner(v,x,root,isQ));
  Theorem qNotZ=move_test(z,logic_weaken(yes,awayZ),isQ,false);
  Theorem qNonfixed=move_test(z,qNotZ,logic_eq_symmetry(logic_weaken(yes,e1z)),false);
  Theorem keptAtQ=move_test(z,logic_weaken(yes,zNotFixed),logic_eq_symmetry(e1q),false);
  Theorem atQ=second_cut_branch(b,y,logic_weaken(yes,live),qNonfixed,logic_weaken(yes,secondHit));
  atQ=chain(choose_value(atQ,false,keptAtQ),e1q);
  Theorem goalQ=four_color_walkup_choose(qTest,r,tail,true,isQ);

  Symbol exTest=eq_value(ey,x),hit=both(no,exTest);
  Theorem forcesQ=plain_back(v,y,yIn,logic_and_right(logic_assume(hit)));
  Theorem eyNotX=reject(exTest,contradict(forcesQ,logic_weaken(hit,notQ),boolean.False));
  Theorem e1=choose_value(row,false,eyNotX);
  Symbol atR=both(no,rTest),notR=both(no,neg(rTest));
  Theorem isR=logic_and_right(logic_assume(atR)),offR=logic_and_right(logic_assume(notR));
  Theorem e0r=edge_from_partner(v,z,zIn,isR);
  Theorem e1r=chain(logic_weaken(atR,e1),e0r);
  Theorem rNotX=move_test(x,logic_weaken(atR,awayX),isR,false);
  Symbol qz=eq_value(q,z),withQZ=both(atR,qz);
  Theorem forcesCross=plain_back(v,x,root,logic_and_right(logic_assume(withQZ)));
  Theorem noCross=reject(qz,contradict(logic_eq_symmetry(forcesCross),logic_weaken(withQZ,rNotX),boolean.False));
  Theorem active=move_test(z,noCross,logic_eq_symmetry(logic_weaken(atR,e1z)),false);
  Theorem atRValue=second_cut_branch(b,y,logic_weaken(atR,live),active,logic_weaken(atR,secondHit));
  atRValue=choose_value(atRValue,true,e1r);
  Theorem nFixed=fol_object_congruence(logic_weaken(atR,nz),field_body(mid,EDGE));
  atRValue=chain(chain(atRValue,nFixed),logic_weaken(atR,e1z));
  Theorem goalR=four_color_walkup_choose(rTest,q,ey,true,isR);

  Symbol eyz=eq_value(ey,z),wouldHit=both(notR,eyz);
  Theorem forcesR=plain_back(v,y,yIn,logic_and_right(logic_assume(wouldHit)));
  Theorem eyNotZ=reject(eyz,contradict(forcesR,logic_weaken(wouldHit,offR),boolean.False));
  Symbol e1zTest=eq_value(step(mid,EDGE,z),z);
  Symbol fixed=both(notR,e1zTest),ordinary=both(notR,neg(e1zTest));
  Theorem eq=logic_and_right(logic_assume(fixed)),ne=logic_and_right(logic_assume(ordinary));
  Theorem atFixed=chain(choose_value(full,true,eq),logic_weaken(fixed,e1));
  Theorem atOrdinary=second_cut_branch(b,y,logic_weaken(ordinary,live),ne,logic_weaken(ordinary,secondHit));
  Theorem noBypass=move_test(z,logic_weaken(ordinary,eyNotZ),logic_eq_symmetry(logic_weaken(ordinary,e1)),false);
  atOrdinary=chain(choose_value(atOrdinary,false,noBypass),logic_weaken(ordinary,e1));
  Theorem rest=cases(notR,e1zTest,atFixed,atOrdinary);
  Theorem goalRest=four_color_walkup_choose(rTest,q,ey,false,offR);
  Theorem tailRows=cases(no,rTest,chain(atRValue,logic_eq_symmetry(goalR)),chain(rest,logic_eq_symmetry(goalRest)));
  Theorem goalTail=four_color_walkup_choose(qTest,r,tail,false,notQ);
  return cases(g,qTest,chain(atQ,logic_eq_symmetry(goalQ)),chain(tailRows,logic_eq_symmetry(goalTail)));
}
