typedef struct {
  const Patch *p;
  PatchSide disk,rem;
  Symbol carrier[3],graph[3],map[3],space[3],orbit,closedOp;
  Theorem finite[3],permutation[3],closed[3];
} PatchFaces;

static Theorem patch_face_fact(const PatchFaces *c,const char *name,Symbol a,Symbol b,Symbol g){
  return truth(g,four_color_finitary_fact(c->p->s,name,a,b));
}
static PatchFaces patch_faces(const Patch *p){
  DefinitionState *s=p->s;Symbol g=p->g;
  PatchSide d=four_color_patch_side(p,PATCH_DISK_SIDE),r=four_color_patch_side(p,PATCH_REMAINDER_SIDE);
  PatchFaces c={.p=p,.disk=d,.rem=r,.map={p->ambientMap,d.map,r.map},.carrier={p->ambientCarrier,d.carrier,r.carrier},
    .orbit=require_finite_orbit(s),.closedOp=require_closed_under(s)};
  for(unsigned i=0;i<3;++i){
    Symbol f=unary(require_map_face(s),c.map[i]);
    c.graph[i]=f;
    c.space[i]=pair(c.carrier[i],f);
    Theorem maps=patch_face_fact(&c,"map-permutations",c.map[i],Y,g);
    c.finite[i]=logic_and_left(maps);
    c.permutation[i]=logic_and_right(logic_and_right(logic_and_right(maps)));
    c.closed[i]=apply(patch_face_fact(&c,"permutation-closed-carrier",c.carrier[i],f,g),c.permutation[i]);
  }
  return c;
}

static Symbol patch_face_class(const PatchFaces *c,unsigned side,Symbol x){
  return term(c->orbit,c->space[side],x);
}

static Theorem patch_face_self(const PatchFaces *c,unsigned side,Symbol x,Theorem in){
  return apply(patch_face_fact(c,"orbit-self",c->space[side],x,get_thm(in)->x),in);
}

static Theorem patch_face_same(const PatchFaces *c,unsigned side,Symbol x,Symbol y,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem input=bool_implications_conjoin(logic_weaken(g,c->finite[side]),bool_implications_conjoin(logic_weaken(g,c->permutation[side]),in));
  return apply(patch_face_fact(c,"orbit-equal",c->space[side],pair(x,y),g),input);
}

static Theorem patch_face_closed(const PatchFaces *c,unsigned side,Symbol x,Symbol g){
  return apply(patch_face_fact(c,"orbit-closed",c->space[side],x,g),logic_weaken(g,c->closed[side]));
}

static Theorem patch_face_step(const PatchFaces *c,Symbol area,Symbol graph,Symbol x,Theorem closed,Theorem in){
  Theorem all=fol_rewrite(logic_weaken(get_thm(in)->x,closed),opened(c->closedOp,area,graph));
  return apply(fol_all_eliminate(all,x),in);
}

static Theorem patch_face_subset(const PatchFaces *c,unsigned side,Symbol x,Symbol g){
  return patch_face_fact(c,"orbit-subset",c->space[side],x,g);
}

static Theorem patch_face_least(const PatchFaces *c,unsigned side,Symbol x,Symbol subset,Theorem below,Theorem closed,Theorem in){
  Symbol g=get_thm(in)->x;
  Theorem given=bool_implications_conjoin(logic_weaken(g,below),bool_implications_conjoin(in,logic_weaken(g,closed)));
  return apply(patch_face_fact(c,"orbit-least",c->space[side],pair(x,subset),g),given);
}

static Theorem patch_fibre_membership(Symbol a,Symbol pred,Symbol x){
  Theorem law=set_select_membership(x,a,pred);
  Theorem same=proof_congruence(boolean.And,proof_refl(set_in(x,a)),fol_evaluate(x,pred));
  return proof_trans(law,same);
}

static Theorem patch_fibre_member(Symbol a,Symbol pred,Symbol x,Theorem in,Theorem test){
  Theorem rule=patch_fibre_membership(a,pred,x);
  return fol_rewrite_reverse(fol_align_conclusion(bool_implications_conjoin(in,test),get_thm(rule)->f),rule);
}

static Theorem patch_face_bad_seam(const PatchFaces *c,Symbol z,Symbol u,Theorem seam,Theorem member,Symbol result){
  const Patch *p=c->p;DefinitionState *s=p->s;
  Symbol g=get_thm(member)->x,orbit=require_map_face_orbit(s);
  Symbol zTagged=term(p->at,c->disk.graph,z),uTagged=term(p->at,c->disk.graph,u);
  Symbol raw=patch_face_class(c,PATCH_AMBIENT_ROLE,zTagged),touch=set_in(u,c->disk.range);
  Symbol h=both(g,touch);
  Theorem def=opened(orbit,c->disk.map,z);
  Theorem yIn=fol_rewrite_reverse(logic_weaken(h,logic_and_left(member)),proof_congruence(sets.In,proof_refl(u),def));
  Theorem guard=bool_implications_conjoin(logic_weaken(h,seam),bool_implications_conjoin(
    logic_and_right(logic_assume(h)),yIn));
  Theorem equal=four_color_patch_fact(p,"patch-disk-face-simple",pair(z,u),guard);
  Theorem tags=change_entry(p->at,c->disk.graph,equal,z,u);
  Theorem live=subset_at(c->disk.range,c->disk.carrier,z,logic_and_left(c->disk.cycle),logic_weaken(h,seam));
  Theorem own=patch_face_self(c,PATCH_AMBIENT_ROLE,zTagged,four_color_patch_into_ambient(p,&c->disk,PATCH_DISK_SIDE,z,live));
  Theorem bad=logic_weaken(h,logic_and_right(member));
  Theorem impossible=rewrite(own,fol_object_congruence(tags,set_in(context.Bvar0,ctx_lift(raw))));
  impossible=fol_align_conclusion(impossible,set_in(uTagged,raw));
  Theorem clash=logic_contradiction(impossible,bad,boolean.False);
  return fol_align_conclusion(fol_rewrite(logic_curry(clash),
    boolean_equation(term(boolean.Impl,touch,boolean.False),neg(touch),1,&touch)),result);
}

static Theorem patch_face_bad_closed(const PatchFaces *c,Symbol z,Symbol disk,Symbol ambient,Symbol body,
                                    Theorem seam,Theorem outside){
  const Patch *p=c->p;Symbol g=get_thm(seam)->x,b=context.Bvar0;
  Symbol selected=set_select(disk,body),f=c->graph[1],F=c->graph[0],A=c->carrier[0],D=c->carrier[1];
  Symbol Q=set_difference(A,ambient);
  Theorem def=opened(c->closedOp,selected,f);
  Symbol all=get_thm(def)->f,u=fol_witness(all,false),v=term(p->at,f,u),a=term(p->at,c->disk.graph,u);
  ThmBody row=view(get_thm(fol_evaluate(u,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=fol_rewrite(logic_and_right(logic_assume(h)),patch_fibre_membership(disk,body,u));
  Theorem uD=subset_at(disk,D,u,patch_face_subset(c,PATCH_DISK_ROLE,z,h),logic_and_left(in));
  Theorem off=patch_face_bad_seam(c,z,u,seam,in,neg(set_in(u,c->disk.range)));
  Theorem step=four_color_patch_fact(p,"patch-disk-face-off-boundary",u,bool_implications_conjoin(uD,off));
  Theorem aD=four_color_patch_into_ambient(p,&c->disk,PATCH_DISK_SIDE,u,uD);
  Theorem aQ=fol_rewrite_reverse(bool_implications_conjoin(aD,logic_and_right(in)),set_difference_membership(a,A,ambient));
  Theorem next=patch_face_step(c,Q,F,a,outside,aQ);
  Theorem no=logic_and_right(fol_rewrite(next,set_difference_membership(term(p->at,F,a),A,ambient)));
  Theorem newNo=rewrite(no,fol_object_congruence(logic_eq_symmetry(step),neg(set_in(b,ctx_lift(ambient)))));
  Theorem diskClosed=patch_face_closed(c,PATCH_DISK_ROLE,z,h);
  Theorem stays=patch_face_step(c,disk,f,u,diskClosed,logic_and_left(in));
  Theorem result=patch_fibre_member(disk,body,v,stays,newNo);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y))),def);
}

static Theorem patch_disk_face_on_seam(const PatchFaces *c,Symbol z,Theorem live,Theorem seam){
  const Patch *p=c->p;
  Symbol g=get_thm(live)->x,b=context.Bvar0,h=c->disk.graph,at=p->at;
  Symbol a=term(at,h,z),u=term(at,c->graph[1],z),target=term(at,h,u);
  Symbol disk=patch_face_class(c,PATCH_DISK_ROLE,z),ambient=patch_face_class(c,PATCH_AMBIENT_ROLE,a);
  Symbol body=neg(set_in(term(at,ctx_lift(h),b),ctx_lift(ambient))),bad=set_select(disk,body);
  Theorem old=patch_face_closed(c,PATCH_AMBIENT_ROLE,a,g),below=patch_face_subset(c,PATCH_AMBIENT_ROLE,a,g);
  Theorem shape=bool_implications_conjoin(logic_weaken(g,c->finite[0]),bool_implications_conjoin(
    logic_weaken(g,c->permutation[0]),bool_implications_conjoin(below,old)));
  Theorem outside=apply(patch_face_fact(c,"permutation-closed-complement",c->space[0],ambient,g),shape);
  Theorem badClosed=patch_face_bad_closed(c,z,disk,ambient,body,seam,outside);
  Theorem root=patch_face_self(c,PATCH_DISK_ROLE,z,live),step=patch_face_closed(c,PATCH_DISK_ROLE,z,g);
  Theorem first=patch_face_step(c,disk,c->graph[1],z,step,root);
  Theorem same=patch_face_same(c,PATCH_DISK_ROLE,z,u,first);
  Theorem sub=truth(g,set_select_subset(disk,body));
  Theorem badBelow=apply(truth(g,set_subset_transitive(bad,disk,c->carrier[1])),
    bool_implications_conjoin(sub,patch_face_subset(c,PATCH_DISK_ROLE,z,g)));

  Symbol test=set_in(target,ambient),yes=both(g,test),no=both(g,neg(test));
  Theorem uBad=patch_fibre_member(disk,body,u,logic_weaken(no,first),logic_and_right(logic_assume(no)));
  Theorem smaller=patch_face_least(c,PATCH_DISK_ROLE,u,bad,badBelow,badClosed,uBad);
  Theorem include=rewrite(smaller,fol_object_congruence(logic_eq_symmetry(logic_weaken(no,same)),set_subset(b,ctx_lift(bad))));
  Theorem zBad=subset_at(disk,bad,z,include,logic_weaken(no,root));
  Theorem detail=fol_rewrite(zBad,patch_fibre_membership(disk,body,z));
  Theorem ambientLive=four_color_patch_into_ambient(p,&c->disk,PATCH_DISK_SIDE,z,logic_weaken(no,live));
  Theorem good=patch_face_self(c,PATCH_AMBIENT_ROLE,a,ambientLive);
  Theorem opposite=fol_align_conclusion(logic_and_right(detail),neg(get_thm(good)->y));
  Theorem impossible=logic_contradiction(good,opposite,test);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),logic_and_right(logic_assume(yes)),impossible);
}

static Theorem patch_disk_face_one(const PatchFaces *c,Symbol x,Theorem in){
  const Patch *p=c->p;Symbol g=get_thm(in)->x,h=c->disk.graph,a=term(p->at,h,x);
  Symbol u=term(p->at,c->graph[1],x),target=term(p->at,h,u),ambient=patch_face_class(c,PATCH_AMBIENT_ROLE,a);
  Symbol seam=set_in(x,c->disk.range),yes=both(g,seam),no=both(g,neg(seam));
  Theorem hit=patch_disk_face_on_seam(c,x,logic_weaken(yes,in),logic_and_right(logic_assume(yes)));
  Theorem local=logic_weaken(no,in),off=logic_and_right(logic_assume(no));
  Theorem cast=four_color_patch_fact(p,"patch-disk-face-off-boundary",x,bool_implications_conjoin(local,off));
  Theorem live=four_color_patch_into_ambient(p,&c->disk,PATCH_DISK_SIDE,x,local);
  Theorem self=patch_face_self(c,PATCH_AMBIENT_ROLE,a,live);
  Theorem step=patch_face_step(c,ambient,c->graph[0],a,patch_face_closed(c,PATCH_AMBIENT_ROLE,a,no),self);
  Theorem away=rewrite(step,fol_object_congruence(logic_eq_symmetry(cast),set_in(context.Bvar0,ctx_lift(ambient))));
  return fol_align_conclusion(logic_or_cases(truth(g,proof_symm(bool_or_complement(seam))),hit,away),set_in(target,ambient));
}

static Theorem patch_face_display(const PatchFaces *c,unsigned side,Symbol root,Symbol x,Theorem proof,bool raw){
  DefinitionState *s=c->p->s;
  Theorem law=opened(require_map_face_orbit(s),c->map[side],root);
  Theorem member=proof_congruence(sets.In,proof_refl(x),law);
  return raw?fol_rewrite(proof,member):fol_rewrite_reverse(proof,member);
}

static Theorem patch_face_preimage_closed(const PatchFaces *c,Symbol a,Symbol body,bool remainder){
  const Patch *p=c->p;Symbol g=p->g;
  unsigned side=remainder?PATCH_REMAINDER_ROLE:PATCH_DISK_ROLE;
  Symbol D=c->carrier[side],f=c->graph[side],S=set_select(D,body),hD=remainder?c->rem.graph:c->disk.graph;
  Theorem def=opened(c->closedOp,S,f);
  Symbol all=get_thm(def)->f,z=fol_witness(all,false),u=term(p->at,f,z),q=term(p->at,hD,z),t=term(p->at,hD,u);
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem point=fol_rewrite(logic_and_right(logic_assume(h)),patch_fibre_membership(D,body,z));
  Theorem live=logic_and_left(point),known=logic_and_right(point);
  Theorem successor=patch_face_step(c,D,f,z,c->closed[side],live);
  const char *law=remainder?"patch-remainder-face-step-orbit":"patch-disk-face-step-orbit";
  Theorem advance=four_color_patch_fact(p,law,z,live);
  Theorem raw=patch_face_display(c,PATCH_AMBIENT_ROLE,q,t,advance,true);
  Theorem eq=patch_face_same(c,PATCH_AMBIENT_ROLE,a,q,known);
  Theorem back=member_set(raw,logic_eq_symmetry(eq),t);
  Theorem proof=patch_fibre_member(D,body,u,successor,back);
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(proof,row.y))),def);
}

static Theorem patch_disk_face_orbit(const PatchFaces *c,Symbol x,Symbol y,Theorem live,Theorem together){
  const Patch *p=c->p;Symbol g=get_thm(live)->x,b=context.Bvar0,h=c->disk.graph;
  Symbol a=term(p->at,h,x),v=term(p->at,h,y),D=c->carrier[1];
  Symbol ambient=patch_face_class(c,PATCH_AMBIENT_ROLE,a),disk=patch_face_class(c,PATCH_DISK_ROLE,x);
  Symbol body=set_in(term(p->at,ctx_lift(h),b),ctx_lift(ambient)),pre=set_select(D,body);
  Theorem liveA=four_color_patch_into_ambient(p,&c->disk,PATCH_DISK_SIDE,x,live);
  Theorem root=patch_face_self(c,PATCH_AMBIENT_ROLE,a,liveA);
  Theorem xIn=patch_fibre_member(D,body,x,live,root);
  Theorem closed=patch_face_preimage_closed(c,a,body,false);
  Theorem least=patch_face_least(c,PATCH_DISK_ROLE,x,pre,truth(g,set_select_subset(D,body)),closed,xIn);
  Theorem raw=patch_face_display(c,PATCH_DISK_ROLE,x,y,together,true);
  Theorem member=subset_at(disk,pre,y,least,raw);
  Theorem result=logic_and_right(fol_rewrite(member,patch_fibre_membership(D,body,y)));
  return patch_face_display(c,PATCH_AMBIENT_ROLE,a,v,result,false);
}

#include "patch-face-remainder-step.inc"
#include "patch-face-saturation.inc"
#include "patch-face-interior.inc"

static Theorem patch_face_orbit_theorem(DefinitionState *s,const char *name,Symbol statement){
  bool remainder=!strcmp(name,"patch-remainder-face-step-orbit"),exactRem=!strcmp(name,"patch-remainder-face-orbit");
  bool step=remainder||!strcmp(name,"patch-disk-face-step-orbit");
  bool interior=!strcmp(name,"patch-disk-face-interior");
  const char *const laws[]={"map-permutations","permutation-closed-carrier","orbit-self","orbit-closed","orbit-subset","orbit-least","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  if(remainder||exactRem){
    const char *const deps[]={"patch-disk-face-step-orbit","patch-remainder-face-off-boundary","patch-mixed-face",
      "patch-disk-seam","patch-remainder-seam"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
    (void)fun_inverse_readback(X,Y);
    if(exactRem){
      (void)four_color_finitary_fact(s,"patch-remainder-face-step-orbit",X,Y);
      (void)four_color_finitary_fact(s,"patch-disk-face-simple",X,Y);
      (void)four_color_finitary_fact(s,"patch-disk-face-off-boundary",X,Y);
    }
  }else if(interior){
    (void)four_color_finitary_fact(s,"patch-disk-face-off-boundary",X,Y);
    (void)four_color_finitary_fact(s,"patch-disk-face-orbit",X,Y);
    (void)four_color_finitary_fact(s,"patch-disk-seam",X,Y);
  }else if(step){
    (void)four_color_finitary_fact(s,"patch-disk-face-off-boundary",X,Y);
    (void)four_color_finitary_fact(s,"patch-disk-face-simple",X,Y);
    (void)four_color_finitary_fact(s,"permutation-closed-complement",X,Y);
  }else (void)four_color_finitary_fact(s,"patch-disk-face-step-orbit",X,Y);
  (void)fun_apply_range(X,Y);
  (void)set_select_membership(X,Y,X);
  (void)set_select_subset(X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},
    {require_list_map(s),2,2},{require_list_length(s),0,1},{require_is_list(s),0,1},{require_select(s),2,2},
    {require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},{require_permutation_on(s),0,2},
    {four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),0,1},{four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY),0,1},
    {require_closed_under(s),0,2},{require_finite_orbit(s),0,2},{require_map_face_orbit(s),0,2},{sets.Disjoint,0,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x),input=logic_and_right(given);
  Patch p=four_color_patch_data(s,logic_and_left(given));
  PatchFaces c=patch_faces(&p);
  Theorem result;
  if(step){
    Symbol h=remainder?c.rem.graph:c.disk.graph;
    Symbol x=Y,u=term(p.at,c.graph[remainder?2:1],x);
    Theorem one=remainder?patch_remainder_face_one(&c,x,input):patch_disk_face_one(&c,x,input);
    result=patch_face_display(&c,PATCH_AMBIENT_ROLE,term(p.at,h,x),term(p.at,h,u),one,false);
  }else if(exactRem)result=patch_remainder_face_orbit(&c,input);
  else if(interior)result=patch_disk_face_interior(&c,logic_and_left(input),logic_and_right(input));
  else result=patch_disk_face_orbit(&c,p0(Y),p1(Y),logic_and_left(input),logic_and_right(input));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return result;
}
