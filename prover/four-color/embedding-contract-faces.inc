typedef struct {
  OccurrencePatch patch;
  Symbol kernel,face,original,actual;
  Theorem allowed,kernelBelow;
} OccurrenceFaces;

static OccurrenceFaces occurrence_contract_faces(DefinitionState *s,Theorem base){
  Symbol g=get_thm(base)->x,m=p0(p0(X)),r=p1(p0(X)),a=p0(p1(X));
  Symbol b=context.Bvar0,darts=require_map_darts(s),at=require_graph_apply(s),h=p1(p1(X));
  Symbol G=unary(require_map_occurrence_disk_injection(s),X),disk=term(require_map_embedding_disk_map(s),m,r);
  Symbol carrier=term(require_map_embedding_disk_carrier(s),m,r);
  OccurrencePatch p={.s=s,.g=g,.m=m,.r=r,.a=a,.d=disk,.B=carrier,.D=unary(darts,m),.Da=unary(darts,a),
    .G=G,.beta=term(require_map_embedding_extension(s),ctx_lift(X),b),.at=at,.graph=require_function_graph(s),.base=base};
  p.graphDef=exact(g,opened(require_map_occurrence_disk_injection(s),X,X));
  Theorem allowed=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),logic_and_left(base));
  Theorem subset=apply(fact(s,"embedding-patch-kernel-off-perimeter",p0(X),Y,g),allowed);
  return (OccurrenceFaces){.patch=p,.kernel=term(require_map_ring_kernel(s),m,r),.face=require_map_face_orbit(s),
    .original=h,.actual=unary(require_map_occurrence_patch(s),X),.allowed=allowed,.kernelBelow=subset};
}

static Theorem occurrence_kernel_to_disk(const OccurrenceFaces *v,Symbol x,Theorem in){
  return subset_point(v->kernel,v->patch.B,x,v->kernelBelow,in);
}

static Theorem occurrence_kernel_graph_value(const OccurrenceFaces *v,Symbol x,Theorem kernel){
  const OccurrencePatch *p=&v->patch;
  DefinitionState *s=p->s;
  Theorem in=occurrence_kernel_to_disk(v,x,kernel);
  Theorem steps=logic_and_right(occurrence_extension(p,"embedding-occurs-extension-values",x,in));
  Theorem original=apply(logic_and_left(steps),kernel);
  Symbol goal=eq_value(term(p->at,p->G,x),term(p->at,v->original,x));
  return fol_align_conclusion(chain(extension_read(p,x,in),original),goal);
}

static Theorem occurrence_disk_face_forward(const OccurrenceFaces *v,Symbol x,Symbol y,Theorem inX,Theorem inY,Theorem source){
  const OccurrencePatch *p=&v->patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(source)->x,at=p->at;
  Theorem raw=apply(fact(s,"embedding-patch-disk-data",p0(X),Y,g),logic_weaken(g,v->allowed));
  Theorem carrier=logic_and_left(logic_and_right(logic_and_right(logic_and_right(raw))));
  Theorem typed=move_set(x,inX,logic_eq_symmetry(carrier));
  Theorem guard=bool_implications_conjoin(logic_weaken(g,v->allowed),bool_implications_conjoin(inX,bool_implications_conjoin(inY,source)));
  Theorem disk=apply(fact(s,"embedding-patch-disk-face-membership",p0(X),pair(x,y),g),guard);
  Theorem actual=apply(fact(s,"embedding-occurs-actual-patch",X,Y,g),logic_weaken(g,p->base));
  Theorem proof=fact(s,"patch-disk-face-orbit",v->actual,pair(x,y),g);
  Symbol ops[]={require_map_occurrence_patch(s),four_color_patch_require(s,PATCH_AMBIENT),
    four_color_patch_require(s,PATCH_DISK_MAP),four_color_patch_require(s,PATCH_DISK_INJECTION)};
  FolFold rawOps[sizeof(ops)/sizeof(*ops)];
  for(unsigned i=0;i<sizeof(ops)/sizeof(*ops);++i)fol_unfold_begin(&rawOps[i],ops[i]);
  Theorem ambient=apply(proof,bool_implications_conjoin(actual,bool_implications_conjoin(typed,disk)));
  Symbol hx=term(at,p->G,x),hy=term(at,p->G,y);
  Theorem shown=fol_align_conclusion(ambient,set_in(hy,term(v->face,p->a,hx)));
  for(unsigned i=sizeof(ops)/sizeof(*ops);i-->0;)fol_fold_end(&rawOps[i]);
  return shown;
}

static Theorem occurrence_kernel_face_reflect(const OccurrenceFaces *v,Symbol x,Symbol y,Theorem xIn,Theorem yIn,Theorem image){
  const OccurrencePatch *p=&v->patch;
  DefinitionState *s=p->s;
  Symbol g=get_thm(image)->x,b=context.Bvar0,hy=term(p->at,p->G,y);
  Theorem toOriginal=fol_object_congruence(occurrence_kernel_graph_value(v,x,xIn),term(v->face,ctx_lift(p->a),b));
  Theorem translated=move_set(hy,image,toOriginal);
  Theorem input=bool_implications_conjoin(logic_weaken(g,logic_and_left(p->base)),bool_implications_conjoin(xIn,translated));
  Theorem lift=apply(fact(s,"embedding-occurs-lift-face-dart",X,pair(x,hy),g),input);
  Symbol w=fol_witness(get_thm(lift)->y,true);
  Theorem fields=fol_exists_eliminate(lift),data=logic_and_right(fields);
  Theorem wIn=occurrence_kernel_to_disk(v,w,logic_and_left(data));
  Theorem same=chain(occurrence_kernel_graph_value(v,w,logic_and_left(data)),logic_and_right(data));
  Theorem raw=chain(chain(logic_eq_symmetry(extension_read(p,w,wIn)),same),extension_read(p,y,yIn));
  Theorem premises=bool_implications_conjoin(wIn,bool_implications_conjoin(yIn,raw));
  Theorem dart=occurrence_extension(p,"embedding-occurs-extension-injective",pair(w,y),premises);
  return move_point(term(v->face,p->m,x),logic_and_left(fields),dart);
}

static Theorem occurrence_contract_kernel_face(const OccurrenceFaces *v,Symbol x,Symbol y,Theorem xIn,Theorem yIn){
  const OccurrencePatch *p=&v->patch;
  Symbol g=get_thm(yIn)->x,old=set_in(y,term(v->face,p->m,x));
  Symbol hx=term(p->at,p->G,x),hy=term(p->at,p->G,y),now=set_in(hy,term(v->face,p->a,hx));
  Symbol h=both(g,now),j=both(g,old);
  Theorem forward=occurrence_kernel_face_reflect(v,x,y,logic_weaken(h,xIn),logic_weaken(h,yIn),logic_and_right(logic_assume(h)));
  Theorem disk=occurrence_kernel_to_disk(v,x,logic_weaken(j,xIn));
  Theorem reverse=occurrence_disk_face_forward(v,x,y,disk,logic_weaken(j,yIn),logic_and_right(logic_assume(j)));
  return logic_equivalence(logic_curry(fol_align_conclusion(forward,old)),logic_curry(fol_align_conclusion(reverse,now)));
}

static Theorem build_occurrence_contract_face(DefinitionState *s,Symbol target,bool reflect){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"embedding-occurs-patch","embedding-patch-kernel-off-perimeter","embedding-patch-disk-data",
    "embedding-patch-disk-face-membership","embedding-occurs-actual-patch","patch-disk-face-orbit"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  if(reflect){
    const char *const extra[]={"embedding-occurs-extension-values","embedding-occurs-extension-injective","embedding-occurs-lift-face-dart"};
    for(unsigned i=0;i<sizeof(extra)/sizeof(*extra);++i)(void)four_color_finitary_fact(s,extra[i],X,Y);
    (void)fun_graph_value(s,X,Y,X);
  }
  FolOperator ops[]={{require_map_configuration_occurs(s),0,2},{require_map_minimal_counterexample(s),0,1},{require_map_embeddable(s),0,2},
    {require_map_embedding_disk_map(s),0,2},{require_map_embedding_disk_carrier(s),0,2},{require_map_occurrence_patch(s),0,1},
    {require_map_occurrence_disk_injection(s),0,1},{require_map_embedding_extension(s),0,2},
    {four_color_patch_require(s,PATCH_VALID),0,1},
    {require_map_ring_kernel(s),0,2},{require_map_face_orbit(s),0,2},{require_map_darts(s),0,1},
    {require_graph_apply(s),0,2},{require_function_graph(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem input=logic_assume(law.x),local=logic_and_right(input);
  OccurrenceFaces v=occurrence_contract_faces(s,logic_and_left(input));
  Symbol x=p0(Y),y=p1(Y);
  Theorem result=reflect?occurrence_contract_kernel_face(&v,x,y,logic_and_left(local),logic_and_right(local)):
    occurrence_disk_face_forward(&v,x,y,logic_and_left(local),logic_and_left(logic_and_right(local)),logic_and_right(logic_and_right(local)));
  result=fol_align_conclusion(result,law.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
