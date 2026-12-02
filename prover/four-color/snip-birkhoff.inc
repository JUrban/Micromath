static Theorem snip_opposite_trace_glue(const DiskRegion *v,Theorem inputs,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(inputs)->x,b=context.Bvar0,m=v->m;
  Symbol q=term(require_map_mirror_ring(s),m,v->r),opposite=pair(m,q);
  Symbol family=require_map_trace_family(s),rotate=require_list_rotate_once(s);
  Symbol word=snip_reverse_perimeter(v),back=unary(require_ring_rotate_back(s),word);
  Symbol rem=term(require_map_snip_remainder(s),m,q),patch=term(require_map_snip_patch(s),m,q);
  Symbol x=p0(Y),y=p1(Y),u=unary(rotate,x),S=term(family,rem,back);
  Theorem base=logic_and_left(inputs),traces=logic_and_right(inputs);
  Theorem planar=logic_and_left(logic_and_right(base));
  Theorem topology=logic_and_right(logic_and_right(base)),plain=logic_and_left(topology);
  Theorem simple=logic_and_left(logic_and_right(logic_and_right(topology)));
  Theorem qSimple=apply(fact(s,"map-rlink-ring-reverse",v->data,Y,g),bool_implications_conjoin(plain,simple));
  Theorem cut=bool_implications_conjoin(logic_and_left(base),bool_implications_conjoin(planar,qSimple));
  Theorem valid=logic_and_left(apply(fact(s,"map-snip-remainder-valid",opposite,Y,g),cut));
  Theorem perimeter=apply(fact(s,"map-snip-remainder-perimeter",opposite,Y,g),cut);
  Theorem typed=logic_and_left(fact(s,"patch-reverse-shape",unary(v->normal,q),Y,g));
  Theorem inverse=logic_and_left(apply(fact(s,"ring-rotate-back-inverses",word,Y,g),typed));
  perimeter=snip_rotate_property(s,"ring-rotate-perimeter",require_map_node_perimeter(s),rem,word,back,perimeter,inverse);

  Theorem transfer=apply(fact(s,"map-snip-reverse-trace-family",v->data,Y,g),base);
  Theorem old=move_set(x,logic_and_left(traces),transfer);
  Theorem imageDef=set_image_membership(u,S,unary(rotate,b));
  Theorem witness=fol_exists_intro(get_thm(imageDef)->f,x,bool_implications_conjoin(old,truth(g,eq_reflexive(u))));
  Theorem image=fol_rewrite_reverse(witness,imageDef);
  Theorem rotates=apply(fact(s,"map-trace-family-rotate",rem,back,g),bool_implications_conjoin(valid,perimeter));
  Theorem removeBack=fol_object_congruence(inverse,term(family,ctx_lift(rem),b));
  Theorem inRemainder=move_set(u,image,chain(rotates,removeBack));
  Theorem seam=fol_object_congruence(logic_and_right(logic_and_right(traces)),unary(rotate,b));
  Symbol disk=term(require_map_snip_disk(s),m,q);
  (void)term(family,disk,q);
  Theorem inDisk=move_set(y,logic_and_left(logic_and_right(traces)),fact(s,"map-trace-family-normalized",disk,q,g));
  Theorem patchValid=apply(fact(s,"map-snip-patch-valid",opposite,Y,g),cut);

  Symbol selectors[]={require_map_snip_patch(s),four_color_patch_require(s,PATCH_AMBIENT),
    four_color_patch_require(s,PATCH_DISK_MAP),four_color_patch_require(s,PATCH_REMAINDER_MAP),
    four_color_patch_require(s,PATCH_DISK_BOUNDARY),four_color_patch_require(s,PATCH_REMAINDER_BOUNDARY)};
  FolFold raw[sizeof(selectors)/sizeof(*selectors)];
  for(unsigned i=0;i<sizeof(raw)/sizeof(*raw);++i)fol_unfold_begin(&raw[i],selectors[i]);
  Theorem glue=apply(fact(s,"patch-colorability-trace-families",patch,Y,g),patchValid);
  Symbol exists=view(get_thm(glue)->y,equality_axioms.Eq).y,witnessPair=pair(y,u);
  Symbol body=get_thm(fol_evaluate(witnessPair,fol_body(exists,true)))->f;
  Theorem evidence=bool_implications_conjoin(inDisk,bool_implications_conjoin(inRemainder,seam));
  Theorem compatible=fol_exists_intro(exists,witnessPair,fol_align_conclusion(evidence,body));
  Theorem result=fol_align_conclusion(rewrite(compatible,logic_eq_symmetry(glue)),goal);
  for(unsigned i=sizeof(raw)/sizeof(*raw);i-->0;)fol_fold_end(&raw[i]);
  return result;
}

typedef struct {
  const DiskRegion *ring;
  Theorem valid,planar,plain,bridge,connected,minimal;
  Symbol threshold;
  unsigned length;
} BirkhoffContext;

typedef struct {
  Theorem reverseGuard,closed,hits;
} BirkhoffDisk;

static const char *const birkhoff_basis[]={"replacement-two-basis-hits","replacement-three-basis-hits",
  "replacement-four-basis-hits","replacement-five-basis-hits"};
static const char *const birkhoff_compatibility[]={"replacement-two-trace-compatibility","replacement-three-trace-compatibility",
  "replacement-four-trace-compatibility","replacement-five-trace-compatibility"};
static const char *const birkhoff_chordless[]={"replacement-two-edge-boundary-chordless","replacement-three-edge-boundary-chordless"};

static Theorem snip_birkhoff_proper(const BirkhoffContext *v,Theorem simple,Theorem nontrivial){
  const DiskRegion *r=v->ring;DefinitionState *s=r->s;
  Symbol g=get_thm(simple)->x;
  Theorem base=bool_implications_conjoin(v->valid,bool_implications_conjoin(v->planar,simple));
  Theorem topology=bool_implications_conjoin(v->plain,bool_implications_conjoin(v->bridge,
    bool_implications_conjoin(v->connected,nontrivial)));
  return apply(fact(s,"map-snip-nontrivial-proper",r->data,v->threshold,g),bool_implications_conjoin(base,topology));
}

static Theorem snip_birkhoff_disk_chordless(const BirkhoffContext *v,Theorem base,Theorem size,Symbol disk){
  const DiskRegion *r=v->ring;DefinitionState *s=r->s;
  Symbol g=get_thm(base)->x,m=r->m,rim=r->r;
  Theorem patch=apply(fact(s,"map-snip-patch-valid",r->data,Y,g),base);
  Symbol p=term(require_map_snip_patch(s),m,rim),bridge=require_map_bridgeless(s);
  Theorem sides=snip_apply_patch(s,fact(s,"patch-bridgeless-sides",p,Y,g),bool_implications_conjoin(patch,v->bridge),0);
  FolFold raw[2];
  fol_unfold_begin(&raw[0],require_map_snip_patch(s));
  fol_unfold_begin(&raw[1],four_color_patch_require(s,PATCH_DISK_MAP));
  Theorem diskBridge=fol_align_conclusion(logic_and_left(sides),unary(bridge,disk));
  fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);
  Theorem cycle=apply(fact(s,"map-snip-disk-edge-cycle",r->data,Y,g),base);
  return apply(fact(s,birkhoff_chordless[v->length-2],pair(disk,rim),Y,g),
    bool_implications_conjoin(diskBridge,bool_implications_conjoin(cycle,size)));
}

static BirkhoffDisk snip_birkhoff_disk(const BirkhoffContext *v,Theorem simple,Theorem size,Theorem nontrivial,Theorem chordless){
  const DiskRegion *r=v->ring;
  DefinitionState *s=r->s;
  Symbol g=get_thm(simple)->x,m=r->m,rim=r->r,D=term(require_map_snip_disk(s),m,rim);
  Theorem base=bool_implications_conjoin(v->valid,bool_implications_conjoin(v->planar,simple));
  Theorem proper=snip_birkhoff_proper(v,simple,nontrivial);
  Theorem reverse=bool_implications_conjoin(v->valid,bool_implications_conjoin(v->planar,
    bool_implications_conjoin(v->plain,bool_implications_conjoin(v->connected,bool_implications_conjoin(simple,proper)))));
  if(!chordless)chordless=snip_birkhoff_disk_chordless(v,base,size,D);
  Theorem basisGuard=bool_implications_conjoin(v->valid,bool_implications_conjoin(v->minimal,
    bool_implications_conjoin(simple,bool_implications_conjoin(size,bool_implications_conjoin(nontrivial,chordless)))));
  Theorem hits=apply(fact(s,birkhoff_basis[v->length-2],r->data,Y,g),basisGuard);
  Symbol family=term(require_map_trace_family(s),D,rim);

  Theorem closeGuard=bool_implications_conjoin(v->valid,bool_implications_conjoin(v->minimal,
    bool_implications_conjoin(simple,proper)));
  Theorem closed=apply(fact(s,"map-snip-disk-kempe-closed",r->data,Y,g),closeGuard);
  Theorem length=chain(logic_eq_symmetry(list(s,"list-length-normalized",rim,Y,g)),size);
  Symbol op=require_kempe_closed(s),b=context.Bvar0;
  closed=rewrite(closed,fol_object_congruence(length,term(op,b,ctx_lift(family))));
  return (BirkhoffDisk){.reverseGuard=reverse,.closed=closed,.hits=hits};
}

static Theorem snip_birkhoff_population(Theorem basis,Symbol family){
  Theorem hit=logic_and_left(basis);
  Symbol witness=fol_witness(get_thm(hit)->y,true),trace=p0(witness);
  Theorem member=fol_align_conclusion(logic_and_left(fol_exists_eliminate(hit)),set_in(trace,family));
  return set_member_nonempty(family,trace,member);
}

static Theorem snip_birkhoff_short(const DiskRegion *r,Theorem inputs,Symbol test,unsigned n){
  DefinitionState *s=r->s;
  Symbol g=get_thm(inputs)->x,m=r->m,q=term(require_map_mirror_ring(s),m,r->r);
  Symbol h=both(g,test);
  Theorem data=logic_weaken(h,inputs),valid=logic_and_left(data),rs=logic_and_right(data);
  Theorem minimal=logic_and_left(rs),args=logic_and_right(rs),simple=logic_and_left(args),seam=logic_and_right(args);
  Theorem size=seam,chordless[2]={0};
  if(n>3){
    size=logic_and_left(seam);
    Theorem sides=logic_and_right(seam);
    chordless[0]=logic_and_left(sides);
    chordless[1]=logic_and_right(sides);
  }
  Theorem nontrivial=logic_and_right(logic_assume(h));
  Theorem eligible=apply(fact(s,"minimal-map-eligible",m,Y,h),minimal);
  Theorem geometry=fol_rewrite(eligible,opened(require_map_eligible(s),m,m));
  Theorem tail=logic_and_right(geometry),plain=logic_and_left(logic_and_right(tail));
  Theorem connected=logic_and_right(apply(fact(s,"map-minimal-connected",m,Y,h),minimal));
  Symbol threshold=n==5?boolean.True:boolean.False;
  BirkhoffContext v={.ring=r,.valid=valid,.minimal=minimal,.planar=logic_and_left(geometry),.plain=plain,
    .bridge=logic_and_left(tail),.connected=connected,.threshold=threshold,.length=n};
  BirkhoffDisk first=snip_birkhoff_disk(&v,simple,size,nontrivial,chordless[0]);
  Theorem reflection=apply(fact(s,"map-snip-reverse-nontrivial",r->data,threshold,h),first.reverseGuard);
  Theorem qNontrivial=rewrite(nontrivial,logic_eq_symmetry(reflection));
  Theorem qSimple=apply(fact(s,"map-rlink-ring-reverse",r->data,Y,h),bool_implications_conjoin(plain,simple));
  Theorem length=logic_and_right(fact(s,"ring-mirror-shape",m,r->r,h));
  Theorem qSize=chain(chain(list(s,"list-length-normalized",q,Y,h),length),size);
  DiskRegion opposite=disk_region(s,m,q);
  v.ring=&opposite;
  BirkhoffDisk second=snip_birkhoff_disk(&v,qSimple,qSize,qNontrivial,chordless[1]);
  Symbol disk=require_map_snip_disk(s),family=require_map_trace_family(s);
  Symbol S=term(family,term(disk,m,r->r),r->r),T=term(family,term(disk,m,q),q);
  Theorem left=n<=3?snip_birkhoff_population(first.hits,S):first.hits;
  Theorem right=n<=3?snip_birkhoff_population(second.hits,T):second.hits;
  Theorem needed=bool_implications_conjoin(first.closed,bool_implications_conjoin(second.closed,
    bool_implications_conjoin(left,right)));
  Theorem hit=apply(fact(s,birkhoff_compatibility[n-2],S,T,h),needed);
  Symbol witness=fol_witness(get_thm(hit)->y,true);
  Theorem traces=fol_exists_eliminate(hit);
  Theorem colored=apply(fact(s,"map-snip-opposite-trace-glue",r->data,witness,h),
    bool_implications_conjoin(first.reverseGuard,traces));
  Theorem forbidden=apply(fact(s,"minimal-map-noncolorable",m,Y,h),minimal);
  Theorem bad=logic_contradiction(colored,forbidden,boolean.False);
  return fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem snip_birkhoff_theorem(DefinitionState *s,Symbol target,const char *name){
  ScratchMark mark=theory_scratch_mark();
  bool glue=!strcmp(name,"map-snip-opposite-trace-glue");
  unsigned n=!strcmp(name,"map-snip-birkhoff-two")?2:!strcmp(name,"map-snip-birkhoff-three")?3:
    !strcmp(name,"map-snip-birkhoff-four-chordless")?4:5;
  const char *const glueLaws[]={"map-rlink-ring-reverse","map-snip-remainder-valid","map-snip-remainder-perimeter",
    "map-snip-reverse-trace-family","map-trace-family-rotate","map-trace-family-normalized",
    "patch-reverse-shape","ring-rotate-perimeter","ring-rotate-back-inverses","map-snip-patch-valid","patch-colorability-trace-families"};
  const char *const shortLaws[]={"minimal-map-eligible","minimal-map-noncolorable","map-minimal-connected",
    "map-snip-nontrivial-proper","map-snip-reverse-nontrivial","map-rlink-ring-reverse","ring-mirror-shape",
    "map-snip-patch-valid","patch-bridgeless-sides","map-snip-disk-edge-cycle","map-snip-disk-kempe-closed",
    "map-snip-opposite-trace-glue"};
  const char *const *laws=glue?glueLaws:shortLaws;
  unsigned count=glue?sizeof(glueLaws)/sizeof(*glueLaws):sizeof(shortLaws)/sizeof(*shortLaws);
  for(unsigned i=0;i<count;++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  if(!glue){
    (void)list_truth(s,"list-length-normalized",X,Y);
    if(n<=3)(void)four_color_finitary_fact(s,birkhoff_chordless[n-2],X,Y);
    (void)four_color_finitary_fact(s,birkhoff_basis[n-2],X,Y);
    (void)four_color_finitary_fact(s,birkhoff_compatibility[n-2],X,Y);
  }
  FolOperator ops[]={{require_map_snip_disk(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_snip_patch(s),0,2},
    {require_map_mirror_ring(s),0,2},{require_map_colorable(s),0,1},{require_map_minimal_counterexample(s),0,1},
    {require_map_eligible(s),0,1},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_connected(s),0,1},
    {require_map_bridgeless(s),0,1},{require_map_plain(s),0,1},{require_map_simple_rlink_ring(s),0,2},
    {require_map_proper_ring(s),0,2},{require_map_nontrivial_ring(s),0,2},{require_map_simple_edge_cycle(s),0,2},
    {require_map_chordless_edge_boundary(s),0,2},{require_map_node_perimeter(s),0,2},{require_map_trace_family(s),0,2},
    {require_kempe_closed(s),0,2},{require_list_length(s),0,1},{require_to_list(s),0,1},{require_is_list(s),0,1},
    {require_ring_rotate_back(s),0,1},{require_list_rotate_once(s),0,1},
    {four_color_patch_require(s,PATCH_REVERSE_LIST),0,1},{four_color_patch_require(s,PATCH_VALID),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion region=disk_region(s,p0(X),p1(X));
  region.data=X;
  Theorem given=logic_assume(rule.x);
  Theorem proof=glue?snip_opposite_trace_glue(&region,given,rule.y):
    snip_birkhoff_short(&region,given,view(rule.y,boolean.Not).x,n);
  Theorem result=fol_align_conclusion(proof,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
