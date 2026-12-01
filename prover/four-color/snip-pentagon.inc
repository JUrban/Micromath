typedef struct {
  DiskRegion side,spoke;
  SnipFaceSpace face;
  Symbol u,center,inner,band,body,classes[2],succ;
  Theorem valid,minimal,planar,plain,simple,proper,length,live,strict,spokeSimple,spokeShape;
  Theorem rimLive[2],nodeClosed,classesEqual,spokeRim;
} PentagonSpoke;

static Theorem pentagon_orbit_self(const PentagonSpoke *p,Symbol x,Theorem live){
  Symbol g=get_thm(live)->x;
  return apply(fact(p->side.s,"orbit-self",p->face.space,x,g),live);
}

static Theorem pentagon_spoke_at(const PentagonSpoke *p,Symbol x,Theorem live){
  DefinitionState *s=p->side.s;Symbol g=get_thm(live)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->live),live));
  return apply(fact(s,"map-spoke-ring-range",pair(p->side.m,p->u),x,g),data);
}

static Theorem pentagon_spoke_in_node(const PentagonSpoke *p,Symbol x,Theorem on,Theorem live){
  const DiskRegion *v=&p->side;DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,nx=term(v->at,v->node,x),nnx=term(v->at,v->node,nx),nnnx=term(v->at,v->node,nnx);
  Theorem where=rewrite(on,pentagon_spoke_at(p,x,live));
  Theorem asStrict=move_set(nx,where,logic_eq_symmetry(logic_weaken(g,p->strict)));
  Theorem in=logic_and_left(fol_rewrite(asStrict,snip_strict_member(v,p->inner,nx)));
  Theorem twice=snip_closed_value(v,v->region,v->node,nx,logic_weaken(g,p->nodeClosed),in);
  Theorem thrice=snip_closed_value(v,v->region,v->node,nnx,logic_weaken(g,p->nodeClosed),twice);
  Theorem input=bool_implications_conjoin(logic_weaken(g,p->minimal),live);
  Theorem cube=logic_and_left(logic_and_right(apply(fact(s,"map-minimal-cubic",v->m,x,g),input)));
  Theorem move=logic_eq_argument(sets.In,fol_align_conclusion(cube,eq_value(nnnx,x)),v->region,false);
  return rewrite(thrice,move);
}

static Theorem pentagon_spoke_band_member(const PentagonSpoke *p,Symbol x,Theorem on,Theorem live){
  const DiskRegion *v=&p->side;DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,nx=term(v->at,v->node,x),atom=set_in(x,term(p->band,v->m,v->r)),h=both(g,neg(atom));
  Theorem inside=pentagon_spoke_in_node(p,x,on,live);
  Theorem xStrict=fol_rewrite_reverse(bool_implications_conjoin(logic_weaken(h,inside),logic_and_right(logic_assume(h))),snip_strict_member(v,p->inner,x));
  Theorem exactFace=chain(logic_weaken(h,p->strict),exact(h,snip_face_view(&p->face,p->u)));
  Theorem xCenter=move_set(x,xStrict,exactFace),nxCenter=rewrite(logic_weaken(h,on),pentagon_spoke_at(p,x,logic_weaken(h,live)));
  nxCenter=move_set(nx,nxCenter,exact(h,snip_face_view(&p->face,p->u)));
  Theorem xFace=snip_face_same(&p->face,p->u,x,xCenter),nxFace=snip_face_same(&p->face,p->u,nx,nxCenter);
  Theorem equal=chain(chain(exact(h,snip_face_view(&p->face,nx)),logic_eq_symmetry(nxFace)),chain(xFace,exact(h,proof_symm(snip_face_view(&p->face,x)))));
  Theorem shown=bool_implications_conjoin(logic_weaken(h,p->valid),bool_implications_conjoin(logic_weaken(h,p->minimal),logic_weaken(h,live)));
  Theorem different=logic_and_left(apply(fact(s,"map-minimal-node-third-face",v->m,x,h),shown));
  Theorem denied=fol_align_conclusion(different,neg(get_thm(equal)->y));
  Theorem impossible=logic_contradiction(equal,denied,boolean.False);
  Theorem no=chord_negate_case(neg(atom),impossible);
  return fol_rewrite(no,boolean_equation(neg(neg(atom)),atom,1,&atom));
}

static Theorem pentagon_class_self(const PentagonSpoke *p,unsigned spoke,Symbol x,Theorem on){
  const DiskRegion *v=spoke?&p->spoke:&p->side;Symbol g=get_thm(on)->x,fx=term(p->face.orbit,p->face.space,x);
  return snip_image_include(v->rim,p->body,fx,x,on,truth(g,eq_reflexive(fx)));
}

static Theorem pentagon_spoke_class_subset(const PentagonSpoke *p){
  const DiskRegion *v=&p->side;
  Symbol g=get_thm(p->strict)->x,left=p->classes[1],right=p->classes[0],out=set_subset_witness(left,right),h=both(g,set_in(out,left)),x,z;
  Theorem data=snip_image_point(p->spoke.rim,p->body,out,logic_and_right(logic_assume(h)),&x);
  Theorem on=logic_and_left(data),live=disk_bounded_member(x,p->spoke.rim,v->darts,p->rimLive[1],on);
  Theorem band=pentagon_spoke_band_member(p,x,on,live);
  Theorem exists=fol_rewrite(band,snip_band_member(v,x));
  z=fol_witness(get_thm(exists)->y,true);
  Theorem witness=fol_exists_eliminate(exists),root=logic_and_left(witness);
  Theorem face=move_set(x,logic_and_right(witness),exact(h,snip_face_view(&p->face,z)));
  Theorem same=snip_face_same(&p->face,z,x,face);
  Theorem equal=chain(logic_and_right(data),logic_eq_symmetry(same));
  Theorem result=snip_image_include(v->rim,p->body,out,z,root,equal);
  return set_subset_intro(left,right,logic_curry(fol_align_conclusion(result,set_in(out,right))));
}

static Theorem pentagon_face_count(const PentagonSpoke *p){
  const DiskRegion *v=&p->side;DefinitionState *s=v->s;
  Symbol g=get_thm(p->strict)->x,h,four=four_color_replacement_ordinal(s,4);
  Symbol left=p->classes[1],right=p->classes[0],card=require_cardinality(s),test=eq_value(left,right),k=unary(card,left);
  Theorem subset=pentagon_spoke_class_subset(p);
  Theorem finite[2],native[2],count[2];
  for(unsigned i=0;i<2;++i){
    const DiskRegion *d=i?&p->spoke:v;
    Theorem rim=apply(truth(g,cardinal_truth(s,"finite-subset",d->rim,v->darts)),bool_implications_conjoin(p->face.finite,p->rimLive[i]));
    finite[i]=apply(truth(g,cardinal_truth(s,"finite-image",d->rim,p->body)),rim);
    native[i]=apply(truth(g,cardinal_truth(s,"finite-cardinality",p->classes[i],Y)),finite[i]);
    count[i]=apply(fact(s,"map-rlink-ring-face-count",d->data,Y,g),i?p->spokeSimple:p->simple);
  }
  Theorem target=chain(logic_eq_symmetry(native[0]),chain(count[0],p->length));
  Theorem spokeCard=logic_and_left(logic_and_right(logic_and_right(p->spokeShape)));
  Theorem sizes=chain(chain(count[1],list(s,"list-length-normalized",p->spoke.r,Y,g)),spokeCard);
  Theorem fields=bool_implications_conjoin(p->valid,bool_implications_conjoin(p->minimal,p->live));
  Theorem atLeast=apply(fact(s,"map-spoke-face-arity",v->m,p->u,g),fields);
  Theorem fourIn=move_set(four,atLeast,chain(logic_eq_symmetry(sizes),native[1]));
  h=both(g,neg(test));
  Theorem known=bool_implications_conjoin(logic_weaken(h,finite[0]),bool_implications_conjoin(logic_weaken(h,subset),logic_and_right(logic_assume(h))));
  Theorem smaller=apply(truth(h,cardinal_truth(s,"finite-proper-subset-cardinality",left,right)),known);
  Theorem under=move_set(k,smaller,logic_weaken(h,target));
  Theorem membership=snip_set_law(s,"successor-membership",four,k,h);
  Theorem choices=rewrite(under,membership);
  ThmBody row=view(get_thm(choices)->y,boolean.Or);
  Symbol low=both(h,row.x),same=both(h,row.y);
  Theorem contra=snip_set_law(s,"membership-asymmetric",k,four,low);
  Theorem hit=bool_implications_conjoin(logic_and_right(logic_assume(low)),logic_weaken(low,fourIn));
  Theorem below=logic_contradiction(hit,fol_align_conclusion(contra,neg(get_thm(hit)->y)),boolean.False);
  Theorem reflex=move_set(four,logic_weaken(same,fourIn),logic_and_right(logic_assume(same)));
  Theorem deny=snip_set_law(s,"membership-irreflexive",four,Y,same);
  Theorem tie=logic_contradiction(reflex,fol_align_conclusion(deny,neg(get_thm(reflex)->y)),boolean.False);
  Theorem impossible=logic_or_cases(choices,below,tie),either=chord_negate_case(neg(test),impossible);
  return fol_rewrite(either,boolean_equation(neg(neg(test)),test,1,&test));
}

static Theorem pentagon_band_intro(const PentagonSpoke *p,unsigned spoke,Symbol x,Symbol z,Theorem on,Theorem in){
  const DiskRegion *v=spoke?&p->spoke:&p->side;
  Theorem member=snip_band_member(v,x);
  Theorem exists=fol_exists_intro(get_thm(member)->f,z,bool_implications_conjoin(on,in));
  return fol_rewrite_reverse(exists,member);
}

static Theorem pentagon_band_to_spoke(const PentagonSpoke *p,Symbol x,Theorem band){
  const DiskRegion *v=&p->side;
  Symbol g=get_thm(band)->x,z,t;
  Theorem exists=fol_rewrite(band,snip_band_member(v,x));z=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists),on=logic_and_left(parts);
  Symbol label=term(p->face.orbit,p->face.space,z);
  Theorem from=pentagon_class_self(p,0,z,on);
  Theorem into=move_set(label,from,logic_eq_symmetry(logic_weaken(g,p->classesEqual)));
  Theorem found=snip_image_point(p->spoke.rim,p->body,label,into,&t);
  Theorem actual=move_set(x,logic_and_right(parts),exact(g,snip_face_view(&p->face,z)));
  Theorem equal=chain(logic_and_right(found),exact(g,proof_symm(snip_face_view(&p->face,t))));
  return pentagon_band_intro(p,1,x,t,logic_and_left(found),move_set(x,actual,equal));
}

static Theorem pentagon_side_band(const PentagonSpoke *p,Symbol x,Theorem on,Theorem live,bool edge){
  const DiskRegion *v=&p->side;DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,face=require_map_face_orbit(s);
  if(!edge){
    Theorem named=move_set(x,pentagon_orbit_self(p,x,live),exact(g,proof_symm(snip_face_view(&p->face,x))));
    return pentagon_band_intro(p,0,x,x,on,named);
  }
  Symbol y=term(v->at,v->edge,x);
  Symbol next=term(v->at,unary(p->succ,v->r),x);
  Theorem law=apply(fact(s,"map-rlink-ring-next-face",v->data,x,g),bool_implications_conjoin(logic_weaken(g,p->simple),on));
  Theorem yLive=disk_field_bound(v,0,x,live),self=pentagon_orbit_self(p,y,yLive);
  Theorem faceY=exact(g,proof_symm(snip_face_view(&p->face,y)));
  Theorem onNext=move_set(y,self,chain(faceY,logic_and_right(law)));
  return pentagon_band_intro(p,0,y,next,logic_and_left(law),fol_align_conclusion(onNext,set_in(y,term(face,v->m,next))));
}

static Theorem pentagon_edge_not_rim(const PentagonSpoke *p,Symbol x,Theorem xOn){
  const DiskRegion *v=&p->side;DefinitionState *s=v->s;
  Symbol g=get_thm(xOn)->x,y=term(v->at,v->edge,x),test=set_in(y,v->rim),h=both(g,test);
  Theorem expected=fol_rewrite(logic_weaken(h,p->proper),opened(require_map_proper_ring(s),v->m,v->r));
  Theorem unpaired=apply(fol_all_eliminate(logic_and_right(expected),x),logic_weaken(h,xOn));
  Theorem fields=bool_implications_conjoin(logic_weaken(h,p->plain),bool_implications_conjoin(logic_weaken(h,p->simple),
    bool_implications_conjoin(logic_weaken(h,xOn),logic_and_right(logic_assume(h)))));
  Theorem equal=apply(fact(s,"map-rlink-ring-edge-pair",v->data,x,h),fields);
  Theorem denied=fol_align_conclusion(unpaired,neg(get_thm(equal)->y));
  return chord_negate_case(test,logic_contradiction(equal,denied,boolean.False));
}

static Theorem pentagon_spoke_boundary_point(const PentagonSpoke *p,Symbol x,Theorem xOn){
  const DiskRegion *v=&p->side;DefinitionState *s=v->s;
  Symbol g=get_thm(xOn)->x,y=term(v->at,v->edge,x),goal=set_in(x,p->spoke.rim),b=context.Bvar0;
  Theorem live=disk_bounded_member(x,v->rim,v->darts,p->rimLive[0],xOn),yLive=disk_field_bound(v,0,x,live);
  Theorem bandX=pentagon_band_to_spoke(p,x,pentagon_side_band(p,x,xOn,live,false));
  Theorem bandY=pentagon_band_to_spoke(p,y,pentagon_side_band(p,x,xOn,live,true));
  Theorem valid=logic_weaken(g,p->valid),center=logic_weaken(g,p->live);
  Theorem first=apply(fact(s,"map-spoke-ring-band",pair(v->m,p->u),x,g),bool_implications_conjoin(valid,bool_implications_conjoin(center,live)));
  Theorem second=apply(fact(s,"map-spoke-ring-band",pair(v->m,p->u),y,g),bool_implications_conjoin(valid,bool_implications_conjoin(center,yLive)));
  Theorem good=bool_implications_conjoin(rewrite(bandX,first),rewrite(bandY,second));
  Theorem basics=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->minimal),bool_implications_conjoin(logic_weaken(g,p->live),live)));
  Theorem either=apply(fact(s,"map-spoke-adjacent-edge-rim",pair(v->m,p->u),x,g),bool_implications_conjoin(basics,good));
  ThmBody ways=view(get_thm(either)->y,boolean.Or);
  Symbol yes=both(g,ways.x),no=both(g,ways.y);
  Theorem under=pentagon_spoke_in_node(p,y,logic_and_right(logic_assume(no)),logic_weaken(no,yLive));
  Theorem basic=bool_implications_conjoin(logic_weaken(no,p->valid),bool_implications_conjoin(logic_weaken(no,p->planar),
    bool_implications_conjoin(logic_weaken(no,p->plain),logic_weaken(no,p->simple))));
  Theorem regions=apply(fact(s,"map-snip-edge-region",v->data,y,no),bool_implications_conjoin(basic,logic_weaken(no,yLive)));
  Theorem tested=rewrite(under,regions);
  Theorem twice=logic_and_left(snip_chord_plain_at(v,x,logic_weaken(no,p->plain),logic_weaken(no,live)));
  Symbol body=term(boolean.Or,set_in(ctx_lift(y),ctx_lift(v->rim)),both(set_in(b,ctx_lift(v->region)),neg(set_in(b,ctx_lift(v->rim)))));
  Theorem paired=rewrite(tested,fol_object_congruence(twice,body));
  ThmBody options=view(get_thm(paired)->y,boolean.Or);
  Symbol left=both(no,options.x),right=both(no,options.y);
  Theorem f=logic_and_right(logic_assume(left)),n=logic_and_right(logic_and_right(logic_assume(right)));
  Theorem absent=pentagon_edge_not_rim(p,x,xOn);
  Theorem miss=logic_contradiction(f,fol_align_conclusion(logic_weaken(left,absent),neg(get_thm(f)->y)),goal);
  Theorem clash=logic_contradiction(logic_weaken(right,xOn),fol_align_conclusion(n,neg(get_thm(xOn)->y)),goal);
  Theorem impossible=logic_or_cases(paired,miss,clash);
  return logic_or_cases(either,fol_align_conclusion(logic_and_right(logic_assume(yes)),goal),impossible);
}

static Theorem pentagon_rim_range(const PentagonSpoke *p){
  const DiskRegion *v=&p->side;DefinitionState *s=v->s;Symbol g=get_thm(p->strict)->x;
  Symbol x=set_subset_witness(v->rim,p->spoke.rim),h=both(g,set_in(x,v->rim));
  Theorem forward=set_subset_intro(v->rim,p->spoke.rim,logic_curry(pentagon_spoke_boundary_point(p,x,logic_and_right(logic_assume(h)))));
  Symbol z=set_subset_witness(p->spoke.rim,v->rim),j=both(g,set_in(z,p->spoke.rim)),label=term(p->face.orbit,p->face.space,z),t;
  Theorem on=logic_and_right(logic_assume(j)),cls=pentagon_class_self(p,1,z,on);
  Theorem member=move_set(label,cls,logic_weaken(j,p->classesEqual));
  Theorem found=snip_image_point(v->rim,p->body,label,member,&t);
  Theorem tSpoke=disk_bounded_member(t,v->rim,p->spoke.rim,forward,logic_and_left(found));
  Theorem same=chain(chain(exact(j,snip_face_view(&p->face,z)),logic_and_right(found)),exact(j,proof_symm(snip_face_view(&p->face,t))));
  Theorem details=bool_implications_conjoin(logic_weaken(j,p->spokeSimple),bool_implications_conjoin(on,bool_implications_conjoin(tSpoke,same)));
  Theorem eq=apply(fact(s,"map-rlink-ring-face-unique",p->spoke.data,pair(z,t),j),details);
  Theorem original=rewrite(logic_and_left(found),logic_eq_argument(sets.In,logic_eq_symmetry(eq),v->rim,false));
  Theorem backward=set_subset_intro(p->spoke.rim,v->rim,logic_curry(original));
  return fol_rewrite(bool_implications_conjoin(forward,backward),set_extensionality(v->rim,p->spoke.rim));
}

static Theorem pentagon_spoke_next_value(const PentagonSpoke *p,Symbol x,Theorem on){
  const DiskRegion *v=&p->spoke;DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,b=context.Bvar0,z=boolean.False,i,word=unary(v->normal,v->r);
  Symbol F=v->face,cycle=unary(p->succ,v->r),spoke=require_map_spoke(s);
  FolFold raw;fol_unfold_begin(&raw,require_function_domain(s));
  Theorem position=list_range_witness(s,v->r,x,on,&i);
  fol_fold_end(&raw);
  Theorem index=logic_and_left(position),xValue=logic_and_right(position);
  Theorem size=list(s,"list-length-normalized",v->r,Y,g);
  Theorem guide=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),logic_weaken(g,p->spokeSimple));
  Theorem rows=logic_and_right(logic_and_right(guide));
  Theorem first=fol_object_congruence(xValue,term(v->at,ctx_lift(cycle),b));
  Theorem turn=apply(fol_all_eliminate(rows,i),move_set(i,index,logic_eq_symmetry(size)));
  Symbol j=unary(require_natural_successor(s),i);
  Theorem length=fol_object_congruence(size,term(v->at,ctx_lift(word),ite(eq_value(ctx_lift(j),b),z,ctx_lift(j))));
  Theorem fields=bool_implications_conjoin(logic_weaken(g,p->valid),bool_implications_conjoin(logic_weaken(g,p->minimal),bool_implications_conjoin(logic_weaken(g,p->live),index)));
  Theorem next=apply(fact(s,"map-spoke-ring-next",pair(v->m,p->u),i,g),fields);
  Symbol action=term(v->at,ctx_lift(F),term(spoke,ctx_lift(v->m),b));
  Theorem value=fol_object_congruence(logic_eq_symmetry(xValue),action);
  Theorem model=fol_object_congruence(exact(g,opened(spoke,v->m,x)),term(v->at,ctx_lift(F),b));
  return chain(chain(chain(first,turn),length),chain(chain(next,value),model));
}

static Theorem pentagon_spoke_next_rows(const PentagonSpoke *p,Symbol all){
  const DiskRegion *v=&p->side;DefinitionState *s=v->s;
  Symbol g=get_thm(p->strict)->x,x=fol_witness(all,false),on=set_in(x,v->rim),h=both(g,on);
  Symbol y=term(v->at,unary(p->succ,v->r),x),z=term(v->at,unary(p->succ,p->spoke.r),x);
  Theorem xOn=logic_and_right(logic_assume(h));
  Theorem xSpoke=move_set(x,xOn,logic_weaken(h,p->spokeRim));
  Theorem before=apply(fact(s,"map-rlink-ring-next-face",v->data,x,h),bool_implications_conjoin(logic_weaken(h,p->simple),xOn));
  Theorem after=apply(fact(s,"map-rlink-ring-next-face",p->spoke.data,x,h),bool_implications_conjoin(logic_weaken(h,p->spokeSimple),xSpoke));
  Theorem ySpoke=move_set(y,logic_and_left(before),logic_weaken(h,p->spokeRim));
  Theorem faces=chain(logic_eq_symmetry(logic_and_right(before)),logic_and_right(after));
  Theorem rows=bool_implications_conjoin(logic_weaken(h,p->spokeSimple),bool_implications_conjoin(ySpoke,bool_implications_conjoin(logic_and_left(after),faces)));
  Theorem same=apply(fact(s,"map-rlink-ring-face-unique",p->spoke.data,pair(y,z),h),rows);
  Theorem result=chain(same,pentagon_spoke_next_value(p,x,xSpoke));
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem snip_pentagon_spoke_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const names[]={"map-permutations","permutation-closed-carrier","orbit-self","orbit-equal","map-closed-carrier",
    "map-spoke-ring-range","map-spoke-ring-simple","map-spoke-ring-shape","map-spoke-face-arity","map-minimal-cubic",
    "map-minimal-node-third-face","map-rlink-ring-face-count","map-disk-node-closed","minimal-map-eligible","map-spoke-ring-band",
    "map-spoke-adjacent-edge-rim","map-rlink-ring-edge-pair","map-snip-edge-region","map-rlink-ring-next-face","map-rlink-ring-face-unique",
    "map-rlink-ring-successor","map-spoke-ring-next"};
  for(unsigned i=0;i<sizeof(names)/sizeof(*names);++i)(void)four_color_finitary_fact(s,names[i],X,Y);
  const char *const cards[]={"finite-subset","finite-image","finite-cardinality","finite-proper-subset-cardinality"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  const char *const setsLaws[]={"successor-membership","membership-asymmetric","membership-irreflexive"};
  for(unsigned i=0;i<sizeof(setsLaws)/sizeof(*setsLaws);++i)(void)snip_set_law(s,setsLaws[i],X,Y,boolean.True);
  (void)list_truth(s,"list-length-normalized",X,Y);
  Symbol inner=require_map_disk_face_interior(s),band=require_map_face_band(s),succ=require_ring_cyclic_successor(s);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_map_minimal_counterexample(s),0,1},{require_map_eligible(s),0,1},
    {require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},{require_map_darts(s),0,1},{require_graph_apply(s),0,2},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{inner,0,2},{band,0,2},
    {require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_map_disk_node_region(s),0,2},{require_select(s),2,2},
    {require_map_spoke_ring(s),0,2},{require_map_spoke(s),0,2},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {require_list_length(s),0,1},{require_nat_cardinality(s),0,1},{require_cardinality(s),0,1},{require_finite(s),0,1},
    {require_map_planar(s),0,1},{require_map_plain(s),0,1},{require_map_bridgeless(s),0,1},{require_map_closed(s),0,2},
    {require_closed_under(s),0,2},{require_map_face_adjacent(s),0,2},{require_natural_successor(s),0,1},
    {require_permutation_on(s),0,2},{sets.Image,2,2},{succ,0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl),answer=view(rule.y,boolean.And);
  Symbol g=rule.x,m=p0(X),r=p1(X),u=Y,w=term(require_map_spoke_ring(s),m,u),face=require_map_face_orbit(s),b=context.Bvar0;
  Theorem input=logic_assume(g),rest=logic_and_right(input),data=logic_and_right(rest),next=logic_and_right(data),tail=logic_and_right(next),site=logic_and_right(tail);
  PentagonSpoke p={.side=disk_region(s,m,r),.spoke=disk_region(s,m,w),.u=u,.center=term(face,m,u),.inner=inner,.band=band,.succ=succ,
    .valid=logic_and_left(input),.minimal=logic_and_left(rest),.simple=logic_and_left(data),.proper=logic_and_left(next),
    .length=logic_and_left(tail),.live=logic_and_left(site),.strict=logic_and_right(site)};
  p.face=snip_face_space(&p.side,g);p.body=term(p.face.orbit,ctx_lift(p.face.space),b);
  p.classes[0]=set_image(p.side.rim,p.body);p.classes[1]=set_image(p.spoke.rim,p.body);
  Theorem eligible=apply(fact(s,"minimal-map-eligible",m,Y,g),p.minimal);
  Theorem geometry=fol_rewrite(eligible,opened(require_map_eligible(s),m,m));
  p.planar=logic_and_left(geometry);p.plain=logic_and_left(logic_and_right(logic_and_right(geometry)));
  Theorem guard=bool_implications_conjoin(p.valid,bool_implications_conjoin(p.minimal,p.live));
  p.spokeSimple=apply(fact(s,"map-spoke-ring-simple",m,u,g),guard);
  p.spokeShape=apply(fact(s,"map-spoke-ring-shape",m,u,g),bool_implications_conjoin(p.valid,p.live));
  Symbol op=require_map_simple_rlink_ring(s);
  p.rimLive[0]=logic_and_left(fol_rewrite(p.simple,opened(op,m,r)));
  p.rimLive[1]=logic_and_left(fol_rewrite(p.spokeSimple,opened(op,m,w)));
  Theorem disk=apply(fact(s,"map-disk-node-closed",p.side.data,Y,g),bool_implications_conjoin(p.valid,p.rimLive[0]));
  p.nodeClosed=logic_and_left(logic_and_right(disk));
  p.classesEqual=pentagon_face_count(&p);
  p.spokeRim=pentagon_rim_range(&p);
  Theorem result=bool_implications_conjoin(p.spokeRim,pentagon_spoke_next_rows(&p,answer.y));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
