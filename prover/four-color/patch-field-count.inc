static Theorem patch_image_cancel_subset(const PatchField *v,Symbol A,Symbol B,Theorem belowA,Theorem belowB,Theorem equal){
  const Patch *p=v->p;Symbol g=get_thm(equal)->x,b=context.Bvar0,h=v->side.graph;
  Symbol D=v->side.carrier,image=set_image(B,v->side.body);
  Symbol x=set_subset_witness(A,B),local=both(g,set_in(x,A)),hx=term(p->at,h,x);
  Theorem in=logic_and_right(logic_assume(local));
  Theorem point=subset_at(A,D,x,belowA,in);
  Theorem xIn=member_set(point,logic_eq_symmetry(logic_weaken(local,v->side.domain)),x);
  Theorem elem=patch_face_image_put(A,v->side.body,hx,x,in,truth(local,eq_reflexive(hx)));
  Theorem inside=member_set(elem,logic_weaken(local,equal),hx);
  Theorem dom=logic_eq_symmetry(logic_weaken(local,v->side.domain));
  Theorem Bdom=rewrite(logic_weaken(local,belowB),fol_object_congruence(dom,set_subset(ctx_lift(B),b)));
  Theorem guard=bool_implications_conjoin(logic_weaken(local,v->side.injection),bool_implications_conjoin(Bdom,xIn));
  Theorem formula=compose(guard,fun_injective_image_membership(h,B,x));
  FolFold raw;fol_unfold_begin(&raw,p->at);
  formula=fol_align_conclusion(formula,eq_value(set_in(hx,image),set_in(x,B)));
  fol_fold_end(&raw);
  Theorem out=rewrite(inside,formula);
  return set_subset_intro(A,B,logic_curry(out));
}

static Theorem patch_field_same_classes(const PatchField *v,Symbol oldBody,Symbol newBody){
  const Patch *p=v->p;DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0,op=require_finite_orbit(s);
  Symbol A=v->source,all=fun_image_pair_equivalence(A,oldBody,newBody),z=fol_witness(all,false),x=p0(z),y=p1(z),h=v->side.graph;
  ThmBody row=view(get_thm(fol_evaluate(z,fol_body(all,false)))->f,boolean.Impl);
  Symbol local=both(g,row.x);
  Theorem typed=logic_and_right(logic_assume(local)),xIn=logic_and_left(typed),yIn=logic_and_right(typed);
  Symbol old[2]={term(op,v->sourceSpace,x),term(op,v->sourceSpace,y)};
  Symbol fresh[2]={term(op,v->targetSpace,term(p->at,h,x)),term(op,v->targetSpace,term(p->at,h,y))};
  Theorem xEq=patch_field_orbit(v,x,xIn,false),yEq=patch_field_orbit(v,y,yIn,false);
  Symbol oldEq=eq_value(old[0],old[1]),newEq=eq_value(fresh[0],fresh[1]);
  Symbol forward=both(local,oldEq),backward=both(local,newEq);
  Symbol contextImage=set_image(b,ctx_comp(v->side.body,ctx_keep(context.Tail)));
  Theorem change=fol_object_congruence(logic_and_right(logic_assume(forward)),contextImage);
  Theorem equality=chain(chain(logic_weaken(forward,xEq),change),logic_eq_symmetry(logic_weaken(forward,yEq)));

  Theorem same=chain(chain(logic_eq_symmetry(logic_weaken(backward,xEq)),logic_and_right(logic_assume(backward))),logic_weaken(backward,yEq));
  Theorem xBound=patch_field_fact(v,"orbit-subset",v->sourceSpace,x,backward);
  Theorem yBound=patch_field_fact(v,"orbit-subset",v->sourceSpace,y,backward);
  Symbol D=v->side.carrier;
  Theorem xb=apply(truth(backward,set_subset_transitive(old[0],A,D)),bool_implications_conjoin(xBound,logic_weaken(backward,v->sourceBelow)));
  Theorem yb=apply(truth(backward,set_subset_transitive(old[1],A,D)),bool_implications_conjoin(yBound,logic_weaken(backward,v->sourceBelow)));
  Theorem one=patch_image_cancel_subset(v,old[0],old[1],xb,yb,same);
  Theorem two=patch_image_cancel_subset(v,old[1],old[0],yb,xb,logic_eq_symmetry(same));
  Theorem exact=fol_rewrite(bool_implications_conjoin(one,two),set_extensionality(old[0],old[1]));
  Theorem eq=logic_equivalence(logic_curry(equality),logic_curry(exact));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(eq,row.y)));
}

static Theorem patch_field_family_size(const PatchField *v){
  const Patch *p=v->p;DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0,A=v->source,H=v->target;
  Symbol orbit=require_finite_orbit(s),fam=require_orbit_family(s),card=require_nat_cardinality(s);
  Symbol old=term(orbit,ctx_lift(v->sourceSpace),b),read=term(orbit,ctx_lift(v->targetSpace),b);
  Symbol fresh=term(orbit,ctx_lift(v->targetSpace),v->side.body);
  Symbol i=set_image(A,old),j=set_image(A,fresh),graph=set_image(A,pair(old,fresh)),right=set_image(H,read);
  Theorem same=patch_field_same_classes(v,old,fresh);
  Theorem proof=compose(same,fun_image_pair_bijection(A,old,fresh));
  Theorem equal=compose(proof,cardinal_bijection_cardinality(s,i,j,graph));
  Theorem iFinite=patch_count_image_finite(s,A,old,v->finite),jFinite=patch_count_image_finite(s,A,fresh,v->finite);
  Theorem iCount=apply(truth(g,cardinal_truth(s,"finite-cardinality",i,Y)),iFinite);
  Theorem jCount=apply(truth(g,cardinal_truth(s,"finite-cardinality",j,Y)),jFinite);
  Theorem raw=chain(chain(iCount,equal),logic_eq_symmetry(jCount));
  Theorem d=truth(g,eq_introduce(opened(fam,A,v->sourceGraph)));
  Theorem r=truth(g,eq_introduce(opened(fam,H,v->targetGraph)));
  Theorem move=fol_object_congruence(v->imageMatch,set_image(b,ctx_comp(read,ctx_keep(context.Tail))));
  Theorem compare=set_image_composition(A,v->side.body,read);
  compare=proof_trans(compare,fol_equal(get_thm(compare)->f,j));
  Theorem trans=chain(chain(r,fol_align_conclusion(move,eq_value(right,get_thm(compare)->out))),truth(g,eq_introduce(compare)));
  return chain(chain(fol_object_congruence(d,unary(card,b)),raw),fol_object_congruence(logic_eq_symmetry(trans),unary(card,b)));
}

static Theorem patch_field_partition(const Patch *p,const PatchField *a,const PatchField *b){
  Symbol g=p->g,H=p->diskImage,J=p->remImage;
  Theorem cover=logic_and_left(apply(truth(g,four_color_finitary_fact(p->s,"patch-cover-overlap",X,Y)),p->valid));
  if(a->field==NODE_FIELD){
    Theorem unioned=truth(g,eq_introduce(set_union_difference(H,J)));
    return chain(unioned,cover);
  }
  Theorem reverse=truth(g,eq_introduce(set_lattice_commutative(true,a->target,b->target)));
  Theorem join=truth(g,eq_introduce(set_union_difference(J,H)));
  Theorem swap=truth(g,eq_introduce(set_lattice_commutative(true,J,H)));
  return chain(chain(chain(reverse,join),swap),cover);
}

static Theorem patch_field_count_split(const PatchField *v,Symbol full,Symbol a,Symbol b,Symbol graph,
                                       Theorem finite,Theorem sourceClosed,Theorem joined,Theorem apart,Theorem fa,Theorem fb){
  const Patch *p=v->p;
  Symbol g=p->g,source=pair(full,graph),target=pair(pair(a,graph),pair(b,graph));
  Theorem fixedA=patch_field_equal_rows(v,a,graph,g),fixedB=patch_field_equal_rows(v,b,graph,g);
  Theorem parts=bool_implications_conjoin(bool_implications_conjoin(fa,fixedA),bool_implications_conjoin(fb,fixedB));
  Theorem input=bool_implications_conjoin(finite,bool_implications_conjoin(sourceClosed,
    bool_implications_conjoin(joined,bool_implications_conjoin(apart,parts))));
  return apply(patch_field_fact(v,"orbit-closed-block-count",source,target,g),input);
}

static Theorem patch_seam_field_singleton(const PatchField *v,Theorem closed,Theorem nonempty,Theorem permutation,Theorem finite){
  const Patch *p=v->p;DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0,D=v->side.carrier,R=v->side.range,f=v->sourceGraph;
  Symbol normal=unary(p->list,v->side.word),z=term(p->at,normal,boolean.False),O=require_finite_orbit(s);
  Symbol space=pair(D,f),rim=pair(R,f),family=require_orbit_family(s);
  Theorem typed=truth(g,list_truth(s,"to-list-valid",v->side.word,Y));
  Theorem zR=list_index_range(s,normal,boolean.False,typed,nonempty);
  Theorem full=apply(patch_field_fact(v,"permutation-closed-carrier",D,f,g),permutation);
  Theorem flags=logic_and_right(v->side.cycle);
  Theorem cycle=logic_and_right(flags);
  Theorem data=bool_implications_conjoin(full,bool_implications_conjoin(nonempty,bool_implications_conjoin(logic_and_left(v->side.cycle),cycle)));
  Theorem shape=apply(patch_field_fact(v,"orbit-list-cycle-range",space,v->side.word,g),data);
  Symbol body=term(O,ctx_lift(rim),b),image=set_image(R,body),unit=set_singleton(R);
  Symbol a=set_subset_witness(image,unit),h=both(g,set_in(a,image)),x;
  Theorem sample=patch_face_image_take(R,body,a,logic_and_right(logic_assume(h)),&x);
  Theorem member=member_set(logic_and_left(sample),logic_weaken(h,shape),x);
  Theorem old=apply(patch_field_fact(v,"orbit-equal",space,pair(z,x),h),
    bool_implications_conjoin(logic_weaken(h,finite),bool_implications_conjoin(logic_weaken(h,permutation),member)));
  Theorem same=chain(logic_weaken(h,shape),old);
  Theorem ident=patch_field_equal_rows(v,R,f,h);
  Theorem law=bool_implications_conjoin(logic_weaken(h,full),bool_implications_conjoin(logic_weaken(h,logic_and_left(v->side.cycle)),
    bool_implications_conjoin(logic_weaken(h,closed),bool_implications_conjoin(ident,logic_and_left(sample)))));
  Theorem restricted=apply(patch_field_fact(v,"orbit-closed-agreement",pair(space,rim),x,h),law);
  Theorem classEq=chain(chain(logic_and_right(sample),logic_eq_symmetry(restricted)),logic_eq_symmetry(same));
  Theorem one=set_subset_intro(image,unit,logic_curry(fol_rewrite_reverse(classEq,set_singleton_membership(a,R))));
  Symbol w=set_subset_witness(unit,image),k=both(g,set_in(w,unit));
  Theorem id=patch_field_equal_rows(v,R,f,k);
  Theorem root=bool_implications_conjoin(logic_weaken(k,full),bool_implications_conjoin(logic_weaken(k,logic_and_left(v->side.cycle)),
    bool_implications_conjoin(logic_weaken(k,closed),bool_implications_conjoin(id,logic_weaken(k,zR)))));
  Theorem rootAgreement=apply(patch_field_fact(v,"orbit-closed-agreement",pair(space,rim),z,k),root);
  Theorem singleton=fol_rewrite(logic_and_right(logic_assume(k)),set_singleton_membership(w,R));
  Theorem wEq=chain(chain(singleton,logic_weaken(k,shape)),rootAgreement);
  Theorem in=patch_face_image_put(R,body,w,z,logic_weaken(k,zR),wEq);
  Theorem two=set_subset_intro(unit,image,logic_curry(in));
  Theorem eq=fol_rewrite(bool_implications_conjoin(one,two),set_extensionality(image,unit));
  return chain(truth(g,eq_introduce(opened(family,R,f))),eq);
}

static Theorem patch_field_ambient_count(const PatchField *a,const PatchField *b,Theorem finite){
  const Patch *p=a->p;Symbol g=p->g,H=p->diskImage,J=p->remImage;
  Theorem apart;
  if(a->field==NODE_FIELD)apart=truth(g,set_disjoint_difference(H,J));
  else{
    Theorem raw=truth(g,set_disjoint_difference(J,H));
    apart=fol_rewrite(raw,set_disjoint_symmetric(J,a->target));
  }
  return patch_field_count_split(a,p->ambientCarrier,a->target,b->target,a->targetGraph,finite,a->ambientClosed,
    patch_field_partition(p,a,b),apart,a->targetClosed,b->targetClosed);
}

static Theorem patch_field_onside_count(const PatchField *v,Theorem nonempty){
  const Patch *p=v->p;DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0,D=v->side.carrier,R=v->side.range;
  Symbol graph=v->sourceGraph,A=v->source,card=require_nat_cardinality(s),fam=require_orbit_family(s),add=require_integer_add(s);
  unsigned role=v->kind?PATCH_REMAINDER_ROLE:PATCH_DISK_ROLE;
  const char *boundary=v->kind?"map-sew-remainder-boundary":"map-sew-disk-boundary";
  Theorem guard=bool_implications_conjoin(p->mapValid[role],v->kind?p->remCycle:p->diskCycle);
  Theorem rim=apply(patch_field_fact(v,boundary,v->side.map,v->side.word,g),guard),closed=logic_and_right(rim);
  Theorem maps=patch_field_fact(v,"map-permutations",v->side.map,Y,g),rest=logic_and_right(maps);
  Theorem permutation=v->field==EDGE_FIELD?logic_and_left(rest):logic_and_left(logic_and_right(rest));
  Theorem finite=logic_and_left(maps);
  Theorem whole=apply(patch_field_fact(v,"permutation-closed-carrier",D,graph,g),permutation);
  Theorem sub=logic_and_left(v->side.cycle);
  Theorem parts=truth(g,eq_introduce(set_union_difference(R,D))),absorbed=compose(sub,set_lattice_selected(true,R,D));
  Theorem order=truth(g,eq_introduce(set_lattice_commutative(true,A,R)));
  Theorem cover=chain(chain(order,parts),absorbed);
  Theorem apart=fol_rewrite(truth(g,set_disjoint_difference(R,D)),set_disjoint_symmetric(R,A));
  Theorem count=patch_field_count_split(v,D,A,R,graph,finite,whole,cover,apart,v->sourceClosed,closed);
  Theorem singleton=patch_seam_field_singleton(v,closed,nonempty,permutation,finite);
  Symbol unit=set_singleton(R);
  Theorem fin=truth(g,cardinal_truth(s,"finite-singleton",R,Y));
  Theorem nc=apply(truth(g,cardinal_truth(s,"finite-cardinality",unit,Y)),fin);
  Theorem c1=truth(g,cardinal_truth(s,"cardinality-singleton",R,Y));
  Theorem cast=fol_object_congruence(singleton,unary(card,b));
  Theorem one=chain(chain(cast,nc),c1);
  return chain(count,fol_object_congruence(one,term(add,ctx_lift(unary(card,term(fam,A,graph))),b)));
}

static Theorem patch_field_count(const Patch *p,unsigned field,Theorem nonempty[2],Theorem finite){
  DefinitionState *s=p->s;Symbol g=p->g,b=context.Bvar0,one=boolean.True;
  Symbol add=require_integer_add(s),fam=require_orbit_family(s),card=require_nat_cardinality(s);
  bool node=field==NODE_FIELD;
  PatchField disk=patch_field_data(p,PATCH_DISK_SIDE,field),rem=patch_field_data(p,PATCH_REMAINDER_SIDE,field);
  const PatchField *clipped=node?&rem:&disk;
  Theorem a=patch_field_family_size(&disk),r=patch_field_family_size(&rem);
  Theorem seam=patch_field_onside_count(clipped,nonempty[node]);
  Symbol D=unary(card,term(fam,disk.target,disk.targetGraph)),R=unary(card,term(fam,rem.target,rem.targetGraph));
  Theorem oneMore=fol_object_congruence(node?r:a,term(add,b,ctx_lift(one)));
  Theorem lower=chain(seam,oneMore);
  Theorem lhs=patch_count_sum(add,node?a:lower,node?lower:r);
  Theorem start;
  if(node)start=truth(g,eq_introduce(proof_symm(integer_equation(s,"int-add-assoc",pair(D,R),one))));
  else{
    Theorem assoc=truth(g,eq_introduce(integer_equation(s,"int-add-assoc",pair(D,one),R)));
    Theorem swap=truth(g,eq_introduce(integer_equation(s,"int-add-comm",one,R)));
    Theorem inside=fol_object_congruence(swap,term(add,ctx_lift(D),b));
    Theorem record=truth(g,eq_introduce(proof_symm(integer_equation(s,"int-add-assoc",pair(D,R),one))));
    start=chain(chain(assoc,inside),record);
  }
  Theorem ambient=patch_field_ambient_count(&disk,&rem,finite);
  Theorem end=fol_object_congruence(logic_eq_symmetry(ambient),term(add,b,ctx_lift(one)));
  return chain(chain(lhs,start),end);
}

static Theorem patch_field_count_theorem(DefinitionState *s,Symbol statement){
  const char *const facts[]={"map-permutations","permutation-closed-carrier","permutation-closed-complement","map-sew-disk-boundary",
    "map-sew-remainder-boundary","orbit-closed-agreement","orbit-image-transport","orbit-subset","orbit-equal","orbit-list-cycle-range",
    "orbit-closed-block-count","patch-remainder-seam","patch-disk-seam","patch-cover-overlap","patch-boundary-lengths"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const cards[]={"finite-subset","finite-image","finite-cardinality","finite-singleton","cardinality-singleton"};
  for(unsigned i=0;i<sizeof(cards)/sizeof(*cards);++i)(void)cardinal_truth(s,cards[i],X,Y);
  const char *const lists[]={"to-list-valid","list-length-valid","list-length-normalized"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_apply_range(X,Y);(void)fun_inverse_readback(X,Y);(void)fun_injective_image_membership(X,Y,X);
  (void)fun_image_pair_bijection(X,p0(Y),p1(Y));(void)cardinal_bijection_cardinality(s,X,Y,X);
  (void)integer_equation(s,"int-add-assoc",pair(X,Y),Y);(void)integer_equation(s,"int-add-comm",X,Y);
  FolOperator ops[]={{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_map(s),2,2},{require_list_length(s),0,1},
    {require_is_list(s),0,1},{require_select(s),2,2},{require_map_simple_edge_cycle(s),0,2},{require_map_node_perimeter(s),0,2},
    {require_permutation_on(s),0,2},{four_color_patch_require(s,PATCH_DISK_IMAGE_BOUNDARY),0,1},
    {four_color_patch_require(s,PATCH_REMAINDER_IMAGE_BOUNDARY),0,1},{require_finite_orbit(s),0,2},{require_orbit_family(s),0,2},
    {require_closed_under(s),0,2},{require_nat_cardinality(s),0,1},{require_integer_add(s),0,2},{sets.Disjoint,0,2}};
  FolFold scopes[sizeof(ops)/sizeof(*ops)];fol_operators_begin(scopes,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(statement,X,Y))->f,boolean.Impl);
  Theorem given=logic_assume(rule.x);
  Patch p=four_color_patch_data(s,logic_and_left(given));
  PatchSide rem=four_color_patch_side(&p,PATCH_REMAINDER_SIDE);
  Theorem old=truth(rule.x,list_truth(s,"list-length-normalized",p.diskWord,Y));
  Theorem other=truth(rule.x,list_truth(s,"list-length-normalized",rem.word,Y));
  Theorem sizes=apply(truth(rule.x,four_color_finitary_fact(s,"patch-boundary-lengths",X,Y)),p.valid);
  Theorem len=chain(chain(old,logic_eq_symmetry(sizes)),logic_eq_symmetry(other));
  Theorem nonempty[2]={logic_and_right(given),0};
  nonempty[1]=member_set(nonempty[0],len,boolean.False);
  Theorem finite=logic_and_left(truth(rule.x,four_color_finitary_fact(s,"map-permutations",p.ambientMap,Y)));
  Theorem e=patch_field_count(&p,EDGE_FIELD,nonempty,finite),n=patch_field_count(&p,NODE_FIELD,nonempty,finite);
  Theorem result=fol_align_conclusion(bool_implications_conjoin(e,n),rule.y);
  fol_operators_end(scopes,sizeof(ops)/sizeof(*ops));
  return result;
}
