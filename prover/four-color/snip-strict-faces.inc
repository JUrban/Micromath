static Theorem snip_band_member(const DiskRegion *v,Symbol x){
  Theorem definition=opened(require_map_face_band(v->s),v->m,v->r);
  ThmBody unionBody=view(get_thm(definition)->f,sets.Iunion);
  return proof_trans(proof_congruence(sets.In,proof_refl(x),definition),
    set_iunion_membership(x,unionBody.x,unionBody.y));
}

static Theorem snip_reverse_band_inclusion(const DiskRegion *v,const DiskRegion *q,const CutPermutation *cycle,
                                           Theorem simple,Theorem mappedRange,bool fromReverse){
  DefinitionState *s=v->s;
  Symbol g=get_thm(simple)->x,b=context.Bvar0,op=require_map_face_band(s),face=require_map_face_orbit(s);
  const DiskRegion *source=fromReverse?q:v,*target=fromReverse?v:q;
  Symbol first=term(op,v->m,source->r),second=term(op,v->m,target->r);
  Symbol x=set_subset_witness(first,second),h=both(g,set_in(x,first)),z;
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),snip_band_member(source,x));
  z=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists);
  Theorem root=fol_align_conclusion(logic_and_left(parts),set_in(z,source->rim)),member=logic_and_right(parts);
  Symbol edgeBody=term(v->at,ctx_lift(v->edge),b),point;
  Theorem reach,change;
  if(fromReverse){
    Symbol y;
    Theorem image=move_set(z,root,logic_weaken(h,mappedRange));
    Theorem read=snip_image_point(v->rim,edgeBody,z,image,&y);
    Theorem next=apply(fact(s,"map-rlink-ring-next-face",v->data,y,h),
      bool_implications_conjoin(logic_weaken(h,simple),logic_and_left(read)));
    point=term(v->at,cycle->f,y);
    reach=logic_and_left(next);
    Theorem move=fol_object_congruence(logic_and_right(read),term(face,ctx_lift(v->m),b));
    change=chain(move,logic_and_right(next));
  }else{
    Symbol y=term(v->at,cycle->inv,z);
    Theorem prior=snip_closed_value(v,v->rim,cycle->inv,z,cycle->inverseClosed,root);
    Theorem exhaust=cut_inverse_value(cycle,z,root,true);
    Theorem read=apply(fact(s,"map-rlink-ring-next-face",v->data,y,h),
      bool_implications_conjoin(logic_weaken(h,simple),prior));
    point=term(v->at,v->edge,y);
    Theorem image=snip_image_include(v->rim,edgeBody,point,y,prior,truth(h,eq_reflexive(point)));
    reach=move_set(point,image,logic_eq_symmetry(logic_weaken(h,mappedRange)));
    Theorem move=fol_object_congruence(exhaust,term(face,ctx_lift(v->m),b));
    change=logic_eq_symmetry(chain(logic_and_right(read),move));
  }
  Theorem memberNew=move_set(x,member,change);
  Theorem result=snip_band_member(target,x);
  Theorem present=fol_exists_intro(get_thm(result)->f,point,bool_implications_conjoin(reach,memberNew));
  Theorem in=fol_rewrite_reverse(present,result);
  return set_subset_intro(first,second,logic_curry(in));
}

static Theorem snip_reverse_band(const DiskRegion *v,Theorem simple){
  DefinitionState *s=v->s;
  Symbol g=get_thm(simple)->x,b=context.Bvar0,q=term(require_map_mirror_ring(s),v->m,v->r);
  DiskRegion other=disk_region(s,v->m,q);
  Theorem shape=fact(s,"ring-mirror-shape",v->m,v->r,g);
  Theorem norm=apply(list(s,"to-list-identity",q,Y,g),logic_and_left(shape));
  Theorem range=chain(fol_object_congruence(norm,unary(v->image,b)),fact(s,"ring-mirror-range",v->m,v->r,g));
  Theorem laws=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),simple);
  CutPermutation cycle=cut_permutation(s,v->rim,unary(require_ring_cyclic_successor(s),v->r),
    logic_and_left(logic_and_right(laws)));
  Theorem forward=snip_reverse_band_inclusion(v,&other,&cycle,simple,range,true);
  Theorem reverse=snip_reverse_band_inclusion(v,&other,&cycle,simple,range,false);
  Symbol band=require_map_face_band(s),r1=term(band,v->m,q),r2=term(band,v->m,v->r);
  return fol_rewrite(bool_implications_conjoin(forward,reverse),set_extensionality(r1,r2));
}

static Theorem snip_strict_member(const DiskRegion *v,Symbol op,Symbol x){
  Theorem def=opened(op,v->m,v->r);
  ThmBody body=view(get_thm(def)->f,require_select(v->s));
  Theorem select=set_select_membership(x,body.x,body.y);
  Theorem expand=proof_congruence(boolean.And,proof_refl(set_in(x,body.x)),fol_evaluate(x,body.y));
  return proof_trans(proof_trans(proof_congruence(sets.In,proof_refl(x),def),select),expand);
}

static Theorem snip_reverse_strict_subset(const DiskRegion *v,const DiskRegion *q,Theorem complement,Theorem sameBand,
                                         unsigned outside,bool backward){
  DefinitionState *s=v->s;
  Symbol in=require_map_disk_face_interior(s),out=require_map_disk_face_exterior(s);
  Symbol leftOp=outside?out:in,rightOp=outside?in:out;
  Symbol a=term(leftOp,q->m,q->r),b=term(rightOp,v->m,v->r);
  Symbol source=backward?b:a,target=backward?a:b,g=get_thm(complement)->x;
  Symbol x=set_subset_witness(source,target),h=both(g,set_in(x,source));
  Theorem before=snip_strict_member(q,leftOp,x),after=snip_strict_member(v,rightOp,x);
  Symbol band=require_map_face_band(s),newBand=term(band,q->m,q->r),oldBand=term(band,v->m,v->r);
  Symbol D=set_in(x,v->darts),N=set_in(x,v->region),R=set_in(x,q->region),B=set_in(x,newBand),C=set_in(x,oldBand);
  Theorem inside=logic_eq_argument(sets.In,logic_weaken(h,complement),x,true);
  Theorem def=exact(h,set_difference_membership(x,v->darts,v->region));
  inside=chain(inside,def);
  Theorem bandMove=logic_eq_argument(sets.In,logic_weaken(h,sameBand),x,true);
  bandMove=fol_align_conclusion(bandMove,eq_value(B,C));
  inside=fol_align_conclusion(inside,eq_value(R,both(D,neg(N))));
  Theorem sem=fol_rewrite(logic_and_right(logic_assume(h)),backward?after:before);
  Symbol aMember=outside?both(D,both(neg(R),neg(B))):both(R,neg(B));
  Symbol bMember=outside?both(N,neg(C)):both(D,both(neg(N),neg(C)));
  Symbol body=context.Bvar0,d=ctx_lift(D),r=ctx_lift(R),c=ctx_lift(C);
  Symbol overBand=outside?both(d,both(neg(r),neg(body))):both(r,neg(body));
  Symbol overRegion=outside?both(d,both(neg(body),neg(c))):both(body,neg(c));
  Theorem move=chain(fol_object_congruence(bandMove,overBand),fol_object_congruence(inside,overRegion));
  Symbol normalized=outside?both(D,both(neg(both(D,neg(N))),neg(C))):both(both(D,neg(N)),neg(C));
  move=fol_align_conclusion(move,eq_value(aMember,normalized));
  Symbol from=backward?bMember:normalized,to=backward?normalized:bMember;
  Symbol bounded=term(boolean.Impl,N,D),withN=both(h,N);
  Theorem bound=logic_curry(disk_bounded_member(x,v->region,v->darts,disk_region_subset(v,withN),
    logic_and_right(logic_assume(withN))));
  Symbol atoms[]={D,N,C};
  Symbol alias=term(boolean.Impl,both(bounded,from),to);
  Theorem rule=truth(h,boolean_tautology(alias,sizeof(atoms)/sizeof(*atoms),atoms));
  if(!backward)sem=rewrite(sem,move);
  Theorem output=apply(rule,bool_implications_conjoin(bound,fol_align_conclusion(sem,from)));
  if(backward)output=rewrite(output,logic_eq_symmetry(move));
  output=fol_rewrite_reverse(output,backward?before:after);
  return set_subset_intro(source,target,logic_curry(output));
}

static Theorem snip_reverse_strict_regions(const DiskRegion *v,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,r=term(require_map_mirror_ring(s),v->m,v->r);
  DiskRegion q=disk_region(s,v->m,r);
  Theorem comp=apply(fact(s,"map-snip-reverse-cut",v->data,Y,g),given);
  Theorem trail=logic_and_right(logic_and_right(logic_and_right(logic_and_right(given))));
  Theorem band=apply(fact(s,"map-rlink-ring-reverse-band",v->data,Y,g),logic_and_left(trail));
  Theorem match[2];
  for(unsigned i=0;i<2;++i){
    Symbol in=require_map_disk_face_interior(s),out=require_map_disk_face_exterior(s);
    Symbol a=term(i?out:in,v->m,q.r),b=term(i?in:out,v->m,v->r);
    Theorem f=snip_reverse_strict_subset(v,&q,comp,band,i,false);
    Theorem k=snip_reverse_strict_subset(v,&q,comp,band,i,true);
    match[i]=fol_rewrite(bool_implications_conjoin(f,k),set_extensionality(a,b));
  }
  return bool_implications_conjoin(match[0],match[1]);
}

static Theorem snip_strict_faces_theorem(DefinitionState *s,Symbol target,bool band){
  ScratchMark mark=theory_scratch_mark();
  if(band){
    const char *const laws[]={"ring-mirror-shape","ring-mirror-range","map-rlink-ring-successor","map-rlink-ring-next-face",
      "permutation-inverse","permutation-closed-carrier"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
    (void)list_truth(s,"to-list-identity",X,Y);
    (void)fun_inverse_readback(X,Y);
  }else{
    (void)four_color_finitary_fact(s,"map-snip-reverse-cut",X,Y);
    (void)four_color_finitary_fact(s,"map-rlink-ring-reverse-band",X,Y);
  }
  FolOperator ops[]={{require_map_face_band(s),0,2},{require_map_face_orbit(s),0,2},{require_map_mirror_ring(s),0,2},
    {require_map_disk_face_interior(s),0,2},{require_map_disk_face_exterior(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_is_list(s),0,1},{require_function_image(s),0,1},
    {require_function_domain(s),0,1},{require_inverse(s),0,1},{require_ring_cyclic_successor(s),0,1},{require_closed_under(s),0,2},
    {require_permutation_on(s),0,2},{require_injective_function(s),0,1},{require_select(s),2,2},{sets.Image,2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x);
  Theorem result=band?snip_reverse_band(&v,given):snip_reverse_strict_regions(&v,given);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem snip_reverse_nontrivial_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-snip-reverse-strict-faces",X,Y);
  Symbol card=require_nat_cardinality(s),orbit=require_map_face_orbit(s),rev=require_map_mirror_ring(s),
    nontrivial=require_map_nontrivial_ring(s),nat=require_to_nat(s),b=context.Bvar0;
  FolOperator ops[]={{card,0,1},{orbit,0,2},{rev,0,2},{nat,0,1},{sets.Image,2,2},
    {require_map_disk_face_exterior(s),0,2},{require_map_disk_face_interior(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,m=p0(X),r=p1(X),q=term(rev,m,r),criterion=unary(nat,Y);
  Theorem regions=apply(fact(s,"map-snip-reverse-strict-faces",X,Y,g),logic_assume(g));
  Theorem shape[]={logic_and_left(regions),logic_and_right(regions)};
  Theorem bound[2];
  Symbol old[2],new[2];
  Symbol read=term(orbit,ctx_lift(m),b);
  Symbol lift=set_image(b,ctx_comp(read,ctx_keep(context.Tail)));
  for(unsigned i=0;i<2;++i){
    Theorem image=fol_object_congruence(shape[i],lift);
    Theorem size=fol_object_congruence(image,unary(card,b));
    bound[i]=logic_eq_argument(sets.In,size,criterion,true);
    ThmBody row=view(get_thm(bound[i])->y,equality_axioms.Eq);
    new[i]=row.x;old[1-i]=row.y;
  }
  Theorem newInterior=logic_eq_argument(boolean.And,bound[0],new[1],false);
  Theorem newExterior=logic_eq_argument(boolean.And,bound[1],old[1],true);
  Theorem swap=exact(g,boolean_equation(both(old[1],old[0]),both(old[0],old[1]),2,old));
  Theorem body=chain(chain(newInterior,newExterior),swap);
  Theorem from=exact(g,opened(nontrivial,pair(m,q),Y));
  Theorem to=exact(g,opened(nontrivial,X,Y));
  Theorem answer=chain(chain(from,body),logic_eq_symmetry(to));
  answer=fol_align_conclusion(answer,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,answer);
}
