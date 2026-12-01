static Theorem cut_remainder_returns_row(const DiskRegion *v,Symbol remain,Symbol cut,Symbol all,Theorem base){
  DefinitionState *s=v->s;
  Symbol g=get_thm(base)->x,b=context.Bvar0,x=fol_witness(all,false);
  Symbol old=pair(v->darts,v->face),z=term(v->at,unary(require_inverse(s),v->edge),x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl),branches=view(row.y,boolean.Or);
  Symbol h=both(g,row.x),test=set_in(z,v->rim),on=both(h,test),off=both(h,neg(test));
  Theorem core=logic_weaken(h,base),parts=logic_and_right(core),simple=logic_and_right(parts);
  Theorem in=fol_align_conclusion(logic_and_right(logic_assume(h)),set_in(x,remain));
  Theorem start=bool_implications_conjoin(logic_and_left(core),bool_implications_conjoin(logic_and_left(parts),
    bool_implications_conjoin(simple,in)));
  Theorem laws=apply(fact(s,"map-snip-remainder-face-value",v->data,x,h),start);
  Theorem direct=apply(logic_weaken(off,logic_and_right(logic_and_right(laws))),logic_and_right(logic_assume(off)));
  Theorem left=logic_or_intro(fol_align_conclusion(direct,branches.x),branches.y,false);

  Theorem allParts=bool_implications_conjoin(logic_weaken(on,in),logic_and_right(logic_assume(on)));
  Theorem cutoff=bool_implications_conjoin(logic_weaken(on,logic_and_left(core)),bool_implications_conjoin(
    logic_weaken(on,logic_and_left(parts)),bool_implications_conjoin(logic_weaken(on,simple),allParts)));
  Theorem path=apply(fact(s,"map-snip-remainder-first-return",v->data,x,on),cutoff);
  Symbol w=fol_witness(get_thm(path)->y,true),F=p1(cut);
  Theorem word=fol_exists_eliminate(path);
  Symbol input=pair(cut,pair(x,w)),P=require_finite_orbit_path(s),op=require_finite_orbit_return_segment(s);
  Theorem def=opened(op,old,input);
  SnipFaceSpace face=snip_face_space(v,on);
  Symbol ends=pair(term(v->at,v->face,x),pair(term(v->at,F,x),w));
  Theorem orbit=exact(on,snip_face_view(&face,x));
  Theorem change=fol_object_congruence(orbit,term(P,pair(b,ctx_lift(v->face)),ctx_lift(ends)));
  Theorem converted=rewrite(logic_and_left(word),change);
  Theorem proof=bool_implications_conjoin(converted,logic_and_right(word));
  Theorem segment=fol_rewrite_reverse(fol_align_conclusion(proof,get_thm(def)->f),def);
  Theorem exists=fol_exists_intro(branches.y,w,bool_implications_conjoin(segment,truth(on,proof_refl(boolean.True))));
  Theorem right=logic_or_intro(exists,branches.x,true);
  Theorem result=logic_or_cases(truth(h,proof_symm(bool_or_complement(test))),right,left);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem cut_remainder_orbit(const DiskRegion *v,Symbol x,Theorem given){
  DefinitionState *s=v->s;Symbol g=get_thm(given)->x,b=context.Bvar0;
  Symbol rem=term(require_map_snip_remainder(s),v->m,v->r),D=unary(require_map_darts(s),rem),F=unary(require_map_face(s),rem);
  Symbol A=term(require_map_disk_edge_interior(s),v->m,v->r),remain=set_difference(v->darts,A);
  Symbol old=pair(v->darts,v->face),cut=pair(remain,F),returnOp=require_finite_orbit_first_returns(s);
  Theorem more=logic_and_right(given),tail=logic_and_right(more);
  Theorem base=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(logic_and_left(more),logic_and_left(tail)));
  Theorem map=apply(fact(s,"map-snip-remainder-valid",v->data,Y,g),base);
  Theorem carrier=logic_and_left(logic_and_right(map));
  Theorem close=fol_rewrite(fact(s,"map-closed-carrier",rem,Y,g),opened(require_map_closed(s),rem,D));
  Symbol closed=require_closed_under(s);
  Theorem faceClosed=rewrite(logic_and_right(logic_and_right(close)),fol_object_congruence(carrier,term(closed,b,ctx_lift(F))));
  SnipFaceSpace ambient=snip_face_space(v,g);
  Theorem below=truth(g,set_difference_subset(v->darts,A));
  Theorem def=opened(returnOp,old,cut);
  Theorem rows=cut_remainder_returns_row(v,remain,cut,get_thm(def)->f,base);
  Theorem returns=fol_rewrite_reverse(rows,def);
  Theorem input=bool_implications_conjoin(below,bool_implications_conjoin(ambient.closed,
    bool_implications_conjoin(faceClosed,bool_implications_conjoin(returns,logic_and_right(tail)))));
  Theorem exactOrbit=apply(fact(s,"orbit-first-return",pair(old,cut),x,g),input);
  Symbol orbit=require_finite_orbit(s),named=require_map_face_orbit(s),raw=term(orbit,pair(D,F),x);
  Theorem shape=opened(named,rem,x);
  shape=proof_trans(shape,fol_equal(get_thm(shape)->f,raw));
  Theorem move=fol_object_congruence(carrier,term(orbit,pair(b,ctx_lift(F)),ctx_lift(x)));
  Theorem first=chain(exact(g,shape),move);
  Theorem finish=fol_object_congruence(exact(g,proof_symm(snip_face_view(&ambient,x))),set_intersect2(b,ctx_lift(remain)));
  return chain(chain(first,exactOrbit),finish);
}

static Theorem snip_remainder_orbit_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-remainder-valid","map-snip-remainder-face-value","map-snip-remainder-first-return",
    "map-closed-carrier","map-permutations","permutation-closed-carrier","orbit-first-return"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  FolOperator ops[]={{require_map_snip_remainder(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_map_node(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_inverse(s),0,1},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_select(s),2,2},{require_intersection(s),0,2},
    {require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},
    {require_finite_orbit_path(s),0,2},{require_finite_orbit_first_returns(s),0,2},{require_finite_orbit_return_segment(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(cut_remainder_orbit(&v,Y,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
