static Theorem cut_remainder_range_touch(const DiskRegion *v,Symbol q,Symbol end,Theorem inDisk,Theorem hits,Theorem endpoint,Symbol all){
  DefinitionState *s=v->s;
  Symbol g=get_thm(inDisk)->x,A=term(require_map_disk_edge_interior(s),v->m,v->r),J=set_difference(v->darts,A);
  Symbol S=unary(v->image,unary(v->normal,q)),x=fol_witness(all,false),test=set_in(x,v->rim);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),on=both(h,test),off=both(h,neg(test));
  Theorem in=logic_and_right(logic_assume(h)),word=logic_and_left(in);
  Theorem bound=disk_bounded_member(x,S,v->region,inDisk,logic_weaken(off,word));
  Theorem def=disk_edge_member(v,x);
  Theorem parts=bool_implications_conjoin(bound,logic_and_right(logic_assume(off)));
  Theorem inner=fol_rewrite_reverse(fol_align_conclusion(parts,get_thm(def)->f),def);
  Theorem outside=fol_rewrite(fol_align_conclusion(logic_weaken(off,logic_and_right(in)),set_in(x,J)),
    set_difference_membership(x,v->darts,A));
  Theorem absurd=logic_contradiction(inner,logic_and_right(outside),row.y);
  Theorem eq=apply(fol_all_eliminate(logic_weaken(on,hits),x),
    bool_implications_conjoin(logic_weaken(on,word),logic_and_right(logic_assume(on))));
  Theorem touches=chain(fol_align_conclusion(eq,eq_value(x,end)),logic_weaken(on,endpoint));
  Theorem formula=logic_or_cases(truth(h,proof_symm(bool_or_complement(test))),fol_align_conclusion(touches,row.y),absurd);
  return fol_all_intro(all,logic_curry(formula));
}

static Theorem cut_remainder_segment_path(const DiskRegion *v,Symbol q,Theorem from,Theorem to,Theorem sameOrbit,Theorem path){
  Symbol b=context.Bvar0,P=require_finite_orbit_path(v->s);
  ThmBody ends=view(get_thm(from)->y,equality_axioms.Eq),goal=view(get_thm(to)->y,equality_axioms.Eq);
  ThmBody orbits=view(get_thm(sameOrbit)->y,equality_axioms.Eq);
  Symbol newSpace=pair(orbits.y,v->face),tail=pair(goal.x,q);
  Theorem shape=fol_object_congruence(sameOrbit,term(P,pair(b,ctx_lift(v->face)),ctx_lift(pair(ends.x,tail))));
  Theorem starts=fol_object_congruence(from,term(P,ctx_lift(newSpace),pair(b,ctx_lift(tail))));
  Theorem endsAt=fol_object_congruence(to,term(P,ctx_lift(newSpace),pair(ctx_lift(ends.y),pair(b,ctx_lift(q)))));
  return rewrite(rewrite(rewrite(path,shape),starts),endsAt);
}

static Theorem cut_remainder_first_return(const DiskRegion *v,Symbol x,Theorem given,Symbol goal){
  DefinitionState *s=v->s;Symbol g=get_thm(given)->x,b=context.Bvar0;
  Symbol A=term(require_map_disk_edge_interior(s),v->m,v->r);
  Symbol ex=term(v->at,unary(require_inverse(s),v->edge),x);
  Symbol w=unary(v->normal,v->r),n=unary(v->len,w),G=unary(require_ring_cyclic_successor(s),v->r);
  Theorem valid=logic_and_left(given),rest=logic_and_right(given),more=logic_and_right(rest),args=logic_and_right(more);
  Theorem simple=logic_and_left(more),in=logic_and_left(args),rim=logic_and_right(args);
  Theorem part=bool_implications_conjoin(simple,in),guard=bool_implications_conjoin(valid,bool_implications_conjoin(logic_and_left(rest),part));
  Theorem values=apply(fact(s,"map-snip-remainder-face-value",v->data,x,g),guard);
  Theorem returnValue=apply(logic_and_left(logic_and_right(values)),rim);
  Theorem xD=logic_and_left(fol_rewrite(in,set_difference_membership(x,v->darts,A)));
  Theorem exD=logic_and_left(fol_rewrite(logic_and_left(values),set_difference_membership(ex,v->darts,A)));
  CutPermutation edge=cut_permutation(s,v->darts,v->edge,logic_and_left(logic_and_right(fact(s,"map-permutations",v->m,Y,g))));
  Theorem readback=cut_inverse_value(&edge,x,xD,true);

  Symbol i;Theorem indexed=list_range_witness(s,v->r,ex,rim,&i);
  Theorem iIn=move_set(i,logic_and_left(indexed),logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g)));
  Symbol z=term(v->at,w,i),j=cut_cyclic_next(s,n,i),y=term(v->at,w,j),root=term(v->at,v->inverse,z);
  Theorem zEq=logic_eq_symmetry(logic_and_right(indexed));
  Theorem indices=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),simple);
  Theorem step=apply(fol_all_eliminate(logic_and_right(logic_and_right(indices)),i),iIn);
  Theorem zRead=fol_object_congruence(zEq,term(v->at,ctx_lift(G),b));
  Theorem end=chain(chain(logic_eq_symmetry(step),zRead),logic_eq_symmetry(returnValue));
  Theorem inv=apply(fact(s,"map-node-inverse-normalized",v->m,ex,g),bool_implications_conjoin(valid,exD));
  Theorem start=chain(chain(fol_object_congruence(zEq,term(v->at,ctx_lift(v->inverse),b)),inv),
    fol_object_congruence(readback,term(v->at,ctx_lift(v->face),b)));
  start=fol_align_conclusion(start,eq_value(root,term(v->at,v->face,x)));

  Theorem s0=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
  Theorem link=apply(fol_all_eliminate(logic_and_right(logic_and_right(s0)),i),iIn);
  Theorem movement=fol_rewrite(link,opened(require_map_rlink(s),v->m,pair(z,y)));
  Theorem zx=chain(fol_object_congruence(zEq,term(v->at,ctx_lift(v->edge),b)),readback);
  Symbol orbit=require_map_face_orbit(s);
  Theorem yIn=move_set(y,logic_and_right(movement),fol_object_congruence(zx,term(orbit,ctx_lift(v->m),b)));
  SnipFaceSpace space=snip_face_space(v,g);
  Theorem raw=move_set(y,yIn,exact(g,snip_face_view(&space,x)));
  Theorem equal=snip_face_same(&space,x,y,raw);
  Theorem orbits=logic_eq_symmetry(chain(chain(exact(g,snip_face_view(&space,x)),equal),exact(g,proof_symm(snip_face_view(&space,y)))));
  Theorem segment=apply(fact(s,"map-disk-face-segment-contained",v->data,i,g),
    bool_implications_conjoin(valid,bool_implications_conjoin(simple,iIn)));
  Symbol q=fol_witness(get_thm(segment)->y,true);
  Theorem data=fol_exists_eliminate(segment),proof=logic_and_left(data),touch=logic_and_right(data);
  Theorem path=cut_remainder_segment_path(v,q,start,end,orbits,proof);
  ThmBody finish=view(get_thm(fol_evaluate(q,fol_body(goal,true)))->f,boolean.And);
  Theorem stop=cut_remainder_range_touch(v,q,y,logic_and_right(touch),logic_and_left(touch),end,finish.y);
  Theorem evidence=bool_implications_conjoin(fol_align_conclusion(path,finish.x),stop);
  return fol_exists_intro(goal,q,evidence);
}

static Theorem snip_remainder_first_return(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-snip-remainder-face-value","map-rlink-ring-successor","map-node-inverse-normalized",
    "map-disk-face-segment-contained","map-permutations","permutation-inverse","permutation-closed-carrier","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","list-length-valid","list-length-normalized"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)fun_inverse_readback(X,Y);
  FolOperator ops[]={{require_map_snip_remainder(s),0,2},{require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},
    {require_map_simple_rlink_ring(s),0,2},{require_is_finite_map(s),0,1},{require_map_planar(s),0,1},{require_map_darts(s),0,1},
    {require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},{require_inverse(s),0,1},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_list_length(s),0,1},{require_is_list(s),0,1},{require_select(s),2,2},
    {require_map_rlink(s),0,2},{require_ring_cyclic_successor(s),0,1},{require_natural_successor(s),0,1},
    {require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_finite_orbit_path(s),0,2},
    {require_closed_under(s),0,2},{require_permutation_on(s),0,2},{require_injective_function(s),0,1},{require_finite(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(cut_remainder_first_return(&v,Y,logic_assume(rule.x),rule.y),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
