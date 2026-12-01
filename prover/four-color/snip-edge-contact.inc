static Theorem contact_disjoint(Symbol a,Symbol b,Theorem absent){
  Symbol g=get_thm(absent)->x,w=context.Bvar0;
  Symbol exists=quant_exists_and(set_in(w,ctx_lift(a)),set_in(w,ctx_lift(b)));
  Theorem def=set_disjoint_definition(a,b);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),test=set_in(x,b);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,test);
  Theorem left=logic_weaken(k,logic_and_right(logic_assume(h)));
  Theorem right=logic_and_right(logic_assume(k));
  Theorem impossible=fol_exists_intro(exists,x,bool_implications_conjoin(left,right));
  Theorem off=interval_nonmembership(test,impossible,logic_weaken(k,absent));
  Theorem value=fol_all_intro(all,logic_curry(fol_align_conclusion(off,row.y)));
  return fol_rewrite_reverse(value,def);
}

static Theorem edge_contact_no_ring(const DiskRegion *v,Symbol x,Theorem valid,Theorem simple,Theorem inside,Theorem disjoint){
  DefinitionState *s=v->s;
  Symbol g=get_thm(inside)->x,b=context.Bvar0,e=term(v->at,v->edge,x),u=term(v->at,v->inverse,x);
  Symbol faceOp=require_map_face_orbit(s),U=term(faceOp,v->m,u),Df=term(faceOp,v->m,e);
  SnipFaceSpace face=snip_face_space(v,g);
  Theorem live=logic_and_left(fol_rewrite(inside,disk_membership(v,x))),edge=disk_field_bound(v,0,x,live);
  Theorem rim=logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r)));
  Theorem closed=apply(fact(s,"map-disk-node-closed",v->data,Y,g),bool_implications_conjoin(valid,rim));
  Theorem next=snip_closed_value(v,v->region,v->inverse,x,logic_and_right(logic_and_right(closed)),inside);

  Theorem inverse=apply(fact(s,"map-node-inverse-normalized",v->m,x,g),bool_implications_conjoin(valid,live));
  Theorem namedE=exact(g,snip_face_view(&face,e)),namedU=exact(g,proof_symm(snip_face_view(&face,u)));
  Theorem raw=snip_face_advance(&face,e,edge);
  Theorem change=fol_object_congruence(logic_eq_symmetry(inverse),term(face.orbit,ctx_lift(face.space),b));
  Theorem same=chain(chain(chain(namedE,raw),change),namedU);
  FolFold predicate;
  fol_fold_begin(&predicate,sets.Disjoint);
  Theorem safe=rewrite(disjoint,fol_object_congruence(same,set_disjoint(b,ctx_lift(v->rim))));
  fol_fold_end(&predicate);
  Theorem outside=apply(fact(s,"map-disk-face-disjoint-contained",v->data,u,g),bool_implications_conjoin(next,safe));
  Theorem self=apply(fact(s,"orbit-self",face.space,e,g),edge);
  Theorem own=move_set(e,self,logic_eq_symmetry(namedE));
  Theorem member=move_set(e,own,fol_align_conclusion(same,eq_value(Df,U)));
  Symbol target=term(require_map_disk_edge_interior(s),v->m,v->r);
  return disk_bounded_member(e,U,target,outside,member);
}

static Theorem edge_contact_some_ring(const DiskRegion *v,Symbol x,Theorem valid,Theorem simple,Theorem interior,
                                      Theorem some,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(some)->x,y=fol_witness(get_thm(some)->y,true),j,w=unary(v->normal,v->r),n=unary(v->len,w);
  Theorem parts=fol_exists_eliminate(some),onRing=logic_and_right(parts);
  Theorem index=list_range_witness(s,v->r,y,onRing,&j);
  Theorem natural=move_set(j,logic_and_left(index),logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g)));
  Theorem reverse=apply(fact(s,"ring-cyclic-inverse",w,j,g),natural);
  Symbol rev=require_color_reverse_index(s),succ=require_natural_successor(s),b=context.Bvar0;
  Symbol r=term(rev,n,j),next=unary(succ,r),i=term(rev,n,ite(eq_value(next,n),boolean.False,next)),z=term(v->at,w,i);
  Theorem lands=logic_and_left(logic_and_right(reverse));
  Theorem value=fol_object_congruence(lands,term(v->at,ctx_lift(w),b));
  Theorem reaches=chain(logic_and_right(index),logic_eq_symmetry(value));
  Symbol e=term(v->at,v->edge,x),of=term(require_map_face_orbit(s),v->m,e);
  Theorem hit=move_point(of,logic_and_left(parts),reaches);
  Theorem details=bool_implications_conjoin(interior,bool_implications_conjoin(logic_and_left(reverse),hit));
  Theorem given=bool_implications_conjoin(valid,bool_implications_conjoin(simple,details));
  Theorem result=apply(fact(s,"map-disk-edge-ring-contact",v->data,pair(x,i),g),given);
  ThmBody sides=view(get_thm(result)->y,boolean.Or),target=view(goal,boolean.Or);
  Symbol l=both(g,sides.x),h=both(g,sides.y);
  Theorem left=logic_or_intro(fol_align_conclusion(logic_and_right(logic_assume(l)),target.x),target.y,false);
  Theorem exists=logic_and_right(logic_assume(h)),witness=fol_exists_eliminate(exists);
  Symbol v0=fol_witness(get_thm(exists)->y,true);
  Theorem zRim=list_index_range(s,w,i,list(s,"to-list-valid",v->r,Y,h),logic_weaken(h,logic_and_left(reverse)));
  Theorem payload=bool_implications_conjoin(zRim,witness);
  Theorem reverseWitness=fol_exists_intro(target.y,pair(z,v0),payload);
  return logic_or_cases(result,left,logic_or_intro(reverseWitness,target.x,true));
}

static Theorem disk_edge_contact(const DiskRegion *v,Theorem given,Symbol goal){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,x=Y,e=term(v->at,v->edge,x);
  Symbol face=term(require_map_face_orbit(s),v->m,e),meet=quant_exists_and(set_in(b,ctx_lift(face)),set_in(b,ctx_lift(v->rim)));
  Symbol yes=both(g,meet),no=both(g,neg(meet));
  Theorem valid=logic_and_left(given),rest=logic_and_right(given),simple=logic_and_left(rest),original=logic_and_right(rest);
  Theorem inside=logic_and_left(fol_rewrite(original,disk_edge_member(v,x)));
  Theorem disjoint=contact_disjoint(face,v->rim,logic_and_right(logic_assume(no)));
  Theorem clear=edge_contact_no_ring(v,x,logic_weaken(no,valid),logic_weaken(no,simple),logic_weaken(no,inside),disjoint);
  Theorem exits=edge_contact_some_ring(v,x,logic_weaken(yes,valid),logic_weaken(yes,simple),
    logic_weaken(yes,original),logic_and_right(logic_assume(yes)),goal);
  ThmBody conclusion=view(goal,boolean.Or);
  Theorem safe=logic_or_intro(fol_align_conclusion(clear,conclusion.x),conclusion.y,false);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(meet))),exits,safe);
}

static Theorem snip_edge_contact(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const labs[]={"map-disk-edge-ring-contact","map-disk-node-closed","map-disk-face-disjoint-contained",
    "map-closed-carrier","map-node-inverse-normalized","map-permutations","permutation-closed-carrier","orbit-closed","orbit-self",
    "orbit-equal","ring-cyclic-inverse"};
  for(unsigned i=0;i<sizeof(labs)/sizeof(*labs);++i)(void)four_color_finitary_fact(s,labs[i],X,Y);
  const char *const lists[]={"list-length-normalized","list-length-valid","to-list-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_map_disk_edge_interior(s),0,2},{require_map_disk_node_region(s),0,2},
    {require_map_disk_contour(s),0,2},{require_map_contour_exterior_reach(s),0,2},{require_map_disk_link(s),0,2},
    {require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},{require_map_face(s),0,1},
    {require_inverse(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},
    {require_function_image(s),0,1},{require_map_closed(s),0,2},{require_closed_under(s),0,2},{require_map_clink(s),0,2},
    {require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_map_simple_rlink_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_natural_successor(s),0,1},{require_color_reverse_index(s),0,2},
    {require_is_list(s),0,1},{require_list_path(s),2,2},{require_list_last_or(s),0,2},
    {require_permutation_on(s),0,2},{require_finite(s),0,1},{require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem result=fol_align_conclusion(disk_edge_contact(&v,logic_assume(rule.x),rule.y),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
