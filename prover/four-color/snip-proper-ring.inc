static Theorem rlink_ring_next_face(const DiskRegion *v,Symbol z,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,b=context.Bvar0,w=unary(v->normal,v->r),n=unary(v->len,w);
  Symbol G=unary(require_ring_cyclic_successor(s),v->r),i;
  Theorem simple=logic_and_left(given),rim=logic_and_right(given);
  Theorem locate=list_range_witness(s,v->r,z,rim,&i);
  Theorem in=move_set(i,logic_and_left(locate),logic_eq_symmetry(list(s,"list-length-normalized",v->r,Y,g)));
  Symbol j=cut_cyclic_next(s,n,i),x=term(v->at,w,i),end=term(v->at,w,j);
  Theorem next=apply(list(s,"list-cyclic-index",w,i,g),in);
  Theorem endRim=list_index_range(s,w,j,list(s,"to-list-valid",v->r,Y,g),next);
  Theorem Ginfo=apply(fact(s,"map-rlink-ring-successor",v->data,Y,g),simple);
  Theorem read=apply(fol_all_eliminate(logic_and_right(logic_and_right(Ginfo)),i),in);
  Theorem value=chain(fol_object_congruence(logic_and_right(locate),term(v->at,ctx_lift(G),b)),read);
  Theorem yRim=move_point(v->rim,endRim,logic_eq_symmetry(value));

  Theorem ring=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r));
  Theorem rlink=apply(fol_all_eliminate(logic_and_right(logic_and_right(ring)),i),in);
  Theorem parts=fol_rewrite(rlink,opened(require_map_rlink(s),v->m,pair(x,end)));
  Symbol op=require_map_face_orbit(s),ez=term(v->at,v->edge,z);
  Theorem edge=fol_object_congruence(logic_eq_symmetry(logic_and_right(locate)),term(v->at,ctx_lift(v->edge),b));
  Theorem parent=fol_object_congruence(edge,term(op,ctx_lift(v->m),b));
  Theorem goes=move_set(end,logic_and_right(parts),parent);
  SnipFaceSpace ambient=snip_face_space(v,g);
  Theorem raw=move_set(end,goes,exact(g,snip_face_view(&ambient,ez)));
  Theorem same=snip_face_same(&ambient,ez,end,raw);
  Theorem fEnd=exact(g,proof_symm(snip_face_view(&ambient,end)));
  Theorem cast=fol_object_congruence(logic_eq_symmetry(value),term(op,ctx_lift(v->m),b));
  Theorem final=chain(chain(chain(exact(g,snip_face_view(&ambient,ez)),same),fEnd),cast);
  return bool_implications_conjoin(yRim,final);
}

static Theorem rlink_ring_edge_successor(const DiskRegion *v,Symbol z,Theorem simple,Theorem rim,Theorem edgeRim){
  DefinitionState *s=v->s;Symbol g=get_thm(rim)->x,G=unary(require_ring_cyclic_successor(s),v->r);
  Symbol ez=term(v->at,v->edge,z),gz=term(v->at,G,z);
  Theorem after=apply(fact(s,"map-rlink-ring-next-face",v->data,z,g),bool_implications_conjoin(simple,rim));
  Theorem row=bool_implications_conjoin(simple,bool_implications_conjoin(edgeRim,
    bool_implications_conjoin(logic_and_left(after),logic_and_right(after))));
  Theorem rule=fact(s,"map-rlink-ring-face-unique",v->data,pair(ez,gz),g);
  Theorem same=apply(rule,row);
  return logic_eq_symmetry(same);
}

static Theorem snip_closed_pair(const DiskRegion *v,Symbol G,Symbol z,Symbol ez,Theorem first,Theorem second){
  DefinitionState *s=v->s;Symbol g=get_thm(first)->x,set=set_upair(z,ez),b=context.Bvar0;
  Theorem def=opened(require_closed_under(s),set,G);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),gx=term(v->at,G,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem cases=fol_rewrite(logic_and_right(logic_assume(h)),set_upair_membership(x,z,ez));
  Symbol a=both(h,eq_value(x,z)),c=both(h,eq_value(x,ez));
  Symbol context=term(v->at,ctx_lift(G),b);
  Theorem left=chain(fol_object_congruence(logic_and_right(logic_assume(a)),context),logic_weaken(a,first));
  Theorem right=chain(fol_object_congruence(logic_and_right(logic_assume(c)),context),logic_weaken(c,second));
  Theorem l=logic_or_intro(left,eq_value(gx,z),true),r=logic_or_intro(right,eq_value(gx,ez),false);
  Theorem out=fol_rewrite_reverse(logic_or_cases(cases,l,r),set_upair_membership(gx,z,ez));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(out,row.y))),def);
}

static Theorem rlink_ring_edge_pair(const DiskRegion *v,Symbol z,Theorem given){
  DefinitionState *s=v->s;Symbol g=get_thm(given)->x,G=unary(require_ring_cyclic_successor(s),v->r);
  Symbol ez=term(v->at,v->edge,z),set=set_upair(z,ez);
  Theorem plain=logic_and_left(given),rest=logic_and_right(given),simple=logic_and_left(rest),last=logic_and_right(rest);
  Theorem rim=logic_and_left(last),edgeRim=logic_and_right(last);
  Theorem bound=logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v->m,v->r)));
  Theorem live=disk_bounded_member(z,v->rim,v->darts,bound,rim);
  Theorem rows=fol_rewrite(plain,opened(require_map_plain(s),v->m,v->m));
  Theorem twice=logic_and_left(apply(fol_all_eliminate(rows,z),live));
  Theorem partner=move_point(v->rim,rim,logic_eq_symmetry(twice));
  Theorem first=rlink_ring_edge_successor(v,z,simple,rim,edgeRim);
  Theorem next=rlink_ring_edge_successor(v,ez,simple,edgeRim,partner);
  Theorem second=chain(next,twice);
  Theorem closed=snip_closed_pair(v,G,z,ez,first,second);
  Theorem cover=apply(truth(g,set_upair_subset(z,ez,v->rim)),bool_implications_conjoin(rim,edgeRim));
  Theorem present=fol_rewrite_reverse(logic_or_intro(truth(g,eq_reflexive(z)),eq_value(z,ez),false),set_upair_membership(z,z,ez));
  Theorem least=apply(fact(s,"orbit-least",pair(v->rim,G),pair(z,set),g),
    bool_implications_conjoin(cover,bool_implications_conjoin(present,closed)));
  Theorem orbit=apply(fact(s,"map-rlink-ring-successor-orbit",v->data,z,g),bool_implications_conjoin(simple,rim));
  Theorem change=fol_object_congruence(orbit,set_subset(context.Bvar0,ctx_lift(set)));
  Theorem firstSubset=rewrite(least,change);
  return fol_rewrite(bool_implications_conjoin(firstSubset,cover),set_extensionality(v->rim,set));
}

static Theorem snip_proper_ring_theorem(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();bool edge=!strcmp(name,"map-rlink-ring-edge-pair");
  if(edge){
    const char *const labs[]={"map-rlink-ring-next-face","map-rlink-ring-face-unique","map-rlink-ring-successor-orbit","orbit-least"};
    for(unsigned i=0;i<sizeof(labs)/sizeof(*labs);++i)(void)four_color_finitary_fact(s,labs[i],X,Y);
  }else{
    const char *const labs[]={"map-rlink-ring-successor","map-permutations","permutation-closed-carrier","orbit-equal"};
    for(unsigned i=0;i<sizeof(labs)/sizeof(*labs);++i)(void)four_color_finitary_fact(s,labs[i],X,Y);
    const char *const lists[]={"to-list-valid","list-length-normalized","list-length-valid","list-cyclic-index"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  }
  FolOperator ops[]={{require_map_simple_rlink_ring(s),0,2},{require_map_darts(s),0,1},{require_map_edge(s),0,1},{require_map_node(s),0,1},
    {require_map_face(s),0,1},{require_map_face_orbit(s),0,2},{require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},
    {require_map_plain(s),0,1},{require_closed_under(s),0,2},{require_ring_cyclic_successor(s),0,1},{require_to_list(s),0,1},
    {require_is_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},{require_natural_successor(s),0,1},
    {require_map_rlink(s),0,2},{require_permutation_on(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x);
  Theorem result=fol_align_conclusion((edge?rlink_ring_edge_pair:rlink_ring_next_face)(&v,Y,given),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem unpaired_ring_rows(const DiskRegion *v,Symbol all,Symbol z,Theorem plain,Theorem cover,Theorem on,Theorem mateOff){
  DefinitionState *s=v->s;
  Symbol g=get_thm(on)->x,b=context.Bvar0,x=fol_witness(all,false),e=term(v->at,v->edge,x),ez=term(v->at,v->edge,z);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),edgePair=set_upair(x,e),test=eq_value(v->rim,edgePair),k=both(h,test);
  Theorem equation=logic_and_right(logic_assume(k));
  Theorem cases=fol_rewrite(move_set(z,logic_weaken(k,on),equation),set_upair_membership(z,x,e));
  ThmBody ends=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(k,ends.x),d=both(k,ends.y),applyEdge=term(v->at,ctx_lift(v->edge),b);
  Theorem goesRight=fol_object_congruence(logic_and_right(logic_assume(a)),applyEdge);
  Theorem live=disk_bounded_member(x,v->rim,v->darts,cover,fol_align_conclusion(logic_extract(d,row.x),set_in(x,v->rim)));
  Theorem plainRows=fol_rewrite(logic_weaken(d,plain),opened(require_map_plain(s),v->m,v->m));
  Theorem back=logic_and_left(apply(fol_all_eliminate(plainRows,x),live));
  Theorem goesLeft=chain(fol_object_congruence(logic_and_right(logic_assume(d)),applyEdge),back);
  Theorem first=logic_or_intro(goesRight,eq_value(ez,x),true);
  Theorem second=logic_or_intro(goesLeft,eq_value(ez,e),false);
  Theorem atMate=fol_rewrite_reverse(logic_or_cases(cases,first,second),set_upair_membership(ez,x,e));
  Theorem wouldBe=move_set(ez,atMate,logic_eq_symmetry(equation));
  Theorem bad=logic_contradiction(wouldBe,fol_align_conclusion(logic_weaken(k,mateOff),neg(get_thm(wouldBe)->y)),boolean.False);
  Theorem notPair=fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  return fol_all_intro(all,logic_curry(fol_align_conclusion(notPair,row.y)));
}

static Theorem snip_unpaired_ring_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-rlink-ring-two-positions",X,Y);
  FolOperator ops[]={{require_map_plain(s),0,1},{require_map_bridgeless(s),0,1},{require_map_simple_rlink_ring(s),0,2},
    {require_map_proper_ring(s),0,2},{require_graph_apply(s),0,2},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_list_length(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Symbol g=rule.x;
  Theorem given=logic_assume(g),plain=logic_and_left(given),a=logic_and_right(given),bridge=logic_and_left(a);
  Theorem b=logic_and_right(a),simple=logic_and_left(b),c=logic_and_right(b),d=logic_and_right(c);
  Theorem active=logic_and_left(c),on=logic_and_left(d),mateOff=logic_and_right(d);
  Theorem data=bool_implications_conjoin(bridge,bool_implications_conjoin(simple,active));
  Theorem lower=apply(fact(s,"map-rlink-ring-two-positions",v.data,Y,g),data);
  Theorem cover=logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),v.m,v.r)));
  Theorem definition=opened(require_map_proper_ring(s),v.m,v.r);
  ThmBody shape=view(get_thm(definition)->f,boolean.And);
  Theorem rows=unpaired_ring_rows(&v,shape.y,Y,plain,cover,on,mateOff);
  Theorem result=fol_align_conclusion(fol_rewrite_reverse(bool_implications_conjoin(lower,rows),definition),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
