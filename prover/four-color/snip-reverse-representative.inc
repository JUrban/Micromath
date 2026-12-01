static Theorem reverse_representative_value(const DiskRegion *v,Symbol x,Theorem test,bool inside){
  DefinitionState *s=v->s;Symbol g=get_thm(test)->x,op=require_map_snip_reverse_representative(s);
  Symbol step=unary(require_ring_cyclic_successor(s),v->r),rep=term(v->at,step,term(v->at,v->edge,x));
  Symbol guard=set_in(x,v->region);
  Theorem direct=four_color_walkup_choose(guard,x,rep,inside,test);
  return chain(exact(g,opened(op,v->data,x)),direct);
}

static ReverseCut reverse_seam_data(const DiskRegion *v,Theorem base){
  DefinitionState *s=v->s;
  Symbol g=get_thm(base)->x,b=context.Bvar0,q=term(require_map_mirror_ring(s),v->m,v->r);
  ReverseGeometry geometry=reverse_geometry(base);
  ReverseCut c={.side={*v,disk_region(s,v->m,q)},.plain=geometry.plain,.edgeBody=term(v->at,ctx_lift(v->edge),b)};
  Theorem first=geometry.simple;
  Theorem second=apply(fact(s,"map-rlink-ring-reverse",v->data,Y,g),bool_implications_conjoin(geometry.plain,first));
  c.simple[0]=first;c.simple[1]=second;
  c.rimBelow[0]=logic_and_left(fol_rewrite(first,opened(require_map_simple_rlink_ring(s),v->m,v->r)));
  c.rimBelow[1]=logic_and_left(fol_rewrite(second,opened(require_map_simple_rlink_ring(s),v->m,q)));
  Theorem shape=fact(s,"ring-mirror-shape",v->m,v->r,g);
  Theorem normalize=apply(list(s,"to-list-identity",q,Y,g),logic_and_left(shape));
  c.oppositeRange=chain(fol_object_congruence(normalize,unary(v->image,b)),fact(s,"ring-mirror-range",v->m,v->r,g));
  return c;
}

static Theorem snip_reverse_representative(const DiskRegion *v,Symbol x,Theorem geometry,Theorem live){
  DefinitionState *s=v->s;
  Symbol g=get_thm(geometry)->x,b=context.Bvar0,op=require_map_face_orbit(s),rep=term(require_map_snip_reverse_representative(s),v->data,x);
  ReverseCut c=reverse_seam_data(v,geometry);
  Symbol N=v->region,R=c.side[1].rim,ex=term(v->at,v->edge,x);
  Theorem rule=apply(fact(s,"map-snip-reverse-carrier",v->data,Y,g),geometry);
  Theorem carrier=logic_and_left(rule),separation=logic_and_right(rule);
  Symbol test=set_in(x,N),on=both(g,test),off=both(g,neg(test)),xR=set_in(x,R);
  Theorem yesIn=logic_and_right(logic_assume(on));
  Theorem inside=reverse_representative_value(v,x,yesIn,true);
  Theorem first=move_point(N,yesIn,logic_eq_symmetry(inside));
  Theorem own=fol_object_congruence(inside,term(op,ctx_lift(v->m),b));
  Theorem yes=bool_implications_conjoin(first,own);

  Theorem offN=logic_and_right(logic_assume(off));
  Theorem insideUnion=move_set(x,logic_weaken(off,live),logic_weaken(off,carrier));
  Theorem cases=fol_rewrite(insideUnion,set_union2_membership(x,N,R));
  Symbol impossible=both(off,test),keep=both(off,xR);
  Theorem failed=logic_contradiction(logic_and_right(logic_assume(impossible)),logic_weaken(impossible,offN),xR);
  Theorem ring=logic_or_cases(cases,failed,logic_and_right(logic_assume(keep)));
  Theorem mate=reverse_cut_edge_rim(&c,1,x,ring);
  Theorem exD=disk_bounded_member(x,R,v->darts,c.rimBelow[1],ring);
  Theorem twice=reverse_cut_edge_twice(&c,x,exD);
  Theorem next=apply(fact(s,"map-rlink-ring-next-face",v->data,ex,off),bool_implications_conjoin(logic_weaken(off,c.simple[0]),mate));
  ReverseGeometry base=reverse_geometry(logic_weaken(off,geometry));
  Theorem around=apply(fact(s,"map-disk-node-closed",v->data,Y,off),bool_implications_conjoin(base.valid,logic_weaken(off,c.rimBelow[0])));
  Symbol nr=term(v->at,unary(require_ring_cyclic_successor(s),v->r),ex);
  Theorem reached=disk_bounded_member(nr,v->rim,N,logic_and_left(around),logic_and_left(next));
  Theorem lift=reverse_representative_value(v,x,offN,false);
  Theorem part=move_point(N,reached,logic_eq_symmetry(lift));
  Theorem before=fol_object_congruence(lift,term(op,ctx_lift(v->m),b));
  Theorem after=fol_object_congruence(twice,term(op,ctx_lift(v->m),b));
  Theorem same=chain(chain(before,logic_eq_symmetry(logic_and_right(next))),after);
  Theorem proof=logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,bool_implications_conjoin(part,same));
  proof=fol_align_conclusion(proof,both(set_in(rep,N),eq_value(term(op,v->m,rep),term(op,v->m,x))));
  Symbol h=both(g,xR);
  Theorem disjoint=fol_rewrite(logic_weaken(h,separation),set_disjoint_symmetric(N,R));
  Theorem away=set_disjoint_member(R,N,x,disjoint,logic_and_right(logic_assume(h)));
  Theorem onRim=reverse_representative_value(v,x,away,false);
  return bool_implications_conjoin(proof,bool_implications_conjoin(logic_curry(inside),logic_curry(onRim)));
}

static Theorem snip_reverse_pull_edge(const DiskRegion *v,Symbol x,Theorem geometry,Theorem xIn){
  DefinitionState *s=v->s;Symbol g=get_thm(geometry)->x;
  ReverseCut c=reverse_seam_data(v,geometry);
  ReverseGeometry base=reverse_geometry(geometry);
  Symbol b=context.Bvar0,disk=term(require_map_snip_disk(s),v->m,v->r),Ed=unary(require_map_edge(s),disk);
  Symbol e=term(v->at,v->edge,x),G=unary(require_ring_cyclic_successor(s),v->r),test=set_in(x,v->rim);
  Symbol on=both(g,test),off=both(g,neg(test)),op=require_map_snip_reverse_representative(s),rep=term(op,v->data,e);
  Theorem diskCase=reverse_geometry_side(base,base.simple);
  Theorem fields=apply(fact(s,"map-snip-disk-valid",v->data,Y,g),diskCase);
  Theorem value=apply(fol_all_eliminate(logic_and_right(logic_and_right(fields)),x),xIn);
  Theorem carrier=apply(fact(s,"map-snip-reverse-carrier",v->data,Y,g),geometry);
  Symbol rem=term(require_map_snip_remainder(s),v->m,c.side[1].r),D=unary(require_map_darts(s),rem),R=c.side[1].rim,N=v->region;
  Theorem unionEq=logic_and_left(carrier);
  Theorem rSub=rewrite(truth(g,set_union_inclusion(N,R,true)),fol_object_congruence(logic_eq_symmetry(unionEq),set_subset(ctx_lift(R),b)));
  Theorem nSub=rewrite(truth(g,set_union_inclusion(N,R,false)),fol_object_congruence(logic_eq_symmetry(unionEq),set_subset(ctx_lift(N),b)));
  Theorem lands=reverse_cut_edge_rim(&c,0,x,logic_and_right(logic_assume(on)));
  Theorem eD=disk_bounded_member(e,R,D,rSub,lands);
  Theorem points=apply(fact(s,"map-snip-reverse-representative",v->data,e,on),bool_implications_conjoin(logic_weaken(on,geometry),eD));
  Theorem represented=apply(logic_and_right(logic_and_right(points)),lands);
  Theorem old=disk_bounded_member(x,N,v->darts,disk_region_subset(v,g),xIn);
  Theorem twice=reverse_cut_edge_twice(&c,x,logic_weaken(on,old));
  Theorem change=fol_object_congruence(twice,term(v->at,ctx_lift(G),b));
  Theorem seam=apply(logic_weaken(on,logic_and_left(logic_and_right(value))),logic_and_right(logic_assume(on)));
  Theorem yes=chain(chain(represented,change),logic_eq_symmetry(seam));

  Symbol A=term(require_map_disk_edge_interior(s),v->m,v->r);
  Theorem def=disk_edge_member(v,x),isOff=logic_and_right(logic_assume(off));
  Theorem data=bool_implications_conjoin(logic_weaken(off,xIn),isOff);
  Theorem a=fol_rewrite_reverse(fol_align_conclusion(data,get_thm(def)->f),def);
  Theorem edge=apply(fact(s,"map-disk-edge-closed",v->data,Y,g),diskCase);
  Theorem next=snip_closed_value(v,A,v->edge,x,edge,a);
  Theorem eIn=logic_and_left(fol_rewrite(next,disk_edge_member(v,e)));
  Theorem eSide=disk_bounded_member(e,N,D,nSub,eIn);
  Theorem read=apply(fact(s,"map-snip-reverse-representative",v->data,e,off),bool_implications_conjoin(logic_weaken(off,geometry),eSide));
  Theorem known=apply(logic_and_left(logic_and_right(read)),eIn);
  Theorem same=apply(logic_weaken(off,logic_and_right(logic_and_right(value))),isOff);
  Theorem no=chain(known,logic_eq_symmetry(same));
  Theorem result=logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),yes,no);
  return fol_align_conclusion(result,eq_value(rep,term(v->at,Ed,x)));
}

static Theorem snip_reverse_rep_theorem(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool edge=!strcmp(name,"map-snip-reverse-pull-edge");
  const char *const laws[]={"map-snip-reverse-carrier","map-rlink-ring-reverse","ring-mirror-shape","ring-mirror-range"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  if(edge){
    const char *const extra[]={"map-snip-disk-valid","map-disk-edge-closed","map-snip-reverse-representative"};
    for(unsigned i=0;i<sizeof(extra)/sizeof(*extra);++i)(void)four_color_finitary_fact(s,extra[i],X,Y);
  }else{
    (void)four_color_finitary_fact(s,"map-rlink-ring-next-face",X,Y);
    (void)four_color_finitary_fact(s,"map-disk-node-closed",X,Y);
    (void)four_color_walkup_choose(set_in(X,Y),X,Y,true,logic_assume(set_in(X,Y)));
  }
  (void)list_truth(s,"to-list-identity",X,Y);
  FolOperator ops[]={{require_map_mirror_ring(s),0,2},{require_map_snip_remainder(s),0,2},{require_map_snip_disk(s),0,2},
    {require_map_snip_reverse_representative(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_map_connected(s),0,1},
    {require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_darts(s),0,1},{require_map_edge(s),0,1},
    {require_map_face_orbit(s),0,2},{require_ring_cyclic_successor(s),0,1},{require_graph_apply(s),0,2},{require_closed_under(s),0,2},
    {require_to_list(s),0,1},{require_function_image(s),0,1},{require_is_list(s),0,1},{require_select(s),2,2},
    {sets.Union2,0,2},{sets.Image,2,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v=disk_region(s,p0(X),p1(X));
  Theorem args=logic_assume(rule.x),geometry=logic_and_left(args),in=logic_and_right(args);
  Theorem result=edge?snip_reverse_pull_edge(&v,Y,geometry,in):snip_reverse_representative(&v,Y,geometry,in);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
