static Theorem snip_rim_band_subset(const DiskRegion *p,const DiskRegion *q,Theorem rims){
  Symbol op=require_map_face_band(p->s),A=term(op,p->m,p->r),B=term(op,q->m,q->r),g=get_thm(rims)->x;
  Symbol x=set_subset_witness(A,B),h=both(g,set_in(x,A));
  Theorem exists=fol_rewrite(logic_and_right(logic_assume(h)),snip_band_member(p,x));
  Symbol z=fol_witness(get_thm(exists)->y,true);
  Theorem parts=fol_exists_eliminate(exists),on=move_set(z,logic_and_left(parts),logic_weaken(h,rims));
  Theorem result=snip_chord_band_point(q,z,x,on,logic_and_right(parts));
  return set_subset_intro(A,B,logic_curry(result));
}

static Theorem snip_rim_selected_member(const DiskRegion *v,Symbol x,bool band){
  if(band)return snip_strict_member(v,require_map_disk_face_interior(v->s),x);
  return disk_edge_member(v,x);
}

static Theorem snip_rim_selected_subset(const DiskRegion *p,const DiskRegion *q,Theorem nodes,Theorem exclusions,bool band){
  DefinitionState *s=p->s;
  Symbol g=get_thm(nodes)->x,b=context.Bvar0,op=band?require_map_disk_face_interior(s):require_map_disk_edge_interior(s);
  Symbol A=term(op,p->m,p->r),B=term(op,q->m,q->r),x=set_subset_witness(A,B),h=both(g,set_in(x,A));
  Theorem shown=fol_rewrite(logic_and_right(logic_assume(h)),snip_rim_selected_member(p,x,band));
  Theorem region=move_set(x,logic_and_left(shown),logic_weaken(h,nodes));
  Theorem changed=fol_object_congruence(logic_weaken(h,exclusions),neg(set_in(ctx_lift(x),b)));
  Theorem edge=rewrite(logic_and_right(shown),changed);
  Theorem member=fol_rewrite_reverse(bool_implications_conjoin(region,edge),snip_rim_selected_member(q,x,band));
  return set_subset_intro(A,B,logic_curry(member));
}

static Theorem snip_rim_selected_equal(const DiskRegion *p,const DiskRegion *q,Theorem nodes,Theorem exclusions,bool band){
  DefinitionState *s=p->s;
  Symbol op=band?require_map_disk_face_interior(s):require_map_disk_edge_interior(s);
  Theorem ab=snip_rim_selected_subset(p,q,nodes,exclusions,band);
  Theorem ba=snip_rim_selected_subset(q,p,logic_eq_symmetry(nodes),logic_eq_symmetry(exclusions),band);
  return fol_rewrite(bool_implications_conjoin(ab,ba),set_extensionality(term(op,p->m,p->r),term(op,q->m,q->r)));
}

static Theorem snip_rim_views_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"map-disk-node-rim-invariance",X,Y);
  FolOperator ops[]={{require_is_finite_map(s),0,1},{require_map_darts(s),0,1},{require_to_list(s),0,1},
    {require_function_image(s),0,1},{require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},
    {require_map_disk_face_interior(s),0,2},{require_map_face_band(s),0,2},{require_map_face_orbit(s),0,2},{require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,op=require_map_face_band(s),m=p0(X);
  DiskRegion p=disk_region(s,m,p0(p1(X))),q=disk_region(s,m,p1(p1(X)));
  Theorem input=logic_assume(g),rims=logic_and_right(logic_and_right(input));
  Theorem nodes=apply(fact(s,"map-disk-node-rim-invariance",X,Y,g),input);
  Theorem left=snip_rim_band_subset(&p,&q,rims),right=snip_rim_band_subset(&q,&p,logic_eq_symmetry(rims));
  Theorem band=fol_rewrite(bool_implications_conjoin(left,right),set_extensionality(term(op,m,p.r),term(op,m,q.r)));
  Theorem edges=snip_rim_selected_equal(&p,&q,nodes,rims,false);
  Theorem strict=snip_rim_selected_equal(&p,&q,nodes,band,true);
  Theorem result=fol_align_conclusion(bool_implications_conjoin(nodes,bool_implications_conjoin(edges,bool_implications_conjoin(band,strict))),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem snip_proper_rim_length_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  Symbol m=p0(X),w=p0(p1(X)),v=p1(p1(X)),op=require_map_proper_ring(s);
  FolOperator ops[]={{op,0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_map_edge(s),0,1},{require_graph_apply(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,b=context.Bvar0;
  Theorem input=logic_assume(g),next=logic_and_right(input),rims=logic_and_left(input),length=logic_and_left(next);
  Theorem old=fol_rewrite(logic_and_right(next),opened(op,m,w));
  Theorem definition=opened(op,m,v);
  ThmBody shape=view(get_thm(definition)->f,boolean.And);
  Symbol all=shape.y,x=fol_witness(all,false),e=term(require_graph_apply(s),unary(require_map_edge(s),m),x);
  Theorem bound=move_set(boolean.True,logic_and_left(old),length);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem member=move_set(x,logic_and_right(logic_assume(h)),logic_eq_symmetry(logic_weaken(h,rims)));
  Theorem unchanged=apply(fol_all_eliminate(logic_weaken(h,logic_and_right(old)),x),member);
  Theorem updated=fol_object_congruence(logic_weaken(h,rims),neg(eq_value(b,ctx_lift(set_upair(x,e)))));
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(rewrite(unchanged,updated),row.y)));
  Theorem result=fol_align_conclusion(fol_rewrite_reverse(bool_implications_conjoin(bound,rows),definition),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
