typedef struct {
  const DiskRegion *outer,*inner;
  SnipFaceSpace face;
  Symbol kernel,band;
  Theorem valid,outerCover,outerSteps,innerCover,innerKernel,reverse;
} KernelSide;

static Theorem snip_kernel_member(const DiskRegion *v,Symbol x){
  DefinitionState *s=v->s;
  Theorem def=opened(require_map_ring_kernel(s),v->m,v->r);
  ThmBody select=view(get_thm(def)->f,require_select(s));
  Theorem shape=proof_congruence(sets.In,proof_refl(x),def);
  Theorem test=proof_congruence(boolean.And,proof_refl(set_in(x,select.x)),fol_evaluate(x,select.y));
  return proof_trans(proof_trans(shape,set_select_membership(x,select.x,select.y)),test);
}

static Theorem snip_kernel_subset(const DiskRegion *v,Symbol g){
  Theorem def=opened(require_map_ring_kernel(v->s),v->m,v->r);
  ThmBody select=view(get_thm(def)->f,require_select(v->s));
  Theorem view=proof_congruence(sets.Subset,def,proof_refl(v->darts));
  return fol_rewrite_reverse(fol_align_conclusion(truth(g,set_select_subset(select.x,select.y)),get_thm(view)->f),view);
}

static Theorem snip_kernel_outer_face(const KernelSide *c,Symbol t,Theorem rim){
  const DiskRegion *p=c->outer,*q=c->inner;
  DefinitionState *s=p->s;
  Symbol g=get_thm(rim)->x,face=term(require_map_face_orbit(s),p->m,t);
  Theorem d=set_disjoint_definition(face,q->rim);
  Symbol all=get_thm(d)->f,x=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),test=set_in(x,q->rim),a=both(h,test);
  Theorem in=logic_and_right(logic_assume(a)),at=disk_bounded_member(x,q->rim,c->kernel,c->innerKernel,in);
  Theorem outside=logic_and_right(fol_rewrite(at,snip_kernel_member(p,x)));
  Theorem belongs=snip_chord_band_point(p,t,x,logic_weaken(a,rim),logic_extract(a,row.x));
  Theorem wrong=logic_contradiction(belongs,fol_align_conclusion(outside,neg(get_thm(belongs)->y)),boolean.False);
  Theorem absent=chord_negate_case(test,wrong);
  Theorem rows=fol_all_intro(all,logic_curry(fol_align_conclusion(absent,row.y)));
  return fol_rewrite_reverse(rows,d);
}

static Theorem snip_kernel_face_same(const KernelSide *c,Symbol a,Symbol x,Theorem member){
  Symbol g=get_thm(member)->x;
  Theorem shown=fol_rewrite(member,proof_congruence(sets.In,proof_refl(x),snip_face_view(&c->face,a)));
  Theorem same=snip_face_same(&c->face,a,x,shown);
  return chain(chain(exact(g,snip_face_view(&c->face,a)),same),exact(g,proof_symm(snip_face_view(&c->face,x))));
}

static Theorem snip_kernel_disk_face(const KernelSide *c,Symbol x,Theorem inside,Theorem disjoint){
  const DiskRegion *q=c->inner;
  DefinitionState *s=q->s;
  Symbol g=get_thm(inside)->x,orbit=term(require_map_face_orbit(s),q->m,x),edge=term(require_map_disk_edge_interior(s),q->m,q->r);
  Theorem there=apply(fact(s,"map-disk-face-disjoint-contained",q->data,x,g),bool_implications_conjoin(inside,disjoint));
  Theorem d=opened(require_map_disk_edge_interior(s),q->m,q->r);
  ThmBody raw=view(get_thm(d)->f,require_select(s));
  Theorem subset=fol_rewrite_reverse(truth(g,set_select_subset(raw.x,raw.y)),proof_congruence(sets.Subset,d,proof_refl(q->region)));
  return cut_subset_chain(orbit,edge,q->region,there,subset);
}

static Theorem snip_kernel_perimeter_hit(const KernelSide *c,Symbol x,Symbol t,Theorem inside,Theorem rim,Theorem coating){
  const DiskRegion *p=c->outer,*q=c->inner;
  DefinitionState *s=p->s;
  Symbol g=get_thm(inside)->x,b=context.Bvar0,f=require_map_face_orbit(s);
  Theorem close=snip_kernel_face_same(c,t,x,coating);
  Theorem disjoint=snip_kernel_outer_face(c,t,rim);
  disjoint=rewrite(disjoint,fol_object_congruence(close,term(sets.Disjoint,b,ctx_lift(q->rim))));
  Theorem contained=snip_kernel_disk_face(c,x,inside,disjoint);
  Theorem live=disk_bounded_member(t,p->rim,p->darts,c->outerCover,rim);
  Theorem self=apply(fact(s,"orbit-self",c->face.space,t,g),live);
  Theorem named=fol_rewrite_reverse(self,proof_congruence(sets.In,proof_refl(t),snip_face_view(&c->face,t)));
  Theorem same=move_set(t,named,close);
  return disk_bounded_member(t,term(f,p->m,x),q->region,contained,same);
}

static Theorem snip_kernel_zero_index(const DiskRegion *p,Symbol i,Theorem member){
  DefinitionState *s=p->s;
  Symbol g=get_thm(member)->x,n=unary(p->len,p->r),nat=require_natural(s);
  Theorem proof=list(s,"list-length-natural",p->r,Y,g);
  Theorem ordinal=logic_and_left(fol_rewrite(proof,opened(nat,n,n)));
  const DefinitionChallenge *challenge=set_theory_challenge("ordinal-zero-order");
  Theorem eq=proof_equation(require_set_theory_theorem(s,challenge));
  eq=proof_trans(eq,opened(definition_require(s,&challenge->recipe),X,Y));
  eq=apply(truth(g,proof_template_instantiate(eq,n,Y)),ordinal);
  return rewrite(set_member_nonempty(n,i,member),logic_eq_symmetry(eq));
}

static Theorem snip_node_orbit_at(const DiskRegion *p,Symbol t,Theorem rim,Theorem range,Theorem steps){
  DefinitionState *s=p->s;
  Symbol g=get_thm(rim)->x,space=pair(p->darts,p->node),orbit=require_finite_orbit(s),w=unary(p->normal,p->r);
  Symbol head=term(p->at,w,boolean.False),classHead=term(orbit,space,head),classT=term(orbit,space,t),i;
  FolFold raw;
  fol_unfold_begin(&raw,require_function_domain(s));
  Theorem index=list_range_witness(s,p->r,t,rim,&i);
  fol_fold_end(&raw);
  Theorem first=snip_kernel_zero_index(p,i,logic_and_left(index));
  first=move_set(boolean.False,first,logic_eq_symmetry(list(s,"list-length-normalized",p->r,Y,g)));
  Theorem fields=fact(s,"map-permutations",p->m,Y,g),permutation=logic_and_left(logic_and_right(logic_and_right(fields)));
  Theorem ambient=apply(fact(s,"permutation-closed-carrier",p->darts,p->node,g),permutation);
  Theorem geometry=bool_implications_conjoin(ambient,bool_implications_conjoin(first,
    bool_implications_conjoin(logic_weaken(g,range),logic_weaken(g,steps))));
  Theorem cover=apply(fact(s,"orbit-list-cycle-range",space,p->r,g),geometry);
  cover=fol_align_conclusion(cover,eq_value(p->rim,classHead));
  Theorem at=move_set(t,rim,cover);
  Theorem cycle=apply(fact(s,"orbit-equal",space,pair(head,t),g),
    bool_implications_conjoin(logic_and_left(fields),bool_implications_conjoin(permutation,at)));
  cycle=fol_align_conclusion(cycle,eq_value(classHead,classT));
  return chain(cover,cycle);
}

static Theorem snip_kernel_outer_node(const KernelSide *c,Symbol t,Theorem rim,Theorem point){
  const DiskRegion *p=c->outer,*q=c->inner;
  DefinitionState *s=p->s;
  Symbol g=get_thm(rim)->x,space=pair(p->darts,p->node);
  Theorem orbit=snip_node_orbit_at(p,t,rim,c->outerCover,c->outerSteps);
  Theorem inside=apply(fact(s,"map-disk-node-closed",q->data,Y,g),
    bool_implications_conjoin(logic_weaken(g,c->valid),logic_weaken(g,c->innerCover)));
  Theorem data=bool_implications_conjoin(disk_region_subset(q,g),bool_implications_conjoin(point,logic_and_left(logic_and_right(inside))));
  Theorem contained=apply(fact(s,"orbit-least",space,pair(t,q->region),g),data);
  Symbol b=context.Bvar0;
  return rewrite(contained,fol_object_congruence(logic_eq_symmetry(orbit),set_subset(b,ctx_lift(q->region))));
}

static Theorem snip_node_ring_orbit_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-permutations","permutation-closed-carrier","orbit-list-cycle-range","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","list-length-natural","list-length-normalized"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)require_set_theory_theorem(s,set_theory_challenge("ordinal-zero-order"));
  FolOperator ops[]={{require_map_simple_ring(s),0,2},{require_map_darts(s),0,1},{require_map_node(s),0,1},
    {require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_finite_orbit(s),0,2},{require_natural(s),0,1},{require_closed_under(s),0,2},{require_permutation_on(s),0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion p=disk_region(s,p0(X),p1(X));
  Theorem given=logic_assume(rule.x);
  Theorem root=fol_rewrite(logic_and_left(given),opened(require_map_simple_ring(s),p.m,p.r));
  Theorem result=snip_node_orbit_at(&p,Y,logic_and_right(given),logic_and_left(root),logic_and_right(logic_and_right(root)));
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}

static Theorem snip_kernel_band_inside(const KernelSide *c,Theorem witness){
  const DiskRegion *p=c->outer,*q=c->inner;
  Symbol g=get_thm(witness)->x,x=fol_witness(get_thm(witness)->y,true);
  Theorem data=fol_exists_eliminate(witness),band=fol_rewrite(logic_and_right(data),snip_band_member(p,x));
  Symbol t=fol_witness(get_thm(band)->y,true);
  Theorem shown=fol_exists_eliminate(band),rim=logic_and_left(shown);
  Theorem point=snip_kernel_perimeter_hit(c,x,t,logic_and_left(data),rim,logic_and_right(shown));
  Theorem whole=snip_kernel_outer_node(c,t,rim,point);
  Symbol z=set_subset_witness(c->band,q->region),h=both(g,set_in(z,c->band));
  Theorem exposed=fol_rewrite(logic_and_right(logic_assume(h)),snip_band_member(p,z));
  Symbol y=fol_witness(get_thm(exposed)->y,true);
  Theorem pair=fol_exists_eliminate(exposed),root=logic_and_left(pair);
  Theorem seed=disk_bounded_member(y,p->rim,q->region,whole,root);
  Theorem disjoint=snip_kernel_outer_face(c,y,root);
  Theorem fiber=snip_kernel_disk_face(c,y,seed,disjoint);
  Symbol face=term(require_map_face_orbit(p->s),p->m,y);
  Theorem end=disk_bounded_member(z,face,q->region,fiber,logic_and_right(pair));
  return set_subset_intro(c->band,q->region,logic_curry(fol_align_conclusion(end,set_in(z,q->region))));
}

static Theorem snip_kernel_direct(const KernelSide *c,Symbol hit,Theorem absent){
  const DiskRegion *p=c->outer,*q=c->inner;
  Symbol g=get_thm(absent)->x,z=set_subset_witness(q->region,c->kernel),in=set_in(z,q->region);
  Symbol h=both(g,in),test=set_in(z,c->band),a=both(h,test);
  Theorem inside=logic_and_right(logic_assume(h));
  Theorem pair=bool_implications_conjoin(logic_weaken(a,inside),logic_and_right(logic_assume(a)));
  Theorem present=fol_exists_intro(hit,z,pair);
  Theorem no=fol_align_conclusion(logic_weaken(a,absent),neg(get_thm(present)->y));
  Theorem off=chord_negate_case(test,logic_contradiction(present,no,boolean.False));
  Theorem live=disk_bounded_member(z,q->region,q->darts,disk_region_subset(q,h),inside);
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(live,off),snip_kernel_member(p,z));
  return set_subset_intro(q->region,c->kernel,logic_curry(fol_align_conclusion(result,set_in(z,c->kernel))));
}

static Theorem snip_kernel_opposite(const KernelSide *c,Symbol reverse,Theorem bandInside){
  const DiskRegion *p=c->outer,*q=c->inner;
  DefinitionState *s=p->s;
  Symbol g=get_thm(bandInside)->x,z=set_subset_witness(reverse,c->kernel),in=set_in(z,reverse),h=both(g,in);
  Theorem here=logic_and_right(logic_assume(h));
  Theorem set=logic_weaken(h,c->reverse);
  Symbol exposed=view(get_thm(set)->y,equality_axioms.Eq).y;
  ThmBody raw=view(exposed,require_select(s));
  Theorem read=proof_congruence(boolean.And,proof_refl(set_in(z,raw.x)),fol_evaluate(z,raw.y));
  Theorem shape=proof_trans(set_select_membership(z,raw.x,raw.y),read);
  Theorem parts=fol_rewrite(move_set(z,here,set),shape);
  Symbol test=set_in(z,c->band),a=both(h,test);
  Theorem wouldBe=disk_bounded_member(z,c->band,q->region,bandInside,logic_and_right(logic_assume(a)));
  Theorem outside=fol_align_conclusion(logic_weaken(a,logic_and_right(parts)),neg(get_thm(wouldBe)->y));
  Theorem off=chord_negate_case(test,logic_contradiction(wouldBe,outside,boolean.False));
  Theorem result=fol_rewrite_reverse(bool_implications_conjoin(logic_and_left(parts),off),snip_kernel_member(p,z));
  return set_subset_intro(reverse,c->kernel,logic_curry(fol_align_conclusion(result,set_in(z,c->kernel))));
}

static Theorem snip_kernel_side_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const laws[]={"map-disk-node-closed","map-disk-face-disjoint-contained","map-snip-reverse-cut",
    "map-permutations","permutation-closed-carrier","orbit-least","orbit-list-cycle-range","orbit-self","orbit-equal"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)four_color_finitary_fact(s,laws[i],X,Y);
  const char *const lists[]={"to-list-valid","list-length-natural","list-length-normalized"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  (void)require_set_theory_theorem(s,set_theory_challenge("ordinal-zero-order"));
  FolOperator ops[]={{require_map_ring_kernel(s),0,2},{require_map_face_band(s),0,2},{require_map_face_orbit(s),0,2},
    {require_map_disk_node_region(s),0,2},{require_map_disk_edge_interior(s),0,2},{require_map_darts(s),0,1},
    {require_map_node(s),0,1},{require_map_edge(s),0,1},{require_map_face(s),0,1},{require_graph_apply(s),0,2},
    {require_map_mirror_ring(s),0,2},{require_select(s),2,2},{require_to_list(s),0,1},{require_function_image(s),0,1},
    {require_map_simple_ring(s),0,2},{require_map_simple_rlink_ring(s),0,2},{require_map_proper_ring(s),0,2},
    {require_is_finite_map(s),0,1},{require_map_plain(s),0,1},{require_map_planar(s),0,1},{require_map_connected(s),0,1},
    {require_finite_orbit(s),0,2},{require_natural(s),0,1},{require_list_length(s),0,1},{sets.Disjoint,0,2},
    {require_closed_under(s),0,2},{require_permutation_on(s),0,2},{require_inverse(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl),answer=view(rule.y,boolean.Or);
  Symbol g=rule.x,m=p0(X),b=context.Bvar0;
  DiskRegion p=disk_region(s,m,p0(p1(X))),q=disk_region(s,m,p1(p1(X)));
  Symbol kernel=term(require_map_ring_kernel(s),m,p.r),band=term(require_map_face_band(s),m,p.r);
  Symbol reverse=term(require_map_disk_node_region(s),m,term(require_map_mirror_ring(s),m,q.r));
  Theorem given=logic_assume(g),valid=logic_and_left(given),a=logic_and_right(given),planar=logic_and_left(a);
  Theorem d=logic_and_right(a),plain=logic_and_left(d),e=logic_and_right(d),connected=logic_and_left(e);
  Theorem f=logic_and_right(e),outer=logic_and_left(f),i=logic_and_right(f),inner=logic_and_left(i),j=logic_and_right(i);
  Theorem proper=logic_and_left(j),kernelRim=logic_and_right(j);
  Theorem root=fol_rewrite(outer,opened(require_map_simple_ring(s),m,p.r));
  Theorem guard=bool_implications_conjoin(valid,bool_implications_conjoin(planar,bool_implications_conjoin(plain,
    bool_implications_conjoin(connected,bool_implications_conjoin(inner,proper)))));
  KernelSide c={.outer=&p,.inner=&q,.face=snip_face_space(&p,g),.kernel=kernel,.band=band,.valid=valid,
    .outerCover=logic_and_left(root),.outerSteps=logic_and_right(logic_and_right(root)),
    .innerCover=cut_subset_chain(q.rim,kernel,q.darts,kernelRim,snip_kernel_subset(&p,g)),.innerKernel=kernelRim,
    .reverse=apply(fact(s,"map-snip-reverse-cut",q.data,Y,g),guard)};
  Symbol hit=quant_exists_and(set_in(b,ctx_lift(q.region)),set_in(b,ctx_lift(band)));
  Symbol yes=both(g,hit),no=both(g,neg(hit));
  Theorem present=snip_kernel_band_inside(&c,logic_and_right(logic_assume(yes)));
  Theorem opposite=snip_kernel_opposite(&c,reverse,present);
  Theorem direct=snip_kernel_direct(&c,hit,logic_and_right(logic_assume(no)));
  Theorem first=logic_or_intro(fol_align_conclusion(direct,answer.x),answer.y,false);
  Theorem second=logic_or_intro(fol_align_conclusion(opposite,answer.y),answer.x,true);
  Theorem cases=truth(g,proof_symm(bool_or_complement(hit)));
  Theorem result=logic_or_cases(cases,second,first);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
