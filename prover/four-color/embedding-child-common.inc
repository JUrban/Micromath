typedef struct {
  const OccurrenceFaces *v;
  OccurrenceSplice lists;
  Symbol x,p,w,rim,area,node,edge,u,z,t,extended,center;
  Theorem minimal,valid,planar,bridgeless,plain,quasicubic,simple,tailCentral,areaKernel;
  Theorem cover,rimInside,closed,xIn,uIn,zIn,xLive,uLive,zLive;
  Theorem rootKernel,uKernel,zKernel,typed,path,unique,extendedKernel,faceAtEnd;
  Theorem cubic,distinct;
} OccurrenceChildGeometry;

static Symbol child_face(const OccurrenceChildGeometry *c,Symbol x){
  return term(require_map_face_orbit(c->v->s),c->v->source,x);
}

static Symbol child_edge(const OccurrenceChildGeometry *c,Symbol x){
  return term(c->v->at,c->edge,x);
}

static Symbol child_region(const OccurrenceChildGeometry *c,Symbol w){
  return term(require_map_disk_node_region(c->v->s),c->v->source,w);
}

static Symbol child_range(const OccurrenceChildGeometry *c,Symbol w){
  return splice_range(&c->lists,w);
}

static Theorem child_head_rim(const OccurrenceChildGeometry *c,Symbol x,Symbol p,Symbol g){
  Symbol one=set_singleton(x),tail=child_range(c,p);
  Theorem point=fol_rewrite_reverse(truth(g,eq_reflexive(x)),set_singleton_membership(x,x));
  Theorem there=fol_rewrite_reverse(logic_or_intro(point,set_in(x,tail),false),set_union2_membership(x,one,tail));
  return move_set(x,there,logic_eq_symmetry(splice_cons_range(&c->lists,x,p,g)));
}

static Theorem child_node_step(const OccurrenceChildGeometry *c,Symbol area,Symbol x,Theorem closed,Theorem member){
  return occurrence_closed_value(c->v->s,area,c->node,x,closed,member);
}

static Theorem child_kernel_live(const OccurrenceChildGeometry *c,Symbol x,Theorem kernel){
  const OccurrenceFaces *v=c->v;
  return occurrence_subset_member(v->kernel,v->old.darts,x,v->kernelSubset,kernel);
}

static Theorem child_edge_plain(const OccurrenceChildGeometry *c,Symbol x,Theorem live){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,op=require_map_plain(s),m=v->source;
  Theorem all=fol_rewrite(logic_weaken(g,c->plain),opened(op,m,m));
  return apply(fol_all_eliminate(all,x),live);
}

static Theorem child_cut_fields(const OccurrenceChildGeometry *c,Symbol w,Theorem simple,Theorem covered){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(simple)->x;
  Theorem input=bool_implications_conjoin(logic_weaken(g,c->valid),covered);
  return apply(fact(v->s,"map-disk-node-closed",pair(v->source,w),Y,g),input);
}

static OccurrenceChildGeometry occurrence_child_geometry(const OccurrenceFaces *v,Symbol x,Symbol p,
    Theorem minimal,Theorem simple,Theorem tailCentral,Theorem areaKernel){
  DefinitionState *s=v->s;
  Symbol m=v->source,r=p1(p0(X)),g=v->g,b=context.Bvar0,cons=require_list_cons(s),snoc=require_list_snoc(s);
  Symbol w=term(cons,x,p),node=unary(require_map_node(s),m),edge=unary(require_map_edge(s),m);
  Symbol u=term(v->at,node,x),z=term(v->at,node,u),t=term(v->at,edge,u);
  Symbol link=require_map_rlink(s),area=term(require_map_disk_node_region(s),m,w);
  Theorem emb=apply(fact(s,"embedding-occurs-patch",p0(X),p1(X),g),v->occurs);
  Theorem valid=apply(fact(s,"embedding-patch-valid",m,r,g),emb);
  Theorem props=apply(fact(s,"embedding-patch-geometry",m,r,g),emb);
  Theorem geo=fol_rewrite(props,opened(require_map_patch_geometry(s),m,r));
  Theorem a=logic_and_right(logic_and_right(geo)),plain=logic_and_left(a);
  Theorem quasi=logic_and_right(logic_and_right(logic_and_right(a)));
  Theorem coverage=logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),m,w)));
  Theorem closure=apply(fact(s,"map-disk-node-closed",pair(m,w),Y,g),bool_implications_conjoin(valid,coverage));
  Theorem group=logic_and_right(closure);
  OccurrenceChildGeometry c={.v=v,.x=x,.p=p,.w=w,.area=area,.node=node,.edge=edge,.u=u,.z=z,.t=t,
    .extended=term(snoc,p,t),.center=occurrence_central_set(v),.minimal=minimal,.valid=valid,.planar=logic_and_left(geo),
    .bridgeless=logic_and_left(logic_and_right(geo)),
    .plain=plain,.quasicubic=quasi,.simple=simple,.tailCentral=tailCentral,.areaKernel=areaKernel,.cover=coverage,
    .rimInside=logic_and_left(closure),.closed=logic_and_left(group),
    .lists={.v=v,.range=require_function_image(s),.norm=require_to_list(s),.cons=cons,.snoc=snoc,.link=link,
      .step=term(link,ctx_lift(m),b),.len=require_list_length(s),.last=require_list_last_or(s)}};
  c.rim=child_range(&c,w);
  c.xIn=occurrence_subset_member(c.rim,area,x,c.rimInside,child_head_rim(&c,x,p,g));
  c.uIn=child_node_step(&c,area,x,c.closed,c.xIn);
  c.zIn=child_node_step(&c,area,u,c.closed,c.uIn);
  Theorem input=bool_implications_conjoin(v->occurs,bool_implications_conjoin(simple,areaKernel));
  Theorem combined=apply(fact(s,"embedding-occurs-splice-data",X,pair(x,p),g),input);
  Theorem darts=logic_and_left(combined),tail=logic_and_right(combined),list=logic_and_right(tail);
  c.rootKernel=logic_and_left(darts);c.uKernel=logic_and_left(logic_and_right(darts));c.zKernel=logic_and_right(logic_and_right(darts));
  c.xLive=child_kernel_live(&c,x,c.rootKernel);c.uLive=child_kernel_live(&c,u,c.uKernel);c.zLive=child_kernel_live(&c,z,c.zKernel);
  c.typed=logic_and_left(list);c.path=logic_and_left(logic_and_right(list));
  c.unique=logic_and_left(logic_and_right(logic_and_right(list)));
  c.extendedKernel=logic_and_right(logic_and_right(logic_and_right(list)));c.faceAtEnd=logic_and_left(tail);
  OccurrenceNodes n={.faces=v,.ring=r,.node=node,.quasicubic=quasi};
  Theorem cubic=occurrence_node_triple(&n,x,c.rootKernel);
  c.cubic=logic_and_left(cubic);c.distinct=logic_and_left(logic_and_right(cubic));
  return c;
}

static Theorem child_spoke_class(const OccurrenceChildGeometry *c,Symbol previous,Symbol next,
    Theorem prevLive,Theorem nextLive,Theorem step){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(step)->x,b=context.Bvar0,m=v->source,spoke=require_map_spoke(s),e=child_edge(c,next);
  Theorem law=apply(fact(s,"map-spoke-inverse",m,previous,g),bool_implications_conjoin(logic_weaken(g,c->valid),prevLive));
  Theorem source=logic_and_right(logic_and_right(logic_and_right(law)));
  Theorem shifted=fol_object_congruence(logic_eq_symmetry(step),term(spoke,ctx_lift(m),b));
  FolFold raw;fol_unfold_begin(&raw,spoke);
  Theorem read=chain(chain(exact(g,proof_symm(opened(spoke,m,next))),shifted),source);
  read=fol_align_conclusion(read,eq_value(term(v->at,v->old.face,e),previous));
  fol_fold_end(&raw);
  Theorem eLive=occurrence_field_live(&v->old,0,next,nextLive);
  Theorem inside=occurrence_face_step(&v->old,e,eLive);
  Theorem same=fol_object_congruence(read,term(v->old.orbit,ctx_lift(v->old.space),b));
  return chain(chain(chain(exact(g,occurrence_face_view(&v->old,e)),inside),same),
    exact(g,proof_symm(occurrence_face_view(&v->old,previous))));
}

static Theorem child_bad_off_rim(const OccurrenceChildGeometry *c,Symbol head,Symbol tail,Symbol bad,
    Theorem tailCentral,Theorem different,Theorem noncentral){
  Symbol g=get_thm(noncentral)->x,word=term(c->lists.cons,head,tail),rim=child_range(c,word),test=set_in(bad,rim);
  Symbol h=both(g,test),single=set_singleton(head),range=child_range(c,tail);
  Theorem unioned=move_set(bad,logic_and_right(logic_assume(h)),splice_cons_range(&c->lists,head,tail,h));
  Theorem cases=fol_rewrite(unioned,set_union2_membership(bad,single,range));
  ThmBody options=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(h,options.x),b=both(h,options.y);
  Theorem headEq=fol_rewrite(logic_and_right(logic_assume(a)),set_singleton_membership(bad,head));
  Theorem unlike=fol_align_conclusion(logic_weaken(a,different),neg(get_thm(headEq)->y));
  Theorem first=logic_contradiction(headEq,unlike,boolean.False);
  Theorem central=occurrence_subset_member(range,c->center,bad,tailCentral,logic_and_right(logic_assume(b)));
  Theorem absent=fol_align_conclusion(logic_weaken(b,noncentral),neg(get_thm(central)->y));
  Theorem second=logic_contradiction(central,absent,boolean.False);
  Theorem impossible=logic_curry(logic_or_cases(cases,first,second));
  return fol_rewrite(impossible,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem child_cut_edge(const OccurrenceChildGeometry *c,Symbol w,Symbol x,Theorem simple,
    Theorem live,Theorem inside,Theorem off){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(inside)->x,m=v->source;
  Theorem geo=bool_implications_conjoin(logic_weaken(g,c->valid),bool_implications_conjoin(logic_weaken(g,c->planar),
    bool_implications_conjoin(logic_weaken(g,c->plain),logic_weaken(g,simple))));
  Theorem data=bool_implications_conjoin(geo,logic_weaken(g,live));
  Theorem law=apply(fact(s,"map-snip-edge-region",pair(m,w),x,g),data);
  Theorem cases=rewrite(inside,law);
  ThmBody split=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(g,split.x),b=both(g,split.y);
  Theorem at=logic_and_right(logic_assume(a));
  Theorem none=fol_align_conclusion(logic_weaken(a,off),neg(get_thm(at)->y));
  Theorem conflict=logic_contradiction(at,none,split.y);
  return logic_or_cases(cases,conflict,logic_and_right(logic_assume(b)));
}

static Theorem child_head_excluded(const OccurrenceChildGeometry *c,Symbol head,Symbol tail,Symbol mate,
    unsigned depth,Theorem simple,Theorem tailCentral,Theorem mateLive,Theorem mateBad){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(simple)->x,m=v->source,word=term(c->lists.cons,head,tail);
  Symbol area=child_region(c,word),rim=child_range(c,word),test=set_in(c->x,area),h=both(g,test);
  Theorem packed=fol_rewrite(simple,opened(require_map_simple_rlink_ring(s),m,word));
  Theorem closed=logic_and_left(logic_and_right(child_cut_fields(c,word,simple,logic_and_left(packed))));
  Theorem first=child_node_step(c,area,c->x,closed,logic_and_right(logic_assume(h)));
  Theorem inside=depth==1?first:child_node_step(c,area,c->u,closed,first);
  Theorem plain=child_edge_plain(c,mate,mateLive);
  Symbol differs=neg(eq_value(mate,head));
  Theorem swap=proof_diagonal_congruence(boolean.Not,eq_symmetric_values(child_edge(c,mate),mate));
  Theorem distinct=fol_align_conclusion(fol_rewrite(logic_and_right(plain),swap),differs);
  Theorem offMate=child_bad_off_rim(c,head,tail,mate,tailCentral,distinct,mateBad);
  Theorem atEdge=child_cut_edge(c,word,mate,simple,mateLive,inside,offMate);
  Theorem on=child_head_rim(c,head,tail,h);
  Theorem bad=logic_contradiction(on,fol_align_conclusion(logic_and_right(atEdge),neg(set_in(head,rim))),boolean.False);
  return fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem child_central_edge(const OccurrenceChildGeometry *c,Symbol x,Theorem live){
  const OccurrenceFaces *v=c->v;Symbol g=get_thm(live)->x;
  Theorem data=bool_implications_conjoin(logic_weaken(g,v->occurs),bool_implications_conjoin(logic_weaken(g,c->minimal),live));
  return apply(fact(v->s,"embedding-occurs-central-edge",X,x,g),data);
}

static Theorem child_snoc_range(const OccurrenceChildGeometry *c,Symbol p,Symbol x,Symbol g){
  Symbol b=context.Bvar0,w=term(c->lists.snoc,p,x);
  Theorem typed=splice_list(&c->lists,"list-snoc-valid",p,x,g);
  Theorem fixed=apply(splice_list(&c->lists,"to-list-identity",w,Y,g),typed);
  Theorem move=fol_object_congruence(fixed,unary(c->lists.range,b));
  return chain(move,splice_list(&c->lists,"list-snoc-image",p,x,g));
}

static Theorem child_snoc_cover(const OccurrenceChildGeometry *c,Symbol p,Symbol x,Symbol set,
    Theorem prefix,Theorem terminal){
  Symbol g=get_thm(prefix)->x,b=context.Bvar0,one=set_singleton(x);
  Theorem member=apply(truth(g,set_singleton_subset_member(x,set)),terminal);
  Theorem both=apply(truth(g,set_union_subset(child_range(c,p),one,set)),bool_implications_conjoin(prefix,member));
  return rewrite(both,fol_object_congruence(logic_eq_symmetry(child_snoc_range(c,p,x,g)),set_subset(b,ctx_lift(set))));
}

static Theorem child_original_in_extended(const OccurrenceChildGeometry *c,Symbol g){
  Symbol b=context.Bvar0,p=child_range(c,c->p);
  Theorem inclusion=truth(g,set_union_inclusion(p,set_singleton(c->t),false));
  Theorem displayed=fol_object_congruence(logic_eq_symmetry(child_snoc_range(c,c->p,c->t,g)),set_subset(ctx_lift(p),b));
  return rewrite(inclusion,displayed);
}

static Theorem child_tail_in_parent(const OccurrenceChildGeometry *c,Symbol g){
  Symbol b=context.Bvar0,p=child_range(c,c->p);
  Theorem old=truth(g,set_union_inclusion(set_singleton(c->x),p,true));
  Theorem same=fol_object_congruence(logic_eq_symmetry(splice_cons_range(&c->lists,c->x,c->p,g)),set_subset(ctx_lift(p),b));
  Theorem within=rewrite(old,same);
  return occurrence_subset_chain(p,c->rim,c->area,within,c->rimInside);
}

static Theorem child_retarget_path(const OccurrenceChildGeometry *c,Symbol start,Theorem live,Theorem same){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(live)->x,b=context.Bvar0,m=v->source,p=c->extended,old=c->x;
  Symbol mapPath=require_map_rlink_path(s),linear=require_list_path(s),cons=c->lists.cons,range=c->lists.range;
  Theorem tail=occurrence_subset_chain(child_range(c,p),v->kernel,v->old.darts,logic_weaken(g,c->extendedKernel),v->kernelSubset);
  Theorem head=apply(truth(g,set_singleton_subset_member(old,v->old.darts)),logic_weaken(g,c->xLive));
  Theorem joined=apply(truth(g,set_union_subset(set_singleton(old),child_range(c,p),v->old.darts)),bool_implications_conjoin(head,tail));
  Theorem split=exact(g,list_cons_image(s,old,unary(c->lists.norm,p)));
  Theorem normal=splice_list(&c->lists,"to-list-idempotent",p,Y,g);
  Theorem moved=fol_object_congruence(normal,set_union2(ctx_lift(set_singleton(old)),unary(range,b)));
  Theorem contents=chain(split,moved);
  Theorem cover=rewrite(joined,fol_object_congruence(logic_eq_symmetry(contents),set_subset(b,ctx_lift(v->old.darts))));
  Theorem fixed=apply(splice_list(&c->lists,"to-list-identity",p,Y,g),logic_weaken(g,c->typed));
  Symbol body=ctx_comp(c->lists.step,ctx_keep(context.Tail));
  Symbol shape=term(linear,term(cons,ctx_lift(old),b),body);
  Theorem path=rewrite(logic_weaken(g,c->path),fol_object_congruence(logic_eq_symmetry(fixed),shape));
  Theorem eq=fact(s,"map-rlink-path-linear",m,pair(old,p),g);
  Theorem map=rewrite(bool_implications_conjoin(cover,path),logic_eq_symmetry(eq));
  map=fol_align_conclusion(map,term(mapPath,m,pair(old,p)));
  Theorem data=bool_implications_conjoin(live,bool_implications_conjoin(map,same));
  Theorem new=apply(fact(s,"map-rlink-path-retarget-start",pair(m,pair(old,start)),p,g),data);
  return occurrence_short_path_view(v,start,p,logic_weaken(g,c->typed),new);
}

static Theorem child_head_measure(const OccurrenceChildGeometry *c,Symbol area,Theorem subset,Theorem excludes){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(subset)->x,card=require_nat_cardinality(s),x=c->x,test=eq_value(area,c->area),h=both(g,test);
  Theorem known=move_set(x,logic_weaken(h,c->xIn),logic_eq_symmetry(logic_and_right(logic_assume(h))));
  Theorem absent=fol_align_conclusion(logic_weaken(h,excludes),neg(get_thm(known)->y));
  Theorem diff=logic_contradiction(known,absent,boolean.False);
  Theorem proper=fol_rewrite(logic_curry(diff),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem parentBound=occurrence_subset_chain(c->area,v->kernel,v->old.darts,logic_weaken(g,c->areaKernel),v->kernelSubset);
  Theorem finite=apply(truth(g,cardinal_truth(s,"finite-subset",c->area,v->old.darts)),
    bool_implications_conjoin(logic_weaken(g,v->old.finite),parentBound));
  Theorem smaller=apply(truth(g,cardinal_truth(s,"finite-subset",area,c->area)),bool_implications_conjoin(finite,subset));
  Theorem strict=apply(truth(g,cardinal_truth(s,"finite-proper-subset-cardinality",area,c->area)),
    bool_implications_conjoin(finite,bool_implications_conjoin(subset,proper)));
  Theorem a=apply(truth(g,cardinal_truth(s,"finite-cardinality",area,Y)),smaller);
  Theorem b=apply(truth(g,cardinal_truth(s,"finite-cardinality",c->area,Y)),finite);
  Theorem eq=logic_eq_congruence(sets.In,logic_eq_symmetry(a),logic_eq_symmetry(b));
  return fol_align_conclusion(rewrite(strict,eq),set_in(unary(card,area),unary(card,c->area)));
}
