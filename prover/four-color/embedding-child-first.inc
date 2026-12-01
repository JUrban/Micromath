typedef struct {
  ChildContact cut;
  Theorem bridge,paths,unique,apart,prefixInside,prefixCentral;
  Theorem live,inside,bad,pTyped,pFresh;
} FirstChildWalk;

static Theorem child_apart_restrict(Symbol a,Symbol b,Symbol sub,Theorem apart,Theorem subset){
  Symbol g=get_thm(subset)->x;
  return apply(truth(g,set_disjoint_subset(a,b,sub)),bool_implications_conjoin(logic_weaken(g,apart),subset));
}

static Theorem child_union_apart(Symbol a,Symbol b,Symbol other,Theorem first,Theorem second){
  Symbol g=get_thm(first)->x;
  return apply(truth(g,set_disjoint_union(a,b,other)),bool_implications_conjoin(first,second));
}

static Theorem child_first_prefix_apart(const OccurrenceChildGeometry *c,Symbol pre,Theorem first){
  Symbol g=get_thm(first)->x,z=context.Bvar0,A=child_classes(c,pre),B=child_classes(c,c->extended);
  Theorem rule=set_disjoint_definition(A,B);
  Symbol all=get_thm(rule)->f,value=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(value,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(both(g,row.x),set_in(value,B));
  Theorem in=move_set(value,logic_extract(h,row.x),child_class_image(c,pre,h));
  Theorem exists=fol_rewrite(in,set_image_membership(value,child_range(c,pre),child_class_body(c)));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem at=fol_exists_eliminate(exists);
  Theorem same=chain(logic_and_right(at),exact(h,fol_value(x,child_class_body(c))));
  Theorem reached=rewrite(logic_and_right(logic_assume(h)),logic_eq_argument(sets.In,same,B,false));
  Symbol predicate=set_in(child_class_body(c),ctx_lift(B));
  Symbol test=quant_exists_and(set_in(z,ctx_lift(child_range(c,pre))),predicate);
  Theorem hit=fol_exists_intro(test,x,bool_implications_conjoin(logic_and_left(at),reached));
  Theorem deny=fol_align_conclusion(logic_weaken(h,first),neg(test));
  Theorem wrong=logic_contradiction(hit,deny,boolean.False);
  Symbol member=set_in(value,B);
  Theorem off=fol_rewrite(logic_curry(wrong),boolean_equation(term(boolean.Impl,member,boolean.False),neg(member),1,&member));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(off,row.y))),rule);
}

static Theorem child_first_parent_classes(const OccurrenceChildGeometry *c,Symbol g){
  Symbol b=context.Bvar0,A=child_classes(c,c->p),B=child_classes(c,c->extended);
  Symbol f=child_face(c,c->x),one=set_singleton(f);
  Theorem endpoint=child_class_member(c,c->extended,c->t,child_append_terminal(c,c->p,c->t,g));
  Theorem moved=rewrite(endpoint,logic_eq_argument(sets.In,logic_weaken(g,c->faceAtEnd),B,false));
  Theorem head=apply(truth(g,set_singleton_subset_member(f,B)),moved);
  Theorem tail=child_classes_subset(c,c->p,c->extended,child_original_in_extended(c,g));
  Theorem both=apply(truth(g,set_union_subset(one,A,B)),bool_implications_conjoin(head,tail));
  return rewrite(both,fol_object_congruence(logic_eq_symmetry(child_classes_of_cons(c,c->x,c->p,g)),set_subset(b,ctx_lift(B))));
}

static Theorem child_first_central_projection(const OccurrenceChildGeometry *c,Symbol source,Theorem subset){
  Symbol g=get_thm(subset)->x,meet=set_intersect2(c->v->kernel,c->center),x=set_subset_witness(source,c->center);
  Symbol h=both(g,set_in(x,source));
  Theorem inside=occurrence_subset_member(source,meet,x,subset,logic_and_right(logic_assume(h)));
  Theorem parts=fol_rewrite(inside,set_intersection_membership(x,c->v->kernel,c->center));
  return set_subset_intro(source,c->center,logic_curry(logic_and_right(parts)));
}

static FirstChildWalk child_first_walk(const OccurrenceChildGeometry *c,Theorem uBad,Theorem pTyped){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(uBad)->x,z=context.Bvar0,m=v->source,t=c->t;
  Theorem uOff=child_bad_off_rim(c,c->x,c->p,c->u,c->tailCentral,logic_and_left(c->distinct),uBad);
  Theorem side=child_cut_edge(c,c->w,c->u,c->simple,c->uLive,c->uIn,uOff);
  Theorem tIn=logic_and_left(side),tOff=logic_and_right(side);
  Theorem tLive=occurrence_field_live(&v->old,0,c->u,c->uLive);
  Theorem tKernel=occurrence_subset_member(c->area,v->kernel,t,c->areaKernel,tIn);
  Theorem involution=logic_and_left(child_edge_plain(c,c->u,c->uLive));
  Theorem mate=rewrite(c->uKernel,logic_eq_argument(sets.In,logic_eq_symmetry(involution),v->kernel,false));
  OccurrenceShortWalk walk=occurrence_short_central_return(v,t,tKernel,mate);
  Symbol end=term(c->lists.last,walk.tail,boolean.False),B=child_classes(c,c->extended);
  Theorem active=set_member_nonempty(unary(c->lists.len,walk.tail),boolean.False,walk.active);
  Theorem finish=apply(child_list_rule(c,"list-last-or-member",walk.tail,boolean.False,g),active);
  Theorem included=child_class_member(c,c->extended,t,child_append_terminal(c,c->p,t,g));
  Theorem found=rewrite(included,logic_eq_argument(sets.In,logic_eq_symmetry(walk.end),B,false));
  Symbol test=set_in(child_class_body(c),ctx_lift(B));
  Symbol hit=quant_exists_and(set_in(z,ctx_lift(walk.range)),test);
  Theorem witness=fol_exists_intro(hit,end,bool_implications_conjoin(finish,found));
  ChildContact cut=child_contact_split(c,walk.tail,test,walk.typed,witness);
  Symbol pre=cut.prefix,rest=term(c->lists.cons,cut.hit,cut.suffix),preRange=child_range(c,pre);
  Theorem decomposition=child_split_word(c,walk.tail,cut,walk.typed);
  Theorem paths=child_split_paths(c,t,pre,rest,walk.path,decomposition);
  Theorem toHit=child_join_rlink(c,t,pre,cut.hit,cut.suffix,logic_and_right(logic_and_right(paths)));
  Theorem unique=logic_and_left(child_class_injective_parts(c,walk.tail,pre,rest,decomposition,walk.unique));
  Theorem apart=child_first_prefix_apart(c,pre,cut.first);
  Theorem preWalk=child_concat_include(c,walk.tail,pre,rest,decomposition,false);
  Symbol allowed=set_intersect2(v->kernel,c->center);
  Theorem bound=occurrence_subset_chain(preRange,walk.range,allowed,preWalk,walk.support);
  Theorem central=child_first_central_projection(c,preRange,bound);
  Theorem preApart=child_apart_restrict(child_classes(c,pre),B,child_classes(c,c->w),apart,child_first_parent_classes(c,g));
  Theorem prefixPath=logic_and_left(paths);
  Theorem inside=child_apply_arc(c,c->w,t,pre,t,c->simple,prefixPath,preApart,tOff,child_head_rim(c,t,pre,g),tIn,false);
  Theorem preInside=occurrence_subset_chain(preRange,child_range(c,term(c->lists.cons,t,pre)),c->area,child_append_cover(c,t,pre,g),inside);
  Theorem edge=child_central_edge(c,c->u,c->uLive);
  Theorem bad=rewrite(uBad,fol_object_congruence(logic_eq_symmetry(edge),neg(z)));
  Theorem ring=apply(fact(s,"map-rlink-ring-list-cycle",m,c->w,g),c->simple);
  Theorem fields=child_classes_cons_parts(c,c->x,c->p,logic_and_left(logic_and_right(ring)));
  Theorem newFresh=rewrite(logic_and_right(fields),fol_object_congruence(logic_eq_symmetry(c->faceAtEnd),
    neg(set_in(z,ctx_lift(child_classes(c,c->p))))));
  return (FirstChildWalk){.cut=cut,.bridge=toHit,.paths=prefixPath,.unique=unique,.apart=apart,
    .prefixInside=preInside,.prefixCentral=central,.live=tLive,.inside=tIn,.bad=bad,.pTyped=pTyped,.pFresh=newFresh};
}

static Theorem child_first_omitted(const OccurrenceChildGeometry *c,Symbol all,Symbol oldPrefix,Symbol retained,
    Symbol child,Theorem outside,Theorem split,Theorem retainedIn){
  Symbol g=get_thm(outside)->x,y=fol_witness(all,false),oldHead=c->x;
  Symbol omitted=child_range(c,term(c->lists.cons,oldHead,oldPrefix)),area=child_region(c,child);
  ThmBody row=view(get_thm(fol_evaluate(y,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem data=logic_and_right(logic_assume(h)),on=logic_and_left(data),off=logic_and_right(data);
  if(!split){
    Theorem none=child_distinct_classes(omitted,area,outside,on);
    return fol_all_intro(all,logic_curry(fol_align_conclusion(none,row.y)));
  }
  Symbol first=child_range(c,oldPrefix),rest=child_range(c,retained),one=set_singleton(oldHead),b=context.Bvar0,p=child_range(c,c->p);
  Theorem old=move_set(y,on,splice_cons_range(&c->lists,oldHead,c->p,h));
  Theorem cases=fol_rewrite(old,set_union2_membership(y,one,p));
  ThmBody sides=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(h,sides.x),d=both(h,sides.y);
  Theorem root=fol_rewrite_reverse(logic_or_intro(logic_and_right(logic_assume(a)),set_in(y,first),false),
    set_union2_membership(y,one,first));
  root=move_set(y,root,logic_eq_symmetry(splice_cons_range(&c->lists,oldHead,oldPrefix,a)));
  Theorem firstCase=child_distinct_classes(omitted,area,outside,root);
  Theorem separated=chain(fol_object_congruence(logic_weaken(d,split),unary(c->lists.range,unary(c->lists.norm,b))),
    child_concat_range(c,oldPrefix,retained,d));
  Theorem tail=move_set(y,logic_and_right(logic_assume(d)),separated);
  Theorem choices=fol_rewrite(tail,set_union2_membership(y,first,rest));
  ThmBody arms=view(get_thm(choices)->y,boolean.Or);
  Symbol e=both(d,arms.x),f=both(d,arms.y);
  Theorem listed=occurrence_subset_member(first,omitted,y,child_append_cover(c,oldHead,oldPrefix,e),logic_and_right(logic_assume(e)));
  Theorem excluded=child_distinct_classes(omitted,area,outside,listed);
  Theorem in=occurrence_subset_member(rest,child_range(c,child),y,retainedIn,logic_and_right(logic_assume(f)));
  Theorem kept=logic_contradiction(in,fol_align_conclusion(logic_weaken(f,off),neg(get_thm(in)->y)),row.y);
  Theorem second=logic_or_cases(choices,fol_align_conclusion(excluded,row.y),kept);
  Theorem result=logic_or_cases(cases,fol_align_conclusion(firstCase,row.y),second);
  return fol_all_intro(all,logic_curry(result));
}

static Theorem child_first_fresh(const OccurrenceChildGeometry *c,Theorem freshInPrefix,
    Theorem freshInSuffix,Symbol pre,Symbol suffix){
  Symbol g=get_thm(freshInPrefix)->x,b=context.Bvar0,head=child_face(c,c->t);
  Symbol p=child_classes(c,pre),q=child_classes(c,suffix);
  Theorem shape=set_union2_membership(head,p,q);
  Symbol a=set_in(head,p),d=set_in(head,q),atoms[]={a,d};
  Theorem empty=fol_rewrite(bool_implications_conjoin(freshInPrefix,freshInSuffix),
    boolean_equation(both(neg(a),neg(d)),neg(term(boolean.Or,a,d)),2,atoms));
  Theorem away=fol_rewrite_reverse(empty,proof_diagonal_congruence(boolean.Not,shape));
  Theorem ranges=child_classes_of_concat(c,pre,suffix,g);
  return rewrite(away,fol_object_congruence(logic_eq_symmetry(ranges),neg(set_in(ctx_lift(head),b))));
}

static Theorem child_first_off_from_disk(const OccurrenceChildGeometry *c,Symbol word,Theorem simple,Theorem outside){
  const OccurrenceFaces *v=c->v;
  Symbol g=get_thm(simple)->x,x=c->x,rim=child_range(c,word),area=child_region(c,word),test=set_in(x,rim),h=both(g,test);
  Theorem valid=logic_and_left(fol_rewrite(simple,opened(require_map_simple_rlink_ring(v->s),v->source,word)));
  Theorem contained=logic_and_left(child_cut_fields(c,word,simple,valid));
  Theorem in=occurrence_subset_member(rim,area,x,contained,logic_and_right(logic_assume(h)));
  Theorem failed=logic_contradiction(in,fol_align_conclusion(logic_weaken(h,outside),neg(get_thm(in)->y)),boolean.False);
  return fol_rewrite(logic_curry(failed),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem child_first_finish(const OccurrenceChildGeometry *c,Symbol goal,Symbol tail,Theorem uBad,
    Theorem tailTyped,Theorem path,Theorem unique,Theorem fresh,Theorem closing,Theorem central,Theorem inside,
    Symbol oldPrefix,Symbol retained,Theorem omittedPath,Theorem apart,Theorem oldSplit,Theorem retainedIn,
    Theorem headLive,Theorem headInside,Theorem headBad){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(path)->x,m=v->source,head=c->t,word=term(c->lists.cons,head,tail),area=child_region(c,word);
  Symbol tailR=child_range(c,tail);
  Theorem kernel=occurrence_subset_chain(tailR,c->area,v->kernel,inside,c->areaKernel);
  Theorem carrier=occurrence_subset_chain(tailR,v->kernel,v->old.darts,kernel,v->kernelSubset);
  Theorem data=bool_implications_conjoin(headLive,bool_implications_conjoin(carrier,bool_implications_conjoin(path,
    bool_implications_conjoin(unique,bool_implications_conjoin(fresh,closing)))));
  Theorem simple=apply(fact(s,"map-rlink-cycle-from-tail",pair(m,head),tail,g),data);
  Theorem excluded=child_head_excluded(c,head,tail,c->u,1,simple,central,c->uLive,uBad);
  Theorem headOff=child_first_off_from_disk(c,word,simple,excluded);
  Theorem outside=child_apply_arc(c,word,c->x,oldPrefix,c->x,simple,omittedPath,apart,headOff,
    child_head_rim(c,c->x,oldPrefix,g),excluded,true);
  Theorem nesting=fact(s,"map-disk-node-nesting",pair(m,pair(c->w,word)),Y,g);
  ThmBody rule=view(view(get_thm(nesting)->y,boolean.Impl).x,boolean.And),n=view(rule.y,boolean.And);
  Symbol all=view(n.y,boolean.And).y;
  Theorem omitted=child_first_omitted(c,all,oldPrefix,retained,word,outside,oldSplit,retainedIn);
  Theorem rim=child_head_extend_cover(c,head,tail,c->area,inside,headInside);
  Theorem subset=apply(nesting,bool_implications_conjoin(logic_weaken(g,c->valid),bool_implications_conjoin(logic_weaken(g,c->cover),
    bool_implications_conjoin(rim,omitted))));
  Theorem domain=occurrence_subset_chain(area,c->area,v->kernel,subset,c->areaKernel);
  Theorem smaller=child_head_measure(c,area,subset,excluded);
  Theorem result=bool_implications_conjoin(tailTyped,bool_implications_conjoin(simple,bool_implications_conjoin(headBad,
    bool_implications_conjoin(central,bool_implications_conjoin(domain,smaller)))));
  return fol_exists_intro(goal,pair(head,tail),result);
}

static Theorem child_first_subset_absent(Symbol x,Symbol a,Symbol b,Theorem subset,Theorem absent){
  Symbol g=get_thm(subset)->x,test=set_in(x,a),h=both(g,test);
  Theorem there=occurrence_subset_member(a,b,x,subset,logic_and_right(logic_assume(h)));
  Theorem none=fol_align_conclusion(logic_weaken(h,absent),neg(get_thm(there)->y));
  Theorem result=logic_contradiction(there,none,boolean.False);
  return fol_rewrite(logic_curry(result),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem child_first_omitted_classes(const OccurrenceChildGeometry *c,FirstChildWalk walk,
    Symbol oldPre,Symbol suffix,Theorem oldIncluded,Theorem oldApart){
  Symbol g=get_thm(oldIncluded)->x,b=context.Bvar0,pre=walk.cut.prefix,t=c->t;
  Symbol A=child_classes(c,oldPre),P=child_classes(c,c->p),B=child_classes(c,c->extended);
  Symbol U=child_classes(c,pre),one=set_singleton(child_face(c,t));
  Theorem oldExtended=occurrence_subset_chain(A,P,B,oldIncluded,
    child_classes_subset(c,c->p,c->extended,child_original_in_extended(c,g)));
  Theorem apart=child_apart_restrict(U,B,A,walk.apart,oldExtended);
  Theorem fresh=child_first_subset_absent(child_face(c,t),A,P,oldIncluded,walk.pFresh);
  Theorem noHead=child_no_singleton(child_face(c,t),A,fresh);
  Symbol tail=pre;
  if(oldApart){
    Symbol R=child_classes(c,suffix);
    Theorem reverse=fol_rewrite(oldApart,set_disjoint_symmetric(A,R));
    Theorem both=child_union_apart(U,R,A,apart,reverse);
    Theorem shape=child_classes_of_concat(c,pre,suffix,g);
    apart=rewrite(both,fol_object_congruence(logic_eq_symmetry(shape),term(sets.Disjoint,b,ctx_lift(A))));
    tail=term(require_list_concat(c->v->s),pre,suffix);
  }
  Theorem joined=child_union_apart(one,child_classes(c,tail),A,noHead,apart);
  Theorem shape=child_classes_of_cons(c,t,tail,g);
  Theorem result=rewrite(joined,fol_object_congruence(logic_eq_symmetry(shape),term(sets.Disjoint,b,ctx_lift(A))));
  return fol_rewrite(result,set_disjoint_symmetric(child_classes(c,term(c->lists.cons,t,tail)),A));
}

static Theorem child_first_snoc_path(const OccurrenceChildGeometry *c,Symbol x,Symbol p,Theorem path){
  Symbol g=get_thm(path)->x,base=term(c->lists.cons,x,p);
  Theorem eq=splice_list(&c->lists,"list-snoc-cons",pair(x,p),c->t,g);
  Theorem moved=child_list_relation(c,path,logic_eq_symmetry(eq));
  return apply(child_list_rule(c,"list-path-snoc-split",pair(base,c->t),c->lists.step,g),moved);
}

static Theorem child_first_retarget(const OccurrenceChildGeometry *c,FirstChildWalk walk,Symbol to,
    Theorem live,Theorem matching){
  const OccurrenceFaces *v=c->v;Symbol g=get_thm(matching)->x;
  Symbol last=term(c->lists.last,walk.cut.prefix,c->t);
  Theorem data=bool_implications_conjoin(logic_weaken(g,walk.bridge),bool_implications_conjoin(live,matching));
  return apply(fact(v->s,"map-rlink-retarget-end",pair(v->source,last),pair(walk.cut.hit,to),g),data);
}

static Theorem child_first_forward_join(const OccurrenceChildGeometry *c,FirstChildWalk walk,Symbol y,Symbol suffix,
    Theorem restPath,Theorem bridge){
  const OccurrenceFaces *v=c->v;Symbol g=get_thm(bridge)->x,z=boolean.False,b=context.Bvar0;
  Symbol pre=walk.cut.prefix,l=term(c->lists.cons,c->t,pre),r=term(c->lists.cons,y,suffix);
  Theorem law=child_list_rule(c,"list-concat-path",pair(l,r),c->lists.step,g);
  ThmBody entry=view(view(get_thm(law)->y,boolean.Impl).x,boolean.And);
  ThmBody row=view(view(entry.y,boolean.And).y,boolean.Impl);
  Symbol h=both(g,row.x);
  Symbol lEnd=term(c->lists.last,l,z),rStart=term(v->at,unary(c->lists.norm,r),z),args=pair(lEnd,rStart);
  Theorem parts=logic_eq_congruence(boolean.Pair,splice_list(&c->lists,"list-last-or-cons",pair(c->t,pre),z,h),
    child_cons_first_value(c,y,suffix,h));
  Theorem same=fol_object_congruence(logic_eq_symmetry(parts),term(c->lists.link,ctx_lift(v->source),b));
  Theorem at=rewrite(logic_weaken(h,bridge),same);
  Theorem round=ite_round_definition(ctx_let(args,c->lists.step)),eval=fol_evaluate(args,c->lists.step);
  Theorem view=proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(eval)->out)),eval);
  Theorem direct=fol_match(get_thm(at)->y,row.y);
  Theorem joins=direct?fol_rewrite(at,direct):fol_rewrite_reverse(at,view);
  Theorem data=bool_implications_conjoin(logic_weaken(g,walk.paths),bool_implications_conjoin(restPath,logic_curry(fol_align_conclusion(joins,row.y))));
  Theorem path=apply(law,data);
  Theorem assoc=splice_list(&c->lists,"list-cons-concat",pair(c->t,pre),r,g);
  return child_list_relation(c,path,assoc);
}

static Theorem child_first_parent_contact(const OccurrenceChildGeometry *c,FirstChildWalk walk,Theorem different){
  Symbol g=get_thm(different)->x,b=context.Bvar0,f=child_face(c,walk.cut.hit),target=child_face(c,c->t);
  Symbol p=child_range(c,c->p),one=set_singleton(c->t),C=child_classes(c,c->extended);
  Theorem member=fol_align_conclusion(logic_weaken(g,walk.cut.same),set_in(f,C));
  Theorem exists=child_find_face(c,c->extended,f,member);
  Symbol y=fol_witness(get_thm(exists)->y,true),goal=child_word_hit(c,c->p,f);
  Theorem data=fol_exists_eliminate(exists),same=logic_and_right(data);
  Theorem cases=fol_rewrite(move_set(y,logic_and_left(data),child_snoc_range(c,c->p,c->t,g)),set_union2_membership(y,p,one));
  ThmBody sides=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(g,sides.x),d=both(g,sides.y);
  Theorem here=fol_exists_intro(goal,y,bool_implications_conjoin(logic_and_right(logic_assume(a)),logic_weaken(a,same)));
  Theorem terminal=fol_rewrite(logic_and_right(logic_assume(d)),set_singleton_membership(y,c->t));
  Theorem yFace=fol_object_congruence(terminal,term(require_map_face_orbit(c->v->s),ctx_lift(c->v->source),b));
  Theorem contrary=chain(logic_eq_symmetry(logic_weaken(d,same)),yFace);
  contrary=fol_align_conclusion(contrary,eq_value(f,target));
  Theorem impossible=logic_contradiction(contrary,logic_weaken(d,different),goal);
  return logic_or_cases(cases,here,impossible);
}

static Theorem child_first_concat_bound(const OccurrenceChildGeometry *c,Symbol p,Symbol q,Symbol a,
    Theorem first,Theorem second){
  Symbol g=get_thm(first)->x,b=context.Bvar0;
  Theorem unioned=apply(truth(g,set_union_subset(child_range(c,p),child_range(c,q),a)),
    bool_implications_conjoin(first,second));
  return rewrite(unioned,fol_object_congruence(logic_eq_symmetry(child_concat_range(c,p,q,g)),set_subset(b,ctx_lift(a))));
}

static Theorem child_first_prefix_fresh(const OccurrenceChildGeometry *c,FirstChildWalk walk,Symbol g){
  Symbol t=c->t,p=walk.cut.prefix;
  Theorem endpoint=child_class_member(c,c->extended,t,child_append_terminal(c,c->p,t,g));
  Theorem away=fol_rewrite(logic_weaken(g,walk.apart),set_disjoint_symmetric(child_classes(c,p),child_classes(c,c->extended)));
  return child_distinct_classes(child_classes(c,c->extended),child_classes(c,p),away,endpoint);
}

static Theorem child_first_terminal(const OccurrenceChildGeometry *c,FirstChildWalk walk,Symbol goal,
    Theorem uBad,Theorem matching){
  Symbol g=get_thm(matching)->x,pre=walk.cut.prefix;
  Theorem closing=child_first_retarget(c,walk,c->t,logic_weaken(g,walk.live),matching);
  Theorem parentPath=child_first_snoc_path(c,c->x,c->p,logic_weaken(g,c->path));
  Theorem oldClasses=truth(g,set_subset_reflexive(child_classes(c,c->p)));
  Theorem apart=child_first_omitted_classes(c,walk,c->p,0,oldClasses,0);
  return child_first_finish(c,goal,pre,logic_weaken(g,uBad),logic_weaken(g,walk.cut.prefixTyped),logic_weaken(g,walk.paths),
    logic_weaken(g,walk.unique),child_first_prefix_fresh(c,walk,g),closing,logic_weaken(g,walk.prefixCentral),
    logic_weaken(g,walk.prefixInside),c->p,0,logic_and_left(parentPath),apart,0,0,
    logic_weaken(g,walk.live),logic_weaken(g,walk.inside),logic_weaken(g,walk.bad));
}

static Theorem child_first_new_last(const OccurrenceChildGeometry *c,Symbol pre,Symbol y,Symbol r,Theorem tailLink){
  Symbol g=get_thm(tailLink)->x,z=boolean.False,b=context.Bvar0,t=c->t,suffix=term(c->lists.cons,y,r);
  Theorem active=child_cons_active(c,y,r,g),bridge=apply(tailLink,active);
  Symbol last=term(c->lists.last,suffix,z),args=pair(last,t);
  Symbol link=term(c->lists.link,c->v->source,args);
  Theorem expanded=fol_match(get_thm(bridge)->y,link);
  if(expanded)bridge=fol_rewrite(bridge,expanded);
  else{
    Theorem round=ite_round_definition(ctx_let(args,c->lists.step)),eval=fol_evaluate(args,c->lists.step);
    Theorem shape=proof_trans(proof_trans(round,fol_equal(get_thm(round)->f,get_thm(eval)->out)),eval);
    bridge=fol_rewrite(bridge,shape);
  }
  Theorem from=apply(child_list_rule(c,"list-concat-right-last",pair(pre,suffix),t,g),active);
  Theorem fallback=apply(child_list_rule(c,"list-last-or-fallback",suffix,pair(t,z),g),active);
  Theorem change=fol_object_congruence(logic_eq_symmetry(chain(from,fallback)),term(c->lists.link,ctx_lift(c->v->source),pair(b,ctx_lift(t))));
  return rewrite(bridge,change);
}

static Theorem child_first_shared(const OccurrenceChildGeometry *c,FirstChildWalk walk,Symbol goal,
    Theorem uBad,Theorem different){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(different)->x,t=c->t,pre=walk.cut.prefix,p=c->p,cat=require_list_concat(s),cons=c->lists.cons;
  Symbol bClass=child_face(c,walk.cut.hit),tClass=child_face(c,t);
  Theorem pTyped=logic_weaken(g,walk.pTyped);
  Theorem hit=child_first_parent_contact(c,walk,different);
  ChildContact cut=child_contact_split(c,p,child_contact_body(c,bClass),pTyped,hit);
  Symbol oldPre=cut.prefix,y=cut.hit,r=cut.suffix,suffix=term(cons,y,r),suffixRange=child_range(c,suffix);
  Symbol tail=term(cat,pre,suffix),word=term(cons,t,tail),pRange=child_range(c,p);
  Theorem split=child_split_word(c,p,cut,pTyped);
  Theorem extended=child_extended_split(c,cut,pTyped);
  Symbol after=term(cons,y,term(c->lists.snoc,r,t));
  Theorem parent=child_split_paths(c,c->x,oldPre,after,logic_weaken(g,c->path),extended);
  Theorem leftover=child_first_snoc_path(c,y,r,logic_and_left(logic_and_right(parent)));
  Theorem suffixIn=child_concat_include(c,p,oldPre,suffix,split,true);
  Theorem preIn=child_concat_include(c,p,oldPre,suffix,split,false);
  Theorem sInside=occurrence_subset_chain(suffixRange,pRange,c->area,suffixIn,child_tail_in_parent(c,g));
  Theorem sCentral=occurrence_subset_chain(suffixRange,pRange,c->center,suffixIn,logic_weaken(g,c->tailCentral));
  Theorem sKernel=occurrence_subset_chain(suffixRange,c->area,v->kernel,sInside,c->areaKernel);
  Theorem yKernel=occurrence_subset_member(suffixRange,v->kernel,y,sKernel,child_head_rim(c,y,r,g));
  Theorem yLive=child_kernel_live(c,y,yKernel);
  Theorem matching=fol_align_conclusion(logic_eq_symmetry(fol_align_conclusion(cut.same,eq_value(child_face(c,y),bClass))),
    eq_value(bClass,child_face(c,y)));
  Theorem bridge=child_first_retarget(c,walk,y,yLive,matching);
  Theorem path=child_first_forward_join(c,walk,y,r,logic_and_left(leftover),bridge);
  Theorem closing=child_first_new_last(c,pre,y,r,logic_and_right(leftover));
  Theorem ring=apply(fact(s,"map-rlink-ring-list-cycle",v->source,c->w,g),logic_weaken(g,c->simple));
  Theorem parentUnique=logic_and_left(logic_and_right(ring));
  Theorem oldUnique=logic_and_left(child_classes_cons_parts(c,c->x,p,parentUnique));
  Theorem oldUniform=logic_and_right(child_class_injective_parts(c,p,oldPre,suffix,split,oldUnique));
  Theorem sClasses=child_classes_subset(c,suffix,p,suffixIn);
  Theorem inherited=occurrence_subset_chain(child_classes(c,suffix),child_classes(c,p),child_classes(c,c->extended),sClasses,
    child_classes_subset(c,p,c->extended,child_original_in_extended(c,g)));
  Theorem apart=child_apart_restrict(child_classes(c,pre),child_classes(c,c->extended),child_classes(c,suffix),walk.apart,inherited);
  Theorem unique=child_classes_join_unique(c,pre,suffix,logic_weaken(g,walk.unique),logic_and_left(oldUniform),apart);
  Theorem sFresh=child_first_subset_absent(tClass,child_classes(c,suffix),child_classes(c,p),sClasses,walk.pFresh);
  Theorem fresh=child_first_fresh(c,child_first_prefix_fresh(c,walk,g),sFresh,pre,suffix);
  Theorem inside=child_first_concat_bound(c,pre,suffix,c->area,logic_weaken(g,walk.prefixInside),sInside);
  Theorem central=child_first_concat_bound(c,pre,suffix,c->center,logic_weaken(g,walk.prefixCentral),sCentral);
  Theorem saved=child_concat_include(c,tail,pre,suffix,exact(g,proof_refl(tail)),true);
  Theorem kept=occurrence_subset_chain(suffixRange,child_range(c,tail),child_range(c,word),saved,child_append_cover(c,t,tail,g));
  Theorem omitted=child_first_omitted_classes(c,walk,oldPre,suffix,child_classes_subset(c,oldPre,p,preIn),logic_and_right(oldUniform));
  Theorem typed=splice_list(&c->lists,"list-concat-valid",pre,suffix,g);
  return child_first_finish(c,goal,tail,logic_weaken(g,uBad),typed,path,unique,fresh,closing,central,inside,
    oldPre,suffix,logic_and_left(parent),omitted,split,kept,logic_weaken(g,walk.live),logic_weaken(g,walk.inside),logic_weaken(g,walk.bad));
}

static Theorem child_first_next(const OccurrenceChildGeometry *c,Symbol goal,Theorem uBad,Theorem pTyped){
  FirstChildWalk walk=child_first_walk(c,uBad,pTyped);
  Symbol g=get_thm(uBad)->x,test=eq_value(child_face(c,walk.cut.hit),child_face(c,c->t));
  Symbol yes=both(g,test),no=both(g,neg(test));
  Theorem cases=truth(g,proof_symm(bool_or_complement(test)));
  Theorem terminal=child_first_terminal(c,walk,goal,uBad,logic_and_right(logic_assume(yes)));
  Theorem shared=child_first_shared(c,walk,goal,uBad,logic_and_right(logic_assume(no)));
  return logic_or_cases(cases,terminal,shared);
}
