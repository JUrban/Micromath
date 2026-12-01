static Symbol child_face_hit(const OccurrenceChildGeometry *c,Symbol point){
  Symbol b=context.Bvar0,orbit=require_map_face_orbit(c->v->s),map=c->v->source;
  Symbol by=term(orbit,ctx_lift(map),b),target=ctx_lift(child_face(c,point));
  return quant_exists_and(set_in(b,ctx_lift(child_range(c,c->extended))),eq_value(by,target));
}

static Theorem child_nohit_class(const OccurrenceChildGeometry *c,Symbol point,Theorem noHit){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(noHit)->x,b=context.Bvar0,m=v->source,body=term(require_map_face_orbit(s),ctx_lift(m),b);
  Symbol p=c->extended,profiles=term(require_list_map(s),p,body),image=child_range(c,profiles),value=child_face(c,point);
  Symbol look=set_in(value,image),h=both(g,look);
  Theorem typed=splice_list(&c->lists,"list-map-valid",p,body,h);
  Theorem fixed=apply(splice_list(&c->lists,"to-list-identity",profiles,Y,h),typed);
  Theorem mapped=chain(fol_object_congruence(fixed,unary(c->lists.range,b)),splice_list(&c->lists,"list-map-image",p,body,h));
  Theorem in=move_set(value,logic_and_right(logic_assume(h)),mapped);
  Theorem exists=fol_rewrite(in,set_image_membership(value,child_range(c,p),body));
  Symbol x=fol_witness(get_thm(exists)->y,true);
  Theorem read=fol_exists_eliminate(exists),named=chain(logic_and_right(read),exact(h,fol_value(x,body)));
  Theorem contrary=fol_exists_intro(child_face_hit(c,point),x,bool_implications_conjoin(logic_and_left(read),logic_eq_symmetry(named)));
  Theorem absent=fol_align_conclusion(logic_weaken(h,noHit),neg(get_thm(contrary)->y));
  Theorem fail=logic_contradiction(contrary,absent,boolean.False);
  return fol_rewrite(logic_curry(fail),boolean_equation(term(boolean.Impl,look,boolean.False),neg(look),1,&look));
}

static Theorem child_nohit_off_next(const OccurrenceChildGeometry *c,Symbol head,Theorem same,Theorem absent){
  Symbol g=get_thm(absent)->x,u=c->u,rim=c->rim,off=set_in(u,rim),h=both(g,off);
  Symbol single=set_singleton(c->x),tail=child_range(c,c->p);
  Theorem unioned=move_set(u,logic_and_right(logic_assume(h)),splice_cons_range(&c->lists,c->x,c->p,h));
  Theorem cases=fol_rewrite(unioned,set_union2_membership(u,single,tail));
  ThmBody disj=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(h,disj.x),b=both(h,disj.y);
  Theorem sameHead=fol_rewrite(logic_and_right(logic_assume(a)),set_singleton_membership(u,c->x));
  Theorem distinct=fol_align_conclusion(logic_weaken(a,logic_and_left(c->distinct)),neg(get_thm(sameHead)->y));
  Theorem first=logic_contradiction(sameHead,distinct,boolean.False);
  Theorem here=occurrence_subset_member(tail,child_range(c,c->extended),u,child_original_in_extended(c,b),
    logic_and_right(logic_assume(b)));
  Theorem exists=fol_exists_intro(child_face_hit(c,head),u,bool_implications_conjoin(here,logic_weaken(b,same)));
  Theorem no=fol_align_conclusion(logic_weaken(b,absent),neg(get_thm(exists)->y));
  Theorem second=logic_contradiction(exists,no,boolean.False);
  Theorem result=logic_curry(logic_or_cases(cases,first,second));
  return fol_rewrite(result,boolean_equation(term(boolean.Impl,off,boolean.False),neg(off),1,&off));
}

static Theorem child_head_extend_cover(const OccurrenceChildGeometry *c,Symbol head,Symbol tail,Symbol set,
    Theorem included,Theorem headIn){
  Symbol g=get_thm(included)->x,b=context.Bvar0,w=term(c->lists.cons,head,tail),one=set_singleton(head);
  Theorem headCover=apply(truth(g,set_singleton_subset_member(head,set)),headIn);
  Theorem both=apply(truth(g,set_union_subset(one,child_range(c,tail),set)),bool_implications_conjoin(headCover,included));
  Theorem eq=splice_cons_range(&c->lists,head,tail,g);
  return fol_align_conclusion(rewrite(both,fol_object_congruence(logic_eq_symmetry(eq),set_subset(b,ctx_lift(set)))),
    set_subset(child_range(c,w),set));
}

static Theorem child_nohit_omissions(const OccurrenceChildGeometry *c,Symbol all,Symbol head,Symbol word,
    Theorem excludes){
  Symbol g=get_thm(excludes)->x,y=fol_witness(all,false),b=context.Bvar0,tail=child_range(c,c->p);
  Symbol base=child_range(c,c->extended),newRim=child_range(c,word),one=set_singleton(head);
  ThmBody row=view(get_thm(fol_evaluate(y,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),headSet=set_singleton(c->x);
  Theorem info=logic_and_right(logic_assume(h)),hit=logic_and_left(info),off=logic_and_right(info);
  Theorem move=splice_cons_range(&c->lists,c->x,c->p,h);
  Theorem cases=fol_rewrite(move_set(y,hit,move),set_union2_membership(y,headSet,tail));
  ThmBody disj=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(h,disj.x),d=both(h,disj.y);
  Theorem same=fol_rewrite(logic_and_right(logic_assume(a)),set_singleton_membership(y,c->x));
  Symbol body=neg(set_in(b,ctx_lift(child_region(c,word))));
  Theorem first=rewrite(logic_weaken(a,excludes),fol_object_congruence(logic_eq_symmetry(same),body));
  Theorem in=occurrence_subset_member(tail,base,y,child_original_in_extended(c,d),logic_and_right(logic_assume(d)));
  Theorem point=fol_rewrite_reverse(logic_or_intro(in,set_in(y,one),true),set_union2_membership(y,one,base));
  Theorem there=move_set(y,point,logic_eq_symmetry(splice_cons_range(&c->lists,head,c->extended,d)));
  there=fol_align_conclusion(there,set_in(y,newRim));
  Theorem absent=fol_align_conclusion(logic_weaken(d,off),neg(get_thm(there)->y));
  Theorem second=logic_contradiction(there,absent,row.y);
  Theorem result=logic_or_cases(cases,fol_align_conclusion(first,row.y),second);
  return fol_all_intro(all,logic_curry(result));
}

static Theorem child_nohit_second(const OccurrenceChildGeometry *c,Symbol goal,Theorem uCentral,
    Theorem zBad,Theorem noHit){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,m=v->source,u=c->u,z=c->z,x=c->x,p=c->extended;
  Symbol new=child_edge(c,z),t=c->t,w=term(c->lists.cons,new,p);
  Symbol a=child_region(c,w),pe=child_edge(c,new),ex=child_edge(c,x);
  Theorem live=occurrence_field_live(&v->old,0,z,c->zLive);
  Theorem tLive=occurrence_field_live(&v->old,0,u,c->uLive);
  Theorem returns=logic_and_left(child_edge_plain(c,z,c->zLive));
  Theorem equals=child_spoke_class(c,z,x,c->zLive,c->xLive,c->cubic);
  Theorem matching=chain(equals,logic_eq_symmetry(fol_object_congruence(returns,term(require_map_face_orbit(s),ctx_lift(m),b))));
  matching=fol_align_conclusion(matching,eq_value(child_face(c,ex),child_face(c,pe)));
  Theorem path=child_retarget_path(c,new,live,matching);
  Theorem fresh=child_nohit_class(c,new,noHit);
  Theorem target=child_spoke_class(c,u,z,c->uLive,c->zLive,truth(g,eq_reflexive(z)));
  Theorem to=logic_eq_symmetry(target);
  Theorem tReturn=logic_and_left(child_edge_plain(c,u,c->uLive));
  Theorem orbit=term(require_map_face_orbit(s),ctx_lift(m),b);
  Theorem terminal=chain(fol_object_congruence(tReturn,orbit),to);
  Theorem row=apply(fact(s,"map-rlink-ring-from-face-match",m,pair(t,new),g),
    bool_implications_conjoin(tLive,bool_implications_conjoin(live,terminal)));
  Theorem read=splice_list(&c->lists,"list-last-or-snoc",pair(c->p,t),new,g);
  Theorem closeView=term(c->lists.link,ctx_lift(m),pair(b,ctx_lift(new)));
  Theorem close=rewrite(row,fol_object_congruence(logic_eq_symmetry(read),closeView));
  Theorem tailBound=occurrence_subset_chain(child_range(c,p),v->kernel,v->old.darts,c->extendedKernel,v->kernelSubset);
  Theorem prem=bool_implications_conjoin(live,bool_implications_conjoin(tailBound,bool_implications_conjoin(path,
    bool_implications_conjoin(c->unique,bool_implications_conjoin(fresh,close)))));
  Theorem simple=apply(fact(s,"map-rlink-cycle-from-tail",pair(m,new),p,g),prem);

  Theorem known=child_central_edge(c,u,c->uLive),tCentral=rewrite(uCentral,logic_eq_symmetry(known));
  Theorem pCentral=child_snoc_cover(c,c->p,t,c->center,c->tailCentral,tCentral);
  Theorem preserved=child_central_edge(c,z,c->zLive);
  Theorem exception=rewrite(zBad,fol_object_congruence(logic_eq_symmetry(preserved),neg(b)));
  Theorem zOff=child_bad_off_rim(c,x,c->p,z,c->tailCentral,logic_and_left(logic_and_right(c->distinct)),zBad);
  Theorem newInside=logic_and_left(child_cut_edge(c,c->w,z,c->simple,c->zLive,c->zIn,zOff));
  Theorem uOff=child_nohit_off_next(c,new,to,noHit);
  Theorem tInside=logic_and_left(child_cut_edge(c,c->w,u,c->simple,c->uLive,c->uIn,uOff));
  Theorem tailInside=child_snoc_cover(c,c->p,t,c->area,child_tail_in_parent(c,g),tInside);
  Theorem rimInside=child_head_extend_cover(c,new,p,c->area,tailInside,newInside);

  Theorem excludes=child_head_excluded(c,new,p,z,2,simple,pCentral,c->zLive,zBad);
  Theorem nesting=fact(s,"map-disk-node-nesting",pair(m,pair(c->w,w)),Y,g);
  ThmBody entry=view(view(get_thm(nesting)->y,boolean.Impl).x,boolean.And),next=view(entry.y,boolean.And);
  Symbol all=view(next.y,boolean.And).y;
  Theorem other=child_nohit_omissions(c,all,new,w,excludes);
  Theorem within=apply(nesting,bool_implications_conjoin(c->valid,bool_implications_conjoin(c->cover,
    bool_implications_conjoin(rimInside,other))));
  Theorem kernel=occurrence_subset_chain(a,c->area,v->kernel,within,c->areaKernel);
  Theorem smaller=child_head_measure(c,a,within,excludes);
  Theorem result=bool_implications_conjoin(c->typed,bool_implications_conjoin(simple,bool_implications_conjoin(exception,
    bool_implications_conjoin(pCentral,bool_implications_conjoin(kernel,smaller)))));
  return fol_exists_intro(goal,pair(new,p),result);
}
