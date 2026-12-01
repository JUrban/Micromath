static Theorem child_contact_hit_off(const OccurrenceChildGeometry *c,Symbol head,Symbol pre,Symbol y,
    Theorem sameFace,Theorem yCentral,Theorem headBad,Theorem fresh){
  Symbol g=get_thm(sameFace)->x,word=term(c->lists.cons,head,pre),R=child_range(c,word),test=set_in(y,R);
  Symbol h=both(g,test),single=set_singleton(head),tail=child_range(c,pre);
  Theorem moved=move_set(y,logic_and_right(logic_assume(h)),splice_cons_range(&c->lists,head,pre,h));
  Theorem cases=fol_rewrite(moved,set_union2_membership(y,single,tail));
  ThmBody split=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(h,split.x),d=both(h,split.y);
  Theorem same=fol_rewrite(logic_and_right(logic_assume(a)),set_singleton_membership(y,head));
  Theorem good=rewrite(logic_weaken(a,yCentral),logic_eq_argument(sets.In,same,c->center,false));
  Theorem first=logic_contradiction(good,fol_align_conclusion(logic_weaken(a,headBad),neg(get_thm(good)->y)),boolean.False);
  Theorem classed=child_class_member(c,pre,y,logic_and_right(logic_assume(d)));
  Theorem atHead=rewrite(classed,logic_eq_argument(sets.In,logic_weaken(d,sameFace),child_classes(c,pre),false));
  Theorem second=logic_contradiction(atHead,fol_align_conclusion(logic_weaken(d,fresh),neg(get_thm(atHead)->y)),boolean.False);
  Theorem answer=logic_curry(logic_or_cases(cases,first,second));
  return fol_rewrite(answer,boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
}

static Theorem child_extended_split(const OccurrenceChildGeometry *c,ChildContact cut,Theorem pTyped){
  DefinitionState *s=c->v->s;
  Symbol g=get_thm(pTyped)->x,b=context.Bvar0,cat=require_list_concat(s),snoc=c->lists.snoc,cons=c->lists.cons;
  Symbol suffix=term(cons,cut.hit,cut.suffix),newTail=term(snoc,cut.suffix,c->t);
  Theorem norm=apply(splice_list(&c->lists,"to-list-identity",c->p,Y,g),pTyped);
  Theorem old=chain(logic_eq_symmetry(norm),cut.word);
  Theorem extended=fol_object_congruence(old,term(snoc,b,ctx_lift(c->t)));
  Theorem split=child_snoc_concat(c,cut.prefix,suffix,c->t,g);
  Theorem step=splice_list(&c->lists,"list-snoc-cons",pair(cut.hit,cut.suffix),c->t,g);
  Theorem after=fol_object_congruence(step,term(cat,ctx_lift(cut.prefix),b));
  Theorem result=chain(chain(extended,split),after);
  return fol_align_conclusion(result,eq_value(c->extended,term(cat,cut.prefix,term(cons,cut.hit,newTail))));
}

static Theorem child_contact_old_cover(const OccurrenceChildGeometry *c,ChildContact cut,Theorem pTyped,Theorem *yIn){
  Symbol g=get_thm(pTyped)->x,b=context.Bvar0;
  Symbol p=child_range(c,cut.prefix),suffix=term(c->lists.cons,cut.hit,cut.suffix),later=child_range(c,suffix);
  Theorem normal=apply(splice_list(&c->lists,"to-list-identity",c->p,Y,g),pTyped);
  Theorem split=chain(logic_eq_symmetry(normal),cut.word);
  Theorem eq=chain(fol_object_congruence(split,unary(c->lists.range,unary(c->lists.norm,b))),
    child_concat_range(c,cut.prefix,suffix,g));
  Theorem hit=child_head_rim(c,cut.hit,cut.suffix,g);
  Theorem in=fol_rewrite_reverse(logic_or_intro(hit,set_in(cut.hit,p),true),set_union2_membership(cut.hit,p,later));
  *yIn=move_set(cut.hit,in,logic_eq_symmetry(eq));
  Theorem left=truth(g,set_union_inclusion(p,later,false));
  return rewrite(left,fol_object_congruence(logic_eq_symmetry(eq),set_subset(ctx_lift(p),b)));
}

static Theorem child_contact_omitted(const OccurrenceChildGeometry *c,Symbol all,Symbol head,Symbol pre,Symbol arc,
    Theorem decomposition,Theorem excludes,Theorem arcOutside){
  Symbol g=get_thm(excludes)->x,b=context.Bvar0,y=fol_witness(all,false),word=term(c->lists.cons,head,pre);
  Symbol R=child_range(c,word),Q=child_region(c,word),preSet=child_range(c,pre),arcSet=child_range(c,arc);
  Symbol p=child_range(c,c->p),s=set_singleton(c->x);
  ThmBody row=view(get_thm(fol_evaluate(y,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem from=logic_and_right(logic_assume(h)),omitted=logic_and_right(from);
  Theorem parentImage=splice_cons_range(&c->lists,c->x,c->p,h);
  Theorem cases=fol_rewrite(move_set(y,logic_and_left(from),parentImage),set_union2_membership(y,s,p));
  ThmBody split=view(get_thm(cases)->y,boolean.Or);
  Symbol a=both(h,split.x),d=both(h,split.y);
  Theorem same=fol_rewrite(logic_and_right(logic_assume(a)),set_singleton_membership(y,c->x));
  Theorem first=rewrite(logic_weaken(a,excludes),fol_object_congruence(logic_eq_symmetry(same),neg(set_in(b,ctx_lift(Q)))));
  Theorem extended=occurrence_subset_member(p,child_range(c,c->extended),y,child_original_in_extended(c,d),logic_and_right(logic_assume(d)));
  Theorem exposed=chain(fol_object_congruence(logic_weaken(d,decomposition),unary(c->lists.range,unary(c->lists.norm,b))),
    child_concat_range(c,pre,arc,d));
  Theorem options=fol_rewrite(move_set(y,extended,exposed),set_union2_membership(y,preSet,arcSet));
  ThmBody alt=view(get_thm(options)->y,boolean.Or);
  Symbol e=both(d,alt.x),f=both(d,alt.y);
  Theorem included=occurrence_subset_member(preSet,R,y,child_append_cover(c,head,pre,e),logic_and_right(logic_assume(e)));
  Theorem notIn=fol_align_conclusion(logic_weaken(e,omitted),neg(get_thm(included)->y));
  Theorem already=logic_contradiction(included,notIn,row.y);
  Theorem outside=set_disjoint_member(arcSet,Q,y,logic_weaken(f,arcOutside),logic_and_right(logic_assume(f)));
  Theorem rest=logic_or_cases(options,already,fol_align_conclusion(outside,row.y));
  Theorem result=logic_or_cases(cases,fol_align_conclusion(first,row.y),rest);
  return fol_all_intro(all,logic_curry(result));
}

static Theorem child_contact_arc_outside(const OccurrenceChildGeometry *c,Symbol head,Symbol pre,Symbol y,Symbol r,
    Theorem simple,Theorem path,Theorem sep,Theorem firstOff,Theorem excludes){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(simple)->x,t=c->t,x=c->x,m=v->source;
  Symbol tail=term(c->lists.snoc,r,t),arc=term(c->lists.cons,y,tail),w=term(c->lists.cons,head,pre),area=child_region(c,w);
  Theorem disjoint=child_arc_disjoint(c,y,tail,w,firstOff,sep);
  Theorem terminal=child_append_terminal(c,r,t,g);
  Theorem tt=occurrence_subset_member(child_range(c,tail),child_range(c,arc),t,child_append_cover(c,y,tail,g),terminal);
  Theorem tSep=child_class_face_apart(c,tail,w,t,sep,terminal);
  Symbol test=set_in(t,area),h=both(g,test);
  Theorem in=logic_and_right(logic_assume(h));
  Theorem wouldBe=child_face_disk_member(c,w,t,x,in,logic_weaken(h,tSep),logic_weaken(h,c->faceAtEnd),logic_weaken(h,c->xLive));
  Theorem denied=fol_align_conclusion(logic_weaken(h,excludes),neg(get_thm(wouldBe)->y));
  Theorem bad=logic_contradiction(wouldBe,denied,boolean.False);
  Theorem absent=fol_rewrite(logic_curry(bad),boolean_equation(term(boolean.Impl,test,boolean.False),neg(test),1,&test));
  Theorem rule=fact(s,"map-disk-rlink-arc-outside",pair(m,pair(w,arc)),t,g);
  ThmBody fields=view(view(get_thm(rule)->y,boolean.Impl).x,boolean.And),more=view(fields.y,boolean.And);
  Symbol rows=view(view(more.y,boolean.And).y,boolean.And).x;
  Theorem destinations=child_arc_faces(c,rows,y,tail,w,sep);
  Theorem geo=bool_implications_conjoin(c->valid,bool_implications_conjoin(c->planar,bool_implications_conjoin(c->plain,simple)));
  Theorem data=bool_implications_conjoin(path,bool_implications_conjoin(disjoint,bool_implications_conjoin(destinations,
    bool_implications_conjoin(tt,absent))));
  return apply(rule,bool_implications_conjoin(geo,data));
}

static Theorem child_second_at_contact(const OccurrenceChildGeometry *c,Symbol goal,Theorem zBad,
    Theorem pTyped,Theorem hit){
  const OccurrenceFaces *v=c->v;DefinitionState *s=v->s;
  Symbol g=v->g,b=context.Bvar0,m=v->source,x=c->x,z=c->z,h=child_edge(c,z),ex=child_edge(c,x);
  Symbol cons=c->lists.cons,cl=child_face(c,h);
  Theorem headLive=occurrence_field_live(&v->old,0,z,c->zLive);
  Theorem tTwice=logic_and_left(child_edge_plain(c,z,c->zLive));
  Theorem equal=child_spoke_class(c,z,x,c->zLive,c->xLive,c->cubic);
  Theorem forHead=fol_object_congruence(tTwice,term(require_map_face_orbit(s),ctx_lift(m),b));
  Theorem matching=chain(equal,logic_eq_symmetry(forHead));
  matching=fol_align_conclusion(matching,eq_value(child_face(c,ex),child_face(c,child_edge(c,h))));
  Theorem walk=child_retarget_path(c,h,headLive,matching);
  ChildContact cut=child_contact_split(c,c->p,child_contact_body(c,cl),pTyped,hit);
  Symbol pre=cut.prefix,y=cut.hit,tail=term(c->lists.snoc,cut.suffix,c->t),arc=term(cons,y,tail);
  Symbol word=term(cons,h,pre),area=child_region(c,word);
  Theorem decomposition=child_extended_split(c,cut,pTyped);
  Theorem moved=fol_object_congruence(decomposition,term(cons,ctx_lift(h),b));
  Theorem join=splice_list(&c->lists,"list-cons-concat",pair(h,pre),arc,g);
  Theorem path=child_list_relation(c,walk,chain(moved,logic_eq_symmetry(join)));
  Theorem views=apply(child_list_rule(c,"list-concat-path-split",pair(word,arc),c->lists.step,g),path);
  Theorem prefixPath=logic_and_left(views),restPath=logic_and_right(views);
  Symbol last=term(c->lists.last,pre,h);
  Theorem toHit=child_join_rlink(c,h,pre,y,tail,logic_and_right(restPath));
  Theorem same=fol_align_conclusion(cut.same,eq_value(child_face(c,y),cl));
  Theorem input=bool_implications_conjoin(toHit,bool_implications_conjoin(headLive,same));
  Theorem closing=apply(fact(s,"map-rlink-retarget-end",pair(m,last),pair(y,h),g),input);
  Theorem uniqueParts=child_class_injective_parts(c,c->extended,pre,arc,decomposition,c->unique);
  Theorem prefixInj=logic_and_left(uniqueParts),parts=logic_and_right(uniqueParts);
  Theorem fresh=child_class_absent(c,pre,cl,cut.first);
  Theorem yOn;
  Theorem pSubset=child_contact_old_cover(c,cut,pTyped,&yOn);
  Symbol preRange=child_range(c,pre),oldTail=child_range(c,c->p);
  Theorem preCentral=occurrence_subset_chain(preRange,oldTail,c->center,pSubset,c->tailCentral);
  Theorem yes=occurrence_subset_member(oldTail,c->center,y,c->tailCentral,yOn);
  Theorem preParent=occurrence_subset_chain(preRange,oldTail,c->area,pSubset,child_tail_in_parent(c,g));
  Theorem preDarts=occurrence_subset_chain(preRange,c->area,v->kernel,preParent,c->areaKernel);
  preDarts=occurrence_subset_chain(preRange,v->kernel,v->old.darts,preDarts,v->kernelSubset);
  Theorem data=bool_implications_conjoin(headLive,bool_implications_conjoin(preDarts,bool_implications_conjoin(prefixPath,
    bool_implications_conjoin(prefixInj,bool_implications_conjoin(fresh,closing)))));
  Theorem simple=apply(fact(s,"map-rlink-cycle-from-tail",pair(m,h),pre,g),data);
  Theorem edge=child_central_edge(c,z,c->zLive);
  Theorem bad=rewrite(zBad,fol_object_congruence(logic_eq_symmetry(edge),neg(b)));
  Theorem zOff=child_bad_off_rim(c,x,c->p,z,c->tailCentral,logic_and_left(logic_and_right(c->distinct)),zBad);
  Theorem headIn=logic_and_left(child_cut_edge(c,c->w,z,c->simple,c->zLive,c->zIn,zOff));
  Theorem inside=child_head_extend_cover(c,h,pre,c->area,preParent,headIn);
  Theorem excluded=child_head_excluded(c,h,pre,z,2,simple,preCentral,c->zLive,zBad);
  Theorem separated=child_contact_disjoint_suffix(c,h,pre,y,tail,same,logic_and_left(parts),logic_and_right(parts));
  Theorem firstOff=child_contact_hit_off(c,h,pre,y,same,yes,bad,fresh);
  Theorem omitted=child_contact_arc_outside(c,h,pre,y,cut.suffix,simple,logic_and_left(restPath),separated,firstOff,excluded);
  Theorem nesting=fact(s,"map-disk-node-nesting",pair(m,pair(c->w,word)),Y,g);
  ThmBody rule=view(view(get_thm(nesting)->y,boolean.Impl).x,boolean.And),n=view(rule.y,boolean.And);
  Symbol all=view(n.y,boolean.And).y;
  Theorem outside=child_contact_omitted(c,all,h,pre,arc,decomposition,excluded,omitted);
  Theorem subset=apply(nesting,bool_implications_conjoin(c->valid,bool_implications_conjoin(c->cover,bool_implications_conjoin(inside,outside))));
  Theorem kernel=occurrence_subset_chain(area,c->area,v->kernel,subset,c->areaKernel);
  Theorem smaller=child_head_measure(c,area,subset,excluded);
  Theorem result=bool_implications_conjoin(cut.prefixTyped,bool_implications_conjoin(simple,bool_implications_conjoin(bad,
    bool_implications_conjoin(preCentral,bool_implications_conjoin(kernel,smaller)))));
  return fol_exists_intro(goal,pair(h,pre),result);
}
