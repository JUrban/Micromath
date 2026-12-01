typedef struct {
  DefinitionState *s;
  Symbol domain,carrier,descriptor,graph,at,segment,sourceRange,approachRange,allowed,exterior,head;
  Theorem permutation,carrierBound,segmentPath,approachBound,approachEnd;
} OrbitApproach;

static Theorem snip_join_member(Symbol x,Symbol left,Symbol right,Theorem proof,bool second){
  Theorem rule=set_union2_membership(x,left,right);
  Theorem member=logic_or_intro(proof,set_in(x,second?left:right),second);
  return fol_rewrite_reverse(fol_align_conclusion(member,get_thm(rule)->f),rule);
}

static Theorem snip_join_before_endpoint(Symbol x,Symbol left,Symbol endpoint,Theorem bothSets,Theorem distinct){
  Symbol g=get_thm(bothSets)->x;
  Symbol a=set_in(x,left),b=set_in(x,set_singleton(endpoint)),h=both(g,a),k=both(g,b);
  Theorem options=fol_rewrite(bothSets,set_union2_membership(x,left,set_singleton(endpoint)));
  Theorem eq=fol_rewrite(logic_and_right(logic_assume(k)),set_singleton_membership(x,endpoint));
  Theorem impossible=logic_contradiction(eq,fol_align_conclusion(logic_weaken(k,distinct),neg(get_thm(eq)->y)),a);
  return logic_or_cases(options,logic_and_right(logic_assume(h)),impossible);
}

static Theorem snip_difference_member(Symbol x,Symbol domain,Symbol excluded,Theorem ambient,Theorem absent){
  Theorem rule=set_difference_membership(x,domain,excluded);
  Theorem combined=bool_implications_conjoin(ambient,absent);
  return fol_rewrite_reverse(fol_align_conclusion(combined,get_thm(rule)->f),rule);
}

static Theorem approach_live(const OrbitApproach *a,Symbol x,Theorem member){
  Theorem local=disk_bounded_member(x,a->approachRange,a->carrier,a->approachBound,member);
  return disk_bounded_member(x,a->carrier,a->domain,a->carrierBound,local);
}

static Theorem approach_step(const OrbitApproach *a,Symbol from,Symbol to,Theorem fromLive,Theorem toLive,
                             Theorem fromOutside,Theorem link){
  DefinitionState *s=a->s;
  Symbol g=get_thm(link)->x,fx=term(a->at,a->graph,from),hit=set_in(to,a->sourceRange);
  Symbol on=both(g,hit),off=both(g,neg(hit)),arrive=eq_value(to,a->head);
  Symbol same=both(on,arrive),other=both(on,neg(arrive));
  Theorem bOff=snip_difference_member(to,a->domain,a->sourceRange,logic_weaken(off,toLive),logic_and_right(logic_assume(off)));
  Theorem stays=snip_join_member(to,a->exterior,set_singleton(a->head),bOff,false);
  Theorem atHead=fol_rewrite_reverse(logic_and_right(logic_assume(same)),set_singleton_membership(to,a->head));
  Theorem allowed=snip_join_member(to,a->exterior,set_singleton(a->head),atHead,true);
  Theorem value=logic_eq_symmetry(logic_weaken(other,link));
  Theorem in=move_point(a->sourceRange,logic_weaken(other,logic_and_right(logic_assume(on))),value);
  Theorem apart=fol_object_congruence(value,neg(eq_value(context.Bvar0,ctx_lift(a->head))));
  Theorem before=rewrite(logic_and_right(logic_assume(other)),apart);
  before=fol_align_conclusion(before,neg(eq_value(fx,a->head)));
  Theorem reach=bool_implications_conjoin(logic_weaken(other,fromLive),bool_implications_conjoin(in,before));
  Theorem premise=bool_implications_conjoin(logic_weaken(other,a->permutation),bool_implications_conjoin(
    logic_weaken(other,a->carrierBound),bool_implications_conjoin(logic_weaken(other,a->segmentPath),reach)));
  Theorem backward=apply(fact(s,"orbit-simple-path-backward",a->descriptor,pair(a->carrier,pair(a->segment,from)),other),premise);
  Theorem bad=logic_and_left(backward);
  Theorem absurd=logic_contradiction(bad,
    fol_align_conclusion(logic_weaken(other,fromOutside),neg(get_thm(bad)->y)),set_in(to,a->allowed));
  Theorem touching=logic_or_cases(truth(on,proof_symm(bool_or_complement(arrive))),allowed,absurd);
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(hit))),touching,stays);
}

static Theorem approach_rows(const OrbitApproach *a,Symbol all){
  Symbol g=get_thm(a->segmentPath)->x,p=fol_witness(all,false),x=p0(p),y=p1(p);
  ThmBody row=view(get_thm(fol_evaluate(p,fol_body(all,false)))->f,boolean.Impl),step=view(row.y,boolean.Impl);
  Symbol h=both(g,row.x),k=both(h,step.x),b=context.Bvar0;
  Theorem in=logic_extract(k,row.x),rest=logic_and_right(in),evidence=logic_and_right(rest);
  Theorem offEnd=logic_and_right(evidence);
  Theorem end=fol_object_congruence(logic_weaken(k,a->approachEnd),neg(eq_value(ctx_lift(x),b)));
  Theorem apart=rewrite(offEnd,end);
  Theorem from=snip_join_before_endpoint(x,a->exterior,a->head,logic_and_left(evidence),apart);
  from=fol_rewrite(from,set_difference_membership(x,a->domain,a->sourceRange));
  Theorem live=approach_live(a,y,logic_and_left(rest));
  Theorem link=fol_align_conclusion(logic_and_right(logic_assume(k)),eq_value(term(a->at,a->graph,x),y));
  Theorem out=approach_step(a,x,y,logic_and_left(from),live,logic_and_right(from),link);
  return fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(out,step.y))));
}

static Theorem orbit_approach(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"orbit-simple-path-backward",X,Y);
  const char *const lists[]={"list-simple-path-closed-range","list-length-normalized","list-length-valid","to-list-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  Symbol path=require_finite_orbit_path(s),at=require_graph_apply(s),image=require_function_image(s),normal=require_to_list(s);
  FolOperator ops[]={{path,0,2},{at,0,2},{image,0,1},{normal,0,1},{require_list_length(s),0,1},
    {require_is_list(s),0,1},{require_list_last_or(s),0,2},{require_injective_function(s),0,1},
    {require_permutation_on(s),0,2},{require_list_path(s),2,2},{require_select(s),2,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,b=context.Bvar0,z=boolean.False,D=p0(X),f=p1(X),A=p0(Y),segment=p0(p1(Y)),entry=p1(p1(Y));
  Symbol head=p0(segment),u=p0(entry),w=p1(entry),w0=p1(p1(segment)),word=unary(normal,w);
  Symbol range=unary(image,unary(normal,w0)),approachRange=unary(image,word);
  Symbol outside=set_difference(D,range),allowed=set_union2(outside,set_singleton(head));
  Theorem given=logic_assume(g),d=logic_and_right(given),pieces=logic_and_right(d),rest=logic_and_right(pieces);
  Theorem wordFact=logic_and_left(rest);
  SimpleWord q=simple_read(path,wordFact);
  OrbitApproach a={.s=s,.domain=D,.carrier=A,.descriptor=pair(D,f),.graph=f,.at=at,.segment=segment,.sourceRange=range,
    .approachRange=approachRange,.allowed=allowed,.exterior=outside,.head=head,.permutation=logic_and_left(given),
    .carrierBound=logic_and_left(d),.segmentPath=logic_and_left(pieces),.approachBound=q.cover,.approachEnd=q.end};

  Theorem zero=move_set(z,q.nonempty,logic_eq_symmetry(list(s,"list-length-normalized",w,Y,g)));
  Theorem first=list_index_range(s,word,z,list(s,"to-list-valid",w,Y,g),zero);
  Theorem initial=move_point(approachRange,first,q.head);
  Theorem live=approach_live(&a,u,initial);
  Theorem outside0=snip_difference_member(u,D,range,live,logic_and_right(rest));
  Theorem usable=snip_join_member(u,outside,set_singleton(head),outside0,false);
  Theorem start=move_point(allowed,usable,logic_eq_symmetry(q.head));
  Symbol body=eq_value(term(at,ctx_lift(f),p0(b)),p1(b));
  Theorem propagation=list(s,"list-simple-path-closed-range",pair(w,allowed),body,g);
  Symbol guard=view(get_thm(propagation)->y,boolean.Impl).x;
  Symbol all=view(view(view(guard,boolean.And).y,boolean.And).y,boolean.And).y;
  Theorem rows=approach_rows(&a,all);
  Theorem input=bool_implications_conjoin(q.unique,bool_implications_conjoin(q.path,bool_implications_conjoin(start,rows)));
  Theorem result=fol_align_conclusion(apply(propagation,input),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
