typedef struct {
  const DiskRegion *v;
  Symbol D,f,C,step,oldSpace,newSpace,orbit,base,saturation,saturationInput;
  Theorem cover,oldClosed,newClosed,returns,baseCover,baseClosed;
} OrbitReturns;

typedef struct {
  Symbol x,w,start,end,orbit,space,data,range;
  Theorem segment,path,touch;
  SimpleWord word;
} OrbitReturnSegment;

static OrbitReturnSegment orbit_return_segment(const OrbitReturns *c,Symbol x,Symbol w,Theorem segment){
  const DiskRegion *v=c->v;
  Symbol op=require_finite_orbit_return_segment(v->s),record=pair(c->newSpace,pair(x,w));
  Symbol start=term(v->at,c->f,x),end=term(v->at,c->step,x),orbit=term(c->orbit,c->oldSpace,x);
  Symbol space=pair(orbit,c->f),range=unary(v->image,unary(v->normal,w));
  Theorem contents=fol_rewrite(segment,opened(op,c->oldSpace,record));
  Theorem path=logic_and_left(contents);
  return (OrbitReturnSegment){x,w,start,end,orbit,space,pair(start,pair(end,w)),range,segment,path,
    logic_and_right(contents),simple_read(require_finite_orbit_path(v->s),path)};
}

static Theorem orbit_return_row(const OrbitReturns *c,Symbol x,Theorem in){
  const DiskRegion *v=c->v;Symbol g=get_thm(in)->x;
  Symbol op=require_finite_orbit_first_returns(v->s);
  Theorem rows=fol_rewrite(logic_weaken(g,c->returns),opened(op,c->oldSpace,c->newSpace));
  return apply(fol_all_eliminate(rows,x),in);
}

static Theorem orbit_return_saturation_member(const OrbitReturns *c,Symbol x){
  const DiskRegion *v=c->v;
  Theorem def=opened(require_finite_orbit_return_saturation(v->s),c->oldSpace,c->saturationInput);
  Symbol selected=get_thm(def)->f;
  Symbol select=require_select(v->s);
  ThmBody form=view(selected,select);
  Theorem same=proof_congruence(sets.In,proof_refl(x),def);
  Theorem open=set_select_membership(x,form.x,form.y);
  Theorem body=proof_congruence(boolean.And,proof_refl(set_in(x,form.x)),fol_evaluate(x,form.y));
  return proof_trans(proof_trans(same,open),body);
}

static Theorem orbit_return_insert(const OrbitReturns *c,Symbol y,Theorem bound,Theorem base,Theorem segment,Symbol witness){
  Theorem def=orbit_return_saturation_member(c,y);
  ThmBody form=view(get_thm(def)->f,boolean.And),options=view(form.y,boolean.Or);
  Theorem body;
  if(segment){
    Theorem exists=fol_exists_intro(options.y,witness,segment);
    body=logic_or_intro(exists,options.x,true);
  }else body=logic_or_intro(fol_align_conclusion(base,options.x),options.y,false);
  Theorem all=bool_implications_conjoin(bound,body);
  return fol_rewrite_reverse(fol_align_conclusion(all,get_thm(def)->f),def);
}

static Theorem orbit_return_from_base(const OrbitReturns *c,Symbol x,Theorem in){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(in)->x,fx=term(v->at,c->f,x),gx=term(v->at,c->step,x);
  Theorem cIn=disk_bounded_member(x,c->base,c->C,c->baseCover,in);
  Theorem dIn=disk_bounded_member(x,c->C,c->D,c->cover,cIn);
  Theorem fxD=snip_closed_value(v,c->D,c->f,x,c->oldClosed,dIn);
  Theorem cases=orbit_return_row(c,x,cIn);
  ThmBody choices=view(get_thm(cases)->y,boolean.Or);
  Symbol h=both(g,choices.x),k=both(g,choices.y);
  Theorem old=snip_closed_value(v,c->base,c->step,x,c->baseClosed,logic_weaken(h,in));
  Theorem same=fol_align_conclusion(logic_and_right(logic_assume(h)),eq_value(gx,fx));
  Theorem direct=orbit_return_insert(c,fx,logic_weaken(h,fxD),move_point(c->base,old,same),0,0);
  Theorem exists=logic_and_right(logic_assume(k)),data=fol_exists_eliminate(exists);
  Symbol w=fol_witness(get_thm(exists)->y,true);
  OrbitReturnSegment p=orbit_return_segment(c,x,w,logic_and_left(data));
  Theorem starts=interval_head(v,w,p.start,p.word);
  Theorem witness=bool_implications_conjoin(logic_weaken(k,in),bool_implications_conjoin(p.segment,starts));
  Theorem excursion=orbit_return_insert(c,fx,logic_weaken(k,fxD),0,witness,pair(x,w));
  return logic_or_cases(cases,direct,excursion);
}

static Theorem orbit_return_from_segment(const OrbitReturns *c,Symbol y,Theorem bound,Theorem exists){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(exists)->x,pairing=fol_witness(get_thm(exists)->y,true),x=p0(pairing),w=p1(pairing),fy=term(v->at,c->f,y);
  Theorem data=fol_exists_eliminate(exists),base=logic_and_left(data),rest=logic_and_right(data);
  OrbitReturnSegment p=orbit_return_segment(c,x,w,logic_and_left(rest));
  Symbol test=eq_value(y,p.end),atEnd=both(g,test),before=both(g,neg(test));
  Theorem final=snip_closed_value(v,c->base,c->step,x,c->baseClosed,base);
  Theorem inside=move_point(c->base,logic_weaken(atEnd,final),logic_eq_symmetry(logic_and_right(logic_assume(atEnd))));
  Theorem restart=orbit_return_from_base(c,y,inside);
  Theorem forward=apply(fact(s,"orbit-simple-path-step",p.space,pair(p.data,y),before),
    bool_implications_conjoin(logic_weaken(before,p.path),
      bool_implications_conjoin(logic_weaken(before,logic_and_right(rest)),logic_and_right(logic_assume(before)))));
  Theorem witness=bool_implications_conjoin(logic_weaken(before,base),bool_implications_conjoin(logic_weaken(before,p.segment),forward));
  Theorem next=snip_closed_value(v,c->D,c->f,y,c->oldClosed,logic_weaken(before,bound));
  Theorem advance=orbit_return_insert(c,fy,next,0,witness,pair(x,w));
  return logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),restart,advance);
}

static Theorem orbit_return_saturation_closed(const OrbitReturns *c,Symbol g){
  const DiskRegion *v=c->v;Symbol close=require_closed_under(v->s);
  Theorem def=opened(close,c->saturation,c->f);
  Symbol all=get_thm(def)->f,y=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(y,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem evidence=fol_rewrite(logic_and_right(logic_assume(h)),orbit_return_saturation_member(c,y));
  Theorem cases=logic_and_right(evidence);
  ThmBody forms=view(get_thm(cases)->y,boolean.Or);
  Symbol left=both(h,forms.x),right=both(h,forms.y);
  Theorem straight=orbit_return_from_base(c,y,logic_and_right(logic_assume(left)));
  Theorem next=orbit_return_from_segment(c,y,logic_weaken(right,logic_and_left(evidence)),logic_and_right(logic_assume(right)));
  Theorem result=logic_or_cases(cases,fol_align_conclusion(straight,row.y),fol_align_conclusion(next,row.y));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),def);
}

static Theorem orbit_return_saturation_restrict(const OrbitReturns *c,Symbol y,Theorem inside,Theorem inC){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(inside)->x,test=set_in(y,c->base);
  Theorem cases=logic_and_right(fol_rewrite(inside,orbit_return_saturation_member(c,y)));
  ThmBody branches=view(get_thm(cases)->y,boolean.Or);
  Symbol left=both(g,branches.x),right=both(g,branches.y);
  Theorem exists=logic_and_right(logic_assume(right)),data=fol_exists_eliminate(exists),rest=logic_and_right(data);
  Symbol arg=fol_witness(get_thm(exists)->y,true),x=p0(arg),w=p1(arg);
  OrbitReturnSegment p=orbit_return_segment(c,x,w,logic_and_left(rest));
  Theorem end=apply(fol_all_eliminate(p.touch,y),bool_implications_conjoin(logic_and_right(rest),logic_weaken(right,inC)));
  Theorem belongs=snip_closed_value(v,c->base,c->step,x,c->baseClosed,logic_and_left(data));
  Theorem move=move_point(c->base,belongs,logic_eq_symmetry(end));
  Theorem direct=fol_align_conclusion(logic_and_right(logic_assume(left)),test);
  return logic_or_cases(cases,direct,fol_align_conclusion(move,test));
}

static Theorem orbit_return_end(const OrbitReturns *c,const OrbitReturnSegment *p){
  const DiskRegion *v=c->v;
  Symbol g=get_thm(p->path)->x,z=boolean.False;
  Theorem nonempty=set_member_nonempty(unary(v->len,p->w),z,p->word.nonempty);
  Theorem last=apply(list(v->s,"list-last-or-member",p->w,z,g),nonempty);
  last=move_point(p->range,last,p->word.end);
  return disk_bounded_member(p->end,p->range,p->orbit,p->word.cover,last);
}

static Theorem orbit_return_forward_closed(const OrbitReturns *c,Symbol root,Symbol common,Theorem oldClose,Theorem oldCover){
  const DiskRegion *v=c->v;DefinitionState *s=v->s;
  Symbol g=get_thm(oldClose)->x,old=term(c->orbit,c->oldSpace,root);
  Theorem def=opened(require_closed_under(s),common,c->step);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),fx=term(v->at,c->f,x),gx=term(v->at,c->step,x);
  ThmBody row=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem in=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(x,old,c->C));
  Theorem cases=orbit_return_row(c,x,logic_and_right(in));
  ThmBody forms=view(get_thm(cases)->y,boolean.Or);
  Symbol left=both(h,forms.x),right=both(h,forms.y);
  Theorem direct=snip_closed_value(v,old,c->f,x,oldClose,logic_weaken(left,logic_and_left(in)));
  Theorem same=fol_align_conclusion(logic_and_right(logic_assume(left)),eq_value(gx,fx));
  direct=move_point(old,direct,logic_eq_symmetry(same));
  Theorem exists=logic_and_right(logic_assume(right)),data=fol_exists_eliminate(exists);
  Symbol w=fol_witness(get_thm(exists)->y,true);
  OrbitReturnSegment p=orbit_return_segment(c,x,w,logic_and_left(data));
  Theorem least=apply(fact(s,"orbit-least",c->oldSpace,pair(x,old),right),bool_implications_conjoin(logic_weaken(right,oldCover),
    bool_implications_conjoin(logic_weaken(right,logic_and_left(in)),logic_weaken(right,oldClose))));
  Theorem arrived=disk_bounded_member(gx,p.orbit,old,least,orbit_return_end(c,&p));
  Theorem oldIn=logic_or_cases(cases,direct,arrived);
  Theorem small=snip_closed_value(v,c->C,c->step,x,c->newClosed,logic_and_right(in));
  Theorem output=fol_rewrite_reverse(bool_implications_conjoin(oldIn,small),set_intersection_membership(gx,old,c->C));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(fol_align_conclusion(output,row.y))),def);
}

static Theorem orbit_return_exact(const DiskRegion *v,Symbol x,Theorem given){
  DefinitionState *s=v->s;
  Symbol g=get_thm(given)->x,old=p0(X),cut=p1(X),D=p0(old),f=p1(old),C=p0(cut),step=p1(cut);
  Symbol orbit=require_finite_orbit(s),base=term(orbit,cut,x),parent=term(orbit,old,x),common=set_intersect2(parent,C);
  Symbol saturate=require_finite_orbit_return_saturation(s),data=pair(cut,base),sat=term(saturate,old,data);
  Theorem details=logic_and_right(given),subset=logic_and_left(given),oldClosed=logic_and_left(details);
  details=logic_and_right(details);
  Theorem newClosed=logic_and_left(details),tail=logic_and_right(details),anchor=logic_and_right(tail);
  OrbitReturns c={v,D,f,C,step,old,cut,orbit,base,sat,data,subset,oldClosed,newClosed,logic_and_left(tail),
    fact(s,"orbit-subset",cut,x,g),apply(fact(s,"orbit-closed",cut,x,g),newClosed)};
  Theorem inside=apply(fact(s,"orbit-self",cut,x,g),anchor);
  Theorem outside=disk_bounded_member(x,C,D,subset,anchor);
  Theorem parentIn=apply(fact(s,"orbit-self",old,x,g),outside);
  Theorem parentCover=fact(s,"orbit-subset",old,x,g);
  Theorem parentClosed=apply(fact(s,"orbit-closed",old,x,g),oldClosed);

  Theorem intersection=set_intersection_membership(x,parent,C);
  Theorem small=fol_rewrite_reverse(bool_implications_conjoin(parentIn,anchor),intersection);
  Theorem family=orbit_return_forward_closed(&c,x,common,parentClosed,parentCover);
  Theorem direction=apply(fact(s,"orbit-least",cut,pair(x,common),g),bool_implications_conjoin(
    cut_intersection_subset(parent,C,g,true),bool_implications_conjoin(small,family)));

  Theorem satDef=opened(saturate,old,data);
  ThmBody select=view(get_thm(satDef)->f,require_select(s));
  Theorem raw=truth(g,set_select_subset(select.x,select.y));
  Theorem satCover=fol_rewrite_reverse(raw,proof_congruence(sets.Subset,satDef,proof_refl(D)));
  Theorem satIn=orbit_return_insert(&c,x,outside,inside,0,0),satClosed=orbit_return_saturation_closed(&c,g);
  Theorem transported=apply(fact(s,"orbit-least",old,pair(x,sat),g),bool_implications_conjoin(
    satCover,bool_implications_conjoin(satIn,satClosed)));
  Symbol z=set_subset_witness(common,base),h=both(g,set_in(z,common));
  Theorem parts=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(z,parent,C));
  Theorem reaches=disk_bounded_member(z,parent,sat,transported,logic_and_left(parts));
  Theorem recovered=orbit_return_saturation_restrict(&c,z,reaches,logic_and_right(parts));
  Theorem back=set_subset_intro(common,base,logic_curry(recovered));
  return fol_rewrite(bool_implications_conjoin(direction,back),set_extensionality(base,common));
}

static Theorem orbit_first_return_theorem(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  const char *const facts[]={"orbit-subset","orbit-self","orbit-closed","orbit-least","orbit-simple-path-step"};
  for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
  const char *const lists[]={"to-list-valid","list-length-normalized","list-length-valid","list-last-or-member"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_finite_orbit(s),0,2},{require_finite_orbit_path(s),0,2},{require_finite_orbit_first_returns(s),0,2},
    {require_finite_orbit_return_segment(s),0,2},{require_finite_orbit_return_saturation(s),0,2},{require_select(s),2,2},
    {require_closed_under(s),0,2},{require_graph_apply(s),0,2},{require_to_list(s),0,1},{require_intersection(s),0,2},
    {require_function_image(s),0,1},{require_list_length(s),0,1},{require_list_last_or(s),0,2},{require_list_path(s),2,2},
    {require_is_list(s),0,1},{require_injective_function(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  DiskRegion v={.s=s,.at=require_graph_apply(s),.normal=require_to_list(s),.image=require_function_image(s),.len=require_list_length(s)};
  Theorem result=fol_align_conclusion(orbit_return_exact(&v,Y,logic_assume(rule.x)),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
