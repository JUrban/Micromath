static Theorem orbit_cycle_rows(const SimpleOrbit *v,Symbol w,Symbol relation,Theorem cycle,Symbol all){
  DefinitionState *s=v->s;
  Symbol i=fol_witness(all,false),g=get_thm(cycle)->x,b=context.Bvar0,n=unary(v->length,w);
  Symbol graph=unary(v->normal,w),next=unary(require_natural_successor(s),i);
  Symbol j=ite(eq_value(next,n),boolean.False,next),first=term(v->at,graph,i),second=term(v->at,graph,j);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x);
  Theorem len=list(s,"list-length-normalized",w,Y,h);
  Theorem iIn=move_set(i,logic_and_right(logic_assume(h)),len);
  Theorem rows=fol_rewrite(logic_weaken(h,cycle),opened(require_list_cycle(s),w,relation));
  Theorem linked=apply(fol_all_eliminate(rows,i),iIn);
  Symbol data=pair(first,second);
  Theorem value=fol_evaluate(data,relation);
  linked=fol_align_conclusion(linked,get_thm(value)->f);
  Theorem normalizedIndex=fol_object_congruence(logic_eq_symmetry(len),ite(eq_value(ctx_lift(next),b),boolean.False,ctx_lift(next)));
  Theorem point=fol_object_congruence(normalizedIndex,term(v->at,ctx_lift(graph),b));
  Theorem result=chain(linked,point);
  return fol_all_intro(all,logic_curry(fol_align_conclusion(result,row.y)));
}

static Theorem orbit_cycle_word(const SimpleOrbit *v,Symbol w,Symbol relation,SimpleWord path,Theorem back){
  DefinitionState *s=v->s;
  Symbol g=get_thm(back)->x,b=context.Bvar0,z=boolean.False;
  Symbol head=term(v->at,unary(v->normal,w),z),last=term(v->last,w,z),data=pair(last,head);
  Theorem left=fol_object_congruence(path.end,term(v->at,ctx_lift(v->graph),b));
  Theorem follows=chain(chain(left,back),logic_eq_symmetry(path.head));
  Theorem evaluate=ite_round_definition(ctx_let(data,relation)),value=fol_evaluate(data,relation);
  evaluate=proof_trans(proof_trans(evaluate,fol_equal(get_thm(evaluate)->f,get_thm(value)->out)),value);
  Theorem closing=fol_rewrite_reverse(fol_align_conclusion(follows,get_thm(evaluate)->f),evaluate);
  Theorem rule=list(s,"list-cycle-path",w,relation,g);
  ThmBody parts=view(view(get_thm(rule)->y,equality_axioms.Eq).y,boolean.And),step=view(parts.y,boolean.Impl);
  Theorem condition=logic_curry(fol_align_conclusion(logic_weaken(both(g,step.x),closing),step.y));
  return rewrite(bool_implications_conjoin(path.path,condition),logic_eq_symmetry(rule));
}

static Theorem orbit_simple_cycle_range(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"orbit-list-cycle-range",X,Y);
  const char *const lists[]={"list-length-normalized","list-cycle-path"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  FolOperator ops[]={{require_finite_orbit_path(s),0,2},{require_finite_orbit(s),0,2},{require_graph_apply(s),0,2},
    {require_to_list(s),0,1},{require_is_list(s),0,1},{require_list_length(s),0,1},{require_function_image(s),0,1},
    {require_closed_under(s),0,2},{require_list_path(s),2,2},{require_list_cycle(s),2,2},
    {require_injective_function(s),0,1},{require_list_last_or(s),0,2},{require_natural_successor(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=rule.x,b=context.Bvar0,z=boolean.False,start=p0(Y),end=p0(p1(Y)),w=p1(p1(Y)),d=p0(X),f=p1(X);
  SimpleOrbit v={.s=s,.domain=d,.graph=f,.start=start,.descriptor=pair(d,f),.op=require_finite_orbit_path(s),
    .normal=require_to_list(s),.range=require_function_image(s),.at=require_graph_apply(s),
    .length=require_list_length(s),.last=require_list_last_or(s),.inj=require_injective_function(s)};
  Theorem given=logic_assume(g),parts=logic_and_right(given);
  SimpleWord path=simple_read(v.op,logic_and_left(parts));
  Symbol relation=eq_value(term(v.at,ctx_lift(f),p0(b)),p1(b));
  Theorem back=fol_align_conclusion(logic_and_right(parts),eq_value(term(v.at,f,end),start));
  Theorem cycle=orbit_cycle_word(&v,w,relation,path,back);
  Theorem law=fact(s,"orbit-list-cycle-range",v.descriptor,w,g);
  ThmBody want=view(view(get_thm(law)->y,boolean.Impl).x,boolean.And);
  Symbol q=view(view(want.y,boolean.And).y,boolean.And).y;
  Theorem rows=orbit_cycle_rows(&v,w,relation,cycle,q);
  Theorem len=logic_eq_symmetry(list(s,"list-length-normalized",w,Y,g));
  Theorem zero=move_set(z,path.nonempty,len);
  Theorem input=bool_implications_conjoin(logic_and_left(given),bool_implications_conjoin(zero,bool_implications_conjoin(path.cover,rows)));
  Theorem all=apply(law,input);
  Theorem head=fol_object_congruence(path.head,term(require_finite_orbit(s),ctx_lift(v.descriptor),b));
  Theorem result=fol_align_conclusion(chain(all,head),rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
