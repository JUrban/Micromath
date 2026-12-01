static Theorem telescope_fact(DefinitionState *s,Symbol g,const char *name,Symbol a,Symbol b){
  return logic_from_truth(g,color_law(s,name,a,b));
}

static Theorem telescope_round_application(Symbol p){
  Theorem application=theory_node(p).definition;
  if(!application||get_thm(application)->f!=conditional.RoundBool)return proof_refl(p);
  Symbol let=view(p,conditional.RoundBool).x;
  ThmBody call=view(let,context.Let);
  return chain(ite_round_definition(let),fol_evaluate(call.x,call.y));
}

static Theorem telescope_xor_cancel(DefinitionState *s,Symbol g,Symbol a,Symbol middle,Symbol end){
  Symbol xor=require_four_color_xor(s),z=boolean.False,b=context.Bvar0;
  Symbol m=term(xor,middle,end),h=term(xor,a,end),normal=unary(require_to_four_color(s),end);
  Theorem association=telescope_fact(s,g,"color-xor-associative",term(boolean.Pair,a,middle),m);
  Theorem cancel=telescope_fact(s,g,"color-xor-cancel",middle,end);
  Theorem inside=fol_object_congruence(cancel,term(xor,ctx_lift(a),b));
  Theorem right=telescope_fact(s,g,"color-xor-zero",end,Y);
  Theorem shift=fol_object_congruence(right,term(xor,ctx_lift(a),b));
  Theorem zeroAssoc=telescope_fact(s,g,"color-xor-associative",term(boolean.Pair,a,end),z);
  Theorem remove=telescope_fact(s,g,"color-xor-zero",h,Y);
  Theorem clamp=under(g,proof_template_instantiate(four_color_xor_clamp(s),a,end));
  Theorem exact=fol_align_conclusion(qchain(remove,clamp),eq_value(term(xor,h,z),h));
  Theorem bridge=qchain(qchain(logic_eq_symmetry(shift),logic_eq_symmetry(zeroAssoc)),exact);
  bridge=fol_align_conclusion(bridge,eq_value(term(xor,a,normal),h));
  return qchain(qchain(association,inside),bridge);
}

static Theorem telescope_list_base(DefinitionState *s,Symbol g,Symbol end){
  Symbol fold=require_color_trace_xor(s),xor=require_four_color_xor(s),b=context.Bvar0;
  Theorem empty=telescope_fact(s,g,"color-path-trace-empty",end,end);
  Theorem sum=fol_object_congruence(empty,unary(fold,b));
  Theorem left=qchain(sum,telescope_fact(s,g,"color-trace-xor-empty",X,Y));
  Theorem head=logic_from_truth(g,list_truth(s,"list-head-or-empty",end,Y));
  Theorem right=fol_object_congruence(head,term(xor,b,ctx_lift(end)));
  Theorem cancel=telescope_fact(s,g,"color-xor-diagonal",end,end);
  return qchain(left,logic_eq_symmetry(qchain(right,cancel)));
}

static Theorem telescope_list_step(DefinitionState *s,Symbol a,Symbol tail,Symbol end,Theorem smaller){
  Symbol g=get_thm(smaller)->x,b=context.Bvar0,fold=require_color_trace_xor(s),xor=require_four_color_xor(s),
    head=require_list_head_or(s),first=term(head,tail,end),difference=term(xor,a,first);
  Symbol data=term(boolean.Pair,a,tail),v=path(s,tail,end);
  Theorem cons=telescope_fact(s,g,"color-path-trace-cons",data,end);
  Theorem above=fol_object_congruence(cons,unary(fold,b));
  Theorem unfold=telescope_fact(s,g,"color-trace-xor-cons",difference,v);
  Theorem middle=fol_object_congruence(smaller,term(xor,ctx_lift(difference),b));
  Theorem cancel=telescope_xor_cancel(s,g,a,first,end);
  Theorem headValue=logic_from_truth(g,list_truth(s,"list-head-or-cons",data,end));
  Theorem right=fol_object_congruence(headValue,term(xor,b,ctx_lift(end)));
  return qchain(qchain(qchain(qchain(above,unfold),middle),cancel),logic_eq_symmetry(right));
}

static Theorem telescope_all_lists(DefinitionState *s,Theorem typed){
  Symbol g=get_thm(typed)->x,b=context.Bvar0,end=Y,normal=require_to_list(s),cons=require_list_cons(s),
    fold=require_color_trace_xor(s),xor=require_four_color_xor(s),head=require_list_head_or(s);
  Symbol predicate=eq_value(unary(fold,path(s,b,ctx_lift(end))),term(xor,term(head,b,ctx_lift(end)),ctx_lift(end)));
  Theorem rule=logic_from_truth(g,list_truth(s,"list-structural-induction",predicate,predicate));
  ThmBody law=view(get_thm(rule)->y,boolean.Impl),input=view(law.x,boolean.And);
  Theorem baseForm=telescope_round_application(input.x);
  Theorem base=fol_rewrite_reverse(fol_align_conclusion(telescope_list_base(s,g,end),get_thm(baseForm)->f),baseForm);
  Symbol args=fol_witness(input.y,false),a=unary(boolean.P0,args),tail=unary(boolean.P1,args);
  ThmBody row=view(get_thm(fol_evaluate(args,fol_body(input.y,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),T=unary(normal,tail),child=term(cons,a,T);
  Theorem prior=fol_rewrite(logic_and_right(logic_assume(h)),telescope_round_application(row.x));
  prior=fol_align_conclusion(prior,get_thm(fol_evaluate(T,predicate))->f);
  Theorem step=telescope_list_step(s,a,T,end,prior);
  step=fol_align_conclusion(step,get_thm(fol_evaluate(child,predicate))->f);
  Theorem change=logic_from_truth(h,list_truth(s,"list-cons-normalized",a,tail));
  step=fol_eq_rewrite_bounded(step,fol_predicate_congruence(change,predicate),NULL);
  Theorem finish=telescope_round_application(row.y);
  step=fol_rewrite_reverse(fol_align_conclusion(step,get_thm(finish)->f),finish);
  Theorem all=logic_apply(rule,bool_implications_conjoin(base,fol_all_intro(input.y,logic_curry(step))));
  Theorem useAt=fol_all_eliminate(all,X);
  Theorem onNormal=fol_rewrite(useAt,telescope_round_application(get_thm(useAt)->y));
  onNormal=fol_align_conclusion(onNormal,get_thm(fol_evaluate(unary(normal,X),predicate))->f);
  Theorem fixed=normalize_list(s,X,typed);
  return fol_eq_rewrite_bounded(onNormal,fol_predicate_congruence(fixed,predicate),NULL);
}

static Theorem telescope_head_default(DefinitionState *s,Symbol g,Symbol value){
  Symbol op=require_list_head_or(s),z=boolean.False,head=term(op,value,z);
  Theorem inner=opened(op,value,z),outer=opened(op,value,head);
  ThmBody call=view(get_thm(inner)->f,conditional.Ite),args=view(call.y,boolean.Pair);
  Symbol yes=both(g,call.x),no=both(g,unary(boolean.Not,call.x));
  Theorem hasDefault=logic_weaken(yes,selected(call.x,head,args.y,true));
  Theorem outerRead=logic_weaken(no,selected(call.x,head,args.y,false));
  Theorem innerRead=logic_weaken(no,selected(call.x,z,args.y,false));
  Theorem whenEmpty=qchain(under(yes,outer),hasDefault);
  Theorem whenNonempty=qchain(qchain(under(no,outer),outerRead),logic_eq_symmetry(qchain(under(no,inner),innerRead)));
  Theorem alternatives=logic_from_truth(g,proof_symm(bool_or_complement(call.x)));
  return logic_or_cases(alternatives,whenEmpty,whenNonempty);
}

static Theorem telescope_cyclic(DefinitionState *s,Theorem word){
  Symbol g=get_thm(word)->x,b=context.Bvar0,z=boolean.False,head=term(require_list_head_or(s),X,z);
  Symbol fold=require_color_trace_xor(s),wordType=require_is_color_word(s);
  Theorem form=fol_rewrite(word,opened(wordType,X,X));
  Theorem cycle=use(color_law(s,"color-path-trace-cyclic",X,Y),word);
  Theorem open=use(color_law(s,"color-path-trace-xor",X,head),logic_and_left(form));
  Theorem same=fol_object_congruence(logic_eq_symmetry(cycle),unary(fold,b));
  Theorem fixed=telescope_head_default(s,g,X);
  Theorem close=fol_object_congruence(fixed,term(require_four_color_xor(s),b,ctx_lift(head)));
  return qchain(qchain(qchain(same,open),close),telescope_fact(s,g,"color-xor-diagonal",head,head));
}

Theorem four_color_trace_xor_telescope(DefinitionState *s,const char *name,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  bool cyclic=!strcmp(name,"color-trace-xor-zero");
  const char *const shared[]={"color-xor-diagonal","color-xor-cancel","color-xor-associative","color-xor-zero"};
  for(unsigned i=0;i<sizeof(shared)/sizeof(*shared);++i)(void)color_law(s,shared[i],X,Y);
  if(cyclic){
    (void)color_law(s,"color-path-trace-cyclic",X,Y);
    (void)color_law(s,"color-path-trace-xor",X,Y);
  }else{
    const char *const facts[]={"color-path-trace-empty","color-path-trace-cons","color-trace-xor-empty","color-trace-xor-cons"};
    for(unsigned i=0;i<sizeof(facts)/sizeof(*facts);++i)(void)color_law(s,facts[i],X,Y);
    const char *const lists[]={"list-head-or-empty","list-head-or-cons","list-structural-induction","list-cons-normalized","to-list-identity"};
    for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
    (void)four_color_xor_clamp(s);
  }
  FolOperator ops[]={{require_color_path_trace(s),0,2},{require_color_trace(s),0,1},{require_color_trace_xor(s),0,1},
    {require_four_color_xor(s),0,2},{require_to_four_color(s),0,1},{require_is_color_word(s),0,1},
    {require_list_cons(s),0,2},{require_list_head_or(s),0,2},{require_to_list(s),0,1},{require_is_list(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Theorem hypothesis=logic_assume(rule.x);
  Theorem result=cyclic?telescope_cyclic(s,hypothesis):telescope_all_lists(s,hypothesis);
  result=fol_align_conclusion(result,rule.y);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return theory_scratch_return(mark,result);
}
