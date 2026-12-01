typedef struct {
  DefinitionState *s;
  Symbol n,target,normalized,reader,selector,step,at,rec,succ,snoc,len,range,select,list,norm;
  Theorem length;
} ResidualWord;

static Symbol residual_run(const ResidualWord *v,Symbol n){
  return term(v->rec,pair(boolean.False,n),v->step);
}

static Symbol residual_choice(DefinitionState *s,Symbol set,Symbol predicate){
  return term(require_select(s),set,predicate);
}

static Symbol residual_prefix(const ResidualWord *v,Symbol n){
  return residual_choice(v->s,set_image(n,v->reader),v->selector);
}

static Theorem residual_rewrite(Theorem statement,Theorem equal){
  return logic_eq_rewrite(fol_align_conclusion(statement,view(get_thm(equal)->y,equality_axioms.Eq).x),equal);
}

static Theorem residual_ite(Symbol test,Symbol left,Symbol right,Theorem condition,bool keep){
  Symbol g=get_thm(condition)->x,given=keep?test:unary(boolean.Not,test);
  Symbol all=ite(test,left,right),out=keep?left:right;
  Theorem selection;
  if(keep)selection=proof_trans(ite_same_then(test,left,right,left),ite_diagonal(test,left));
  else{
    Theorem swap=ite_rewrite(proof_refl(given),proof_symm(ite_swap(test,right,left)),proof_refl(right));
    selection=proof_trans(proof_trans(swap,ite_same_then(given,right,left,right)),ite_diagonal(given,right));
  }
  Theorem law=conditional_predicate_with_round(conditional_selection(given,all,out,selection),logic_proposition(given));
  return apply(truth(g,law),condition);
}

static Theorem residual_base(const ResidualWord *v,Symbol g){
  Symbol z=boolean.False,b=context.Bvar0;
  Theorem run=set_law(v->s,"nat-recursion-zero",z,v->step,g);
  Theorem typed=residual_rewrite(list(v->s,"list-empty",X,Y,g),fol_object_congruence(logic_eq_symmetry(run),unary(v->list,b)));
  Theorem bound=truth(g,set_subset_reflexive(z));
  Theorem length=chain(fol_object_congruence(run,unary(v->len,b)),list(v->s,"list-length-empty",X,Y,g));
  Theorem shorter=residual_rewrite(bound,fol_object_congruence(logic_eq_symmetry(length),set_subset(b,z)));
  Theorem images=proof_congruence(v->select,set_image_empty(v->reader),proof_refl(v->selector));
  Theorem empty=chain(exact(g,images),exact(g,set_select_empty(v->selector)));
  Theorem raw=exact(g,opened(v->range,z,z));
  Theorem emptyRange=logic_and_right(logic_and_right(truth(g,fun_empty_properties())));
  Theorem range=chain(chain(chain(fol_object_congruence(run,unary(v->range,b)),raw),emptyRange),logic_eq_symmetry(empty));
  return bool_implications_conjoin(typed,bool_implications_conjoin(shorter,range));
}

static Theorem residual_prefix_after(const ResidualWord *v,Symbol i,Symbol x,Symbol g){
  Symbol s=unary(v->succ,i),one=sets.Singleton,b=context.Bvar0;
  Symbol prior=set_image(i,v->reader),current=term(v->at,v->normalized,i);
  Theorem ordinal=opened(v->succ,i,i);
  Theorem prefix=proof_congruence(sets.Image,ordinal,proof_refl(v->reader));
  Theorem add=set_image_insert(i,v->reader,i);
  Theorem exactValue=fol_value(i,v->reader);
  exactValue=proof_trans(exactValue,fol_equal(get_thm(exactValue)->f,current));
  exactValue=proof_trans(exactValue,fol_equal(current,x));
  Theorem newValue=proof_diagonal_congruence(one,exactValue);
  Theorem shown=proof_congruence(sets.Union2,proof_refl(prior),newValue);
  Theorem next=chain(chain(exact(g,prefix),exact(g,add)),exact(g,shown));
  Symbol extended=set_union2(prior,set_singleton(x));
  next=fol_align_conclusion(next,eq_value(set_image(s,v->reader),extended));
  Symbol body=term(v->select,b,ctx_comp(v->selector,ctx_keep(context.Tail)));
  Theorem equal=fol_object_congruence(next,body);
  equal=fol_align_conclusion(equal,eq_value(residual_prefix(v,s),residual_choice(v->s,extended,v->selector)));
  Theorem insert=set_select_insert(prior,v->selector,x);
  ThmBody out=view(get_thm(insert)->f,conditional.Ite),cases=view(out.y,boolean.Pair);
  Theorem cond=fol_value(x,v->selector);
  cond=proof_trans(fol_equal(out.x,get_thm(cond)->out),cond);
  Theorem tested=ite_rewrite(cond,proof_refl(cases.x),proof_refl(cases.y));
  return chain(chain(equal,exact(g,insert)),exact(g,tested));
}

static Theorem residual_after(const ResidualWord *v,Symbol i,Theorem natural,Symbol x){
  Symbol g=get_thm(natural)->x,s=unary(v->succ,i),before=residual_run(v,i);
  Theorem raw=apply(set_law(v->s,"nat-recursion-successor",pair(boolean.False,i),v->step,g),natural);
  Theorem value=exact(g,fol_value(pair(i,before),v->step));
  Symbol test=set_in(x,v->target),snoc=term(v->snoc,before,x);
  return fol_align_conclusion(chain(raw,value),eq_value(residual_run(v,s),ite(test,snoc,before)));
}

static Theorem residual_snoc_length(const ResidualWord *v,Symbol w,Symbol x,Theorem typed){
  DefinitionState *s=v->s;
  Symbol g=get_thm(typed)->x,k=unary(v->len,w),step=require_natural_successor(s);
  Theorem natural=list(s,"list-length-natural",w,Y,g);
  const DefinitionChallenge *c=arithmetic_challenge("to-nat-identity");
  Theorem proof=proof_equation(require_arithmetic_theorem(s,c)),shape=opened(definition_require(s,&c->recipe),X,Y);
  Theorem rule=proof_template_instantiate(proof_trans(proof,shape),k,Y);
  Theorem number=apply(truth(g,rule),natural);
  Theorem native=list(s,"list-snoc-length",w,x,g);
  Theorem definition=exact(g,opened(step,k,k));
  Theorem cast=fol_object_congruence(number,unary(v->succ,context.Bvar0));
  return fol_align_conclusion(chain(chain(native,definition),cast),eq_value(unary(v->len,term(v->snoc,w,x)),unary(v->succ,k)));
}

static Theorem residual_step_fields(const ResidualWord *v,Symbol i,Symbol x,Theorem natural,Theorem previous,
    Theorem condition,Theorem next,Theorem selected,bool keep){
  DefinitionState *s=v->s;
  Symbol g=get_thm(condition)->x,b=context.Bvar0,w=residual_run(v,i),word=term(v->snoc,w,x),n=unary(v->succ,i);
  Symbol test=set_in(x,v->target),current=residual_prefix(v,i),extra=set_union2(current,set_singleton(x));
  Theorem accumulator=chain(logic_weaken(g,next),residual_ite(test,word,w,condition,keep));
  Theorem image=chain(logic_weaken(g,selected),residual_ite(test,extra,current,condition,keep));
  Theorem given=logic_weaken(g,previous),typed=logic_and_left(given),facts=logic_and_right(given);
  Theorem bound=logic_and_left(facts),range=logic_and_right(facts);
  Theorem nextTyped=typed,nextBound,nextRange=range;
  Symbol length=unary(v->len,w),count=unary(v->len,residual_run(v,n));
  if(keep){
    nextTyped=list(s,"list-snoc-valid",w,x,g);
    Theorem ordinalI=logic_and_left(fol_rewrite(logic_weaken(g,natural),opened(require_natural(s),i,i)));
    Theorem ordinalW=logic_and_left(fol_rewrite(list(s,"list-length-natural",w,Y,g),opened(require_natural(s),length,length)));
    Theorem law=apply(set_law(s,"ordinal-successor-subset",length,i,g),bool_implications_conjoin(ordinalW,ordinalI));
    Theorem size=residual_rewrite(bound,law);
    Theorem append=residual_snoc_length(v,w,x,typed);
    Theorem changed=fol_object_congruence(logic_eq_symmetry(append),set_subset(b,ctx_lift(n)));
    nextBound=residual_rewrite(size,changed);
    Theorem fixed=apply(list(s,"to-list-identity",w,Y,g),typed);
    Theorem src=chain(fol_object_congruence(fixed,unary(v->range,b)),range);
    Theorem extraMember=fol_object_congruence(src,set_union2(b,ctx_lift(set_singleton(x))));
    nextRange=chain(list(s,"list-snoc-image",w,x,g),extraMember);
  }else{
    Theorem inclusion=truth(g,set_union_inclusion(i,set_singleton(i),false));
    Theorem shown=fol_rewrite_reverse(inclusion,proof_congruence(sets.Subset,proof_refl(i),opened(v->succ,i,i)));
    Theorem both=bool_implications_conjoin(bound,shown);
    nextBound=apply(truth(g,set_subset_transitive(length,i,n)),both);
  }
  Theorem view=logic_eq_symmetry(accumulator);
  Theorem valid=residual_rewrite(nextTyped,fol_object_congruence(view,unary(v->list,b)));
  Theorem size=fol_object_congruence(view,unary(v->len,b));
  Theorem shorter=residual_rewrite(nextBound,fol_object_congruence(size,set_subset(b,ctx_lift(n))));
  shorter=fol_align_conclusion(shorter,set_subset(count,n));
  Theorem rangeOf=fol_object_congruence(accumulator,unary(v->range,b));
  Theorem support=chain(chain(rangeOf,nextRange),logic_eq_symmetry(image));
  return bool_implications_conjoin(valid,bool_implications_conjoin(shorter,support));
}

static Theorem residual_step(const ResidualWord *v,Symbol i,Theorem index,Theorem previous){
  Symbol g=get_thm(index)->x,x=term(v->at,v->normalized,i),test=set_in(x,v->target);
  Symbol yes=both(g,test),no=both(g,unary(boolean.Not,test));
  Theorem element=bool_implications_conjoin(logic_weaken(g,v->length),index);
  Theorem natural=apply(set_law(v->s,"nat-member",v->n,i,g),element);
  Theorem next=residual_after(v,i,natural,x),select=residual_prefix_after(v,i,x,g);
  Theorem kept=residual_step_fields(v,i,x,natural,previous,logic_and_right(logic_assume(yes)),next,select,true);
  Theorem dropped=residual_step_fields(v,i,x,natural,previous,logic_and_right(logic_assume(no)),next,select,false);
  Theorem result=logic_or_cases(truth(g,proof_symm(bool_or_complement(test))),kept,fol_align_conclusion(dropped,get_thm(kept)->y));
  return result;
}

static Theorem residual_induction(const ResidualWord *v){
  DefinitionState *s=v->s;
  Symbol b=context.Bvar0,env=ctx_keep(context.Tail),g=boolean.True;
  Symbol acc=term(v->rec,pair(boolean.False,b),ctx_comp(v->step,env));
  Symbol prefix=set_image(b,ctx_comp(v->reader,env));
  Symbol kept=residual_choice(s,prefix,ctx_comp(v->selector,env));
  Symbol predicate=both(unary(v->list,acc),both(set_subset(unary(v->len,acc),b),eq_value(unary(v->range,acc),kept)));
  Theorem induction=list(s,"bounded-induction",v->n,predicate,g);
  ThmBody law=view(get_thm(induction)->y,boolean.Impl),data=view(law.x,boolean.And),rest=view(data.y,boolean.And);
  Symbol all=rest.y,i=fol_witness(all,false);
  ThmBody row=view(get_thm(fol_evaluate(i,fol_body(all,false)))->f,boolean.Impl);
  ThmBody implication=view(row.y,boolean.Impl);
  Symbol under=both(both(g,row.x),implication.x);
  Theorem index=fol_align_conclusion(logic_extract(under,row.x),set_in(i,v->n));
  Theorem previous=logic_and_right(logic_assume(under));
  Symbol run=residual_run(v,i);
  previous=fol_align_conclusion(previous,both(unary(v->list,run),both(set_subset(unary(v->len,run),i),
    eq_value(unary(v->range,run),residual_prefix(v,i)))));
  Theorem step=residual_step(v,i,index,previous);
  Theorem rows=fol_all_intro(all,logic_curry(logic_curry(fol_align_conclusion(step,implication.y))));
  Theorem base=fol_align_conclusion(hide_at(residual_base(v,g),boolean.False,predicate),rest.x);
  Theorem result=apply(induction,bool_implications_conjoin(v->length,bool_implications_conjoin(base,rows)));
  Theorem evaluated=rounded_at(v->n,predicate);
  result=fol_rewrite(fol_align_conclusion(result,get_thm(evaluated)->out),evaluated);
  run=residual_run(v,v->n);
  return fol_align_conclusion(result,both(unary(v->list,run),both(set_subset(unary(v->len,run),v->n),
    eq_value(unary(v->range,run),residual_prefix(v,v->n)))));
}

static Theorem residual_tail_image(const ResidualWord *v){
  DefinitionState *s=v->s;
  Symbol g=boolean.True,b=context.Bvar0,dom=require_function_domain(s),word=v->normalized,range=unary(v->range,word);
  Theorem valid=list(s,"to-list-valid",Y,Y,g);
  Theorem length=list(s,"list-length-normalized",Y,Y,g);
  Theorem domain=apply(list(s,"list-length-valid",word,Y,g),valid);
  Theorem lengthDomain=chain(logic_eq_symmetry(length),domain);
  Theorem function=list_function(s,word,valid);
  FolFold raw[4];
  fol_unfold_begin(&raw[0],require_function(s));
  fol_unfold_begin(&raw[1],dom);
  fol_unfold_begin(&raw[2],v->at);
  fol_unfold_begin(&raw[3],v->range);
  Theorem evaluation=apply(truth(g,fun_range_evaluation(word)),function);
  evaluation=fol_align_conclusion(evaluation,eq_value(range,set_image(unary(dom,word),v->reader)));
  for(unsigned i=4;i>0;--i)fol_fold_end(&raw[i-1]);
  Theorem changed=fol_object_congruence(lengthDomain,set_image(b,ctx_comp(v->reader,ctx_keep(context.Tail))));
  Theorem support=chain(changed,logic_eq_symmetry(evaluation));
  return fol_object_congruence(support,term(v->select,b,ctx_comp(v->selector,ctx_keep(context.Tail))));
}

static Theorem residual_strict_length(const ResidualWord *v,Symbol head,Symbol word,Theorem bound){
  DefinitionState *s=v->s;
  Symbol g=get_thm(bound)->x,k=unary(v->len,word),n=v->n,b=context.Bvar0,cons=require_list_cons(s);
  Theorem ordK=logic_and_left(fol_rewrite(list(s,"list-length-natural",word,Y,g),opened(require_natural(s),k,k)));
  Theorem ordN=logic_and_left(fol_rewrite(v->length,opened(require_natural(s),n,n)));
  Theorem order=apply(set_law(s,"ordinal-subset-order",k,n,g),bool_implications_conjoin(ordK,ordN));
  Theorem before=residual_rewrite(bound,order);
  Symbol next=unary(v->succ,n);
  Theorem inNext=residual_rewrite(before,logic_eq_symmetry(set_law(s,"successor-membership",n,k,g)));
  Symbol step=require_natural_successor(s);
  const DefinitionChallenge *c=arithmetic_challenge("to-nat-identity");
  Theorem template=proof_trans(proof_equation(require_arithmetic_theorem(s,c)),opened(definition_require(s,&c->recipe),X,Y));
  Theorem identity=apply(truth(g,proof_template_instantiate(template,n,Y)),v->length);
  Theorem successor=chain(exact(g,opened(step,n,n)),fol_object_congruence(identity,unary(v->succ,b)));
  Theorem full=chain(list(s,"list-cons-length",head,Y,g),successor);
  full=fol_align_conclusion(full,eq_value(unary(v->len,term(cons,head,Y)),next));
  return residual_rewrite(inNext,fol_object_congruence(logic_eq_symmetry(full),set_in(ctx_lift(k),b)));
}

static Theorem build_residual_word(DefinitionState *s,Symbol target){
  const char *const lists[]={"bounded-induction","list-length-natural","list-length-valid","list-length-normalized",
    "list-length-empty","list-empty","list-snoc-length","list-snoc-valid","list-snoc-image","list-cons-length","to-list-identity","to-list-valid"};
  for(unsigned i=0;i<sizeof(lists)/sizeof(*lists);++i)(void)list_truth(s,lists[i],X,Y);
  const char *const laws[]={"nat-recursion-zero","nat-recursion-successor","nat-member","ordinal-successor-subset",
    "ordinal-subset-order","successor-membership"};
  for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)set_law(s,laws[i],X,Y,boolean.True);
  (void)require_arithmetic_theorem(s,arithmetic_challenge("to-nat-identity"));
  (void)fun_empty_properties();
  (void)fun_range_evaluation(X);
  Symbol b=context.Bvar0,g=boolean.True,op=require_map_contract_residual(s),cut=require_map_contract_edge(s);
  Symbol word=term(op,X,Y),m=p0(X),head=p1(X),h=term(cut,m,head),darts=require_map_darts(s);
  ResidualWord v={.s=s,.target=unary(darts,h),.at=require_graph_apply(s),.rec=require_natural_recursion(s),
    .succ=require_successor(s),.snoc=require_list_snoc(s),.len=require_list_length(s),.range=require_function_image(s),
    .select=require_select(s),.list=require_is_list(s),.norm=require_to_list(s)};
  v.n=unary(v.len,Y);
  v.normalized=unary(v.norm,Y);
  v.reader=term(v.at,ctx_lift(v.normalized),b);
  v.selector=set_in(b,ctx_lift(v.target));
  Theorem definition=opened(op,X,Y);
  v.step=view(get_thm(definition)->f,v.rec).y;
  FolOperator ops[]={{op,0,2},{cut,0,2},{darts,0,1},{v.at,0,2},{v.rec,2,2},{v.succ,0,1},{v.snoc,0,2},
    {v.len,0,1},{v.range,0,1},{v.select,2,2},{sets.Image,2,2},{v.list,0,1},{v.norm,0,1},
    {require_natural(s),0,1},{require_ordinal(s),0,1},{require_natural_successor(s),0,1},{require_to_nat(s),0,1}};
  FolFold folds[sizeof(ops)/sizeof(*ops)],recData,imageData,selectData;
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  fol_fold_function_data_begin(&recData,v.rec);
  fol_fold_function_data_begin(&imageData,sets.Image);
  fol_fold_function_data_begin(&selectData,v.select);
  v.length=list(s,"list-length-natural",Y,Y,g);
  Theorem induction=residual_induction(&v);
  Theorem fold=fol_align_conclusion(exact(g,proof_symm(definition)),eq_value(residual_run(&v,v.n),word));
  Theorem typed=residual_rewrite(logic_and_left(induction),fol_object_congruence(fold,unary(v.list,b)));
  Theorem length=fol_object_congruence(fold,unary(v.len,b)),remaining=logic_and_right(induction);
  Theorem bound=residual_rewrite(logic_and_left(remaining),fol_object_congruence(length,set_subset(b,ctx_lift(v.n))));
  Theorem strict=residual_strict_length(&v,head,word,bound);
  Theorem read=fol_object_congruence(logic_eq_symmetry(fold),unary(v.range,b));
  Theorem image=chain(chain(read,logic_and_right(remaining)),residual_tail_image(&v));
  Theorem proof=bool_implications_conjoin(typed,bool_implications_conjoin(bound,bool_implications_conjoin(strict,image)));
  proof=fol_align_conclusion(proof,get_thm(opened(target,X,Y))->f);
  fol_fold_end(&selectData);
  fol_fold_end(&imageData);
  fol_fold_end(&recData);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return logic_close(proof);
}
