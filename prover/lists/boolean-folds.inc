/* Generic raw conjunction, used by the compiled matching/predecessor folds.
 * Constructor equations do not require predicate values to be propositions. */
static Theorem and_fold_expose(Symbol n,Symbol body,Theorem number) {
  Symbol g=get_thm(number)->x,rec=require_natural_recursion(state);
  Theorem d=opened(require_natural_and_fold(state),n,body);
  ThmBody call=app(get_thm(d)->f,rec);
  Theorem normal=use_truth(arithmetic("to-nat-identity",n,Y),number);
  Symbol expression=term(rec,term(boolean.Pair,boolean.True,context.Bvar0),
    ctx_comp(call.y,ctx_keep(context.Tail)));
  return equal_chain(under(g,d),fol_object_congruence(normal,expression));
}
static Theorem and_fold_zero_at(Symbol body) {
  Theorem d=and_fold_expose(boolean.False,body,
    logic_from_truth(boolean.True,set_law("nat-zero",X,Y)));
  ThmBody call=app(app(get_thm(d)->y,equality_axioms.Eq).y,require_natural_recursion(state));
  return chain(exact(logic_close(d)),exact(set_law("nat-recursion-zero",boolean.True,call.y)));
}
static Theorem and_fold_step_at(Symbol n,Symbol body,Theorem number) {
  Symbol g=get_thm(number)->x,rec=require_natural_recursion(state),succ=require_successor(state);
  Theorem next=use_truth(set_law("nat-successor",n,Y),number);
  Theorem d=and_fold_expose(unary(succ,n),body,next);
  ThmBody call=app(app(get_thm(d)->y,equality_axioms.Eq).y,rec);
  Theorem step=use_truth(set_law("nat-recursion-successor",term(boolean.Pair,boolean.True,n),call.y),number);
  Symbol old=term(rec,term(boolean.Pair,boolean.True,n),call.y);
  step=equal_chain(step,under(g,fol_value(term(boolean.Pair,n,old),call.y)));
  Theorem previous=and_fold_expose(n,body,number);
  step=equal_chain(step,arg(boolean.And,logic_eq_symmetry(previous),ctx_let(n,body),false));
  return equal_chain(d,step);
}
static Theorem natural_and_fold_zero(void) {return eq_introduce(and_fold_zero_at(Y));}
static Theorem natural_and_fold_successor(void) {
  return and_fold_step_at(X,Y,logic_assume(nat(X)));
}
static Symbol and_shift(Symbol body){
 return ctx_let(unary(require_successor(state),context.Bvar0),ctx_comp(body,ctx_keep(context.Tail)));
}
static Symbol and_head_statement(Symbol n,Symbol body){
 Symbol fold=require_natural_and_fold(state);
 return eq_value(term(fold,unary(require_successor(state),n),body),both(ctx_let(boolean.False,body),term(fold,n,and_shift(body))));
}
static Theorem and_head_step(Symbol n,Theorem number,Theorem previous){
 Symbol g=get_thm(number)->x,succ=require_successor(state),fold=require_natural_and_fold(state),body=and_shift(Y),
  first=ctx_let(boolean.False,Y),old=term(fold,n,body),last=ctx_let(unary(succ,n),Y);
 previous=match(previous,and_head_statement(n,Y));
 Theorem next=use_truth(set_law("nat-successor",n,Y),number);
 Theorem left=and_fold_step_at(unary(succ,n),Y,next);
 left=equal_chain(left,arg(boolean.And,previous,last,false));
 Symbol atoms[]={first,old,last};
 left=equal_chain(left,under(g,boolean_equation(both(both(first,old),last),both(first,both(old,last)),3,atoms)));
 Theorem right=and_fold_step_at(n,body,number),value=fol_value(n,body);
 value=chain(value,fol_equal(get_thm(value)->f,last));
 right=equal_chain(right,under(g,proof_congruence(boolean.And,proof_refl(old),value)));
 right=arg(boolean.And,right,first,true);
 return match(equal_chain(left,logic_eq_symmetry(right)),and_head_statement(unary(succ,n),Y));
}
static Theorem natural_and_fold_head(void){
 Symbol first=ctx_let(boolean.False,Y),body=and_shift(Y);
 Theorem left=and_fold_step_at(boolean.False,Y,logic_from_truth(boolean.True,set_law("nat-zero",X,Y)));
 left=equal_chain(left,under(boolean.True,proof_congruence(boolean.And,and_fold_zero_at(Y),proof_refl(first))));
 left=equal_chain(left,under(boolean.True,boolean_equation(both(boolean.True,first),first,1,&first)));
 Theorem right=proof_congruence(boolean.And,proof_refl(first),and_fold_zero_at(body));
 right=chain(right,boolean_equation(both(first,boolean.True),first,1,&first));
 Theorem base=logic_close(equal_chain(left,under(boolean.True,proof_symm(right))));
 Symbol lifted=ctx_comp(Y,ctx_keep(context.Tail)),predicate=and_head_statement(context.Bvar0,lifted);
 Theorem all=arithmetic_natural_induction(state,predicate,proof_equation(base),and_head_step,require_to_nat(state));
 Theorem result=fol_all_eliminate(logic_from_truth(boolean.True,all),X);
 return logic_close(result);
}
static Symbol and_interval_body(Symbol m,Symbol body){
 return ctx_let(add(ctx_lift(m),context.Bvar0),ctx_comp(body,ctx_keep(context.Tail)));
}
static Symbol and_interval_statement(Symbol m,Symbol n,Symbol body){
 Symbol fold=require_natural_and_fold(state);
 return eq_value(term(fold,add(m,n),body),both(term(fold,m,body),term(fold,n,and_interval_body(m,body))));
}
static Theorem and_interval_step(Symbol n,Theorem number,Theorem previous){
 Symbol g=get_thm(number)->x,m=unary(require_to_nat(state),boolean.P0),sum=add(m,n),
  succ=require_successor(state),fold=require_natural_and_fold(state),body=and_interval_body(m,Y),
  first=term(fold,m,Y),old=term(fold,n,body),last=ctx_let(sum,Y);
 Theorem nm=logic_from_truth(g,arithmetic("to-nat-closed",boolean.P0,Y));
 Theorem total=logic_and_left(sum_partition(m,n,nm,number));
 Theorem ns=use_truth(arithmetic("int-succ-natural",n,Y),number);
 Theorem index=arg(require_integer_add(state),logic_eq_symmetry(ns),m,true);
 index=equal_chain(index,under(g,exact(arithmetic("int-add-succ-right",m,n))));
 index=equal_chain(index,use_truth(arithmetic("int-succ-natural",sum,Y),total));
 Theorem left=fol_object_congruence(index,term(fold,context.Bvar0,ctx_comp(Y,ctx_keep(context.Tail))));
 left=equal_chain(left,and_fold_step_at(sum,Y,total));
 previous=match(previous,and_interval_statement(m,n,Y));
 left=equal_chain(left,arg(boolean.And,previous,last,false));
 left=equal_chain(left,under(g,proof_equation(proof_instantiate3(boolean.associative,first,old,last))));
 Theorem right=and_fold_step_at(n,body,number),value=fol_value(n,body);
 value=chain(value,fol_equal(get_thm(value)->f,last));
 right=equal_chain(right,under(g,proof_congruence(boolean.And,proof_refl(old),value)));
 right=arg(boolean.And,right,first,true);
 return match(equal_chain(left,logic_eq_symmetry(right)),and_interval_statement(m,unary(succ,n),Y));
}
static Theorem natural_and_fold_split(void){
 Symbol fold=require_natural_and_fold(state),m=unary(require_to_nat(state),boolean.P0),n=unary(require_to_nat(state),boolean.P1),body=and_interval_body(m,Y);
 Theorem nm=logic_from_truth(boolean.True,arithmetic("to-nat-closed",boolean.P0,Y));
 Theorem zero=equal_chain(under(boolean.True,exact(arithmetic("int-add-zero-right",m,Y))),natural_int(m,nm));
 zero=fol_object_congruence(zero,term(fold,context.Bvar0,ctx_comp(Y,ctx_keep(context.Tail))));
 Theorem right=proof_congruence(boolean.And,proof_refl(term(fold,m,Y)),and_fold_zero_at(body));
 right=chain(right,proof_equation_symm(proof_instantiate(boolean.identity,term(fold,m,Y),Y)));
 Theorem base=logic_close(equal_chain(zero,under(boolean.True,proof_symm(right))));
 Symbol predicate=and_interval_statement(ctx_lift(m),context.Bvar0,ctx_comp(Y,ctx_keep(context.Tail)));
 Theorem all=arithmetic_natural_induction(state,predicate,base,and_interval_step,require_integer_add(state));
 Theorem at=fol_all_eliminate(logic_from_truth(boolean.True,all),n);
 at=logic_apply(at,match(logic_from_truth(boolean.True,arithmetic("to-nat-closed",boolean.P1,Y)),app(get_thm(at)->y,boolean.Impl).x));
 return logic_close(at);
}
/* Keep the selected entry raw, including when it is an opaque predicate.
 * Split at the successor of the bound index, then select its final factor. */
static Theorem natural_and_fold_member(void){
 const char *arith[]={"to-nat-identity","natural-add-remainder"};
 const char *ordinal[]={"nat-member","nat-successor","transitive-successor-subset","membership-irreflexive"};
 for(unsigned j=0;j<2;++j)(void)arithmetic(arith[j],X,Y);
 for(unsigned j=0;j<4;++j)(void)set_law(ordinal[j],X,Y);
 (void)truth("natural-and-fold-split",X,Y);
 (void)truth("natural-and-fold-successor",X,Y);
 Symbol fold=require_natural_and_fold(state),ord=require_ordinal(state),normal=require_to_nat(state),
  succ=require_successor(state),sum=require_integer_add(state),b=context.Bvar0,
  n=unary(boolean.P0,X),i=unary(boolean.P1,X),next=unary(succ,i);
 FolOperator ops[]={{fold,2,2},{ord,0,1},{normal,0,1},{succ,0,1},{sum,0,2},{require_natural(state),0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Symbol typed=both(nat(n),set_in(i,n)),guard=both(typed,term(fold,n,Y));
 Theorem nn=logic_extract(guard,nat(n)),bounded=logic_extract(guard,set_in(i,n));
 Theorem ni=use_truth(set_law("nat-member",n,i),bool_implications_conjoin(nn,bounded));
 Theorem next_nat=use_truth(set_law("nat-successor",i,Y),ni);
 Theorem transitive=logic_and_left(fol_rewrite(logic_and_left(fol_rewrite(nn,opened(require_natural(state),n,n))),opened(ord,n,n)));
 Theorem contain=use_truth(set_law("transitive-successor-subset",i,n),transitive);
 contain=logic_eq_rewrite(bounded,logic_eq_symmetry(contain));
 Symbol invalid=set_in(n,next),bad=both(guard,invalid);
 Theorem subset=logic_from_truth(bad,proof_equation(set_subset_eliminate(n,next,n)));
 Theorem self=fol_apply_bounded(fol_apply_bounded(subset,logic_weaken(bad,contain),NULL),logic_and_right(logic_assume(bad)),NULL);
 Theorem impossible=logic_contradiction(self,logic_from_truth(bad,set_law("membership-irreflexive",n,Y)),boolean.False);
 Theorem closed=logic_curry(impossible);
 Theorem outside=fol_rewrite(closed,boolean_equation(term(boolean.Impl,invalid,boolean.False),neg(invalid),1,&invalid));
 Theorem rem=use_truth(arithmetic("natural-add-remainder",n,next),bool_implications_conjoin(bool_implications_conjoin(nn,next_nat),outside));
 Symbol k=fol_witness(get_thm(rem)->y,true);
 Theorem witness=fol_exists_eliminate(rem),equation=logic_and_right(witness);
 Theorem nk=use_truth(set_law("nat-member",unary(succ,n),k),
  bool_implications_conjoin(use_truth(set_law("nat-successor",n,Y),nn),logic_and_left(witness)));
 Theorem norm_next=use_truth(arithmetic("to-nat-identity",next,Y),next_nat);
 Theorem norm_k=use_truth(arithmetic("to-nat-identity",k,Y),nk);
 Theorem sum_terms=fol_object_congruence(logic_eq_congruence(boolean.Pair,norm_next,norm_k),term(sum,unary(boolean.P0,b),unary(boolean.P1,b)));
 equation=equal_chain(equation,logic_eq_symmetry(sum_terms));
 Symbol lifted=ctx_comp(Y,ctx_keep(context.Tail)),body=term(fold,b,lifted);
 Theorem length=fol_object_congruence(equation,body);
 Theorem split=eq_law("natural-and-fold-split",term(boolean.Pair,next,k),Y);
 Theorem components=equal_chain(length,under(guard,split));
 Theorem full=logic_and_right(logic_assume(guard));
 Theorem first=logic_and_left(logic_eq_rewrite(match(full,app(get_thm(components)->y,equality_axioms.Eq).x),components));
 Theorem remove=fol_object_congruence(norm_next,body);
 first=logic_eq_rewrite(match(first,app(get_thm(remove)->y,equality_axioms.Eq).x),remove);
 Theorem head=use_truth(truth("natural-and-fold-successor",i,Y),ni);
 Theorem selected=logic_and_right(logic_eq_rewrite(match(first,app(get_thm(head)->y,equality_axioms.Eq).x),head));
 selected=match(selected,ctx_let(i,Y));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return logic_curry(selected);
}
/* Agreement of the predicate values is lifted once to agreement of the
 * recursion steps. The accumulator is carried unchanged through And. */
static Theorem natural_and_fold_congruence(void){
 Symbol fold=require_natural_and_fold(state),rec=require_natural_recursion(state),n=unary(require_to_nat(state),X),
  f=unary(boolean.P0,Y),h=unary(boolean.P1,Y),b=context.Bvar0,shift=ctx_keep(context.Tail),
  rows=term(quantifiers.AllImpl,set_in(b,ctx_lift(n)),eq_value(ctx_let(b,ctx_comp(f,shift)),ctx_let(b,ctx_comp(h,shift))));
 Theorem left=opened(fold,X,f),right=opened(fold,X,h);ThmBody lc=app(get_thm(left)->f,rec),rc=app(get_thm(right)->f,rec);
 Theorem rule=arithmetic("nat-recursion-congruence",term(boolean.Pair,boolean.True,X),term(boolean.Pair,lc.y,rc.y));
 Symbol all=app(get_thm(rule)->f,boolean.Impl).x,w=fol_witness(all,false),k=unary(boolean.P0,w),v=unary(boolean.P1,w);
 ThmBody item=app(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol g=both(rows,item.x);Theorem agree=fol_all_eliminate(logic_extract(g,rows),k);
 agree=fol_apply_bounded(agree,logic_extract(g,item.x),NULL);
 agree=arg(boolean.And,agree,v,true);
 Theorem lv=fol_value(term(boolean.Pair,k,v),lc.y),rv=fol_value(term(boolean.Pair,k,v),rc.y);
 agree=match(agree,eq_value(get_thm(lv)->f,get_thm(rv)->f));
 agree=equal_chain(under(g,lv),agree);agree=equal_chain(agree,under(g,proof_symm(rv)));
 agree=match(agree,item.y);
 Theorem proof=use_truth(rule,fol_all_intro(all,logic_curry(agree)));
 proof=equal_chain(under(rows,left),proof);proof=equal_chain(proof,under(rows,proof_symm(right)));
 return proof;
}
static Symbol fold_all_on(Symbol n,Symbol body) {
  return term(quantifiers.AllImpl,set_in(context.Bvar0,ctx_lift(n)),body);
}
static Symbol fold_rounded(Symbol n,Symbol body) {
  return ite_round(term(require_natural_and_fold(state),n,body));
}
static Theorem and_fold_round_step(Symbol n,Theorem number,Theorem previous) {
  Symbol g=get_thm(number)->x,fold=require_natural_and_fold(state),
    old=term(fold,n,Y),value=ctx_let(n,Y),sn=unary(require_successor(state),n);
  previous=match(previous,eq_value(fold_rounded(n,Y),fold_all_on(n,Y)));
  Theorem result=map(conditional.RoundBool,and_fold_step_at(n,Y,number));
  Theorem split=chain(ite_round_definition(both(old,value)),ite_round_and(old,value));
  split=chain(split,proof_congruence(boolean.And,proof_refl(ite_round(old)),proof_symm(ite_round_definition(value))));
  result=equal_chain(result,under(g,split));
  result=equal_chain(result,arg(boolean.And,previous,unary(conditional.RoundBool,value),false));
  Theorem insert=set_all_insert(n,n,Y);
  result=equal_chain(result,under(g,proof_symm(insert)));
  Theorem lhs=ite_round_definition(term(fold,sn,Y));
  result=equal_chain(under(g,proof_symm(lhs)),result);
  Theorem quant=proof_congruence(quantifiers.AllImpl,
    proof_congruence(sets.In,proof_refl(context.Bvar0),proof_diagonal_congruence(context.Lift,opened(require_successor(state),n,n))),proof_refl(Y));
  return equal_chain(result,under(g,proof_symm(quant)));
}
static Theorem natural_and_fold_round(void) {
  Symbol fold=require_natural_and_fold(state),n=unary(require_to_nat(state),X),
    body=ctx_comp(Y,ctx_keep(context.Tail));
  Symbol predicate=eq_value(fold_rounded(context.Bvar0,body),fold_all_on(context.Bvar0,body));
  Theorem base=proof_diagonal_congruence(conditional.RoundBool,and_fold_zero_at(Y));
  base=chain(proof_symm(ite_round_definition(term(fold,boolean.False,Y))),base);
  base=chain(base,ite_round_definition(boolean.True));
  base=chain(base,ite_true(boolean.True,boolean.False));
  base=chain(base,proof_equation_symm(set_all_empty(Y)));
  Theorem all=arithmetic_natural_induction(state,predicate,proof_equation(eq_introduce(base)),and_fold_round_step,require_to_nat(state));
  Theorem atn=fol_all_eliminate(logic_from_truth(boolean.True,all),n);
  atn=fol_apply_bounded(atn,logic_from_truth(boolean.True,arithmetic("to-nat-closed",X,Y)),NULL);
  atn=match(atn,eq_value(fold_rounded(n,Y),fold_all_on(n,Y)));
  Theorem d=opened(fold,X,Y);ThmBody call=app(get_thm(d)->f,require_natural_recursion(state));
  ThmBody pair=app(call.x,boolean.Pair);
  if(pair.y!=n){
    Theorem canonical=proof_equation(theory_node(pair.y).definition);
    theory_require(get_thm(canonical)->f==n,"fold count unary alias");
    d=chain(d,proof_congruence(call.f,proof_congruence(boolean.Pair,proof_refl(boolean.True),canonical),proof_refl(call.y)));
  }
  Theorem norm=and_fold_expose(n,Y,logic_from_truth(boolean.True,arithmetic("to-nat-closed",X,Y)));
  Theorem same=chain(exact(logic_close(norm)),proof_symm(d));
  Theorem rounded=ite_rewrite(same,proof_refl(boolean.True),proof_refl(boolean.False));
  Theorem result=chain(proof_symm(rounded),exact(logic_close(atn)));
  result=chain(ite_round_definition(term(fold,X,Y)),result);
  return eq_introduce(result);
}
static Symbol and_round_map_statement(Symbol n,Symbol body){
 Symbol fold=require_natural_and_fold(state);
 return eq_value(unary(conditional.RoundBool,term(fold,n,body)),term(fold,n,unary(conditional.RoundBool,body)));
}
static Theorem and_round_map_step(Symbol n,Theorem number,Theorem previous){
 Symbol g=get_thm(number)->x,fold=require_natural_and_fold(state),rounded=unary(conditional.RoundBool,Y),
  old=term(fold,n,Y),value=ctx_let(n,Y);
 previous=match(previous,and_round_map_statement(n,Y));
 Theorem result=map(conditional.RoundBool,and_fold_step_at(n,Y,number));
 Theorem split=chain(ite_round_definition(both(old,value)),ite_round_and(old,value));
 split=chain(split,proof_congruence(boolean.And,proof_symm(ite_round_definition(old)),proof_symm(ite_round_definition(value))));
 result=equal_chain(result,under(g,split));
 result=equal_chain(result,arg(boolean.And,previous,unary(conditional.RoundBool,value),false));
 Theorem right=and_fold_step_at(n,rounded,number);
 right=equal_chain(right,under(g,proof_congruence(boolean.And,proof_refl(term(fold,n,rounded)),ctx_let_congruence(conditional.RoundBool,n,Y,Y))));
 return equal_chain(result,logic_eq_symmetry(right));
}
static Theorem natural_and_fold_round_map(void){
 FolOperator op={conditional.RoundBool,0,1};FolFold scope;fol_operators_begin(&scope,1,&op);
 Symbol rounded=unary(conditional.RoundBool,Y),body=ctx_comp(Y,ctx_keep(context.Tail));
 Theorem base=proof_diagonal_congruence(conditional.RoundBool,and_fold_zero_at(Y));
 base=chain(base,chain(ite_round_definition(boolean.True),ite_true(boolean.True,boolean.False)));
 base=chain(base,proof_symm(and_fold_zero_at(rounded)));
 Symbol predicate=and_round_map_statement(context.Bvar0,body);
 Theorem all=arithmetic_natural_induction(state,predicate,proof_equation(eq_introduce(base)),and_round_map_step,require_to_nat(state));
 Theorem result=fol_apply_bounded(fol_all_eliminate(logic_from_truth(nat(X),all),X),logic_assume(nat(X)),NULL);
 fol_operators_end(&scope,1);return result;
}
static Theorem list_and_fold_empty(void) {
  Symbol fold=require_list_and_fold(state),prefix=require_natural_and_fold(state);
  Theorem d=opened(fold,boolean.False,Y);ThmBody call=app(get_thm(d)->f,prefix);
  d=chain(d,proof_congruence(prefix,eq_law("list-length-empty",X,Y),proof_refl(call.y)));
  return eq_introduce(chain(d,and_fold_zero_at(call.y)));
}
static Theorem list_and_fold_raw_cons(void){
 Symbol fold=require_list_and_fold(state),prefix=require_natural_and_fold(state),head=boolean.P0,tail=boolean.P1,
  word=term(require_list_cons(state),head,tail),n=len(tail);
 Theorem left=opened(fold,word,Y),right=opened(fold,tail,Y);
 ThmBody lc=app(get_thm(left)->f,prefix),rc=app(get_thm(right)->f,prefix);
 Theorem number=logic_from_truth(boolean.True,truth("list-length-natural",tail,Y));
 Theorem canonical=exact(logic_close(use_truth(arithmetic("to-nat-identity",n,Y),number)));
 Theorem size=eq_law("list-cons-length",head,tail);
 Theorem successor=chain(opened(require_natural_successor(state),n,n),proof_diagonal_congruence(require_successor(state),canonical));
 size=chain(size,successor);
 left=chain(left,proof_congruence(prefix,size,proof_refl(lc.y)));
 Theorem first=use_truth(truth("natural-and-fold-head",n,lc.y),number);
 left=chain(left,exact(logic_close(first)));
 Symbol shifted=and_shift(lc.y);
 Theorem valid_word=logic_from_truth(boolean.True,truth("list-cons-valid",head,tail));
 Theorem normalized=exact(logic_close(use_truth(truth("to-list-identity",word,Y),valid_word)));
 Theorem access=chain(proof_congruence(require_graph_apply(state),normalized,proof_refl(boolean.False)),eq_law("list-cons-head",head,tail));
 Theorem head_value=fol_value(boolean.False,lc.y);
 head_value=chain(head_value,proof_congruence(context.Let,access,proof_refl(Y)));
 Theorem law=truth("natural-and-fold-congruence",n,term(boolean.Pair,shifted,rc.y));
 Symbol all=app(get_thm(law)->f,boolean.Impl).x,k=fol_witness(all,false);
 ThmBody item=app(get_thm(fol_evaluate(k,fol_body(all,false)))->f,boolean.Impl);
 Symbol guard=both(boolean.True,item.x);
 Theorem bound=fol_rewrite(logic_and_right(logic_assume(guard)),proof_congruence(sets.In,proof_refl(k),canonical));
 Symbol sk=unary(require_successor(state),k);
 Theorem tail_value=under(guard,proof_congruence(require_graph_apply(state),normalized,proof_refl(sk)));
 tail_value=equal_chain(tail_value,use_truth(truth("list-cons-tail-value",term(boolean.Pair,head,tail),k),bound));
 tail_value=fol_object_congruence(tail_value,ctx_let(context.Bvar0,ctx_comp(Y,ctx_keep(context.Tail))));
 Theorem av=fol_value(k,shifted),bv=fol_value(k,rc.y);
 tail_value=match(tail_value,eq_value(get_thm(av)->f,get_thm(bv)->f));
 tail_value=equal_chain(under(guard,av),tail_value);tail_value=equal_chain(tail_value,under(guard,proof_symm(bv)));
 tail_value=match(tail_value,item.y);
 Theorem agreement=fol_all_intro(all,logic_curry(tail_value));
 Theorem same=exact(logic_close(use_truth(law,agreement)));
 same=chain(same,proof_symm(right));
 left=chain(left,proof_congruence(boolean.And,head_value,same));
 return eq_introduce(left);
}
static Theorem list_and_fold_normalized(void){
 Symbol fold=require_list_and_fold(state),prefix=require_natural_and_fold(state),b=context.Bvar0,
  predicate=ctx_comp(Y,ctx_keep(ctx_comp(context.Tail,context.Tail))),
  body=term(prefix,ctx_lift(len(X)),ctx_let(at(ctx_lift(b),b),predicate));
 Theorem normal=eq_law("to-list-idempotent",X,Y);
 Theorem middle=exact(logic_close(fol_object_congruence(under(boolean.True,normal),body)));
 Theorem left=opened(fold,norm(X),Y),right=opened(fold,X,Y);ThmBody call=app(get_thm(left)->f,prefix);
 left=chain(left,proof_congruence(prefix,eq_law("list-length-normalized",X,Y),proof_refl(call.y)));
 FolFold raw;fol_unfold_begin(&raw,fold);
 Theorem result=eq_introduce(chain(chain(left,middle),proof_symm(right)));
 fol_fold_end(&raw);return result;
}
static Symbol raw_concat_statement(Symbol a,Symbol b,Symbol predicate){
 Symbol fold=require_list_and_fold(state);
 return eq_value(term(fold,cat(a,b),predicate),both(term(fold,a,predicate),term(fold,b,predicate)));
}
static Theorem and_normalized_at(Symbol word,Symbol predicate){
 Symbol fold=require_list_and_fold(state);Theorem t=eq_law("list-and-fold-normalized",word,predicate);
 /* The generic RHS is the bare fold symbol, so substitution can expose its
  * defining application. Align this single wrapper before binder use. */
 FolFold raw;fol_unfold_begin(&raw,fold);
 t=chain(fol_equal(term(fold,norm(word),predicate),get_thm(t)->out),t);
 t=chain(t,fol_equal(get_thm(t)->f,term(fold,word,predicate)));
 fol_fold_end(&raw);return t;
}
static Theorem list_and_fold_raw_concat(void){
 Symbol fold=require_list_and_fold(state),right=boolean.P1,b=context.Bvar0,
  predicate=raw_concat_statement(b,ctx_lift(right),ctx_comp(Y,ctx_keep(context.Tail)));
 Theorem induction=truth("list-structural-induction",predicate,predicate);
 ThmBody premise=app(app(get_thm(induction)->f,boolean.Impl).x,boolean.And);
 Theorem zero=proof_congruence(fold,eq_law("list-concat-empty-left",right,Y),proof_refl(Y));
 zero=chain(zero,and_normalized_at(right,Y));
 Symbol value=term(fold,right,Y);
 Theorem base=proof_congruence(boolean.And,eq_law("list-and-fold-empty",X,Y),proof_refl(value));
 base=chain(base,boolean_equation(both(boolean.True,value),value,1,&value));
 Theorem z=under(boolean.True,chain(zero,proof_symm(base)));
 Theorem ev=chain(ite_round_definition(ctx_let(boolean.False,predicate)),fol_evaluate(boolean.False,predicate));
 z=match(fol_rewrite_reverse(z,ev),premise.x);
 Symbol w=fol_witness(premise.y,false),head=unary(boolean.P0,w),tail=norm(unary(boolean.P1,w));
 ThmBody item=app(get_thm(fol_evaluate(w,fol_body(premise.y,false)))->f,boolean.Impl);
 Symbol g=item.x;Theorem ih=match(logic_assume(g),raw_concat_statement(tail,right,Y));
 Theorem left=proof_congruence(fold,eq_law("list-cons-concat",term(boolean.Pair,head,tail),right),proof_refl(Y));
 left=chain(left,eq_law("list-and-fold-raw-cons",term(boolean.Pair,head,cat(tail,right)),Y));
 Symbol first=ctx_let(head,Y),a=term(fold,tail,Y),last=term(fold,right,Y),atoms[]={first,a,last};
 Theorem step=equal_chain(under(g,left),arg(boolean.And,ih,first,true));
 step=equal_chain(step,under(g,boolean_equation(both(first,both(a,last)),both(both(first,a),last),3,atoms)));
 Theorem rhs=proof_congruence(boolean.And,eq_law("list-and-fold-raw-cons",term(boolean.Pair,head,tail),Y),proof_refl(last));
 step=equal_chain(step,under(g,proof_symm(rhs)));
 /* The induction's cons uses its original tail; cons itself normalizes it. */
 Theorem normalized=eq_law("list-cons-normalized",head,unary(boolean.P1,w));
 Theorem lnorm=proof_congruence(fold,proof_congruence(require_list_concat(state),proof_symm(normalized),proof_refl(right)),proof_refl(Y));
 Theorem rnorm=proof_congruence(boolean.And,proof_congruence(fold,normalized,proof_refl(Y)),proof_refl(last));
 step=equal_chain(under(g,lnorm),step);step=equal_chain(step,under(g,rnorm));step=match(step,item.y);
 Theorem all=fol_all_intro(premise.y,logic_from_truth(boolean.True,proof_equation(step)));
 Theorem result=use_truth(induction,bool_implications_conjoin(z,all));
 result=fol_all_eliminate(result,boolean.P0);
 Theorem catnorm=proof_symm(eq_law("list-concat-normalized",boolean.P0,right));
 /* concat-normalized normalizes both inputs; normalize only its left input
  * by composing the same law backwards at the already-normalized left. */
 Theorem once=eq_law("list-concat-normalized",norm(boolean.P0),right);
 once=chain(proof_congruence(require_list_concat(state),proof_symm(eq_law("to-list-idempotent",boolean.P0,Y)),proof_refl(norm(right))),once);
 catnorm=chain(catnorm,once);
 result=equal_chain(under(boolean.True,proof_congruence(fold,catnorm,proof_refl(Y))),result);
 result=equal_chain(result,under(boolean.True,proof_congruence(boolean.And,and_normalized_at(boolean.P0,Y),proof_refl(last))));
 return logic_close(result);
}
/* Quantifier reindexing through a list is independent of its predicate's
 * shape. The range witness may repeat: universal quantification needs no
 * injectivity or duplicate elimination. */
static Theorem list_and_fold_round(void) {
  Symbol fold=require_list_and_fold(state),prefix=require_natural_and_fold(state),range=unary(require_function_image(state),norm(X));
  Theorem opening=opened(fold,X,Y);ThmBody call=app(get_thm(opening)->f,prefix);
  if(call.x!=len(X)){
    Theorem canonical=proof_equation(theory_node(call.x).definition);
    theory_require(get_thm(canonical)->f==len(X),"list fold length unary alias");
    opening=chain(opening,proof_congruence(prefix,canonical,proof_refl(call.y)));
  }
  Symbol indices=fold_all_on(len(X),call.y),values=fold_all_on(range,Y);
  Theorem start=chain(proof_diagonal_congruence(conditional.RoundBool,opening),eq_law("natural-and-fold-round",len(X),call.y));
  Theorem normal=exact(logic_close(use_truth(arithmetic("to-nat-identity",len(X),Y),logic_from_truth(boolean.True,truth("list-length-natural",X,Y)))));
  Theorem bound=proof_congruence(sets.In,proof_refl(context.Bvar0),proof_diagonal_congruence(context.Lift,normal));
  start=chain(start,proof_congruence(quantifiers.AllImpl,bound,proof_refl(call.y)));
  Symbol value=fol_witness(values,false),g=both(indices,set_in(value,range)),index;
  Theorem origin=list_range_witness(state,X,value,logic_and_right(logic_assume(g)),&index);
  Theorem atindex=fol_apply_bounded(fol_all_eliminate(logic_extract(g,indices),index),logic_and_left(origin),NULL);
  Theorem transport=fol_predicate_congruence(logic_eq_symmetry(logic_and_right(origin)),Y);
  atindex=fol_eq_rewrite_bounded(atindex,transport,NULL);
  Theorem forward=fol_all_intro(values,logic_curry(atindex));
  index=fol_witness(indices,false);g=both(values,set_in(index,len(X)));
  Theorem indexbound=fol_rewrite_reverse(logic_and_right(logic_assume(g)),
    proof_congruence(sets.In,proof_refl(index),eq_law("list-length-normalized",X,Y)));
  Theorem member=list_index_range(state,norm(X),index,logic_from_truth(g,truth("to-list-valid",X,Y)),indexbound);
  Theorem atvalue=fol_apply_bounded(fol_all_eliminate(logic_extract(g,values),at(norm(X),index)),member,NULL);
  Theorem backward=fol_all_intro(indices,logic_curry(atvalue));
  return eq_introduce(chain(start,bool_implies_antisymm(forward,backward)));
}
static Theorem list_and_round_at(Symbol word,Symbol body) {
  Theorem t=eq_law("list-and-fold-round",word,body);
  Symbol wanted=unary(conditional.RoundBool,term(require_list_and_fold(state),word,body));
  if(get_thm(t)->out!=wanted){
    FolFold raw;fol_unfold_begin(&raw,require_list_and_fold(state));
    t=chain(fol_equal(wanted,get_thm(t)->out),t);fol_fold_end(&raw);
  }
  return t;
}
static Theorem list_and_fold_cons(void) {
  Symbol a=boolean.P0,l=boolean.P1,fold=require_list_and_fold(state),word=term(require_list_cons(state),a,l),
    image=unary(require_function_image(state),norm(l)),b=context.Bvar0;
  Theorem result=list_and_round_at(word,Y);
  Theorem normword=exact(logic_close(use("to-list-identity",word,Y,logic_from_truth(boolean.True,truth("list-cons-valid",a,l)))));
  Theorem range=chain(proof_diagonal_congruence(require_function_image(state),normword),list_cons_image(state,a,l));
  range=chain(range,set_lattice_commutative(true,unary(sets.Singleton,a),image));
  Theorem domain=proof_congruence(quantifiers.AllImpl,proof_congruence(sets.In,proof_refl(b),proof_diagonal_congruence(context.Lift,range)),proof_refl(Y));
  result=chain(result,domain);result=chain(result,set_all_insert(image,a,Y));
  Theorem tail=list_and_round_at(l,Y);
  result=chain(result,proof_congruence(boolean.And,proof_symm(tail),proof_refl(unary(conditional.RoundBool,ctx_let(a,Y)))));
  Symbol atoms[]={unary(conditional.RoundBool,term(fold,l,Y)),unary(conditional.RoundBool,ctx_let(a,Y))};
  return eq_introduce(chain(result,boolean_equation(both(atoms[0],atoms[1]),both(atoms[1],atoms[0]),2,atoms)));
}
static Theorem list_and_fold_concat(void) {
  Symbol a=boolean.P0,b=boolean.P1,word=cat(a,b),rangea=unary(require_function_image(state),norm(a)),rangeb=unary(require_function_image(state),norm(b));
  Theorem result=list_and_round_at(word,Y);
  Theorem normal=exact(logic_close(use("to-list-identity",word,Y,logic_from_truth(boolean.True,truth("list-concat-valid",a,b)))));
  Theorem range=chain(proof_diagonal_congruence(require_function_image(state),normal),eq_law("list-concat-image",a,b));
  result=chain(result,proof_congruence(quantifiers.AllImpl,proof_congruence(sets.In,proof_refl(context.Bvar0),proof_diagonal_congruence(context.Lift,range)),proof_refl(Y)));
  result=chain(result,set_all_union_equation(rangea,rangeb,Y));
  result=chain(result,proof_congruence(boolean.And,proof_symm(list_and_round_at(a,Y)),proof_symm(list_and_round_at(b,Y))));
  return eq_introduce(result);
}
static Theorem natural_or_fold_zero(void) {
  Theorem t=opened(require_natural_or_fold(state),boolean.False,Y);
  t=chain(t,proof_diagonal_congruence(boolean.Not,and_fold_zero_at(neg(Y))));
  return eq_introduce(chain(t,bool_evaluate(neg(boolean.True))));
}
static Theorem natural_or_fold_successor(void) {
  Symbol n=X,body=neg(Y),g=nat(n),op=require_natural_or_fold(state),
    old=term(require_natural_and_fold(state),n,body),value=ctx_let(n,Y),
    sn=unary(require_successor(state),n);
  Theorem t=under(g,opened(op,sn,Y));
  Theorem step=arg(boolean.And,under(g,fol_equal(ctx_let(n,body),neg(value))),old,true);
  step=equal_chain(and_fold_step_at(n,body,logic_assume(g)),step);
  t=equal_chain(t,logic_eq_congruence(boolean.Not,step,step));
  Symbol atoms[]={old,value};
  Theorem deMorgan=boolean_equation(neg(both(old,neg(value))),term(boolean.Or,neg(old),value),2,atoms);
  t=equal_chain(t,under(g,deMorgan));
  t=equal_chain(t,under(g,proof_congruence(boolean.Or,proof_symm(opened(op,n,Y)),proof_refl(value))));
  return t;
}
static Theorem natural_or_fold_singleton(void){
 Symbol op=require_natural_or_fold(state),value=ctx_let(boolean.False,Y);
 FolFold raw;fol_unfold_begin(&raw,op);
 Theorem step=exact(logic_close(use_truth(truth("natural-or-fold-successor",boolean.False,Y),
   logic_from_truth(boolean.True,set_law("nat-zero",X,Y)))));
 Theorem start=proof_congruence(op,proof_symm(arithmetic_successor_zero(state)),proof_refl(Y));
 start=chain(start,step);
 start=chain(start,proof_congruence(boolean.Or,eq_law("natural-or-fold-zero",X,Y),proof_refl(value)));
 Theorem result=eq_introduce(chain(start,boolean_equation(term(boolean.Or,boolean.False,value),value,1,&value)));
 fol_fold_end(&raw);return result;
}
static Theorem natural_or_fold_head(void){
 Symbol op=require_natural_or_fold(state),andop=require_natural_and_fold(state),g=nat(X),
  sn=unary(require_successor(state),X),value=ctx_let(boolean.False,Y),body=and_shift(Y),
  tail=term(andop,X,neg(body));
 FolFold raw;fol_unfold_begin(&raw,op);
 Theorem split=use("natural-and-fold-head",X,neg(Y),logic_assume(g));
 Theorem result=equal_chain(under(g,opened(op,sn,Y)),logic_eq_congruence(boolean.Not,split,split));
 result=match(result,eq_value(term(op,sn,Y),neg(both(neg(value),tail))));
 Symbol atoms[]={value,tail};
 result=equal_chain(result,under(g,boolean_equation(neg(both(neg(value),tail)),term(boolean.Or,value,neg(tail)),2,atoms)));
 result=equal_chain(result,under(g,proof_congruence(boolean.Or,proof_refl(value),proof_symm(opened(op,X,body)))));
 fol_fold_end(&raw);return result;
}
static Theorem natural_or_fold_congruence(void){
 Symbol op=require_natural_or_fold(state),n=unary(require_to_nat(state),X),f=unary(boolean.P0,Y),h=unary(boolean.P1,Y),
  b=context.Bvar0,shift=ctx_keep(context.Tail),
  rows=term(quantifiers.AllImpl,set_in(b,ctx_lift(n)),eq_value(ctx_let(b,ctx_comp(f,shift)),ctx_let(b,ctx_comp(h,shift))));
 Theorem rule=truth("natural-and-fold-congruence",X,term(boolean.Pair,neg(f),neg(h)));
 Symbol all=app(get_thm(rule)->f,boolean.Impl).x,w=fol_witness(all,false);
 ThmBody item=app(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol g=both(rows,item.x);
 /* Not is unary, so apply the equality to both arguments explicitly. */
 Theorem original=fol_all_eliminate(logic_extract(g,rows),w);
 original=logic_apply(original,match(logic_and_right(logic_assume(g)),app(get_thm(original)->y,boolean.Impl).x));
 Theorem equal=logic_eq_congruence(boolean.Not,original,original);
 equal=match(equal,item.y);
 Theorem result=use_truth(rule,fol_all_intro(all,logic_curry(equal)));
 result=logic_eq_congruence(boolean.Not,result,result);
 FolFold raw;fol_unfold_begin(&raw,op);
 result=equal_chain(under(rows,opened(op,X,f)),result);
 result=equal_chain(result,under(rows,proof_symm(opened(op,X,h))));
 fol_fold_end(&raw);return result;
}
static Theorem or_fold_interpret(bool list) {
  Symbol op=list?require_list_or_fold(state):require_natural_or_fold(state),
    andop=list?require_list_and_fold(state):require_natural_and_fold(state),body=neg(Y),old=term(andop,X,body);
  Theorem t=proof_diagonal_congruence(conditional.RoundBool,opened(op,X,Y));
  Theorem split=chain(ite_round_definition(neg(old)),ite_round_not(old));
  split=chain(split,proof_diagonal_congruence(boolean.Not,proof_symm(ite_round_definition(old))));
  t=chain(t,split);
  Theorem conjunction=list?list_and_round_at(X,body):eq_law("natural-and-fold-round",X,body);
  t=chain(t,proof_diagonal_congruence(boolean.Not,conjunction));
  ThmBody all=app(get_thm(conjunction)->f,quantifiers.AllImpl);
  t=chain(t,quant_bounded_duality(all.x,Y));
  return eq_introduce(t);
}
static Theorem natural_or_fold_round(void){return or_fold_interpret(false);}
static Theorem list_or_fold_round(void){return or_fold_interpret(true);}
/* The raw duals reuse the conjunction algebra, including its one induction
 * for concatenation. No Boolean roundedness hypothesis is introduced. */
static Theorem list_or_fold_empty(void){
  Theorem t=opened(require_list_or_fold(state),boolean.False,Y);
  t=chain(t,proof_diagonal_congruence(boolean.Not,eq_law("list-and-fold-empty",X,neg(Y))));
  return eq_introduce(chain(t,bool_evaluate(neg(boolean.True))));
}
static Theorem list_or_fold_raw(bool concatenate){
  Symbol op=require_list_or_fold(state),a=boolean.P0,b=boolean.P1,
    word=concatenate?cat(a,b):term(require_list_cons(state),a,b);
  Theorem t=opened(op,word,Y),law=eq_law(concatenate?"list-and-fold-raw-concat":"list-and-fold-raw-cons",X,neg(Y));
  t=chain(t,proof_diagonal_congruence(boolean.Not,law));
  Symbol left=concatenate?term(op,a,Y):ctx_let(a,Y);
  Theorem l=concatenate?opened(op,a,Y):proof_refl(left),r=opened(op,b,Y);
  Symbol andop=require_list_and_fold(state),aAnd=concatenate?term(andop,a,neg(Y)):neg(left),bAnd=term(andop,b,neg(Y));
  Symbol form=neg(both(aAnd,bAnd));
  Symbol atoms[]={concatenate?aAnd:left,bAnd};
  t=chain(t,fol_equal(get_thm(t)->f,form));
  t=chain(t,boolean_equation(form,term(boolean.Or,get_thm(l)->f,get_thm(r)->f),2,atoms));
  return eq_introduce(chain(t,proof_congruence(boolean.Or,proof_symm(l),proof_symm(r))));
}
static Theorem list_or_fold_raw_cons(void){return list_or_fold_raw(false);}
static Theorem list_or_fold_raw_concat(void){return list_or_fold_raw(true);}
static Theorem list_or_fold_indexed(void){
  Symbol op=require_list_or_fold(state);
  /* The index lives under a new binder; preserve the predicate's bound slot. */
  Symbol body=ctx_let(term(require_graph_apply(state),ctx_lift(norm(X)),context.Bvar0),ctx_comp(Y,ctx_keep(context.Tail)));
  Theorem left=opened(op,X,Y);
  left=chain(left,proof_diagonal_congruence(boolean.Not,opened(require_list_and_fold(state),X,neg(Y))));
  Theorem right=opened(require_natural_or_fold(state),len(X),body);
  return eq_introduce(chain(left,proof_symm(right)));
}
static Symbol or_fold_recursion(Symbol n,Symbol body) {
  Symbol b=context.Bvar0,step=term(boolean.Or,unary(boolean.P1,b),
    ctx_let(unary(boolean.P0,b),ctx_comp(body,ctx_keep(context.Tail))));
  return term(require_natural_recursion(state),term(boolean.Pair,boolean.False,n),step);
}
static Theorem or_fold_recursion_step(Symbol n,Theorem number,Theorem previous) {
  Symbol g=get_thm(number)->x,fold=require_natural_or_fold(state),old=or_fold_recursion(n,Y),value=ctx_let(n,Y);
  ThmBody rec=app(old,require_natural_recursion(state));
  FolFold raw;fol_unfold_begin(&raw,fold);
  previous=match(previous,eq_value(term(fold,n,Y),old));
  Theorem start=use("natural-or-fold-successor",n,Y,number);
  start=match(start,eq_value(term(fold,unary(require_successor(state),n),Y),term(boolean.Or,term(fold,n,Y),value)));
  fol_fold_end(&raw);
  start=equal_chain(start,arg(boolean.Or,previous,value,false));
  Theorem step=use_truth(set_law("nat-recursion-successor",term(boolean.Pair,boolean.False,n),rec.y),number);
  step=equal_chain(step,under(g,fol_value(term(boolean.Pair,n,old),rec.y)));
  return equal_chain(start,logic_eq_symmetry(step));
}
static Theorem natural_or_fold_recursion(void) {
  Symbol fold=require_natural_or_fold(state),body=ctx_comp(Y,ctx_keep(context.Tail));
  Symbol predicate=eq_value(term(fold,context.Bvar0,body),or_fold_recursion(context.Bvar0,body));
  ThmBody rec=app(or_fold_recursion(boolean.False,Y),require_natural_recursion(state));
  Theorem base=chain(eq_law("natural-or-fold-zero",X,Y),proof_symm(exact(set_law("nat-recursion-zero",boolean.False,rec.y))));
  Theorem all=arithmetic_natural_induction(state,predicate,proof_equation(eq_introduce(base)),or_fold_recursion_step,require_to_nat(state));
  return fol_apply_bounded(fol_all_eliminate(logic_from_truth(nat(X),all),X),logic_assume(nat(X)),NULL);
}
static Symbol or_bound_body(Symbol body,Symbol bound){
  Symbol value=ctx_let(context.Bvar0,ctx_comp(body,ctx_keep(context.Tail))),p=ctx_lift(bound);
  return eq_value(term(boolean.Or,value,p),p);
}
static Symbol or_bound_statement(Symbol n,Symbol body,Symbol bound){
  Symbol value=term(require_natural_or_fold(state),n,body);
  return eq_value(eq_value(term(boolean.Or,value,bound),bound),fold_all_on(n,or_bound_body(body,bound)));
}
static Theorem or_bound_step(Symbol n,Theorem number,Theorem previous){
  Symbol g=get_thm(number)->x,body=unary(boolean.P1,Y),p=unary(boolean.P0,Y),fold=require_natural_or_fold(state),
    old=term(fold,n,body),last=ctx_let(n,body),sn=unary(require_successor(state),n),row=or_bound_body(body,p);
  previous=match(previous,or_bound_statement(n,body,p));
  Theorem step=use("natural-or-fold-successor",n,body,number);
  FolFold raw;fol_unfold_begin(&raw,fold);
  step=match(step,eq_value(term(fold,sn,body),term(boolean.Or,old,last)));fol_fold_end(&raw);
  step=arg(equality_axioms.Eq,arg(boolean.Or,step,p,false),p,false);
  step=equal_chain(step,under(g,logic_or_bound_split(old,last,p)));
  Symbol leaf=eq_value(term(boolean.Or,last,p),p);
  step=equal_chain(step,arg(boolean.And,previous,leaf,false));
  Theorem value=fol_value(n,row);value=chain(value,fol_equal(get_thm(value)->f,leaf));
  Theorem rounded=proof_diagonal_congruence(conditional.RoundBool,value);
  rounded=chain(rounded,ite_round_definition(leaf));
  rounded=chain(rounded,proof_symm(eq_proposition(term(boolean.Or,last,p),p)));
  Theorem insert=set_all_insert(n,n,row);
  insert=chain(insert,proof_congruence(boolean.And,proof_refl(fold_all_on(n,row)),rounded));
  step=equal_chain(step,under(g,proof_symm(insert)));
  Theorem carrier=proof_congruence(quantifiers.AllImpl,
    proof_congruence(sets.In,proof_refl(context.Bvar0),proof_diagonal_congruence(context.Lift,opened(require_successor(state),n,n))),proof_refl(row));
  return match(equal_chain(step,under(g,proof_symm(carrier))),or_bound_statement(sn,body,p));
}
static Theorem natural_or_fold_upper_bound(void){
  Symbol p=unary(boolean.P0,Y),body=unary(boolean.P1,Y),row=or_bound_body(body,p);
  Theorem base=eq_law("natural-or-fold-zero",X,body);
  base=chain(proof_congruence(boolean.Or,base,proof_refl(p)),boolean_equation(term(boolean.Or,boolean.False,p),p,1,&p));
  base=chain(proof_congruence(equality_axioms.Eq,base,proof_refl(p)),proof_symm(proof_equation(eq_reflexive(p))));
  base=chain(base,proof_equation_symm(set_all_empty(row)));
  Symbol predicate=or_bound_statement(context.Bvar0,ctx_comp(body,ctx_keep(context.Tail)),ctx_lift(p));
  Theorem all=arithmetic_natural_induction(state,predicate,proof_equation(eq_introduce(base)),or_bound_step,require_to_nat(state));
  return fol_apply_bounded(fol_all_eliminate(logic_from_truth(nat(X),all),X),logic_assume(nat(X)),NULL);
}
static Symbol or_scale_statement(Symbol n,Symbol c,Symbol body){
  Symbol fold=require_natural_or_fold(state);
  return eq_value(both(c,term(fold,n,body)),term(fold,n,both(ctx_lift(c),body)));
}
static Theorem or_scale_step(Symbol n,Theorem number,Theorem previous){
  Symbol g=get_thm(number)->x,c=unary(boolean.P0,Y),body=unary(boolean.P1,Y),fold=require_natural_or_fold(state),
    scaled=both(ctx_lift(c),body),old=term(fold,n,body),last=ctx_let(n,body),sn=unary(require_successor(state),n);
  previous=match(previous,or_scale_statement(n,c,body));
  Theorem left=use("natural-or-fold-successor",n,body,number),right=use("natural-or-fold-successor",n,scaled,number);
  FolFold raw;fol_unfold_begin(&raw,fold);
  left=match(left,eq_value(term(fold,sn,body),term(boolean.Or,old,last)));
  right=match(right,eq_value(term(fold,sn,scaled),term(boolean.Or,term(fold,n,scaled),ctx_let(n,scaled))));
  fol_fold_end(&raw);
  left=arg(boolean.And,left,c,true);
  Symbol atoms[]={c,old,last};
  left=equal_chain(left,under(g,boolean_equation(both(c,term(boolean.Or,old,last)),term(boolean.Or,both(c,old),both(c,last)),3,atoms)));
  left=equal_chain(left,arg(boolean.Or,previous,both(c,last),false));
  Theorem value=fol_value(n,scaled);value=chain(value,fol_equal(get_thm(value)->f,both(c,last)));
  right=equal_chain(right,arg(boolean.Or,under(g,value),term(fold,n,scaled),true));
  return equal_chain(left,logic_eq_symmetry(right));
}
static Theorem natural_or_fold_scale(void){
  Symbol c=unary(boolean.P0,Y),body=unary(boolean.P1,Y),scaled=both(ctx_lift(c),body);
  Theorem base=proof_congruence(boolean.And,proof_refl(c),eq_law("natural-or-fold-zero",X,body));
  base=chain(base,boolean_equation(both(c,boolean.False),boolean.False,1,&c));
  base=chain(base,proof_symm(eq_law("natural-or-fold-zero",X,scaled)));
  Symbol predicate=or_scale_statement(context.Bvar0,ctx_lift(c),ctx_comp(body,ctx_keep(context.Tail)));
  Theorem all=arithmetic_natural_induction(state,predicate,proof_equation(eq_introduce(base)),or_scale_step,require_to_nat(state));
  return fol_apply_bounded(fol_all_eliminate(logic_from_truth(nat(X),all),X),logic_assume(nat(X)),NULL);
}
static Theorem finite_or_fold_scale(void){
  Symbol c=unary(boolean.P0,Y),body=unary(boolean.P1,Y),scaled=both(ctx_lift(c),body),op=require_finite_or_fold(state),
    nf=require_natural_or_fold(state),n=unary(require_nat_cardinality(state),X);
  Theorem left=opened(op,X,body);ThmBody application=app(get_thm(left)->f,nf);
  Symbol indexed=application.y;
  Theorem number=logic_from_truth(boolean.True,cardinal("nat-cardinality-natural",X,Y));
  Theorem step=use("natural-or-fold-scale",n,term(boolean.Pair,c,indexed),number);
  FolFold raw;fol_unfold_begin(&raw,nf);step=match(step,or_scale_statement(n,c,indexed));fol_fold_end(&raw);
  Theorem result=chain(proof_congruence(boolean.And,proof_refl(c),left),exact(logic_close(step)));
  Theorem right=opened(op,X,scaled);
  return eq_introduce(chain(result,proof_symm(right)));
}
/* Shared image of the choice enumeration. This is a function-library result,
 * not a traversal of the set or a new enumeration induction. */
static Theorem choice_enumeration_image(Symbol a,Theorem finite){
  Symbol g=get_thm(finite)->x,n=unary(require_nat_cardinality(state),a),enumeration=require_choice_enumeration(state),
    graphop=require_choice_enumeration_graph(state),f=term(enumeration,ctx_lift(a),context.Bvar0);
  Theorem properties=cardinal_use("finite-choice-enumeration",a,Y,finite);
  Theorem range=logic_and_right(logic_and_right(properties));
  Theorem graph=opened(graphop,a,n);
  Theorem image=proof_diagonal_congruence(require_function_image(state),graph);
  Symbol graphvalue=get_thm(graph)->f;
  image=chain(image,opened(require_function_image(state),graphvalue,graphvalue));
  Theorem graph_range=fun_graph_range(state,n,f);
  Theorem same=equal_chain(under(g,image),logic_from_truth(g,graph_range));
  return equal_chain(logic_eq_symmetry(same),range);
}
static Theorem finite_or_fold_upper_bound(void){
  Symbol a=X,g=unary(require_finite(state),a),n=unary(require_nat_cardinality(state),a),p=unary(boolean.P0,Y),body=unary(boolean.P1,Y),
    op=require_finite_or_fold(state),nf=require_natural_or_fold(state),enumeration=require_choice_enumeration(state),f=term(enumeration,ctx_lift(a),context.Bvar0),
    indexed=ctx_let(f,ctx_comp(body,ctx_keep(context.Tail))),row=or_bound_body(body,p);
  FolOperator ops[]={{enumeration,0,2},{require_choice_enumeration_graph(state),0,2},{require_nat_cardinality(state),0,1}};
  FolFold folds[3];fol_operators_begin(folds,3,ops);
  Theorem number=logic_from_truth(g,cardinal("nat-cardinality-natural",a,Y));
  Theorem result=use("natural-or-fold-upper-bound",n,term(boolean.Pair,p,indexed),number);
  FolFold raw;fol_unfold_begin(&raw,nf);
  result=match(result,or_bound_statement(n,indexed,p));fol_fold_end(&raw);
  Theorem def=opened(op,a,body);
  fol_unfold_begin(&raw,nf);def=chain(def,fol_equal(get_thm(def)->f,term(nf,n,indexed)));fol_fold_end(&raw);
  def=proof_congruence(equality_axioms.Eq,proof_congruence(boolean.Or,def,proof_refl(p)),proof_refl(p));
  result=equal_chain(under(g,def),result);
  Theorem reindex=set_all_image(n,f,row);
  result=equal_chain(result,under(g,proof_symm(reindex)));
  Theorem range=choice_enumeration_image(a,logic_assume(g));
  Symbol expression=term(quantifiers.AllImpl,set_in(context.Bvar0,ctx_lift(context.Bvar0)),ctx_comp(row,ctx_keep(context.Tail)));
  result=equal_chain(result,fol_object_congruence(range,expression));
  result=match(result,eq_value(eq_value(term(boolean.Or,term(op,a,body),p),p),fold_all_on(a,row)));
  fol_operators_end(folds,3);return result;
}
static Theorem finite_or_bound_at(Symbol a,Symbol body,Symbol p,Theorem finite){
  Theorem result=use("finite-or-fold-upper-bound",a,term(boolean.Pair,p,body),finite);
  FolFold raw;fol_unfold_begin(&raw,require_finite_or_fold(state));
  Symbol value=term(require_finite_or_fold(state),a,body);
  result=match(result,eq_value(eq_value(term(boolean.Or,value,p),p),fold_all_on(a,or_bound_body(body,p))));
  fol_fold_end(&raw);return result;
}
static Theorem finite_or_self_bound(Symbol a,Symbol body,Theorem finite){
  Symbol value=term(require_finite_or_fold(state),a,body),g=get_thm(finite)->x;
  return logic_eq_rewrite(under(g,bool_or_idempotent(value)),finite_or_bound_at(a,body,value,finite));
}
static Theorem or_bounds_equal(Theorem ab,Theorem ba){
  Symbol g=get_thm(ab)->x;ThmBody e=app(get_thm(ab)->y,equality_axioms.Eq),join=app(e.x,boolean.Or);
  Theorem t=logic_eq_symmetry(ba);
  t=equal_chain(t,under(g,bool_or_commutative(join.y,join.x)));
  return equal_chain(t,ab);
}
static Theorem finite_or_fold_singleton(void){
  Symbol a=set_singleton(X),op=require_finite_or_fold(state),value=term(op,a,Y),leaf=ctx_let(X,Y);
  Theorem finite=logic_from_truth(boolean.True,cardinal("finite-singleton",X,Y)),bounds[2];
  FolFold folded;fol_fold_binder_begin(&folded,op,2);
  Symbol targets[]={value,leaf};
  for(unsigned i=0;i<2;++i){
    Symbol p=targets[i],row=or_bound_body(Y,p),comparison=eq_value(term(boolean.Or,leaf,p),p);
    Theorem all=set_all_singleton_equation(X,row),v=fol_value(X,row);
    v=chain(v,fol_equal(get_thm(v)->f,comparison));
    all=chain(all,proof_congruence(conditional.Ite,v,proof_refl(term(boolean.Pair,boolean.True,boolean.False))));
    all=chain(all,proof_symm(eq_proposition(term(boolean.Or,leaf,p),p)));
    Theorem bound=equal_chain(finite_or_bound_at(a,Y,p,finite),under(boolean.True,all));
    bounds[i]=logic_eq_rewrite(under(boolean.True,bool_or_idempotent(p)),i?logic_eq_symmetry(bound):bound);
  }
  Theorem result=logic_close(or_bounds_equal(bounds[1],bounds[0]));fol_fold_end(&folded);return result;
}
static Theorem finite_or_fold_image(void){
  Symbol a=X,f=unary(boolean.P0,Y),p=unary(boolean.P1,Y),im=set_image(a,f),g=unary(require_finite(state),a),
    op=require_finite_or_fold(state),composite=ctx_let(f,ctx_comp(p,ctx_keep(context.Tail))),left=term(op,im,p),right=term(op,a,composite);
  FolFold folded;fol_fold_binder_begin(&folded,op,2);
  Theorem finite=logic_assume(g),fi=cardinal_use("finite-image",a,f,finite);
  Theorem self=finite_or_self_bound(a,composite,finite);
  Theorem transport=set_all_image(a,f,or_bound_body(p,right));
  self=logic_rewrite_reverse(match(self,get_thm(transport)->f),transport);
  Theorem ab=logic_eq_rewrite(self,logic_eq_symmetry(finite_or_bound_at(im,p,right,fi)));
  self=finite_or_self_bound(im,p,fi);
  transport=set_all_image(a,f,or_bound_body(p,left));
  self=logic_rewrite(self,transport);
  Theorem ba=logic_eq_rewrite(match(self,fold_all_on(a,or_bound_body(composite,left))),logic_eq_symmetry(finite_or_bound_at(a,composite,left,finite)));
  Theorem result=or_bounds_equal(ab,ba);fol_fold_end(&folded);return result;
}
static Theorem finite_or_fold_union(void){
  Symbol a=boolean.P0,b=boolean.P1,u=set_union2(a,b),finiteOp=require_finite(state),g=both(unary(finiteOp,a),unary(finiteOp,b)),
    op=require_finite_or_fold(state),av=term(op,a,Y),bv=term(op,b,Y),value=term(op,u,Y),join=term(boolean.Or,av,bv);
  FolFold folded;fol_fold_binder_begin(&folded,op,2);
  Theorem fa=logic_and_left(logic_assume(g)),fb=logic_and_right(logic_assume(g)),fu=cardinal_use("finite-union",a,b,logic_assume(g));
  Theorem bounds[2];Symbol targets[]={value,join};
  for(unsigned i=0;i<2;++i){
    Symbol p=targets[i],row=or_bound_body(Y,p);
    Theorem quant=under(g,set_all_union_equation(a,b,row));
    Theorem la=finite_or_bound_at(a,Y,p,fa),lb=finite_or_bound_at(b,Y,p,fb);
    Theorem joined=logic_eq_congruence(boolean.And,logic_eq_symmetry(la),logic_eq_symmetry(lb));
    Theorem total=finite_or_bound_at(u,Y,p,fu);
    total=equal_chain(total,quant);total=equal_chain(total,joined);
    total=equal_chain(total,under(g,proof_symm(logic_or_bound_split(av,bv,p))));
    Theorem self=under(g,bool_or_idempotent(p));
    bounds[i]=logic_eq_rewrite(self,i?logic_eq_symmetry(total):total);
  }
  Theorem result=or_bounds_equal(bounds[1],bounds[0]);fol_fold_end(&folded);return result;
}
static Symbol fold_product_row(Symbol first,Symbol predicate){
  return ctx_let(term(boolean.Pair,ctx_lift(first),context.Bvar0),ctx_comp(predicate,ctx_keep(context.Tail)));
}
static Symbol or_below(Symbol a,Symbol b){return eq_value(term(boolean.Or,a,b),b);}
static Theorem finite_or_fold_product(void){
  Symbol a=boolean.P0,b=boolean.P1,cart=term(sets.CartProd,a,b),op=require_finite_or_fold(state),finiteOp=require_finite(state),
    g=both(unary(finiteOp,a),unary(finiteOp,b)),nested=term(op,ctx_lift(b),fold_product_row(context.Bvar0,ctx_comp(Y,ctx_keep(context.Tail)))),
    left=term(op,cart,Y),right=term(op,a,nested);
  FolFold folded;fol_fold_binder_begin(&folded,op,2);
  Theorem fa=logic_and_left(logic_assume(g)),fb=logic_and_right(logic_assume(g)),fc=logic_and_left(cardinal_use("finite-product",a,b,logic_assume(g)));

  /* A common upper bound of the rows bounds each pair value. */
  Symbol all=fold_all_on(cart,or_bound_body(Y,right)),z=fol_witness(all,false),h=both(g,set_in(z,cart)),
    i=unary(boolean.P0,z),j=unary(boolean.P1,z),row=fold_product_row(i,Y),inner=term(op,b,row);
  Theorem parts=logic_rewrite(logic_and_right(logic_assume(h)),set_product_membership(z,a,b));
  Theorem coords=logic_and_right(parts),self=finite_or_self_bound(a,nested,fa);
  Theorem bound=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,self),i),logic_and_left(coords),NULL);
  bound=match(bound,or_below(inner,right));
  bound=logic_eq_rewrite(bound,finite_or_bound_at(b,row,right,logic_weaken(h,fb)));
  bound=fol_apply_bounded(fol_all_eliminate(bound,j),logic_and_right(coords),NULL);
  bound=match(bound,or_below(ctx_let(term(boolean.Pair,i,j),Y),right));
  Theorem shape=fol_object_congruence(logic_and_left(parts),ctx_let(context.Bvar0,ctx_comp(Y,ctx_keep(context.Tail))));
  shape=arg(equality_axioms.Eq,arg(boolean.Or,shape,right,false),right,false);
  bound=fol_eq_rewrite_bounded(bound,logic_eq_symmetry(shape),NULL);
  self=fol_all_intro(all,logic_curry(bound));
  Theorem ab=logic_eq_rewrite(self,logic_eq_symmetry(finite_or_bound_at(cart,Y,right,fc)));

  /* Conversely, a common bound of all pair values bounds every row. */
  all=fold_all_on(a,or_bound_body(nested,left));i=fol_witness(all,false);h=both(g,set_in(i,a));
  row=fold_product_row(i,Y);inner=term(op,b,row);
  Symbol rowall=fold_all_on(b,or_bound_body(row,left));j=fol_witness(rowall,false);
  Symbol local=both(h,set_in(j,b)),pair=term(boolean.Pair,i,j);
  Theorem member=bool_implications_conjoin(logic_from_truth(local,proof_equation(eq_reflexive(pair))),
    bool_implications_conjoin(logic_extract(local,set_in(i,a)),logic_and_right(logic_assume(local))));
  Theorem cartlaw=set_product_membership(pair,a,b);
  member=logic_rewrite_reverse(match(member,get_thm(cartlaw)->f),cartlaw);
  self=finite_or_self_bound(cart,Y,fc);
  bound=fol_apply_bounded(fol_all_eliminate(logic_weaken(local,self),pair),member,NULL);
  bound=match(bound,or_below(ctx_let(j,row),left));
  bound=fol_all_intro(rowall,logic_curry(bound));
  bound=logic_eq_rewrite(bound,logic_eq_symmetry(finite_or_bound_at(b,row,left,logic_weaken(h,fb))));
  self=fol_all_intro(all,logic_curry(bound));
  Theorem ba=logic_eq_rewrite(self,logic_eq_symmetry(finite_or_bound_at(a,nested,left,fa)));
  Theorem result=or_bounds_equal(ab,ba);fol_fold_end(&folded);return result;
}
static Theorem finite_choice_or_fold_round(void) {
  Symbol a=X,g=unary(require_finite(state),a),n=unary(require_nat_cardinality(state),a),
    enumeration=require_choice_enumeration(state),graphop=require_choice_enumeration_graph(state),
    f=term(enumeration,ctx_lift(a),context.Bvar0),
    body=ctx_let(f,ctx_comp(Y,ctx_keep(context.Tail)));
  FolOperator ops[]={{enumeration,0,2},{graphop,0,2},{require_nat_cardinality(state),0,1}};
  FolFold folds[3];fol_operators_begin(folds,3,ops);
  Theorem start=eq_law("natural-or-fold-round",n,body);
  Symbol wanted=unary(conditional.RoundBool,term(require_natural_or_fold(state),n,body));
  if(get_thm(start)->out!=wanted){
    FolFold raw;fol_unfold_begin(&raw,require_natural_or_fold(state));
    start=chain(fol_equal(wanted,get_thm(start)->out),start);fol_fold_end(&raw);
  }
  Theorem natural=logic_from_truth(boolean.True,cardinal("nat-cardinality-natural",a,Y));
  Theorem normal=exact(logic_close(use_truth(arithmetic("to-nat-identity",n,Y),natural)));
  Theorem bound=proof_congruence(sets.In,proof_refl(context.Bvar0),proof_diagonal_congruence(context.Lift,normal));
  start=chain(start,proof_congruence(quantifiers.ExistsAnd,bound,proof_refl(body)));
  start=chain(start,proof_symm(set_exists_image(n,f,Y)));
  Theorem same=choice_enumeration_image(a,logic_assume(g));
  Symbol predicate=term(quantifiers.ExistsAnd,set_in(context.Bvar0,ctx_lift(context.Bvar0)),ctx_comp(Y,ctx_keep(context.Tail)));
  Theorem transport=fol_object_congruence(same,predicate);
  Theorem result=equal_chain(under(g,start),transport);
  result=match(result,eq_value(wanted,term(quantifiers.ExistsAnd,set_in(context.Bvar0,ctx_lift(a)),Y)));
  fol_operators_end(folds,3);return result;
}
static Theorem finite_choice_or_fold_recursion_round(void) {
  Symbol a=X,g=unary(require_finite(state),a),n=unary(require_nat_cardinality(state),a),
    enumeration=require_choice_enumeration(state),f=term(enumeration,ctx_lift(a),context.Bvar0),
    body=ctx_let(f,ctx_comp(Y,ctx_keep(context.Tail)));
  FolOperator ops[]={{enumeration,0,2},{require_nat_cardinality(state),0,1}};
  FolFold folds[2];fol_operators_begin(folds,2,ops);
  Theorem natural=logic_from_truth(g,cardinal("nat-cardinality-natural",a,Y));
  Theorem recursion=use("natural-or-fold-recursion",n,body,natural);
  FolFold raw;fol_unfold_begin(&raw,require_natural_or_fold(state));
  recursion=match(recursion,eq_value(term(require_natural_or_fold(state),n,body),or_fold_recursion(n,body)));
  Theorem semantic=use("finite-choice-or-fold-round",a,Y,logic_assume(g));
  Theorem result=equal_chain(map(conditional.RoundBool,logic_eq_symmetry(recursion)),semantic);
  fol_fold_end(&raw);
  fol_operators_end(folds,2);return result;
}
static void boolean_fold_dependencies(const char*name) {
  if(!strcmp(name,"natural-and-fold-split")){
    (void)truth("natural-and-fold-zero",X,Y);(void)truth("natural-and-fold-successor",X,Y);
    (void)set_law("nat-weak-induction",Y,Y);
    const char*deps[]={"to-nat-closed","to-nat-identity","int-natural","to-int-identity","natural-add-interval","int-add-zero-right","int-add-succ-right","int-succ-natural"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)arithmetic(deps[i],X,Y);
    return;
  }
  if(!strcmp(name,"finite-or-fold-singleton")){
    (void)truth("finite-or-fold-upper-bound",X,Y);(void)cardinal("finite-singleton",X,Y);(void)set_all_singleton(X,Y);return;
  }
  if(!strcmp(name,"finite-or-fold-product")){
    (void)truth("finite-or-fold-upper-bound",X,Y);(void)cardinal("finite-product",X,Y);
    (void)set_product_membership(X,Y,X);return;
  }
  if(!strcmp(name,"natural-or-fold-scale")){
    (void)truth("natural-or-fold-zero",X,Y);(void)truth("natural-or-fold-successor",X,Y);
    (void)set_law("nat-weak-induction",Y,Y);return;
  }
  if(!strcmp(name,"finite-or-fold-scale")){
    (void)truth("natural-or-fold-scale",X,Y);(void)cardinal("nat-cardinality-natural",X,Y);return;
  }
  if(!strcmp(name,"finite-or-fold-image")||!strcmp(name,"finite-or-fold-union")){
    (void)truth("finite-or-fold-upper-bound",X,Y);
    bool image=!strcmp(name,"finite-or-fold-image");
    (void)cardinal(image?"finite-image":"finite-union",X,Y);
    if(image)(void)set_all_image(X,Y,X);else (void)set_all_union_equation(X,Y,X);
    return;
  }
  if(!strcmp(name,"finite-or-fold-upper-bound")){
    (void)truth("natural-or-fold-upper-bound",X,Y);
    (void)cardinal("finite-choice-enumeration",X,Y);(void)cardinal("nat-cardinality-natural",X,Y);
    (void)fun_graph_range(state,X,Y);(void)set_all_image(X,Y,X);return;
  }
  if(!strcmp(name,"natural-or-fold-upper-bound")){
    (void)truth("natural-or-fold-zero",X,Y);(void)truth("natural-or-fold-successor",X,Y);
    (void)set_law("nat-weak-induction",Y,Y);(void)set_all_empty(Y);(void)set_all_insert(X,X,Y);
    (void)logic_or_bound_split(X,Y,boolean.P0);return;
  }
  if(!strcmp(name,"finite-choice-or-fold-recursion-round")){
    (void)truth("finite-choice-or-fold-round",X,Y);
    (void)truth("natural-or-fold-recursion",X,Y);
    return;
  }
  if(!strcmp(name,"natural-or-fold-recursion")){
    (void)truth("natural-or-fold-zero",X,Y);(void)truth("natural-or-fold-successor",X,Y);
    (void)set_law("nat-recursion-zero",X,Y);(void)set_law("nat-recursion-successor",X,Y);
    (void)set_law("nat-weak-induction",Y,Y);
    return;
  }
  if(!strcmp(name,"finite-choice-or-fold-round")){
    (void)truth("natural-or-fold-round",X,Y);
    (void)cardinal("finite-choice-enumeration",X,Y);
    (void)cardinal("nat-cardinality-natural",X,Y);
    (void)arithmetic("to-nat-identity",X,Y);
    (void)set_exists_image(X,Y,X);
    (void)fun_graph_range(state,X,Y);
    return;
  }
  if(!strncmp(name,"natural-or-fold-",16)||!strncmp(name,"list-or-fold-",13)){
    if(!strcmp(name,"natural-or-fold-zero"))(void)truth("natural-and-fold-zero",X,Y);
    else if(!strcmp(name,"natural-or-fold-successor"))(void)truth("natural-and-fold-successor",X,Y);
    else if(!strcmp(name,"natural-or-fold-singleton")){(void)truth("natural-or-fold-successor",X,Y);(void)truth("natural-or-fold-zero",X,Y);}
    else if(!strcmp(name,"natural-or-fold-head"))(void)truth("natural-and-fold-head",X,Y);
    else if(!strcmp(name,"natural-or-fold-congruence"))(void)truth("natural-and-fold-congruence",X,Y);
    else if(!strcmp(name,"list-or-fold-empty"))(void)truth("list-and-fold-empty",X,Y);
    else if(!strcmp(name,"list-or-fold-raw-cons"))(void)truth("list-and-fold-raw-cons",X,Y);
    else if(!strcmp(name,"list-or-fold-raw-concat"))(void)truth("list-and-fold-raw-concat",X,Y);
    else if(!strcmp(name,"list-or-fold-indexed"))return;
    else (void)truth(!strcmp(name,"natural-or-fold-round")?"natural-and-fold-round":"list-and-fold-round",X,Y);
    if(strstr(name,"round"))(void)quant_bounded_duality(X,Y);
    return;
  }
  if(strncmp(name,"natural-and-fold-",17)&&strncmp(name,"list-and-fold-",14))return;
  if(!strncmp(name,"natural-and-fold-",17)||!strcmp(name,"list-and-fold-empty")){
    (void)set_law("nat-zero",X,Y);(void)set_law("nat-recursion-zero",X,Y);
    (void)arithmetic("to-nat-identity",X,Y);
    if(strcmp(name,"natural-and-fold-zero")&&strcmp(name,"list-and-fold-empty")){
      (void)set_law("nat-successor",X,Y);(void)set_law("nat-recursion-successor",X,Y);
    }
  }
  if(!strcmp(name,"natural-and-fold-round")){
    (void)arithmetic("to-nat-closed",X,Y);
    (void)set_law("nat-weak-induction",Y,Y);
    (void)set_all_empty(Y);(void)set_all_insert(X,X,Y);
  }
  if(!strcmp(name,"natural-and-fold-round-map"))(void)set_law("nat-weak-induction",Y,Y);
  if(!strcmp(name,"natural-and-fold-head"))(void)set_law("nat-weak-induction",Y,Y);
  if(!strcmp(name,"natural-and-fold-congruence"))(void)arithmetic("nat-recursion-congruence",X,Y);
  if(!strcmp(name,"list-and-fold-raw-cons")){
    const char*deps[]={"natural-and-fold-head","natural-and-fold-congruence","list-cons-length","list-length-natural","list-cons-valid","to-list-identity","list-cons-head","list-cons-tail-value"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)truth(deps[i],X,Y);
    (void)arithmetic("to-nat-identity",X,Y);
  }
  if(!strcmp(name,"list-and-fold-normalized")){
    (void)truth("to-list-idempotent",X,Y);(void)truth("list-length-normalized",X,Y);
  }
  if(!strcmp(name,"list-and-fold-raw-concat")){
    const char*deps[]={"list-and-fold-normalized","list-and-fold-raw-cons","list-and-fold-empty","list-structural-induction","list-cons-concat","list-cons-normalized","list-concat-normalized","list-concat-empty-left"};
    for(unsigned i=0;i<sizeof(deps)/sizeof(*deps);++i)(void)truth(deps[i],X,Y);
  }
  if(!strcmp(name,"list-and-fold-empty"))(void)truth("list-length-empty",X,Y);
  if(!strcmp(name,"list-and-fold-round")){
    (void)truth("natural-and-fold-round",X,Y);
    const char*names[]={"list-length-natural","list-length-normalized","to-list-valid"};
    for(unsigned i=0;i<3;++i)(void)truth(names[i],X,Y);
  }
  if(!strcmp(name,"list-and-fold-cons")||!strcmp(name,"list-and-fold-concat")){
    (void)truth("list-and-fold-round",X,Y);(void)truth("to-list-identity",X,Y);
    if(!strcmp(name,"list-and-fold-cons")){
      (void)truth("list-cons-valid",X,Y);(void)list_cons_image(state,X,Y);
    }else{
      (void)truth("list-concat-valid",X,Y);(void)truth("list-concat-image",X,Y);
      (void)set_all_union_equation(X,Y,X);
    }
  }
}
