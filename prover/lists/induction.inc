/* Structural induction derives from strong natural induction on list length.
 * The public predicate is always evaluated on toList; no malformed-list case
 * is silently assumed away. */
static Theorem oriented_structural_induction(bool fromLast){
 const char *name=fromLast?"list-snoc-induction":"list-structural-induction";
 Symbol op=definition_require(state,&list_challenge(name)->recipe),p=get_thm(opened(op,X,X))->f,guard=app(p,boolean.Impl).x,
  output=app(p,boolean.Impl).y,base=app(guard,boolean.And).x,extendStep=app(guard,boolean.And).y,
  b=context.Bvar0;
 FolOperator tailOp={require_list_tail(state),0,1};FolFold tailFold;fol_operators_begin(&tailFold,1,&tailOp);
 FolOperator lastOps[]={{require_list_snoc(state),0,2},{require_list_prefix(state),0,2},{require_list_last_or(state),0,2}};
 FolFold lastFolds[3];
 if(fromLast)fol_operators_begin(lastFolds,3,lastOps);
 Symbol twoTail=ctx_comp(context.Tail,context.Tail),body=ctx_comp(X,ctx_keep(twoTail)),
  predicate=term(quantifiers.AllImpl,eq_value(len(b),ctx_lift(b)),
    unary(conditional.RoundBool,ctx_let(norm(b),body)));
 Theorem induction=set_law("nat-induction",predicate,predicate);
 Symbol premise=app(get_thm(induction)->f,boolean.Impl).x,n=fol_witness(premise,false);
 Symbol natn=nat(n),ng=both(guard,natn);Theorem stepEval=fol_evaluate(n,app(premise,quantifiers.AllImpl).y);
 ThmBody step=app(get_thm(stepEval)->f,boolean.Impl);Symbol ngih=both(ng,step.x),q=step.y,l=fol_witness(q,false),bound=eq_value(len(l),n),g=both(ngih,bound),zero=eq_value(len(l),boolean.False);
 Theorem cases=logic_from_truth(g,proof_symm(bool_or_complement(zero)));
 Symbol gz=both(g,zero),gn=both(g,neg(zero));
 Theorem empty=list_empty_from_length(state,l,logic_extract(gz,zero));
 Theorem emptyValue=fol_predicate_congruence(empty,X);
 Theorem baseValue=proof_trans(ite_round_definition(ctx_let(boolean.False,X)),fol_evaluate(boolean.False,X));
 Theorem yes=fol_eq_rewrite_bounded(fol_rewrite(logic_extract(gz,base),baseValue),logic_eq_symmetry(emptyValue),NULL);
 const char *split=fromLast?"list-nonempty-snoc-decomposition":"list-nonempty-decomposition";
 Theorem decomposition=use_truth(list_truth(state,split,l,Y),logic_extract(gn,neg(zero)));
 Symbol remainder=fromLast?term(require_list_prefix(state),l,set_bigunion(len(l))):unary(require_list_tail(state),l);
 Symbol item=fromLast?term(require_list_last_or(state),l,boolean.False):at(norm(l),boolean.False);
 Symbol tailLength=len(remainder);
 Theorem length=logic_and_left(decomposition),word=logic_and_right(decomposition);
 Theorem self=logic_from_truth(gn,proof_equation(eq_reflexive(tailLength)));
 Theorem membership=logic_or_intro(self,set_in(tailLength,tailLength),true);
 membership=fol_rewrite_reverse(membership,exact(set_law("successor-membership",tailLength,tailLength)));
 membership=fol_eq_rewrite_bounded(membership,logic_eq_argument(sets.In,logic_eq_symmetry(length),tailLength,true),NULL);
 membership=fol_eq_rewrite_bounded(membership,logic_eq_argument(sets.In,logic_extract(gn,bound),tailLength,true),NULL);
 Theorem previous=fol_all_eliminate(logic_extract(gn,step.x),tailLength);
 previous=logic_apply(previous,membership);previous=fol_all_eliminate(previous,remainder);
 previous=logic_apply(previous,logic_from_truth(gn,proof_equation(eq_reflexive(tailLength))));
 Symbol args=fromLast?term(boolean.Pair,remainder,item):term(boolean.Pair,item,remainder);
 Theorem rule=fol_all_eliminate(logic_extract(gn,extendStep),args);
 ThmBody implication=app(get_thm(rule)->y,boolean.Impl);previous=fol_align_conclusion(previous,implication.x);
 Theorem no=logic_apply(rule,previous);
 Theorem transport=fol_predicate_congruence(logic_eq_symmetry(word),X);
 no=fol_eq_rewrite_bounded(no,transport,NULL);
 Symbol wanted=get_thm(fol_evaluate(norm(l),X))->f;
 yes=fol_align_conclusion(yes,wanted);no=fol_align_conclusion(no,wanted);
 Theorem at=logic_or_cases(cases,yes,no);at=logic_curry(at);
 Theorem all=fol_all_intro(q,at);all=logic_curry(all);
 all=fol_all_intro(premise,logic_curry(all));
 Theorem result=use_truth(induction,all);
 Symbol value=fol_witness(output,false),size=len(value);
 result=fol_all_eliminate(result,size);
 result=logic_apply(result,logic_from_truth(guard,list_truth(state,"list-length-natural",value,Y)));
 result=fol_all_eliminate(result,value);
 result=logic_apply(result,logic_from_truth(guard,proof_equation(eq_reflexive(size))));
 result=proof_equation(fol_all_intro(output,result));
 if(fromLast)fol_operators_end(lastFolds,3);
 fol_operators_end(&tailFold,1);return result;
}
static Theorem structural_induction(void){return oriented_structural_induction(false);}
static Theorem snoc_induction(void){return oriented_structural_induction(true);}
