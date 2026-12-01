/* Add the outgoing sum to the signed score sum. The two summands
 * cancel pointwise, then reindexing identifies incoming and outgoing. */
typedef struct {Symbol incoming,outgoing,added,normalized;} TransferLine;

static Theorem transfer_line(Symbol i,Symbol guard,void *opaque){
 TransferLine *q=opaque;
 Symbol f=ctx_let(i,q->incoming),h=ctx_let(i,q->outgoing);
 Symbol add=require_integer_add(state),sub=require_integer_sub(state);
 Symbol left=term(add,term(sub,f,h),un(to_int,h)),right=un(to_int,f);
 Theorem first=fol_value(i,q->added),second=fol_value(i,q->normalized);
 first=proof_trans(first,fol_equal(get_thm(first)->f,left));
 second=proof_trans(second,fol_equal(get_thm(second)->f,right));
 Theorem cancel=integer_additive_equation(state,left,right);
 return guarded_exact(guard,proof_trans(proof_trans(first,cancel),proof_symm(second)));
}

static Theorem finite_sum_transfers(void){
 Symbol target=definition_require(state,&arithmetic_challenge("integer-finite-sum-transfers")->recipe);
 ThmBody root=app(get_thm(opened(target,X,Y))->f,boolean.Impl),equal=app(root.y,equality_axioms.Eq);
 Symbol sum=require_integer_finite_sum(state),add=require_integer_add(state),sub=require_integer_sub(state);
 ThmBody score=app(equal.x,sum),difference=app(score.y,sub);
 Symbol n=score.x,p=un(boolean.P1,X),zero=boolean.False,g=root.x;
 Theorem given=logic_assume(g),natural=logic_and_left(given),permutation=logic_and_right(given);
 Symbol totals[]= {term(boolean.Pair,n,n),term(boolean.Pair,p,Y)};
 Theorem reindex=interval_law(g,"integer-finite-sum-reindex",totals[0],totals[1]);
 Theorem permuted=interval_apply(reindex,bool_implications_conjoin(bool_implications_conjoin(natural,natural),permutation));
 ThmBody sums=app(get_thm(permuted)->y,equality_axioms.Eq);
 ThmBody inbound=app(sums.x,sum),outbound=app(sums.y,sum);
 Theorem split=interval_law(g,"integer-finite-sum-add",n,term(boolean.Pair,score.y,outbound.y));
 split=interval_apply(split,natural);
 Symbol added=term(add,score.y,outbound.y);
 TransferLine line={difference.x,difference.y,added,inbound.y};
 Theorem replace=finite_sum_agree(n,added,inbound.y,g,transfer_line,&line);
 Theorem all=finite_sum_join(finite_sum_join(logic_eq_symmetry(split),replace),permuted);
 Symbol tally=sums.y;
 Theorem remove=argument_first(sub,all,tally);
 Symbol lhs=term(sub,term(add,equal.x,tally),tally),rhs=term(sub,tally,tally);
 Theorem normalized=guarded_exact(g,integer_additive_equation(state,lhs,un(to_int,equal.x)));
 Theorem typed=interval_apply(interval_law(g,"integer-finite-sum-closed",n,score.y),natural);
 Theorem definition=opened(sum,n,score.y);
 typed=fol_rewrite_reverse(typed,proof_diagonal_congruence(integer,definition));
 Theorem identity=interval_apply(interval_law(g,"to-int-identity",equal.x,Y),typed);
 Theorem start=logic_eq_symmetry(finite_sum_join(normalized,identity));
 Theorem stop=guarded_exact(g,integer_additive_equation(state,rhs,zero));
 return interval_match(finite_sum_join(finite_sum_join(start,remove),stop),root.y);
}
