/* Counting indexed positions, independent of graphs or any certificate
 * format. The only induction is the finite sum's mathematical recurrence. */
static Symbol ff_row(Symbol n,Symbol body){return product(set_singleton(n),unary(require_to_nat(state),ctx_let(n,body)));}
static Symbol ff_body(Symbol body){return product(set_singleton(context.Bvar0),unary(require_to_nat(state),body));}
static Symbol ff_domain(Symbol n,Symbol body){return set_iunion(n,ff_body(body));}
static Symbol ff_step(Symbol body){return term(require_integer_add(state),unary(boolean.P1,context.Bvar0),unary(require_to_nat(state),ctx_let(unary(boolean.P0,context.Bvar0),fc_rebase(body))));}
static Symbol ff_sum(Symbol n,Symbol body){return term(require_natural_recursion(state),fc_pair(boolean.False,n),ff_step(body));}
static Symbol ff_claim(Symbol n,Symbol body){Symbol d=ff_domain(n,body);return and(is_finite(d),eq_value(cardinality(d),ff_sum(n,body)));}
/* The first projection determines the row. */
static Theorem ff_first(Symbol n,Symbol b,Symbol z,Theorem member){
 Theorem p=logic_rewrite(member,set_product_membership(z,set_singleton(n),b));
 return logic_rewrite(logic_and_left(logic_and_right(p)),set_singleton_membership(unary(boolean.P0,z),n));
}
static Theorem ff_disjoint(Symbol n,Symbol body,Symbol g){
 Symbol d=ff_domain(n,body),row=ff_row(n,body),length=unary(require_to_nat(state),ctx_let(n,body));
 Theorem def=set_disjoint_definition(d,row);Symbol q=get_thm(def)->f,z=fol_witness(q,false),h=and(g,set_in(z,d)),k=and(h,set_in(z,row));
 Theorem present=logic_rewrite(logic_extract(k,set_in(z,d)),set_iunion_membership(z,n,ff_body(body)));Symbol i=fol_witness(get_thm(present)->y,true);Theorem parts=fol_exists_eliminate(present);
 Theorem inner=matched(logic_and_right(parts),set_in(z,ff_row(i,body)));
 Theorem first=ff_first(i,unary(require_to_nat(state),ctx_let(i,body)),z,inner),last=ff_first(n,length,z,logic_and_right(logic_assume(k)));
 Theorem same=fc_eq_chain(logic_eq_symmetry(first),last),im=fc_rewrite(logic_and_left(parts),logic_eq_argument(sets.In,same,n,false));
 Theorem absent=refute_last(im,logic_from_truth(k,fc_law("membership-irreflexive",false,n,Y)));
 return logic_rewrite_reverse(fol_all_intro(q,logic_curry(absent)),def);
}
static Theorem ff_induction_step(Symbol n,Theorem number,Theorem hypothesis){
 Symbol g=get_thm(number)->x,body=Y,d=ff_domain(n,body),r=ff_row(n,body),length=unary(require_to_nat(state),ctx_let(n,body)),join=set_union2(d,r),add=require_integer_add(state);
 hypothesis=matched(hypothesis,ff_claim(n,body));
 Theorem rowcard=fc_use(fc_cardinal("cardinality-invariant",length,r),logic_from_truth(g,fc_cardinal("equipotence-product-row",n,length)));
 rowcard=fc_eq_chain(logic_eq_symmetry(rowcard),logic_from_truth(g,fc_cardinal("natural-cardinality",ctx_let(n,body),Y)));
 Theorem rownat=logic_from_truth(g,fc_law("to-nat-closed",true,ctx_let(n,body),Y));
 Theorem rowfinite=fc_rewrite(rownat,fol_object_congruence(logic_eq_symmetry(rowcard),unary(require_natural(state),context.Bvar0)));rowfinite=matched(rowfinite,is_finite(r));
 Theorem joined=fc_use(fc_cardinal("finite-disjoint-union",d,r),bool_implications_conjoin(logic_and_left(hypothesis),bool_implications_conjoin(rowfinite,ff_disjoint(n,body,g))));
 Theorem split=proof_congruence(sets.Iunion,opened(require_successor(state),n,n),proof_refl(ff_body(body)));split=fc_chain(split,set_iunion_insert(n,ff_body(body),n));split=fc_chain(split,proof_congruence(sets.Union2,proof_refl(d),fol_value(n,ff_body(body))));
 split=fc_chain(split,fol_equal(get_thm(split)->f,join));
 Theorem finite=fc_rewrite(logic_and_left(joined),fol_object_congruence(fc_under(g,proof_symm(split)),is_finite(context.Bvar0)));
 Theorem sum=fc_eq_chain(fc_under(g,proof_diagonal_congruence(require_cardinality(state),split)),logic_and_right(joined));
 sum=fc_eq_chain(sum,fol_object_congruence(logic_and_right(hypothesis),term(add,context.Bvar0,ctx_lift(cardinality(r)))));
 sum=fc_eq_chain(sum,fol_object_congruence(rowcard,term(add,ctx_lift(ff_sum(n,body)),context.Bvar0)));
 Theorem rec=fc_use(fc_law("nat-recursion-successor",false,fc_pair(boolean.False,n),ff_step(body)),number);ThmBody e=fc_view(get_thm(rec)->y,equality_axioms.Eq),call=fc_view(e.y,context.Let);
 rec=fc_eq_chain(rec,fc_under(g,fol_value(call.x,call.y)));sum=fc_eq_chain(sum,logic_eq_symmetry(rec));
 return bool_implications_conjoin(finite,sum);
}
static Theorem natural_fiber_cardinality(void){
 FolOperator ops[]={{require_cardinality(state),0,1},{require_natural_recursion(state),2,2},{require_successor(state),0,1},{require_natural(state),0,1},{require_to_nat(state),0,1},{require_integer_add(state),0,2},{sets.CartProd,0,2},{sets.Singleton,0,1}};FolFold folds[8];fol_operators_begin(folds,8,ops);
 Theorem empty=set_iunion_empty(ff_body(Y)),finite=logic_from_truth(boolean.True,fc_cardinal("finite-empty",X,Y));
 finite=fc_rewrite(finite,fol_object_congruence(fc_under(boolean.True,proof_symm(empty)),is_finite(context.Bvar0)));
 Theorem card=fc_chain(proof_diagonal_congruence(require_cardinality(state),empty),fc_exact(fc_cardinal("cardinality-empty",X,Y))),rec=fc_exact(fc_law("nat-recursion-zero",false,boolean.False,ff_step(Y)));
 card=fc_chain(card,proof_symm(rec));Theorem base=logic_close(bool_implications_conjoin(finite,fc_under(boolean.True,card)));
 Theorem all=arithmetic_natural_induction(state,ff_claim(context.Bvar0,fc_rebase(Y)),base,ff_induction_step,require_to_nat(state));
 Symbol n=unary(require_to_nat(state),X);Theorem result=fc_use(logic_close(fol_all_eliminate(logic_from_truth(boolean.True,all),n)),logic_from_truth(boolean.True,fc_law("to-nat-closed",true,X,Y)));
 result=matched(result,ff_claim(n,Y));fol_operators_end(folds,8);return logic_close(result);
}
