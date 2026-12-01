/* Prefix counting is a list/function interface, independent of colors. */
#include "definitions/auxiliary.h"
static Symbol count_index_body(Symbol word,Symbol predicate){
  return ctx_let(at(ctx_lift(norm(word)),context.Bvar0),ctx_comp(predicate,ctx_keep(context.Tail)));
}
static Theorem prefix_count_cons(void){
  Symbol a=boolean.P0,l=boolean.P1,n=unary(boolean.P0,Y),p=unary(boolean.P1,Y),
    cons=require_list_cons(state),succ=require_successor(state),card=require_cardinality(state),
    next=require_natural_successor(state),select=require_select(state),word=term(cons,a,l),
    body=count_index_body(word,p),tail=count_index_body(l,p),
    shift=ctx_let(unary(succ,context.Bvar0),ctx_comp(body,ctx_keep(context.Tail))),
    g=both(nat(n),set_subset(n,len(l)));
  FolOperator ops[]={{cons,0,2},{require_to_list(state),0,1},{require_list_length(state),0,1},
    {require_graph_apply(state),0,2},{select,2,2},{card,0,1},{next,0,1},{succ,0,1},{require_natural(state),0,1}};
  FolFold folds[9],data;fol_operators_begin(folds,9,ops);fol_fold_function_data_begin(&data,select);
  Theorem normal=exact(logic_close(use("to-list-identity",word,Y,
    logic_from_truth(boolean.True,truth("list-cons-valid",a,l)))));
  Theorem head=chain(proof_congruence(require_graph_apply(state),normal,proof_refl(boolean.False)),eq_law("list-cons-head",a,l));
  head=chain(fol_value(boolean.False,body),proof_congruence(context.Let,head,proof_refl(p)));
  Symbol all=term(quantifiers.AllImpl,set_in(context.Bvar0,ctx_lift(n)),eq_value(shift,tail)),
    i=fol_witness(all,false),h=both(g,set_in(i,n)),si=unary(succ,i);
  Theorem bound=logic_apply(bool_implication_transitive(logic_extract(h,set_subset(n,len(l))),
    set_subset_eliminate(i,n,len(l))),logic_and_right(logic_assume(h)));
  Theorem value=equal_chain(under(h,proof_congruence(require_graph_apply(state),normal,proof_refl(si))),
    use("list-cons-tail-value",term(boolean.Pair,a,l),i,bound));
  value=fol_object_congruence(value,ctx_let(context.Bvar0,ctx_comp(p,ctx_keep(context.Tail))));
  Theorem first=chain(fol_value(i,shift),fol_value(si,body)),last=fol_value(i,tail);
  value=equal_chain(equal_chain(under(h,first),value),under(h,proof_symm(last)));
  value=match(value,eq_value(ctx_let(i,shift),ctx_let(i,tail)));
  Theorem pointwise=fol_all_intro(all,logic_curry(value));
  Theorem same=use_truth(proof_equation(set_select_congruence(n,shift,tail)),pointwise);
  same=map(card,same);
  Theorem rule=external(cardinal_challenge("natural-filter-shift"),require_cardinal_theorem,n,body);
  Theorem result=use_truth(rule,logic_extract(g,nat(n)));
  Symbol old=unary(card,set_select(n,shift));
  result=equal_chain(result,under(g,ite_rewrite(head,proof_refl(unary(next,old)),proof_refl(old))));
  result=equal_chain(result,fol_object_congruence(same,ite(ctx_lift(ctx_let(a,p)),unary(next,context.Bvar0),context.Bvar0)));
  fol_fold_end(&data);fol_operators_end(folds,9);return result;
}
static Theorem prefix_rank_cons(void){
  Symbol a=boolean.P0,l=boolean.P1,n=unary(boolean.P0,Y),p=unary(boolean.P1,Y),
    cons=require_list_cons(state),succ=require_successor(state),next=require_natural_successor(state),
    word=term(cons,a,l),size=len(l),sn=unary(succ,n),g=both(nat(n),set_subset(n,size)),
    body=count_index_body(word,p),tail=count_index_body(l,p);
  FolOperator ops[]={{cons,0,2},{require_to_list(state),0,1},{require_list_length(state),0,1},
    {require_graph_apply(state),0,2},{require_select(state),2,2},{require_cardinality(state),0,1},
    {require_nat_cardinality(state),0,1},{next,0,1},{succ,0,1},{require_natural(state),0,1},{require_to_nat(state),0,1}};
  FolFold folds[11],data;fol_operators_begin(folds,11,ops);fol_fold_function_data_begin(&data,require_select(state));
  Theorem number=logic_and_left(logic_assume(g)),length_number=logic_from_truth(g,truth("list-length-natural",l,Y));
  Theorem ordn=logic_and_left(fol_rewrite(number,opened(require_natural(state),n,n))),
    ordsize=logic_and_left(fol_rewrite(length_number,opened(require_natural(state),size,size)));
  Theorem order=use_truth(set_law("ordinal-successor-subset",n,size),bool_implications_conjoin(ordn,ordsize));
  Theorem upper=fol_eq_rewrite_bounded(logic_and_right(logic_assume(g)),order,NULL);
  Theorem normal=use_truth(arithmetic("to-nat-identity",size,Y),length_number);
  Theorem length=equal_chain(under(g,chain(eq_law("list-cons-length",a,l),opened(next,size,size))),map(succ,normal));
  upper=fol_eq_rewrite_bounded(upper,arg(sets.Subset,logic_eq_symmetry(length),sn,true),NULL);
  Theorem next_number=use_truth(set_law("nat-successor",n,Y),number);
  Theorem left=use_truth(external(cardinal_challenge("natural-filter-restrict"),require_cardinal_theorem,len(word),term(boolean.Pair,sn,body)),bool_implications_conjoin(next_number,upper));
  Theorem right=use_truth(external(cardinal_challenge("natural-filter-restrict"),require_cardinal_theorem,size,term(boolean.Pair,n,tail)),logic_assume(g));
  Theorem result=equal_chain(left,use("list-prefix-count-cons",X,Y,logic_assume(g)));
  result=equal_chain(result,fol_object_congruence(logic_eq_symmetry(right),ite(ctx_lift(ctx_let(a,p)),unary(next,context.Bvar0),context.Bvar0)));
  fol_fold_end(&data);fol_operators_end(folds,11);return result;
}

/* No new counting induction: specialize the bounded rank theorem at the full
 * length and erase its two redundant intersections. */
static Theorem filter_count_cons(void){
  Symbol a=boolean.P0,l=boolean.P1,cons=require_list_cons(state),word=term(cons,a,l),n=len(l),
    nc=require_nat_cardinality(state),next=require_natural_successor(state),succ=require_successor(state),
    meet=require_intersection(state),body=count_index_body(word,Y),tail=count_index_body(l,Y),
    left=set_select(len(word),body),right=set_select(n,tail);
  FolOperator ops[]={{cons,0,2},{require_to_list(state),0,1},{require_list_length(state),0,1},
    {require_graph_apply(state),0,2},{require_select(state),2,2},{nc,0,1},{next,0,1},{succ,0,1},{require_natural(state),0,1},{meet,0,2}};
  FolFold folds[10];fol_operators_begin(folds,10,ops);
  Theorem number=logic_from_truth(boolean.True,truth("list-length-natural",l,Y));
  Theorem identity=exact(logic_close(use_truth(arithmetic("to-nat-identity",n,Y),number)));
  Theorem size=chain(eq_law("list-cons-length",a,l),opened(next,n,n));
  size=chain(size,proof_diagonal_congruence(succ,identity));
  Theorem premise=bool_implications_conjoin(number,logic_from_truth(boolean.True,set_subset_reflexive(n)));
  Theorem result=use("list-prefix-rank-cons",X,term(boolean.Pair,n,Y),premise);
  Theorem dropLeft=use_truth(proof_equation(set_lattice_selected(false,left,len(word))),
    logic_from_truth(boolean.True,set_select_subset(len(word),body)));
  Theorem dl=chain(proof_congruence(meet,proof_refl(left),proof_symm(size)),exact(logic_close(dropLeft)));
  Theorem dropRight=use_truth(proof_equation(set_lattice_selected(false,right,n)),
    logic_from_truth(boolean.True,set_select_subset(n,tail)));
  Theorem dr=proof_diagonal_congruence(nc,exact(logic_close(dropRight)));
  result=equal_chain(under(boolean.True,proof_symm(proof_diagonal_congruence(nc,dl))),result);
  result=equal_chain(result,under(boolean.True,ite_rewrite(proof_refl(ctx_let(a,Y)),proof_diagonal_congruence(next,dr),dr)));
  fol_operators_end(folds,10);return logic_close(result);
}
