/* Ordinary finitary justification of the choice-defined tree evaluator.
 * No computation-specific assumptions: rows inspect only strict descendants. */
#include "internal.h"
#include <string.h>
#include "prover/core/lemma-store.h"
#include "definitions/four-color/bulk-tables.h"
#include "prover/sets/pairs.h"
#include "prover/sets/theorems.h"
#include "prover/sets/graphs.h"
#include "prover/logic/ite-rewrite.h"

static Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
static Symbol p0(Symbol a){return unary(boolean.P0,a);}
static Symbol p1(Symbol a){return unary(boolean.P1,a);}
static Theorem chain(Theorem a,Theorem b){
 a=proof_equation(a);b=proof_equation(b);ThmBody x=*get_thm(a),y=*get_thm(b);
 if(x.f!=y.out)a=proof_trans(a,fol_equal(x.f,y.out));
 return proof_trans(a,b);
}
static Theorem under(Symbol g,Theorem t){return logic_from_truth(g,proof_equation(eq_introduce(proof_equation(t))));}
static Theorem eqchain(Theorem a,Theorem b){
 ThmBody x=view(get_thm(a)->y,equality_axioms.Eq),y=view(get_thm(b)->y,equality_axioms.Eq);
 if(x.y!=y.x)a=logic_eq_transitive(a,under(get_thm(a)->x,fol_equal(x.y,y.x)));
 return logic_eq_transitive(a,b);
}
static Theorem use(Theorem law,Theorem premise){
 law=proof_equation(law);ThmBody h=view(get_thm(law)->f,boolean.Impl);
 return logic_apply(logic_from_truth(get_thm(premise)->x,law),fol_align_conclusion(premise,h.x));
}
static Theorem fact(DefinitionState*s,const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=set_theory_challenge(name);
 Theorem t=require_set_theory_theorem(s,c);
 return proof_equation(proof_template_instantiate(chain(t,opened(definition_require(s,&c->recipe),X,Y)),a,b));
}
static Theorem subset_at(Theorem subset,Theorem member,Symbol x,Symbol a,Symbol b){
 subset=fol_align_conclusion(subset,set_subset(a,b));
 member=fol_align_conclusion(member,set_in(x,a));
 return logic_apply(bool_implication_transitive(subset,set_subset_eliminate(x,a,b)),member);
}
static Theorem selected(Theorem yes,Symbol a,Symbol b){
 Symbol c=get_thm(yes)->y;
 Theorem t=chain(ite_same_then(c,a,b,a),ite_diagonal(c,a));
 return use(proof_equation(eq_conditional_intro(c,ite(c,a,b),a,t)),logic_rewrite(yes,logic_proposition(c)));
}
static Theorem select_no(Theorem no,Symbol c,Symbol a,Symbol b){
 return eqchain(under(get_thm(no)->x,proof_symm(ite_swap(c,b,a))),selected(no,b,a));
}
/* Under G, changing a branch requires its equality only under G && test. */
static Theorem branch_equality(Symbol g,Symbol test,Symbol a,Symbol b,Symbol other,Theorem yes){
 Symbol positive=both(g,test),negative=both(g,unary(boolean.Not,test));
 Theorem first=eqchain(selected(logic_extract(positive,test),a,other),yes);
 first=eqchain(first,logic_eq_symmetry(selected(logic_extract(positive,test),b,other)));
 Theorem second=select_no(logic_extract(negative,unary(boolean.Not,test)),test,a,other);
 second=eqchain(second,logic_eq_symmetry(select_no(logic_extract(negative,unary(boolean.Not,test)),test,b,other)));
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(test))),first,second);
}
Theorem four_color_bulk_rule_locality(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();
 Symbol tc=require_transitive_closure(s),kp=require_kuratowski_pair(s),up=require_kuratowski_unpair(s),rule=four_color_bulk_rule_require(s);
 /* Prepare before opening scopes: nested named prerequisites must not depend
  * on the caller's folded representation. */
 fact(s,"kuratowski-descendants",X,Y);fact(s,"tc-transitive",X,Y);fact(s,"tc-least",X,Y);
 FolOperator ops[]={{tc,0,1},{kp,0,2},{up,0,1}};FolFold folds[3];fol_operators_begin(folds,3,ops);
 Symbol node=p0(X),g=p1(X),model=Y,d=unary(tc,node),h=fun_restrict(g,d),
   payload=p1(unary(up,node)),children=unary(up,payload),l=p0(children),r=p1(children),
   inner=term(kp,l,r),code=term(kp,boolean.True,inner),test=eq_value(node,code),
   guard=both(fun_function(g),set_subset(d,fun_domain(g))),local=both(guard,test);
 Theorem code_eq=logic_extract(local,test);
 Theorem desc=logic_from_truth(local,fact(s,"kuratowski-descendants",boolean.True,inner));
 Theorem in_d=logic_and_right(desc);
 Theorem change=fol_object_congruence(logic_eq_symmetry(code_eq),unary(tc,context.Bvar0));
 in_d=logic_eq_rewrite(in_d,logic_eq_argument(sets.In,change,inner,true));
 Theorem trans=logic_from_truth(local,fact(s,"tc-transitive",node,Y));
 trans=fol_align_conclusion(trans,set_subset(set_bigunion(d),d));
 Symbol z=set_subset_witness(inner,d),zg=both(local,set_in(z,inner));
 Theorem member=set_theory_transitive_member(d,inner,z,logic_weaken(zg,trans),logic_weaken(zg,in_d),logic_extract(zg,set_in(z,inner)));
 Theorem below=set_subset_intro(inner,d,logic_curry(member));
 Theorem bounded=use(fact(s,"tc-least",inner,d),bool_implications_conjoin(below,trans));
 desc=logic_from_truth(local,fact(s,"kuratowski-descendants",l,r));
 Theorem values[2];Symbol coords[]={l,r};
 for(unsigned i=0;i<2;++i){
  Symbol v=coords[i];Theorem in_inner=i?logic_and_right(desc):logic_and_left(desc);
  Theorem in_domain=subset_at(bounded,in_inner,v,unary(tc,inner),d);
  Theorem in_graph=subset_at(logic_extract(local,set_subset(d,fun_domain(g))),in_domain,v,d,fun_domain(g));
  Theorem premise=bool_implications_conjoin(logic_extract(local,fun_function(g)),bool_implications_conjoin(in_graph,in_domain));
  values[i]=logic_eq_symmetry(use(fun_restrict_value(g,d,v),premise));
 }
 Symbol join=p1(p1(model)),a=ctx_let(pair(fun_apply(g,l),fun_apply(g,r)),join),b=ctx_let(pair(fun_apply(h,l),fun_apply(h,r)),join);
 Theorem joins=logic_eq_congruence(boolean.Pair,values[0],values[1]);
 joins=conditional_predicate(conditional_let(conditional_equation(joins),join));
 Theorem body=branch_equality(guard,test,a,b,ctx_let(node,p0(model)),joins);
 Symbol isleaf=eq_value(node,term(kp,boolean.False,payload)),leaf=ctx_let(payload,p0(p1(model)));
 body=logic_eq_argument(boolean.Pair,body,leaf,true);
 body=logic_eq_argument(conditional.Ite,body,isleaf,true);
 Symbol left=term(rule,X,Y),right=term(rule,pair(node,h),model);
 ThmBody endpoints=view(get_thm(body)->y,equality_axioms.Eq);
 body=eqchain(under(guard,fol_equal(left,endpoints.x)),body);
 body=eqchain(body,under(guard,fol_equal(endpoints.y,right)));
 fol_operators_end(folds,3);
 return theory_scratch_return(mark,body);
}
typedef struct {DefinitionState*s;const char*name;Symbol target;} BulkRequest;
static Theorem bulk_build(void*data){
 BulkRequest*r=data;Theorem t;
 if(!strcmp(r->name,"bulk-readback-block"))t=four_color_bulk_readback_block(r->s);
 else if(!strcmp(r->name,"bulk-range-length"))t=four_color_bulk_range_length(r->s);
 else if(!strcmp(r->name,"bulk-list-valid"))t=four_color_bulk_list_valid(r->s);
 else if(!strcmp(r->name,"bulk-fold-default"))t=four_color_bulk_default(r->s);
 else if(!strcmp(r->name,"bulk-rule-fork"))t=eq_introduce(four_color_bulk_rule_fork(r->s));
 else if(!strcmp(r->name,"bulk-fold-fork"))t=eq_introduce(four_color_bulk_fold_fork(r->s));
 else if(!strcmp(r->name,"bulk-fold-agreement"))t=four_color_bulk_agreement(r->s);
 else if(!strcmp(r->name,"bulk-fold-solution"))t=four_color_bulk_solution(r->s);
 else if(!strcmp(r->name,"bulk-rule-locality"))t=four_color_bulk_rule_locality(r->s);
 else if(!strcmp(r->name,"bulk-fold-valuation"))t=four_color_bulk_valuation(r->s);
 else if(!strcmp(r->name,"bulk-rule-leaf"))t=eq_introduce(four_color_bulk_rule_leaf(r->s));
 else {theory_require(!strcmp(r->name,"bulk-fold-leaf"),"bulk theorem dispatch");t=eq_introduce(four_color_bulk_fold_leaf(r->s));}
 return chain(t,proof_symm(opened(r->target,X,Y)));
}
Theorem four_color_bulk_fact(DefinitionState*s,const char*name,Symbol a,Symbol b){
 const DefinitionChallenge*c=four_color_finitary_challenge(name);Symbol target=definition_require(s,&c->recipe);
 BulkRequest request={s,name,target};char key[180];
 snprintf(key,sizeof(key),"theorem.fourcolor.finite.%s%s",name,strrchr(c->recipe.key,'.'));
 Theorem t=lemma_require(key,(ThmBody){boolean.True,target,X,Y},bulk_build,&request);
 return proof_equation(proof_template_instantiate(chain(t,opened(target,X,Y)),a,b));
}
static Symbol all_in(Symbol domain,Symbol body){return quant_all_implies(set_in(context.Bvar0,ctx_lift(domain)),body);}
static Symbol transitive(Symbol d){return set_subset(set_bigunion(d),d);}
/* A member of a transitive domain has all its descendants in that domain. */
static Theorem descendants_below(DefinitionState*s,Symbol x,Symbol d,Theorem trans,Theorem member){
 Symbol g=get_thm(member)->x,w=set_subset_witness(x,d),h=both(g,set_in(w,x));
 trans=fol_align_conclusion(trans,transitive(d));
 Theorem at=set_theory_transitive_member(d,x,w,logic_weaken(h,trans),logic_weaken(h,member),logic_extract(h,set_in(w,x)));
 Theorem sub=set_subset_intro(x,d,logic_curry(at));
 return use(fact(s,"tc-least",x,d),bool_implications_conjoin(sub,trans));
}
Theorem four_color_bulk_valuation(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();
 /* Build generic prerequisites before folding the rule used as the recursion
  * body. Its semantics remains the unchanged choice predicate of the fold. */
 fact(s,"tc-recursion-domain",X,Y);fact(s,"tc-singleton",X,Y);
 four_color_bulk_fact(s,"bulk-rule-locality",X,Y);
 Symbol tc=require_transitive_closure(s),rule=four_color_bulk_rule_require(s),sol=require_descendant_recursion_solution(s);
 FolOperator ops[]={{tc,0,1},{rule,2,2},{sol,2,2}};FolFold folds[3];fol_operators_begin(folds,3,ops);
 Symbol b=context.Bvar0,body=term(rule,pair(p0(b),p1(b)),ctx_comp(Y,ctx_keep(context.Tail))),domain=unary(tc,set_singleton(X));
 Theorem exists=logic_from_truth(boolean.True,fact(s,"tc-recursion-domain",X,body));
 Symbol graph=fol_witness(get_thm(exists)->y,true);
 FolFold dom_fold;fol_fold_begin(&dom_fold,require_function_domain(s));
 Theorem chosen=fol_exists_eliminate(exists),domain_eq=logic_and_left(chosen),solution=logic_and_right(chosen);
 fol_fold_end(&dom_fold);

 solution=fol_rewrite(solution,opened(sol,graph,body));
 Theorem function=fol_align_conclusion(logic_and_left(solution),fun_function(graph));
 Theorem trans=logic_and_left(logic_and_right(solution)),old_rows=logic_and_right(logic_and_right(solution));
 domain_eq=eqchain(domain_eq,logic_eq_symmetry(logic_from_truth(boolean.True,fact(s,"tc-singleton",X,Y))));
 domain_eq=fol_align_conclusion(domain_eq,eq_value(fun_domain(graph),domain));
 Symbol rows=all_in(domain,eq_value(fun_apply(ctx_lift(graph),b),term(rule,pair(b,ctx_lift(graph)),ctx_comp(Y,ctx_keep(context.Tail))))),
   x=fol_witness(rows,false),guard=set_in(x,domain);
 Theorem in_domain=logic_eq_rewrite(logic_assume(guard),logic_eq_argument(sets.In,logic_eq_symmetry(logic_from_truth(guard,logic_close(domain_eq))),x,true));
 FolOperator row_ops[]={{require_function_domain(s),0,1},{require_graph_apply(s),0,2},{require_graph_restrict(s),0,2}};
 FolFold row_folds[3];fol_operators_begin(row_folds,3,row_ops);
 Theorem at=fol_all_eliminate(logic_from_truth(guard,logic_close(old_rows)),x);
 fol_operators_end(row_folds,3);
 at=logic_apply(at,fol_align_conclusion(in_domain,view(get_thm(at)->y,boolean.Impl).x));
 Symbol local_value=term(rule,pair(x,fun_restrict(graph,unary(tc,x))),Y);
 at=fol_align_conclusion(at,eq_value(fun_apply(graph,x),local_value));
 Theorem bound=descendants_below(s,x,fun_domain(graph),logic_from_truth(guard,logic_close(trans)),in_domain);
 Theorem local=use(four_color_bulk_fact(s,"bulk-rule-locality",pair(x,graph),Y),bool_implications_conjoin(logic_from_truth(guard,logic_close(function)),bound));
 at=eqchain(at,logic_eq_symmetry(local));
 Theorem all_rows=fol_all_intro(rows,logic_from_truth(boolean.True,proof_equation(at)));
 Theorem parts=bool_implications_conjoin(function,bool_implications_conjoin(domain_eq,all_rows));
 Symbol predicate=four_color_bulk_predicate(s),target=quant_exists(predicate);
 FolOperator val_ops[]={{require_function(s),0,1},{require_function_domain(s),0,1},{require_graph_apply(s),0,2}};
 FolFold val_folds[3];fol_operators_begin(val_folds,3,val_ops);
 Theorem evaluated=fol_evaluate(graph,predicate);
 fol_operators_end(val_folds,3);
 parts=fol_rewrite_reverse(parts,evaluated);
 Theorem present=bool_implication_transitive(parts,quant_exists_intro(graph,predicate));
 theory_require(get_thm(present)->y==target,"bulk valuation existential conclusion");
 fol_operators_begin(val_folds,3,val_ops);
 Theorem value=logic_close(fol_exists_eliminate(present));
 fol_operators_end(val_folds,3);
 Symbol result=ctx_let(quant_choice(predicate),predicate);
 value=chain(value,fol_equal(get_thm(proof_equation(value))->f,result));
 fol_operators_end(folds,3);
 return theory_scratch_return(mark,value);
}
static Theorem exact(Theorem truth){
 truth=proof_equation(truth);ThmBody e=view(get_thm(truth)->f,equality_axioms.Eq);
 return eq_eliminate(proof_as_application(truth,equality_axioms.Eq,e.x,e.y));
}
Theorem four_color_bulk_rule_leaf(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();
 Symbol kp=require_kuratowski_pair(s),rule=four_color_bulk_rule_require(s),leaf=four_color_bulk_require(s,BT_LEAF),
  a=p0(X),graph=p1(X),code=term(kp,boolean.False,a);
 Theorem decode=set_kuratowski_decode(s,boolean.False,a);
 Theorem payload=proof_diagonal_congruence(boolean.P1,decode);
 payload=chain(payload,fol_equal(get_thm(payload)->f,a));
 Theorem row=opened(rule,pair(code,graph),Y);ThmBody select=view(get_thm(row)->f,conditional.Ite),branches=view(select.y,boolean.Pair);
 Theorem test=proof_congruence(equality_axioms.Eq,proof_refl(code),proof_congruence(kp,proof_refl(boolean.False),payload));
 test=chain(test,proof_symm(proof_equation(eq_reflexive(code))));
 /* Eq reflexivity is True=Eq(code,code), hence orient it toward True. */
 Theorem result=chain(row,proof_congruence(conditional.Ite,test,proof_refl(select.y)));
 result=chain(result,ite_true(branches.x,branches.y));
 result=chain(result,proof_congruence(context.Let,payload,proof_refl(p0(p1(Y)))));
 Symbol lhs=term(rule,pair(unary(leaf,a),graph),Y);
 result=chain(fol_equal(lhs,get_thm(result)->out),result);
 return theory_scratch_return(mark,result);
}
Theorem four_color_bulk_fold_leaf(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();
 four_color_bulk_fact(s,"bulk-fold-valuation",X,Y);four_color_bulk_fact(s,"bulk-rule-leaf",X,Y);fact(s,"tc-contains",X,Y);
 Symbol fold=four_color_bulk_fold_require(s),leaf=four_color_bulk_require(s,BT_LEAF),at=require_graph_apply(s),
  rule=four_color_bulk_rule_require(s),tc=require_transitive_closure(s),node=unary(leaf,X),domain=unary(tc,set_singleton(node));
 Theorem opened_fold=opened(fold,node,Y);Symbol graph=view(get_thm(opened_fold)->f,at).x;
 Theorem valuation=logic_from_truth(boolean.True,four_color_bulk_fact(s,"bulk-fold-valuation",node,Y));
 FolOperator ops[]={{tc,0,1},{rule,2,2},{require_function(s),0,1},{require_function_domain(s),0,1},{at,0,2}};
 FolFold folds[5];fol_operators_begin(folds,5,ops);
 ThmBody let=view(get_thm(valuation)->y,context.Let);
 valuation=fol_rewrite(valuation,fol_value(let.x,let.y));
 Theorem rows=logic_and_right(logic_and_right(valuation));
 Theorem row=fol_all_eliminate(rows,node);
 fol_operators_end(folds,5);
 Theorem contains=logic_from_truth(boolean.True,fact(s,"tc-contains",set_singleton(node),Y));
 Theorem member=subset_at(contains,logic_from_truth(boolean.True,proof_symm(set_singleton_contains(node))),node,set_singleton(node),domain);
 row=logic_apply(row,fol_align_conclusion(member,view(get_thm(row)->y,boolean.Impl).x));
 Theorem evaluated=exact(logic_close(row));
 Theorem leaf_value=exact(four_color_bulk_fact(s,"bulk-rule-leaf",pair(X,graph),Y));
 Theorem result=chain(opened_fold,evaluated);result=chain(result,leaf_value);
 return theory_scratch_return(mark,result);
}
/* Views of the actual choice predicate, never a parallel recursive evaluator.
 * These are temporary applications of one globally retained valuation law. */
typedef struct {Symbol root,model,graph,domain;Theorem function,domain_eq,rows;} BulkValuation;
static size_t valuation_folds(DefinitionState*s,FolFold *folds){
 FolOperator ops[]={{require_transitive_closure(s),0,1},{four_color_bulk_rule_require(s),2,2},
  {require_function(s),0,1},{require_function_domain(s),0,1},{require_graph_apply(s),0,2},{require_graph_restrict(s),0,2}};
 fol_operators_begin(folds,6,ops);return 6;
}
static BulkValuation valuation(DefinitionState*s,Symbol root,Symbol model){
 Theorem value=logic_from_truth(boolean.True,four_color_bulk_fact(s,"bulk-fold-valuation",root,model));
 ThmBody call=view(get_thm(value)->y,context.Let);
 FolFold folds[6];size_t n=valuation_folds(s,folds);
 value=fol_rewrite(value,fol_value(call.x,call.y));
 BulkValuation v={root,model,call.x,unary(require_transitive_closure(s),set_singleton(root)),
  logic_and_left(value),logic_and_left(logic_and_right(value)),logic_and_right(logic_and_right(value))};
 fol_operators_end(folds,n);
 v.function=fol_align_conclusion(v.function,fun_function(v.graph));
 v.domain_eq=fol_align_conclusion(v.domain_eq,eq_value(fun_domain(v.graph),v.domain));
 return v;
}
static Theorem valuation_row(DefinitionState*s,const BulkValuation*v,Symbol x,Theorem member){
 Symbol guard=get_thm(member)->x;
 FolFold folds[6];size_t n=valuation_folds(s,folds);
 Theorem at=fol_all_eliminate(logic_from_truth(guard,logic_close(v->rows)),x);
 fol_operators_end(folds,n);
 at=logic_apply(at,fol_align_conclusion(member,view(get_thm(at)->y,boolean.Impl).x));
 Symbol rhs=term(four_color_bulk_rule_require(s),pair(x,v->graph),v->model);
 return fol_align_conclusion(at,eq_value(fun_apply(v->graph,x),rhs));
}
Theorem four_color_bulk_solution(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();
 four_color_bulk_fact(s,"bulk-fold-valuation",X,Y);four_color_bulk_fact(s,"bulk-rule-locality",X,Y);
 fact(s,"tc-transitive",X,Y);fact(s,"tc-least",X,Y);
 BulkValuation v=valuation(s,X,Y);
 Symbol tc=require_transitive_closure(s),rule=four_color_bulk_rule_require(s),sol=require_descendant_recursion_solution(s),
  d=fun_domain(v.graph),b=context.Bvar0,body=term(rule,pair(p0(b),p1(b)),ctx_comp(Y,ctx_keep(context.Tail)));
 Theorem trans=logic_from_truth(boolean.True,fact(s,"tc-transitive",set_singleton(X),Y));
 trans=fol_align_conclusion(trans,transitive(v.domain));
 Theorem domain_change=fol_predicate_congruence(logic_eq_symmetry(v.domain_eq),transitive(b));
 trans=logic_eq_rewrite(trans,domain_change);
 Symbol rows=all_in(d,eq_value(fun_apply(ctx_lift(v.graph),b),
  term(rule,pair(b,fun_restrict(ctx_lift(v.graph),unary(tc,b))),ctx_comp(Y,ctx_keep(context.Tail))))),
  x=fol_witness(rows,false),guard=set_in(x,d);
 Theorem in_bound=logic_eq_rewrite(logic_assume(guard),logic_eq_argument(sets.In,logic_from_truth(guard,logic_close(v.domain_eq)),x,true));
 Theorem at=valuation_row(s,&v,x,in_bound);
 Theorem bounded=descendants_below(s,x,d,logic_from_truth(guard,logic_close(trans)),logic_assume(guard));
 Theorem local=use(four_color_bulk_fact(s,"bulk-rule-locality",pair(x,v.graph),Y),
  bool_implications_conjoin(logic_from_truth(guard,logic_close(v.function)),bounded));
 at=eqchain(at,local);
 FolOperator ops[]={{tc,0,1},{rule,2,2}};FolFold folds[2];fol_operators_begin(folds,2,ops);
 Theorem every=fol_all_intro(rows,logic_from_truth(boolean.True,proof_equation(at)));
 Theorem result=logic_close(bool_implications_conjoin(v.function,bool_implications_conjoin(trans,every)));
 result=chain(result,proof_symm(opened(sol,v.graph,body)));
 fol_operators_end(folds,2);
 return theory_scratch_return(mark,result);
}
static Theorem root_member(DefinitionState*s,Symbol root){
 Symbol single=set_singleton(root),d=unary(require_transitive_closure(s),single);
 Theorem contains=logic_from_truth(boolean.True,fact(s,"tc-contains",single,Y));
 return subset_at(contains,logic_from_truth(boolean.True,proof_symm(set_singleton_contains(root))),root,single,d);
}
Theorem four_color_bulk_agreement(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();
 four_color_bulk_fact(s,"bulk-fold-solution",X,Y);fact(s,"tc-recursion-agreement",X,Y);fact(s,"tc-contains",X,Y);
 Symbol root=p0(X),x=p1(X),rule=four_color_bulk_rule_require(s),b=context.Bvar0,
  body=term(rule,pair(p0(b),p1(b)),ctx_comp(Y,ctx_keep(context.Tail)));
 BulkValuation v=valuation(s,root,Y),w=valuation(s,x,Y);
 Symbol guard=set_in(x,v.domain);
 Theorem vg=logic_from_truth(guard,four_color_bulk_fact(s,"bulk-fold-solution",root,Y)),
   wg=logic_from_truth(guard,four_color_bulk_fact(s,"bulk-fold-solution",x,Y));
 Theorem common=use(fact(s,"tc-recursion-agreement",pair(v.graph,w.graph),body),bool_implications_conjoin(vg,wg));
 FolFold folds[6];size_t n=valuation_folds(s,folds);
 Theorem at=fol_all_eliminate(common,x);
 fol_operators_end(folds,n);
 Theorem left=logic_eq_rewrite(logic_assume(guard),logic_eq_argument(sets.In,
  logic_eq_symmetry(logic_from_truth(guard,logic_close(v.domain_eq))),x,true));
 Theorem right=logic_from_truth(guard,logic_close(root_member(s,x)));
 right=logic_eq_rewrite(right,logic_eq_argument(sets.In,
  logic_eq_symmetry(logic_from_truth(guard,logic_close(w.domain_eq))),x,true));
 at=logic_apply(at,fol_align_conclusion(bool_implications_conjoin(left,right),view(get_thm(at)->y,boolean.Impl).x));
 Theorem result=eqchain(at,under(guard,proof_symm(opened(four_color_bulk_fold_require(s),x,Y))));
 return theory_scratch_return(mark,result);
}
Theorem four_color_bulk_rule_fork(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();
 Symbol kp=require_kuratowski_pair(s),up=require_kuratowski_unpair(s),rule=four_color_bulk_rule_require(s),
  fork=four_color_bulk_require(s,BT_FORK),at=require_graph_apply(s),l=p0(p0(X)),r=p1(p0(X)),graph=p1(X),
  inner=term(kp,l,r),code=term(kp,boolean.True,inner);
 Theorem payload=proof_diagonal_congruence(boolean.P1,set_kuratowski_decode(s,boolean.True,inner));
 payload=chain(payload,fol_equal(get_thm(payload)->f,inner));
 Theorem children=chain(proof_diagonal_congruence(up,payload),set_kuratowski_decode(s,l,r));
 Theorem left=proof_diagonal_congruence(boolean.P0,children),right=proof_diagonal_congruence(boolean.P1,children);
 left=chain(left,fol_equal(get_thm(left)->f,l));right=chain(right,fol_equal(get_thm(right)->f,r));
 Theorem row=opened(rule,pair(code,graph),Y);ThmBody outer=view(get_thm(row)->f,conditional.Ite),branches=view(outer.y,boolean.Pair);
 Theorem no=proof_congruence(equality_axioms.Eq,proof_refl(code),proof_congruence(kp,proof_refl(boolean.False),payload));
 no=chain(no,proof_congruence(equality_axioms.Eq,opened(kp,boolean.True,inner),opened(kp,boolean.False,inner)));
 no=chain(no,set_kuratowski_injective(boolean.True,inner,boolean.False,inner));
 Theorem zero=ite_false(boolean.True,boolean.False);
 Theorem unequal=proof_congruence(equality_axioms.Eq,proof_symm(zero),proof_refl(boolean.True));
 unequal=chain(unequal,eq_round_true(boolean.False));unequal=chain(unequal,zero);
 unequal=chain(eq_symmetric_values(boolean.True,boolean.False),unequal);
 no=chain(no,proof_congruence(boolean.And,unequal,proof_refl(eq_value(inner,inner))));
 no=chain(no,proof_equation(proof_instantiate(boolean.commutative,boolean.False,eq_value(inner,inner))));
 no=chain(no,bool_and_false(eq_value(inner,inner)));
 Theorem result=chain(row,proof_congruence(conditional.Ite,no,proof_refl(outer.y)));
 result=chain(result,ite_false(branches.x,branches.y));
 ThmBody selection=view(branches.y,conditional.Ite),values=view(selection.y,boolean.Pair);
 Theorem yes=proof_congruence(equality_axioms.Eq,proof_refl(code),
  proof_congruence(kp,proof_refl(boolean.True),proof_congruence(kp,left,right)));
 yes=chain(yes,proof_symm(proof_equation(eq_reflexive(code))));
 result=chain(result,proof_congruence(conditional.Ite,yes,proof_refl(selection.y)));
 result=chain(result,ite_true(values.x,values.y));
 Theorem arguments=proof_congruence(boolean.Pair,proof_congruence(at,proof_refl(graph),left),proof_congruence(at,proof_refl(graph),right));
 result=chain(result,proof_congruence(context.Let,arguments,proof_refl(p1(p1(Y)))));
 Symbol lhs=term(rule,pair(term(fork,l,r),graph),Y);
 result=chain(fol_equal(lhs,get_thm(result)->out),result);
 return theory_scratch_return(mark,result);
}
Theorem four_color_bulk_fold_fork(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();
 four_color_bulk_fact(s,"bulk-fold-agreement",X,Y);four_color_bulk_fact(s,"bulk-rule-fork",X,Y);
 fact(s,"kuratowski-descendants",X,Y);fact(s,"tc-transitive",X,Y);fact(s,"tc-least",X,Y);
 Symbol kp=require_kuratowski_pair(s),fork=four_color_bulk_require(s,BT_FORK),fold=four_color_bulk_fold_require(s),
  tc=require_transitive_closure(s),l=p0(X),r=p1(X),inner=term(kp,l,r),node=term(fork,l,r);
 BulkValuation v=valuation(s,node,Y);
 Theorem root=root_member(s,node),trans=logic_from_truth(boolean.True,fact(s,"tc-transitive",set_singleton(node),Y));
 Theorem below=descendants_below(s,node,v.domain,trans,root);
 Theorem inside=logic_and_right(logic_from_truth(boolean.True,fact(s,"kuratowski-descendants",boolean.True,inner)));
 inside=fol_align_conclusion(inside,set_in(inner,unary(tc,node)));
 inside=subset_at(below,inside,inner,unary(tc,node),v.domain);
 below=descendants_below(s,inner,v.domain,trans,inside);
 Theorem children=logic_from_truth(boolean.True,fact(s,"kuratowski-descendants",l,r));
 Theorem child_value[2];Symbol nodes[]={l,r};
 for(unsigned i=0;i<2;++i){
  Symbol x=nodes[i];Theorem member=i?logic_and_right(children):logic_and_left(children);
  member=subset_at(below,member,x,unary(tc,inner),v.domain);
  child_value[i]=exact(logic_close(use(four_color_bulk_fact(s,"bulk-fold-agreement",pair(node,x),Y),member)));
 }
 Theorem row=exact(logic_close(valuation_row(s,&v,node,root)));
 Theorem constructor=exact(four_color_bulk_fact(s,"bulk-rule-fork",pair(pair(l,r),v.graph),Y));
 Theorem result=chain(opened(fold,node,Y),row);result=chain(result,constructor);
 result=chain(result,proof_congruence(context.Let,proof_congruence(boolean.Pair,child_value[0],child_value[1]),proof_refl(p1(p1(Y)))));
 return theory_scratch_return(mark,result);
}
/* The default case completes the recursion interface on arbitrary objects;
 * later tree induction must not silently assume every object is a constructor. */
Theorem four_color_bulk_default(DefinitionState*s){
 ScratchMark mark=theory_scratch_mark();four_color_bulk_fact(s,"bulk-fold-valuation",X,Y);fact(s,"tc-contains",X,Y);
 Symbol rule=four_color_bulk_rule_require(s),fold=four_color_bulk_fold_require(s),leaf=four_color_bulk_require(s,BT_LEAF),
  fork=four_color_bulk_require(s,BT_FORK),up=require_kuratowski_unpair(s),payload=p1(unary(up,X)),children=unary(up,payload),
  not_leaf=unary(boolean.Not,eq_value(X,unary(leaf,payload))),
  not_fork=unary(boolean.Not,eq_value(X,term(fork,p0(children),p1(children)))),guard=both(not_leaf,not_fork);
 BulkValuation v=valuation(s,X,Y);
 Theorem row=exact(logic_close(valuation_row(s,&v,X,root_member(s,X))));
 Theorem definition=chain(chain(opened(fold,X,Y),row),opened(rule,pair(X,v.graph),Y));
 ThmBody outer=view(get_thm(definition)->f,conditional.Ite),choices=view(outer.y,boolean.Pair),
  inner=view(choices.y,conditional.Ite),inner_choices=view(inner.y,boolean.Pair);
 Theorem first=select_no(fol_align_conclusion(logic_extract(guard,not_leaf),unary(boolean.Not,outer.x)),outer.x,choices.x,choices.y);
 Theorem second=select_no(fol_align_conclusion(logic_extract(guard,not_fork),unary(boolean.Not,inner.x)),inner.x,inner_choices.x,inner_choices.y);
 Theorem result=eqchain(under(guard,definition),eqchain(first,second));
 return theory_scratch_return(mark,result);
}

/* Three exhaustive constructor cases. No assertion that an arbitrary object
 * is a tree, nor that opaque logical pairing has eta, is used here. */
static Theorem bulk_cases(DefinitionState*s,Symbol predicate,Symbol g,Symbol node,
                         Theorem smaller,FourColorBulkStep step,void*data){
 Symbol leaf=four_color_bulk_require(s,BT_LEAF),fork=four_color_bulk_require(s,BT_FORK),
  up=require_kuratowski_unpair(s),tc=require_transitive_closure(s),kp=require_kuratowski_pair(s),
  payload=p1(unary(up,node)),children=unary(up,payload),l=p0(children),r=p1(children),
  lc=unary(leaf,payload),fc=term(fork,l,r),isleaf=eq_value(node,lc),isfork=eq_value(node,fc),
  gl=both(g,isleaf),gn=both(g,unary(boolean.Not,isleaf)),
  gf=both(gn,isfork),gd=both(gn,unary(boolean.Not,isfork));
 Theorem first=step(s,gl,1,lc,payload,boolean.False,0,0,data);
 Theorem change=fol_predicate_congruence(logic_eq_symmetry(logic_extract(gl,isleaf)),predicate);
 first=logic_eq_rewrite(fol_align_conclusion(first,view(get_thm(change)->y,equality_axioms.Eq).x),change);
 Theorem ih[2]={0,0};
 if(smaller){
  Symbol d=unary(tc,node),inner=term(kp,l,r);
  Theorem inside=logic_and_right(logic_from_truth(gf,fact(s,"kuratowski-descendants",boolean.True,inner)));
  Theorem same=logic_eq_symmetry(logic_extract(gf,isfork));
  same=fol_align_conclusion(same,eq_value(term(kp,boolean.True,inner),node));
  same=fol_object_congruence(same,unary(tc,context.Bvar0));
  Theorem transport=logic_eq_argument(sets.In,same,inner,true);
  inside=fol_align_conclusion(inside,view(get_thm(transport)->y,equality_axioms.Eq).x);
  inside=logic_eq_rewrite(inside,transport);
  Theorem bound=descendants_below(s,inner,d,logic_from_truth(gf,fact(s,"tc-transitive",node,Y)),inside);
  Theorem members=logic_from_truth(gf,fact(s,"kuratowski-descendants",l,r));Symbol nodes[]={l,r};
  for(unsigned i=0;i<2;++i){
   Theorem member=i?logic_and_right(members):logic_and_left(members);
   member=subset_at(bound,member,nodes[i],unary(tc,inner),d);
   Theorem at=fol_all_eliminate(logic_weaken(gf,smaller),nodes[i]);
   ih[i]=logic_apply(at,fol_align_conclusion(member,view(get_thm(at)->y,boolean.Impl).x));
  }
 }
 Theorem second=step(s,gf,2,fc,l,r,ih[0],ih[1],data);
 change=fol_predicate_congruence(logic_eq_symmetry(logic_extract(gf,isfork)),predicate);
 second=logic_eq_rewrite(fol_align_conclusion(second,view(get_thm(change)->y,equality_axioms.Eq).x),change);
 Theorem last=step(s,gd,0,node,boolean.False,boolean.False,0,0,data);
 last=fol_align_conclusion(last,get_thm(second)->y);
 Theorem noleaf=logic_or_cases(logic_from_truth(gn,proof_symm(bool_or_complement(isfork))),second,last);
 noleaf=fol_align_conclusion(noleaf,get_thm(first)->y);
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(isleaf))),first,noleaf);
}
Theorem four_color_bulk_cases(DefinitionState*s,Symbol predicate,Symbol node,FourColorBulkStep step,void*data){
 return bulk_cases(s,predicate,boolean.True,node,0,step,data);
}
Theorem four_color_bulk_induct(DefinitionState*s,Symbol predicate,FourColorBulkStep step,void*data){
 ScratchMark mark=theory_scratch_mark();
 fact(s,"kuratowski-descendants",X,Y);fact(s,"tc-transitive",X,Y);fact(s,"tc-least",X,Y);
 fact(s,"tc-induction",predicate,predicate);
 FolFold tc_scope;fol_fold_begin(&tc_scope,require_transitive_closure(s));
 Theorem law=fact(s,"tc-induction",predicate,predicate);
 ThmBody schema=view(get_thm(law)->f,boolean.Impl);Symbol node=fol_witness(schema.x,false);
 ThmBody local=view(get_thm(fol_evaluate(node,fol_body(schema.x,false)))->f,boolean.Impl);
 Theorem result=bulk_cases(s,predicate,local.x,node,logic_assume(local.x),step,data);
 result=fol_align_conclusion(result,local.y);
 Theorem progressive=fol_all_intro(schema.x,logic_from_truth(boolean.True,proof_equation(result)));
 result=logic_close(logic_apply(logic_from_truth(boolean.True,law),progressive));
 fol_fold_end(&tc_scope);return theory_scratch_return(mark,result);
}
