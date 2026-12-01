static Theorem presentation_claim_round_build(void *request){
 DefinitionState *s=request;
 Symbol claim=four_color_presentation_scope_require(s,PS_PROVED_CLAIM),
  obligation=four_color_presentation_scope_require(s,PS_OBLIGATION),
  hyps=four_color_presentation_scope_require(s,PS_HYP_ALL),row=four_color_presentation_scope_require(s,PS_HYP_ROW),
  success=four_color_presentation_scope_require(s,PS_SUCCESS),len=require_list_length(s);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)safe_fold_meaning(s,2,X);
 (void)safe_fold_meaning(s,0,X);
 FolOperator ops[]={{claim,0,2},{obligation,0,1},{hyps,0,2},{row,0,2},{success,0,2},{len,0,1},
  {four_color_presentation_scope_require(s,PS_FORCED),0,2},{safe_operation(s,2),0,2},{safe_operation(s,0),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 Theorem def=opened(claim,X,Y);
 ThmBody proved=view(get_thm(def)->f,boolean.Impl),checks=view(proved.x,boolean.And),call=view(proved.y,obligation);
 ThmBody hubs=view(checks.x,safe_operation(s,2)),matches=view(checks.y,safe_operation(s,0));
 Theorem safety=proof_congruence(boolean.And,safe_fold_meaning(s,2,hubs.y),safe_fold_meaning(s,0,matches.y));
 Theorem needed=opened(obligation,call.x,call.x);
 ThmBody rule=view(get_thm(needed)->f,boolean.Impl),clauses_call=view(rule.x,hyps);
 Theorem read=opened(row,context.Bvar0,ctx_lift(clauses_call.y));
 Theorem row_round=chain(rounded_from_meaning(read),proof_symm(ite_round_definition(get_thm(read)->out)));
 Theorem natural=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",p0(clauses_call.y),Y));
 Symbol n=unary(len,p0(clauses_call.y));
 Theorem bounded=four_color_bounded_row_law_with_round(s,hyps,row,n,clauses_call.y,natural,row_round);
 Theorem clauses=exact(logic_close(bounded));
 clauses=chain(fol_equal(rule.x,get_thm(clauses)->out),clauses);
 needed=chain(needed,proof_congruence(boolean.Impl,clauses,proof_refl(rule.y)));
 Theorem meaning=chain(def,proof_congruence(boolean.Impl,safety,needed));
 Theorem result=rounded_from_meaning(meaning);
 result=chain(fol_equal(term(claim,X,Y),get_thm(result)->out),result);
 result=chain(result,fol_equal(get_thm(result)->f,ite(term(claim,X,Y),boolean.True,boolean.False)));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem presentation_step_equation(DefinitionState *s,Symbol target,const char *implication){
 Symbol claim=term(four_color_presentation_scope_require(s,PS_PROVED_CLAIM),X,Y);
 Theorem round=lemma_require("four-color.presentation-proved-claim-round.v1",
  (ThmBody){claim,ite(claim,boolean.True,boolean.False),X,Y},presentation_claim_round_build,s);
 Theorem law=proof_equation(four_color_finitary_fact(s,implication,X,Y));
 ThmBody rule=view(get_thm(law)->f,boolean.Impl);
 round=chain(fol_equal(rule.y,get_thm(round)->out),round);
 round=chain(round,ite_rewrite(fol_equal(claim,rule.y),proof_refl(boolean.True),proof_refl(boolean.False)));
 Theorem equality=eq_symmetric_values(boolean.True,rule.y);
 equality=chain(equality,proof_congruence(equality_axioms.Eq,round,proof_refl(boolean.True)));
 equality=chain(equality,eq_round_true(rule.y));
 equality=chain(equality,proof_symm(round));
 Theorem conditional=logic_rewrite_reverse(proof_as_application(law,boolean.Impl,rule.x,rule.y),equality);
 Theorem result=proof_symm(eq_conditional_select(conditional));
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
 result=chain(fol_equal(goal.x,get_thm(result)->out),result);
 result=chain(result,fol_equal(get_thm(result)->f,goal.y));
 return proof_equation(eq_introduce(result));
}
