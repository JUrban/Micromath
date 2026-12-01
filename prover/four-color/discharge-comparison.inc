/* A comparison equal to two rules out an arm whose result is a smaller
 * comparison code. Preserve the native ITE and its exact branch predicate. */
static Theorem comparison_branch(const DischargeOrdinals *n,Theorem definition,Theorem comparison,
 unsigned invalid,bool chosen,Theorem rounding){
 Symbol g=get_thm(comparison)->x,z=boolean.False;
 ThmBody test=view(get_thm(definition)->f,conditional.Ite);
 Symbol stop=chosen?unary(boolean.Not,test.x):test.x,h=both(g,stop);
 Theorem rejected=discharge_ite_case_with_round(definition,logic_extract(h,stop),!chosen,rounding);
 Theorem wrong=typed_cell_chain(logic_eq_symmetry(rejected),logic_weaken(h,comparison));
 Theorem codes=proof_congruence(equality_axioms.Eq,n->literal[invalid],n->literal[2]);
 codes=chain(codes,four_color_ordinal_literal_equal(n->s,invalid,2));
 wrong=fol_rewrite(wrong,codes);
 Theorem allowed=discharge_reject(fol_align_conclusion(wrong,z),stop);
 if(chosen)allowed=fol_rewrite_reverse(allowed,proof_equation(proof_instantiate(boolean.involution,test.x,Y)));
 return allowed;
}

static Theorem discharge_comparison_rows(DefinitionState *s,Symbol target){
 Symbol op=four_color_discharge_require(s,DR_CMP),row=four_color_discharge_require(s,DR_CMP_ROW),
  subset=four_color_discharge_require(s,DR_SUB_ALL),row_test=four_color_discharge_require(s,DR_SUB_ROW),
  sector=four_color_discharge_require(s,DR_CMP_SECTOR),disjoint=four_color_discharge_require(s,DR_DIS_COUNT),
  len=require_list_length(s),at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),
  b=context.Bvar0;
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)list_truth(s,"natural-and-fold-round-map",X,Y);
 (void)list_equation(s,"natural-and-fold-round",X,Y);
 DischargeOrdinals n={.s=s,.next=require_natural_successor(s),.normal=require_to_nat(s),.natural=require_natural(s),
  .succ=require_successor(s),.identity=arithmetic_template(s,"to-nat-identity")};
 FolOperator ops[]={{op,0,2},{row,0,2},{subset,0,2},{row_test,0,2},{sector,0,2},{disjoint,0,2},
  {len,0,1},{at,0,2},{lt,0,2},{n.next,0,1},{n.normal,0,1},{n.natural,0,1},{n.succ,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 discharge_ordinals(&n,2);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,width=unary(len,Y),pair=score_pair(X,Y);
 Theorem data=logic_assume(g),sizes=logic_and_left(data),comparison=logic_and_right(data);
 Theorem definition=opened(op,X,Y);
 Theorem no_disjoint=comparison_branch(&n,definition,comparison,0,false,0);
 Theorem arm=discharge_ite_case(definition,no_disjoint,false);
 Theorem second=typed_cell_chain(logic_eq_symmetry(arm),comparison);
 ThmBody eq=view(get_thm(second)->y,equality_axioms.Eq);
 Theorem number=logic_from_truth(boolean.True,list_truth(s,"list-length-natural",Y,X));
 Theorem row_round=round_discharge_definition(opened(row_test,b,ctx_lift(pair)));
 row_round=chain(row_round,proof_symm(ite_round_definition(get_thm(row_round)->out)));
 Theorem all=exact_value(logic_close(four_color_bounded_row_law_with_round(s,subset,row_test,width,pair,number,row_round)));
 Symbol bounded_fold=view(eq.x,conditional.Ite).x;
 all=chain(fol_equal(bounded_fold,get_thm(all)->out),all);
 Theorem round=round_discharge_definition(all);
 round=chain(proof_diagonal_congruence(boolean.Not,round),proof_symm(ite_round_not(bounded_fold)));
 Theorem select=comparison_branch(&n,proof_refl(eq.x),second,1,true,round);
 Theorem rows=fol_rewrite(select,all);

 Symbol i=fol_witness(goal.y,false);
 ThmBody step=view(get_thm(fol_evaluate(i,fol_body(goal.y,false)))->f,boolean.Impl);
 Symbol h=both(g,step.x),before=unary(len,X);
 Theorem in=logic_extract(h,step.x);
 Theorem checked=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,rows),i),in,NULL);
 Symbol probe=term(row_test,i,pair);
 Theorem row_meaning=opened(row_test,i,pair);
 Theorem named=fol_match(get_thm(checked)->y,probe);
 if(named)checked=fol_rewrite(logic_rewrite(checked,named),row_meaning);
 else{
  checked=fol_rewrite_reverse(checked,ite_round_definition(probe));
  checked=fol_rewrite(checked,round_discharge_definition(row_meaning));
  checked=fol_rewrite_reverse(checked,logic_proposition(get_thm(row_meaning)->f));
 }
 Symbol bound=term(lt,i,before);
 Theorem meaning=opened(lt,i,before);
 Theorem natural=logic_from_truth(h,list_truth(s,"list-length-natural",X,Y));
 Theorem normal=use(discharge_template_at(n.identity,before,Y),natural);
 Theorem canonical=typed_cell_chain(under(h,meaning),fol_object_congruence(normal,set_in(ctx_lift(i),b)));
 Theorem within=discharge_move(in,logic_eq_symmetry(logic_weaken(h,sizes)),set_in(ctx_lift(i),b));
 Theorem gate=fol_eq_rewrite_bounded(within,logic_eq_symmetry(canonical),NULL);
 gate=fol_align_conclusion(gate,bound);
 Theorem chosen=discharge_ite_case_with_round(opened(row,i,pair),gate,true,round_discharge_definition(meaning));
 ThmBody old=view(get_thm(checked)->y,equality_axioms.Eq);
 checked=discharge_move(checked,chosen,eq_value(b,ctx_lift(old.y)));
 if(!fol_match(get_thm(checked)->y,step.y))checked=fol_rewrite(checked,logic_proposition(get_thm(checked)->y));
 Theorem value=fol_all_intro(goal.y,logic_curry(fol_align_conclusion(checked,step.y)));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return value;
}
