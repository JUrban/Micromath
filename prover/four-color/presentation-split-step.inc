/* Equal normalized labels select the same successful bases. Compare the
 * two conjunctions by bounded access to their labels. */
static Theorem presentation_hypotheses_same(DefinitionState *s,Symbol target){
 Symbol same=four_color_local_bound_require(s,LB_EX_EQ),equal=four_color_local_bound_require(s,LB_EX_EQ_ALL),
  erow=four_color_local_bound_require(s,LB_EX_EQ_ROW),all=four_color_presentation_scope_require(s,PS_HYP_ALL),
  row=four_color_presentation_scope_require(s,PS_HYP_ROW),success=four_color_presentation_scope_require(s,PS_SUCCESS),
  len=require_list_length(s),nat=require_to_nat(s),at_index=four_color_structure_require(s,SC_AT),
  fold=require_natural_and_fold(s),b=context.Bvar0;
 (void)list_truth(s,"natural-and-fold-congruence",X,Y);
 (void)list_truth(s,"list-length-natural",X,Y);
 (void)scalar_fact(s,"to-nat-identity",X,Y,true);
 FolOperator ops[]={{same,0,2},{equal,0,2},{erow,0,2},{all,0,2},{row,0,2},{success,0,2},
  {len,0,1},{nat,0,1},{at_index,0,2},{fold,2,2}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,left=p0(X),right=p1(X),n=unary(len,left),m=unary(len,right);
 Symbol labels=pair(left,right),data[]={pair(left,Y),pair(right,Y)};
 Symbol bodies[]={term(row,b,ctx_lift(data[0])),term(row,b,ctx_lift(data[1]))};
 Theorem given=fol_rewrite(logic_assume(g),opened(same,left,right));
 Theorem sizes=logic_and_left(given);
 Theorem natural=logic_from_truth(g,list_truth(s,"list-length-natural",left,Y));
 Theorem normalized=apply(logic_from_truth(g,scalar_fact(s,"to-nat-identity",n,Y,true)),natural);
 Theorem pointwise=four_color_bounded_row_law_with_round(s,equal,erow,n,labels,natural,0);
 Theorem checks=fol_eq_rewrite_bounded(logic_and_right(given),pointwise,NULL);
 Theorem law=proof_equation(list_truth(s,"natural-and-fold-congruence",n,pair(bodies[0],bodies[1])));
 ThmBody rule=view(get_thm(law)->f,boolean.Impl);
 Symbol i=fol_witness(rule.x,false);
 ThmBody point=view(get_thm(fol_evaluate(i,fol_body(rule.x,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x);
 Theorem bound=logic_extract(h,point.x);
 Theorem length=fol_object_congruence(logic_weaken(h,normalized),set_in(ctx_lift(i),b));
 bound=fol_eq_rewrite_bounded(bound,length,NULL);
 Theorem aligned=apply(fol_all_eliminate(logic_weaken(h,checks),i),bound);
 aligned=fol_rewrite_reverse(aligned,rounded_from_meaning(opened(erow,i,labels)));
 aligned=fol_rewrite(aligned,opened(erow,i,labels));
 Symbol node=term(at_index,ctx_lift(p0(Y)),b);
 for(unsigned field=0;field<5;++field)node=p1(node);
 Theorem values=fol_object_congruence(aligned,term(success,p0(node),ctx_lift(p1(Y))));
 Theorem read_left=opened(row,i,data[0]),read_right=opened(row,i,data[1]);
 values=presentation_fit_chain(presentation_typed_under(h,read_left),values);
 values=presentation_fit_chain(values,presentation_typed_under(h,proof_symm(read_right)));
 values=fol_align_conclusion(values,point.y);
 Theorem folded=apply(logic_from_truth(g,law),fol_all_intro(rule.x,logic_curry(values)));
 Theorem a=four_color_raw_bounded_conjunction(s,all,n,data[0],n,bodies[0],natural);
 Theorem right_natural=logic_from_truth(g,list_truth(s,"list-length-natural",right,Y));
 Theorem d=four_color_raw_bounded_conjunction(s,all,m,data[1],m,bodies[1],right_natural);
 Theorem width=fol_object_congruence(sizes,term(fold,b,ctx_comp(bodies[1],ctx_keep(context.Tail))));
 Theorem outcome=presentation_fit_chain(presentation_fit_chain(a,folded),width);
 outcome=presentation_fit_chain(outcome,logic_eq_symmetry(d));
 outcome=fol_align_conclusion(outcome,goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);
 return outcome;
}
