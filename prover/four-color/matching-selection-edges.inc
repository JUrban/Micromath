/* Selection invariance can be checked on actual graph edges. This also
 * transports a selection to any functional subgraph by edge inclusion. */
Theorem four_color_matching_selection_edges(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)fun_edge_description(X,Y);(void)fun_apply_edge(X,Y);
  Symbol selection=require_matching_selection(s),at=require_graph_apply(s),fn=require_function(s);
  FolFold folds[8];size_t nf=prepare(s,folds);
  FolFold app;fol_unfold_begin(&app,at);
  ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl),goal=view(rule.y,equality_axioms.Eq);
  Symbol g=rule.x,chosen=goal.x,edges=goal.y;
  Theorem known=logic_assume(g),function=fol_rewrite(known,opened(fn,X,X));
  Theorem definition=opened(selection,X,Y);
  Symbol left=term(boolean.And,g,chosen),e=fol_witness(edges,false);
  ThmBody eGoal=view(get_thm(fol_evaluate(e,fol_body(edges,false)))->f,boolean.Impl);
  Symbol h=term(boolean.And,left,eGoal.x);
  Theorem in=logic_and_right(logic_assume(h)),f=logic_weaken(h,function);
  Theorem domain=fun_projection_member(X,e,false,in);
  Theorem row=apply(fol_all_eliminate(logic_weaken(h,fol_rewrite(logic_and_right(logic_assume(left)),definition)),
    unary(boolean.P0,e)),domain);
  Theorem description=fun_edge_description(X,e);
  Theorem entry=bool_implication_transitive(aligned(bool_implications_conjoin(f,in),get_thm(description)->x),description);
  Theorem second=fol_object_congruence(entry,unary(boolean.P1,context.Bvar0));
  Symbol a=unary(boolean.P0,e),b=unary(boolean.P1,e),value=fun_apply(X,a);
  second=aligned(second,eq_value(b,value));
  Theorem moved=logic_eq_argument(sets.In,logic_eq_symmetry(second),Y,false);
  row=aligned(row,eq_value(set_in(a,Y),set_in(value,Y)));
  row=logic_eq_transitive(row,moved);
  Theorem forward=fol_all_intro(edges,logic_curry(aligned(row,eGoal.y)));

  Symbol right=term(boolean.And,g,edges),all=get_thm(definition)->f,x=fol_witness(all,false);
  ThmBody xGoal=view(get_thm(fol_evaluate(x,fol_body(all,false)))->f,boolean.Impl);
  h=term(boolean.And,right,xGoal.x);
  Theorem bound=aligned(logic_and_right(logic_assume(h)),set_in(x,fun_domain(X)));
  Theorem readEdge=fun_apply_edge(X,x);
  Theorem edge=bool_implication_transitive(
    aligned(bool_implications_conjoin(logic_weaken(h,function),bound),get_thm(readEdge)->x),readEdge);
  Theorem actual=apply(fol_all_eliminate(logic_extract(h,edges),term(boolean.Pair,x,fun_apply(X,x))),edge);
  Theorem backward=fol_rewrite_reverse(fol_all_intro(all,logic_curry(aligned(actual,xGoal.y))),definition);
  Theorem result=aligned(logic_equivalence(logic_curry(forward),logic_curry(backward)),rule.y);
  fol_fold_end(&app);fol_operators_end(folds,nf);return theory_scratch_return(mark,result);
}
