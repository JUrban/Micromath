static Theorem presentation_unknown_step(DefinitionState *s,Theorem step,Theorem denied[9],Symbol goal){
 Symbol local=four_color_presentation_scope_require(s,PS_LOCAL_ROW);
 Theorem row=fol_rewrite(logic_and_left(step),opened(local,X,Y));
 Theorem branch=logic_and_right(row);
 Symbol terminal=view(get_thm(branch)->y,conditional.Ite).x;
 ThmBody kinds=view(terminal,boolean.Or);
 Theorem no_hub=fol_align_conclusion(denied[0],unary(boolean.Not,kinds.x));
 Theorem no_match=fol_align_conclusion(denied[2],unary(boolean.Not,kinds.y));
 Theorem no_terminal=fol_rewrite_reverse(bool_implications_conjoin(no_hub,no_match),bool_not_or(kinds.x,kinds.y));
 branch=presentation_take_branch(branch,no_terminal,false);
 Symbol split=view(get_thm(branch)->y,conditional.Ite).x;
 branch=presentation_take_branch(branch,fol_align_conclusion(denied[1],unary(boolean.Not,split)),false);
 Symbol typed=view(get_thm(branch)->y,conditional.Ite).x;
 branch=presentation_take_branch(branch,fol_align_conclusion(denied[8],unary(boolean.Not,typed)),false);
 Theorem mode=logic_and_right(logic_and_right(branch));
 Symbol identity=view(get_thm(mode)->y,conditional.Ite).x;
 mode=presentation_take_branch(mode,fol_align_conclusion(denied[3],unary(boolean.Not,identity)),false);
 Theorem modes=logic_and_left(mode);
 ThmBody alternatives=view(get_thm(modes)->y,boolean.Or),direct=view(alternatives.x,boolean.Or);
 Symbol g=get_thm(modes)->x,left=both(g,alternatives.x),right=both(g,alternatives.y);
 Theorem no_rotation=fol_rewrite_reverse(bool_implications_conjoin(
  fol_align_conclusion(denied[4],unary(boolean.Not,direct.x)),
  fol_align_conclusion(denied[6],unary(boolean.Not,direct.y))),bool_not_or(direct.x,direct.y));
 ThmBody mirrored=view(alternatives.y,boolean.And),ways=view(mirrored.x,boolean.Or);
 Theorem no_mirror=fol_rewrite_reverse(bool_implications_conjoin(
  fol_align_conclusion(denied[5],unary(boolean.Not,ways.x)),
  fol_align_conclusion(denied[7],unary(boolean.Not,ways.y))),bool_not_or(ways.x,ways.y));
 Theorem impossible[2]={
  logic_contradiction(logic_extract(left,alternatives.x),logic_weaken(left,no_rotation),goal),
  logic_contradiction(logic_and_left(logic_extract(right,alternatives.y)),logic_weaken(right,no_mirror),goal)};
 return logic_or_cases(modes,impossible[0],impossible[1]);
}

static Theorem presentation_native_step(DefinitionState *s,Symbol target){
 const char *const facts[]={"presentation-step-hubcap","presentation-step-plain-split","presentation-step-reducibility",
  "presentation-step-label-reuse","presentation-step-local-rotation","presentation-step-local-mirror",
  "presentation-step-closed-rotation","presentation-step-closed-mirror","presentation-step-typed-split"};
 for(unsigned i=0;i<9;++i)(void)four_color_finitary_fact(s,facts[i],X,Y);
 Symbol step=four_color_presentation_scope_require(s,PS_STEP),row=four_color_presentation_scope_require(s,PS_LOCAL_ROW),
  claim=four_color_presentation_scope_require(s,PS_PROVED_CLAIM);
 FolOperator ops[]={{step,0,2},{row,0,2},{claim,0,2},{require_to_nat(s),0,1},{require_natural_successor(s),0,1},
  {four_color_structure_require(s,SC_AT),0,2},{four_color_presentation_scope_require(s,PP_HUB_ALL),0,2},
  {four_color_presentation_scope_require(s,GB_MATCH_ALL),0,2},{four_color_presentation_scope_require(s,PP_NODE_ROW),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol tests[9],negative[9],guards[10];guards[0]=goal.x;
 Theorem cases[9],denied[9];
 for(unsigned i=0;i<9;++i){
  Theorem fact=proof_equation(four_color_finitary_fact(s,facts[i],X,Y));
  ThmBody implication=view(get_thm(fact)->f,boolean.Impl);
  ThmBody guard=view(implication.x,boolean.And);
  tests[i]=guard.x;
  negative[i]=unary(boolean.Not,tests[i]);
  Symbol local=both(guards[i],tests[i]);
  Theorem required=bool_implications_conjoin(logic_extract(local,tests[i]),logic_extract(local,goal.x));
  cases[i]=fol_align_conclusion(apply(logic_from_truth(local,fact),required),goal.y);
  guards[i+1]=both(guards[i],negative[i]);
 }
 for(unsigned i=0;i<9;++i)denied[i]=logic_extract(guards[9],negative[i]);
 Theorem result=presentation_unknown_step(s,logic_extract(guards[9],goal.x),denied,goal.y);
 for(unsigned i=9;i>0;--i){
  unsigned branch=i-1;
  Theorem either=logic_from_truth(guards[branch],proof_symm(bool_or_complement(tests[branch])));
  result=logic_or_cases(either,cases[branch],result);
 }
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
