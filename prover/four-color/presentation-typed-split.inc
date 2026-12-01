static Theorem presentation_typed_under(Symbol guard,Theorem equation){
 return logic_from_truth(guard,proof_equation(eq_introduce(equation)));
}

static Theorem presentation_fit_chain(Theorem first,Theorem second){
 ThmBody a=view(get_thm(first)->y,equality_axioms.Eq),b=view(get_thm(second)->y,equality_axioms.Eq);
 if(a.y!=b.x)first=fol_align_conclusion(first,eq_value(a.x,b.x));
 return logic_eq_transitive(first,second);
}

static Theorem presentation_true_test(Theorem condition){
 ThmBody h=*get_thm(condition);
 Symbol g=h.x,test=h.y,z=boolean.True;
 Theorem a=logic_from_truth(both(g,test),proof_refl(z));
 Theorem b=logic_weaken(both(g,z),condition);
 return logic_equivalence(logic_curry(a),logic_curry(b));
}

static Theorem presentation_typed_part_fit(DefinitionState *s,ThmBody goal){
 Symbol g=goal.x,b=context.Bvar0,hub=p0(X),part=p1(X),map=p0(Y),dart=p1(Y);
 Symbol valid=four_color_presentation_scope_require(s,PS_VALID),fit=four_color_presentation_scope_require(s,PS_FIT),
  source=require_discharge_map_exact_fit(s),exact_fit=require_part_map_exact_fit(s),
  len=require_list_length(s),nat=require_to_nat(s),decode=four_color_discharge_require(s,DR_BOX);
 Symbol size=unary(nat,hub),box=unary(decode,part);
 Theorem input=logic_assume(g),checks=logic_and_right(input);
 Theorem hub_fact=fol_rewrite(logic_and_left(input),opened(valid,hub,Y));
 Theorem arity=logic_and_left(logic_and_right(logic_and_right(hub_fact)));
 Theorem fixed=logic_and_left(checks),width=logic_and_right(checks);
 Theorem definition=opened(source,part,Y);
 Symbol address=pair(ctx_lift(map),pair(ctx_lift(dart),unary(len,b)));
 Theorem raw=fol_object_congruence(fixed,term(exact_fit,unary(decode,b),address));
 Theorem eq=presentation_fit_chain(presentation_typed_under(g,definition),raw);
 Symbol indexed=pair(ctx_lift(map),pair(ctx_lift(dart),b));
 Theorem reshape=fol_object_congruence(width,term(exact_fit,ctx_lift(box),indexed));
 eq=presentation_fit_chain(eq,reshape);
 Theorem expanded=opened(exact_fit,box,pair(map,pair(dart,size)));
 eq=presentation_fit_chain(eq,presentation_typed_under(g,expanded));
 ThmBody tests=view(get_thm(expanded)->f,boolean.And);
 Theorem idempotent=exact(scalar_fact(s,"to-nat-idempotent",hub,Y,true));
 arity=presentation_fit_chain(arity,presentation_typed_under(g,proof_symm(idempotent)));
 Theorem confirmed=presentation_true_test(fol_align_conclusion(arity,tests.x));
 Theorem fixed_fit=logic_from_truth(g,proof_equation(eq_reflexive(tests.y)));
 Theorem both_fit=logic_eq_congruence(boolean.And,confirmed,fixed_fit);
 eq=presentation_fit_chain(eq,both_fit);
 Theorem remove=proof_equation(proof_instantiate(boolean.commutative,boolean.True,tests.y));
 remove=chain(remove,proof_equation_symm(proof_instantiate(boolean.identity,tests.y,Y)));
 eq=presentation_fit_chain(eq,presentation_typed_under(g,remove));
 Theorem presentation=opened(fit,box,pair(hub,Y));
 eq=presentation_fit_chain(eq,presentation_typed_under(g,proof_symm(presentation)));
 return fol_align_conclusion(eq,goal.y);
}

static Theorem presentation_typed_split_fit(DefinitionState *s,ThmBody goal){
 Symbol g=goal.x,b=context.Bvar0,hub=p0(X),map=p0(Y),part=p0(p1(X)),spec=p1(p1(X));
 Symbol valid=four_color_presentation_scope_require(s,PS_VALID),minimal=require_map_minimal_counterexample(s),
  split=four_color_part_split_require(s,TS_SPLIT),out=term(split,part,spec);
 Theorem input=logic_assume(g),valid_hub=logic_and_left(input);
 Theorem shape=fol_rewrite(valid_hub,opened(valid,hub,Y));
 Theorem small=logic_and_left(shape),live=logic_and_left(logic_and_right(shape));
 Theorem arity=logic_and_left(logic_and_right(logic_and_right(shape)));
 Theorem counterexample=logic_and_left(logic_and_right(fol_rewrite(small,opened(minimal,map,map))));
 Theorem finite=logic_and_left(apply(scope_law(s,"map-counterexample-valid",map,Y,g),counterexample));
 Theorem actual=bool_implications_conjoin(finite,bool_implications_conjoin(small,live));
 Theorem source=logic_and_right(input),width=logic_and_left(source),checked=logic_and_right(source);
 Theorem rounded=exact(four_color_finitary_fact(s,"discharge-typed-split-good-round",part,spec));
 checked=fol_rewrite(checked,rounded);
 Theorem width_actual=presentation_fit_chain(width,logic_eq_symmetry(arity));
 Theorem old_and_new=apply(scope_law(s,"discharge-typed-split-part-shape",part,spec,g),checked);
 Theorem data=apply(scope_law(s,"part-fit-typed-split-update",part,spec,g),checked);
 Theorem changed=apply(scope_law(s,"map-discharge-typed-split-fit",pair(Y,part),spec,g),
   bool_implications_conjoin(actual,bool_implications_conjoin(width_actual,checked)));
 Theorem old_check=bool_implications_conjoin(logic_and_left(old_and_new),width);
 Theorem new_width=presentation_fit_chain(logic_and_left(logic_and_right(data)),width);
 Theorem new_check=bool_implications_conjoin(logic_and_right(logic_and_right(old_and_new)),new_width);
 Theorem before=apply(scope_law(s,"presentation-typed-part-fit",pair(hub,part),Y,g),bool_implications_conjoin(valid_hub,old_check));
 Theorem after=apply(scope_law(s,"presentation-typed-part-fit",pair(hub,out),Y,g),bool_implications_conjoin(valid_hub,new_check));
 Theorem law=presentation_fit_chain(logic_eq_symmetry(after),changed);
 Symbol branch=view(view(get_thm(changed)->y,equality_axioms.Eq).y,boolean.And).y;
 law=presentation_fit_chain(law,fol_object_congruence(before,both(b,ctx_lift(branch))));
 return fol_align_conclusion(law,goal.y);
}

static Theorem presentation_typed_fit_theorem(DefinitionState *s,Symbol target,bool part){
 (void)scalar_fact(s,"to-nat-idempotent",X,Y,true);
 if(!part){
  const char *const deps[]={"presentation-typed-part-fit","map-counterexample-valid","discharge-typed-split-good-round",
   "discharge-typed-split-part-shape","part-fit-typed-split-update","map-discharge-typed-split-fit"};
  for(unsigned i=0;i<sizeof deps/sizeof *deps;++i)(void)four_color_finitary_fact(s,deps[i],X,Y);
 }
 FolOperator ops[]={{four_color_presentation_scope_require(s,PS_VALID),0,2},{four_color_presentation_scope_require(s,PS_FIT),0,2},
  {require_discharge_map_exact_fit(s),0,2},{require_part_map_fit(s),0,2},{require_part_map_exact_fit(s),0,2},
  {four_color_discharge_require(s,DR_BOX),0,1},{require_to_discharge_part(s),0,1},{require_list_length(s),0,1},{require_to_nat(s),0,1},
  {four_color_part_split_require(s,TS_GOOD),0,2},{four_color_part_split_require(s,TS_SPLIT),0,2},
  {require_map_degree_prefix(s),0,2},{require_map_degree_sector(s),0,2},{require_map_darts(s),0,1},
  {require_map_face_orbit(s),0,2},{require_nat_cardinality(s),0,1},{require_map_minimal_counterexample(s),0,1},
  {four_color_structure_require(s,SC_AT),0,2},{four_color_structure_require(s,SC_LT),0,2},{require_natural_successor(s),0,1},
  {four_color_parts_require(s,PT_FIT),0,2},{require_map_degree_observations(s),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Theorem result=part?presentation_typed_part_fit(s,goal):presentation_typed_split_fit(s,goal);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}

static Theorem presentation_choice(Theorem meaning,Theorem evidence,bool yes,Theorem rounded){
 ThmBody branch=view(get_thm(meaning)->f,conditional.Ite),values=view(branch.y,boolean.Pair);
 Symbol test=branch.x,selected=yes?values.x:values.y,other=yes?values.y:values.x;
 if(yes==false){
  meaning=chain(meaning,proof_symm(ite_swap(test,selected,other)));
  test=unary(boolean.Not,test);
 }
 Theorem reduction=chain(ite_same_then(test,selected,other,selected),ite_diagonal(test,selected));
 ConditionalEquation choice=conditional_selection(test,ite(test,selected,other),selected,reduction);
 Theorem rule=rounded?conditional_predicate_with_round(choice,rounded):conditional_predicate(choice);
 Theorem value=apply(logic_from_truth(get_thm(evidence)->x,proof_equation(rule)),evidence);
 return presentation_fit_chain(presentation_typed_under(get_thm(evidence)->x,meaning),value);
}

static Theorem presentation_typed_split_cover(DefinitionState *s,ThmBody goal,Symbol fit,Symbol cover){
 ThmBody call=view(goal.y,cover);
 Theorem meaning=opened(cover,call.x,call.y);
 Symbol all=get_thm(meaning)->f,w=fol_witness(all,false),info=pair(p0(X),w);
 ThmBody point=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 ThmBody statement=view(point.y,boolean.Impl);
 Symbol part=p0(p1(X)),spec=p1(p1(X)),other=require_typed_split_opposite(s),opposite=unary(other,spec);
 Symbol base=both(goal.x,point.x),g=both(base,statement.x);
 Theorem checked=logic_extract(g,goal.x),valid=logic_extract(g,point.x);
 Theorem width=logic_and_left(checked),good=logic_and_right(checked);
 Theorem flipped=scope_law(s,"discharge-typed-split-opposite",part,spec,g);
 Theorem other_good=apply(logic_and_left(flipped),good);
 Theorem halves[2]={
  apply(scope_law(s,"presentation-typed-split-fit",X,w,g),bool_implications_conjoin(valid,checked)),
  apply(scope_law(s,"presentation-typed-split-fit",pair(p0(X),pair(part,opposite)),w,g),
   bool_implications_conjoin(valid,bool_implications_conjoin(width,other_good)))
 };
 ThmBody left=view(get_thm(halves[0])->y,equality_axioms.Eq),right=view(get_thm(halves[1])->y,equality_axioms.Eq);
 Symbol branch[]={view(left.y,boolean.And).y,view(right.y,boolean.And).y};
 ThmBody choose=view(branch[0],conditional.Ite),other_choose=view(branch[1],conditional.Ite);
 ThmBody values=view(choose.y,boolean.Pair),other_values=view(other_choose.y,boolean.Pair);
 Symbol test=choose.x,not_test=unary(boolean.Not,test),low=values.x,high=values.y;
 Theorem flag=logic_close(logic_and_right(scope_law(s,"discharge-typed-split-opposite",part,spec,boolean.True)));
 Theorem flag_eq=exact(flag);
 flag_eq=chain(fol_equal(other_choose.x,get_thm(flag_eq)->out),flag_eq);
 flag_eq=chain(flag_eq,fol_equal(get_thm(flag_eq)->f,not_test));
 FolFold expose;fol_unfold_begin(&expose,other);
 Theorem same_low=fol_equal(other_values.x,low),same_high=fol_equal(other_values.y,high);
 fol_fold_end(&expose);
 Theorem swapped=chain(ite_rewrite(flag_eq,same_low,same_high),ite_swap(test,low,high));
 const Theorem flags[]={proof_refl(branch[0]),swapped};
 Symbol left_box=p0(call.y),right_box=p0(p1(call.y)),boxes[]={left_box,right_box};
 Theorem parent=fol_rewrite_reverse(logic_extract(g,statement.x),fit_round(s,call.x,info));
 Symbol flag_cases[]={test,not_test},degree_cases[]={low,high};
 Theorem covered[2];
 for(unsigned order=0;order<2;++order){
  Symbol h=both(g,flag_cases[order]);
  Theorem alternatives[2];
  for(unsigned side=0;side<2;++side){
   unsigned child=side^order;
   Symbol k=both(h,degree_cases[side]);
   Theorem selected=presentation_choice(flags[child],logic_extract(k,flag_cases[order]),order==0,0);
   Theorem degree=fol_eq_rewrite_bounded(logic_extract(k,degree_cases[side]),logic_eq_symmetry(selected),NULL);
   Theorem fitting=bool_implications_conjoin(logic_weaken(k,parent),degree);
   fitting=fol_eq_rewrite_bounded(fitting,logic_eq_symmetry(logic_weaken(k,halves[child])),NULL);
   fitting=fol_rewrite(fitting,fit_round(s,boxes[child],info));
   Symbol other_fit=term(fit,boxes[1-child],info);
   fitting=logic_or_intro(fitting,ite(other_fit,boolean.True,boolean.False),child!=0);
   alternatives[side]=fol_align_conclusion(fitting,statement.y);
  }
  covered[order]=logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(low))),alternatives[0],alternatives[1]);
 }
 Theorem result=logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(test))),covered[0],covered[1]);
 result=fol_align_conclusion(logic_curry(result),point.y);
 return fol_rewrite_reverse(fol_all_intro(all,logic_curry(result)),meaning);
}

static Theorem presentation_typed_split_force(DefinitionState *s,ThmBody goal,Symbol forced){
 ThmBody claim=view(goal.y,boolean.Impl),from=view(claim.x,forced),to=view(claim.y,forced);
 Symbol part=p0(p1(X)),base=p1(p1(X)),hub=p0(X),b=context.Bvar0;
 Symbol decode=four_color_discharge_require(s,DR_BOX),good=four_color_part_split_require(s,TS_GOOD);
 Symbol left_base=p0(to.x),left=p1(to.x),selected=view(left_base,decode).x;
 Symbol test=view(selected,conditional.Ite).x,not_test=unary(boolean.Not,test),guard=both(goal.x,claim.x);
 Theorem positive_round=exact(four_color_finitary_fact(s,"discharge-typed-split-good-round",base,Y));
 Theorem canonical=fol_equal(test,term(good,base,Y));
 positive_round=chain(canonical,positive_round);
 positive_round=chain(positive_round,ite_round_definition(term(good,base,Y)));
 positive_round=chain(positive_round,ite_rewrite(proof_symm(canonical),proof_refl(boolean.True),proof_refl(boolean.False)));
 Theorem negative_round=chain(proof_diagonal_congruence(boolean.Not,positive_round),proof_symm(ite_round_not(test)));
 Symbol yes=both(guard,test),no=both(guard,not_test);
 Theorem fallback=presentation_choice(proof_refl(selected),logic_extract(no,not_test),false,negative_round);
 Theorem changed=fol_object_congruence(fallback,term(forced,pair(unary(decode,b),ctx_lift(left)),ctx_lift(hub)));
 Theorem reflexive=scope_law(s,"presentation-forced-reflexive",left,hub,no);
 Theorem missing=fol_eq_rewrite_bounded(reflexive,logic_eq_symmetry(changed),NULL);
 missing=fol_align_conclusion(missing,claim.y);

 Theorem definition=opened(forced,to.x,to.y);
 Symbol all=get_thm(definition)->f,w=fol_witness(all,false),info=pair(hub,w);
 ThmBody point=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 ThmBody row=view(point.y,boolean.Impl);
 Symbol h=both(yes,point.x),g=both(h,row.x);
 Theorem widths=logic_extract(g,goal.x),rest=logic_and_right(widths),valid=logic_extract(g,point.x);
 Theorem base_check=bool_implications_conjoin(logic_and_left(rest),logic_extract(g,test));
 Theorem part_check=bool_implications_conjoin(logic_and_left(widths),logic_and_right(rest));
 Theorem base_split=apply(scope_law(s,"presentation-typed-split-fit",pair(hub,pair(base,Y)),w,g),
  bool_implications_conjoin(valid,base_check));
 Theorem part_split=apply(scope_law(s,"presentation-typed-split-fit",pair(hub,pair(part,Y)),w,g),
  bool_implications_conjoin(valid,part_check));
 Theorem chosen=presentation_choice(proof_refl(selected),logic_extract(g,test),true,positive_round);
 Symbol fit=four_color_presentation_scope_require(s,PS_FIT);
 Theorem read=fol_object_congruence(chosen,term(fit,unary(decode,b),ctx_lift(info)));
 Theorem first=fol_rewrite_reverse(logic_extract(g,row.x),fit_round(s,left_base,info));
 first=fol_eq_rewrite_bounded(first,presentation_fit_chain(read,base_split),NULL);
 Theorem forced_before=at(forced,from.x,from.y,w,logic_extract(g,claim.x),valid);
 Theorem base_fit=fol_rewrite(logic_and_left(first),fit_round(s,p0(from.x),info));
 Theorem parent_fit=apply(forced_before,base_fit);
 parent_fit=fol_rewrite_reverse(parent_fit,fit_round(s,p1(from.x),info));
 Theorem branch=bool_implications_conjoin(parent_fit,logic_and_right(first));
 branch=fol_eq_rewrite_bounded(branch,logic_eq_symmetry(part_split),NULL);
 branch=fol_rewrite(branch,fit_round(s,left,info));
 Theorem point_fit=fol_align_conclusion(logic_curry(branch),point.y);
 Theorem present=fol_rewrite_reverse(fol_all_intro(all,logic_curry(point_fit)),definition);
 Theorem cases=logic_from_truth(guard,proof_symm(bool_or_complement(test)));
 return logic_curry(logic_or_cases(cases,present,missing));
}
