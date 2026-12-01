static bool native_box_within_name(const char *name){
 return !strcmp(name,"box-within-meet-left")||!strcmp(name,"box-within-meet-right");
}

static Theorem native_claim_selection(Theorem claim,Theorem rounded){
 Symbol value=get_thm(claim)->y,t=boolean.True;
 Theorem equal=eq_symmetric_values(t,value);
 equal=prefix_chain(equal,proof_congruence(equality_axioms.Eq,rounded,proof_refl(t)));
 equal=prefix_chain(equal,prefix_chain(eq_round_true(value),proof_symm(rounded)));
 return proof_symm(eq_conditional_select(logic_rewrite_reverse(claim,equal)));
}

static Theorem native_meet_subset(DefinitionState *s,Symbol lhs,Symbol rhs,Theorem contained,bool right){
 Symbol meet=four_color_parts_require(s,PT_MEET),sub=four_color_parts_require(s,PT_SUBSET);
 Symbol contains=four_color_parts_require(s,PT_CONTAINS),g=get_thm(contained)->x;
 ThmBody block=view(lhs,meet);
 Theorem rule=four_color_range_containment_from_fits(s,lhs,rhs);
 Symbol all=view(get_thm(rule)->f,boolean.Impl).x,w=fol_witness(all,false);
 ThmBody point=view(get_thm(fol_evaluate(w,fol_body(all,false)))->f,boolean.Impl);
 Symbol h=both(g,point.x),fit=term(contains,lhs,w);
 Theorem fitting=logic_extract(h,point.x);
 if(!fol_match(get_thm(fitting)->y,fit))fitting=fol_rewrite_reverse(fitting,logic_proposition(fit));
 Theorem expose=exact(four_color_finitary_fact(s,"degree-range-meet-fits",term(boolean.Pair,block.x,block.y),w));
 fitting=fol_rewrite(fol_align_conclusion(fitting,get_thm(expose)->out),expose);
 Theorem side=right?logic_and_right(fitting):logic_and_left(fitting);
 Symbol first=right?block.y:block.x;
 Theorem contract=four_color_finitary_fact(s,"degree-range-subset-fits",term(boolean.Pair,first,rhs),w);
 ThmBody expected=view(get_thm(contract)->f,boolean.Impl);
 ThmBody constraint=view(expected.x,boolean.And);
 contained=fol_align_conclusion(logic_weaken(h,contained),term(sub,first,rhs));
 Theorem statement=bool_implications_conjoin(contained,fol_align_conclusion(side,constraint.y));
 Theorem result=native_apply(logic_from_truth(h,contract),statement);
 if(!fol_match(get_thm(result)->y,point.y))result=fol_rewrite(result,logic_proposition(get_thm(result)->y));
 Theorem every=fol_all_intro(all,logic_curry(fol_align_conclusion(result,point.y)));
 return native_apply(logic_from_truth(g,rule),every);
}

static Theorem native_box_within(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs){
 bool right=!strcmp(name,"box-within-meet-right");
 Symbol within=require_local_range_within(s),meet=four_color_local_bound_require(s,LB_MEET),
  read=four_color_parts_require(s,PT_AT),sub=four_color_parts_require(s,PT_SUBSET),
  range_meet=four_color_parts_require(s,PT_MEET),fit=four_color_parts_require(s,PT_CONTAINS),b=context.Bvar0;
 (void)four_color_finitary_fact(s,"box-meet-range",X,Y);
 (void)four_color_finitary_fact(s,"degree-range-meet-fits",X,Y);
 (void)four_color_finitary_fact(s,"degree-range-subset-fits",X,Y);
 (void)four_color_range_containment_from_fits(s,X,Y);
 FolOperator ops[]={{within,0,2},{meet,0,2},{read,0,2},{sub,0,2},{range_meet,0,2},{fit,0,2},
  {require_to_nat(s),0,1},{require_list_length(s),0,1},{four_color_structure_require(s,SC_LT),0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody want=view(lhs,within),boxes=view(want.x,meet),selection=view(rhs,conditional.Ite);
 Symbol guard=selection.x,coordinate=unary(boolean.P0,want.y),range=unary(boolean.P1,want.y);
 Theorem join=exact(four_color_finitary_fact(s,"box-meet-range",term(boolean.Pair,boxes.x,boxes.y),coordinate));
 ThmBody look=view(get_thm(join)->f,conditional.Ite),arms=view(look.y,boolean.Pair);
 Symbol present=look.x,absent=unary(boolean.Not,present),h=right?guard:both(guard,present);
 Theorem accepted=logic_assume(h);
 Theorem inside=right?logic_and_left(accepted):logic_and_right(accepted);
 inside=fol_align_conclusion(inside,present);
 Theorem have=right?logic_and_right(accepted):logic_and_left(accepted);
 Symbol source=right?boxes.y:boxes.x;
 Theorem original=opened(within,source,want.y),target=opened(within,want.x,want.y);
 have=fol_rewrite(fol_align_conclusion(have,get_thm(original)->out),original);
 Theorem selected=native_eq_chain(native_under(h,join),prefix_ite_arm(inside,present,arms.x,arms.y,true));
 Theorem relation=native_meet_subset(s,arms.x,range,have,right);
 Theorem body=term(sub,b,ctx_lift(range));
 Theorem expanded=fol_eq_rewrite_bounded(relation,fol_object_congruence(logic_eq_symmetry(selected),body),NULL);
 if(!right){
  Symbol k=both(guard,absent);
  Theorem missing=logic_extract(k,absent);
  Theorem out=native_eq_chain(native_under(k,join),prefix_ite_arm(missing,present,arms.x,arms.y,false));
  Theorem box=opened(read,boxes.x,coordinate);
  ThmBody before=view(get_thm(box)->f,conditional.Ite),branches=view(before.y,boolean.Pair);
  Theorem prior=prefix_ite_arm(fol_align_conclusion(missing,unary(boolean.Not,before.x)),before.x,branches.x,branches.y,false);
  Theorem old=native_eq_chain(native_under(k,box),prior);
  Theorem observed=native_eq_chain(old,logic_eq_symmetry(out));
  Theorem old_guard=fol_align_conclusion(logic_and_left(logic_assume(k)),get_thm(original)->out);
  Theorem allowed=fol_rewrite(old_guard,original);
  Theorem consequent=fol_eq_rewrite_bounded(allowed,fol_object_congruence(observed,body),NULL);
  Theorem cases=logic_from_truth(guard,proof_symm(bool_or_complement(present)));
  expanded=logic_or_cases(cases,expanded,fol_align_conclusion(consequent,get_thm(expanded)->y));
 }
 Theorem result=fol_rewrite_reverse(fol_align_conclusion(expanded,get_thm(target)->f),target);
 Theorem rounded=prefix_chain(target,proof_symm(logic_round_result(target)));
 result=native_claim_selection(result,rounded);
 result=native_adapter_endpoints(result,lhs,rhs);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
