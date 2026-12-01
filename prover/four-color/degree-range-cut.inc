static Theorem cut_successor_normal(const Ranges *r){
 Symbol next=require_natural_successor(r->s);
 Theorem norm=four_color_structural_law(r->s,"nat-normal-successor",unary(r->norm,unary(next,X)),unary(next,X));
 return proof_equation(proof_template_instantiate(norm,Y,X));
}

static Theorem cut_successor_membership(const Ranges *r,Symbol lower,Symbol cut,Symbol end,Theorem end_normal){
 Symbol next=require_natural_successor(r->s),equal=eq_value(lower,cut);
 Theorem next_def=opened(next,Y,Y);
 Theorem successor=range_exact(named(r,"successor-membership",cut,lower,false));
 Theorem native=range_chain(opened(r->lt,lower,end),proof_congruence(sets.In,proof_refl(lower),end_normal));
 native=range_chain(native,proof_congruence(sets.In,proof_refl(lower),next_def));
 native=range_chain(native,successor);
 return range_chain(native,proof_congruence(boolean.Or,proof_symm(less_membership(r,lower,cut)),proof_refl(equal)));
}

static Theorem degree_range_cut_order(const Ranges *r,Symbol target){
 DefinitionState *s=r->s;
 (void)named(r,"to-nat-closed",X,Y,true);
 (void)named(r,"to-nat-identity",X,Y,true);
 (void)named(r,"ordinal-comparison",X,Y,false);
 (void)named(r,"membership-asymmetric",X,Y,false);
 (void)named(r,"successor-membership",X,Y,false);
 Symbol next=require_natural_successor(s);
 FolOperator ops[]={{r->norm,0,1},{r->natural,0,1},{r->lt,0,2},{next,0,1}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,equality_axioms.Eq);
 ThmBody positive=view(goal.x,r->lt),reversed=view(view(goal.y,boolean.Not).x,r->lt);
 Symbol lower=positive.x,cut=reversed.x,end=positive.y,b=context.Bvar0;
 Theorem membership=cut_successor_membership(r,lower,cut,end,cut_successor_normal(r));
 Theorem choices=fol_rewrite(logic_assume(goal.x),membership);
 ThmBody alternatives=view(get_thm(choices)->y,boolean.Or);
 Symbol strict=both(goal.x,alternatives.x),equal=both(goal.x,alternatives.y);
 Theorem ascending=weak_of_strict(r,lower,cut,logic_extract(strict,alternatives.x));
 Theorem irreflexive=logic_from_truth(equal,four_color_natural_order_rule(s,r->lt,lower,false));
 Theorem substituted=fol_object_congruence(logic_extract(equal,alternatives.y),no(term(r->lt,b,ctx_lift(lower))));
 Theorem same=fol_eq_rewrite_bounded(irreflexive,substituted,NULL);
 Theorem weak=logic_or_cases(choices,fol_align_conclusion(ascending,goal.y),fol_align_conclusion(same,goal.y));
 Theorem ordered=weak_cases(r,lower,cut,logic_assume(goal.y));
 Theorem present=fol_rewrite_reverse(ordered,membership);
 Theorem result=bool_implies_antisymm(weak,fol_align_conclusion(present,goal.x));
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return proof_equation(eq_introduce(result));
}

/* Normalize just the two mask projections in the native meet. */
static Theorem cut_meet_view(const Ranges *r,Symbol range,Symbol mask,Symbol meet,
                             Theorem first,Theorem second){
 Symbol lo_a=lo(r,range),hi_a=hi(r,range),z=boolean.False;
 Symbol lo_b=get_thm(first)->out,hi_b=get_thm(second)->out;
 Symbol a_infinite=eq_value(hi_a,z);
 Theorem lower_test=proof_congruence(r->lt,proof_refl(lo_a),first);
 Theorem lower=ite_rewrite(lower_test,first,proof_refl(lo_a));
 Theorem upper_test=proof_congruence(r->lt,proof_refl(hi_a),second);
 Theorem upper=ite_rewrite(upper_test,proof_refl(hi_a),second);
 Theorem b_infinite=proof_congruence(equality_axioms.Eq,second,proof_refl(z));
 upper=ite_rewrite(b_infinite,proof_refl(hi_a),upper);
 upper=ite_rewrite(proof_refl(a_infinite),second,upper);
 Theorem normalized=proof_congruence(boolean.Pair,lower,upper);
 Symbol original=pair(ite(term(r->lt,lo_a,lo_b),lo_b,lo_a),
  ite(a_infinite,hi_b,ite(eq_value(hi_b,z),hi_a,ite(term(r->lt,hi_a,hi_b),hi_a,hi_b))));
 Theorem definition=opened(meet,range,mask);
 return range_chain(range_chain(definition,fol_equal(get_thm(definition)->f,original)),normalized);
}

static Theorem cut_low_upper(const Ranges *r,Symbol high,Symbol end,Theorem upper,Theorem end_normal){
 Symbol g=get_thm(upper)->x,z=boolean.False,infinite=eq_value(high,z);
 Symbol strict=term(r->lt,end,high),finite=both(g,strict),open=both(g,infinite);
 upper=fol_align_conclusion(upper,either(infinite,strict));
 Symbol minimum=ite(term(r->lt,high,end),high,end),inner=ite(eq_value(end,z),high,minimum);
 Theorem a=endpoint_choice(logic_extract(open,infinite),infinite,end,inner,true);
 Theorem follows=logic_extract(finite,strict);
 Theorem member=fol_rewrite(follows,less_membership(r,end,high));
 Theorem finite_high=set_member_nonempty(high,end,member);
 Theorem choose_bound=endpoint_choice(finite_high,infinite,end,inner,false);
 Symbol next=require_natural_successor(r->s);
 Theorem empty=four_color_structural_law(r->s,"eq-successor-zero",eq_value(unary(next,X),z),z);
 empty=proof_equation(proof_template_instantiate(empty,Y,X));
 Theorem not_empty=proof_diagonal_congruence(boolean.Not,empty);
 not_empty=range_chain(not_empty,bool_evaluate(no(z)));
 Theorem positive=fol_align_conclusion(logic_from_truth(finite,proof_symm(not_empty)),no(eq_value(end,z)));
 Theorem choose_minimum=endpoint_choice(positive,eq_value(end,z),high,minimum,false);
 Symbol norm_end=get_thm(end_normal)->out;
 Theorem strict_normal=fol_rewrite_reverse(follows,proof_congruence(r->lt,end_normal,proof_refl(high)));
 Theorem ordered=weak_of_strict(r,norm_end,high,strict_normal);
 Theorem compare=proof_congruence(r->lt,proof_refl(high),end_normal);
 ordered=fol_rewrite(ordered,proof_diagonal_congruence(boolean.Not,compare));
 Theorem choose_end=endpoint_choice(ordered,term(r->lt,high,end),high,end,false);
 Theorem finite_value=logic_eq_transitive(choose_bound,logic_eq_transitive(choose_minimum,choose_end));
 return logic_or_cases(upper,a,finite_value);
}

static Theorem degree_range_strict_split(const Ranges *r,Symbol target){
 DefinitionState *s=r->s;
 (void)named(r,"to-nat-closed",X,Y,true);
 (void)named(r,"to-nat-identity",X,Y,true);
 (void)named(r,"ordinal-comparison",X,Y,false);
 (void)named(r,"membership-asymmetric",X,Y,false);
 (void)named(r,"successor-membership",X,Y,false);
 Symbol meet=four_color_parts_require(s,PT_MEET),next=require_natural_successor(s),z=boolean.False;
 FolOperator ops[]={{r->norm,0,1},{r->natural,0,1},{r->lt,0,2},{next,0,1},{meet,0,2}};
 FolFold folds[sizeof ops/sizeof *ops];fol_operators_begin(folds,sizeof folds/sizeof *folds,ops);
 ThmBody rule=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=rule.x,range=unary(boolean.P0,X),floor=unary(boolean.P1,X),end=unary(next,Y),
  bottom=lo(r,range),top=hi(r,range),cut=unary(r->norm,Y);
 Symbol left=pair(floor,end),right=pair(end,z),floor_norm=unary(r->norm,floor);
 Theorem norm_end=cut_successor_normal(r);
 Theorem norm_zero=four_color_structural_law(s,"nat-normal-zero",unary(r->norm,z),z);
 Theorem low_lo=fol_equal(lo(r,left),floor_norm);
 Theorem low_hi=range_chain(fol_equal(hi(r,left),get_thm(norm_end)->out),norm_end);
 Theorem high_lo=range_chain(fol_equal(lo(r,right),get_thm(norm_end)->out),norm_end);
 Theorem high_hi=range_chain(fol_equal(hi(r,right),get_thm(norm_zero)->out),norm_zero);
 Theorem low_view=cut_meet_view(r,range,left,meet,low_lo,low_hi);
 Theorem high_view=cut_meet_view(r,range,right,meet,high_lo,high_hi);
 Theorem tests=logic_assume(g),floor_test=logic_and_left(tests),inside=logic_and_right(tests);
 Theorem low_first=endpoint_choice(floor_test,term(r->lt,bottom,floor_norm),floor_norm,bottom,false);
 Theorem low_second=cut_low_upper(r,top,end,logic_and_right(inside),norm_end);
 Theorem low=logic_eq_transitive(range_under(g,low_view),logic_eq_congruence(boolean.Pair,low_first,low_second));
 Theorem alternatives=weak_cases(r,bottom,cut,logic_and_left(inside));
 Theorem present=fol_rewrite_reverse(alternatives,cut_successor_membership(r,bottom,cut,end,norm_end));
 Theorem high_first=endpoint_choice(present,term(r->lt,bottom,end),end,bottom,true);
 Symbol inf=eq_value(top,z),min=ite(term(r->lt,top,z),top,z);
 Theorem always=proof_equation_symm(eq_reflexive(z));
 Theorem retain=ite_rewrite(proof_refl(inf),proof_refl(z),
   range_chain(ite_rewrite(always,proof_refl(top),proof_refl(min)),ite_true(top,min)));
 retain=range_chain(retain,ite_rewrite(eq_symmetric_values(top,z),proof_refl(z),proof_refl(top)));
 retain=range_chain(retain,eq_select(z,top));
 Theorem high=logic_eq_transitive(range_under(g,high_view),
   logic_eq_congruence(boolean.Pair,high_first,range_under(g,retain)));
 Theorem result=fol_align_conclusion(bool_implications_conjoin(low,high),rule.y);
 fol_operators_end(folds,sizeof folds/sizeof *folds);
 return result;
}
