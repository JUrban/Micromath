/* The scalar producer's sums and limits are natural. Keep those facts in
 * the schema so that no comparison relies on an untyped structure sum. */
bool four_color_native_scalar_available(const char *name) {
  return !strcmp(name,"count normalized natural (global)")||
    !strcmp(name,"count rounded natural (global)")||
    !strcmp(name,"count addition natural (global)")||
    !strcmp(name,"count indicator upper (global)")||
    !strcmp(name,"count exclusive sum (global)")||
    !strcmp(name,"count sum upper (global)")||
    !strcmp(name,"count sum commutativity (global)")||
    !strcmp(name,"count sum associativity (global)")||
    !strcmp(name,"guard-count-add")||!strcmp(name,"guard-count-weaken");
}

static Theorem scalar_boolean_value(Symbol guard,Symbol bit,bool yes) {
  Symbol value=yes?boolean.True:boolean.False;
  Symbol forward=term(boolean.Impl,bit,value),backward=term(boolean.Impl,value,bit);
  Theorem fact=logic_extract(guard,yes?bit:no(bit));
  Theorem a,b;
  if(yes) {
    a=logic_from_truth(guard,boolean_tautology(forward,1,&bit));
    b=logic_curry(logic_under(value,fact));
  } else {
    a=fol_rewrite_reverse(fact,boolean_equation(forward,no(bit),1,&bit));
    b=logic_from_truth(guard,boolean_tautology(backward,1,&bit));
  }
  return logic_equivalence(a,b);
}

static Theorem scalar_bit_natural(const Charge *c,Symbol rhs,Theorem zero,Theorem one) {
  Symbol bit=view(rhs,c->nat).x,t=boolean.True;
  Symbol h=both(t,bit),l=both(t,no(bit)),body=unary(c->nat,context.Bvar0);
  Theorem high=fol_object_congruence(logic_eq_symmetry(scalar_boolean_value(h,bit,true)),body);
  Theorem low=fol_object_congruence(logic_eq_symmetry(scalar_boolean_value(l,bit,false)),body);
  Theorem yes=fol_eq_rewrite_bounded(logic_from_truth(h,one),high,NULL);
  Theorem no_case=fol_eq_rewrite_bounded(logic_from_truth(l,zero),low,NULL);
  Theorem cases=logic_from_truth(t,proof_symm(bool_or_complement(bit)));
  return logic_close(logic_or_cases(cases,yes,no_case));
}

static Theorem scalar_bit_upper(const Charge *c,Symbol rhs) {
  Symbol upper=require_pattern_count_upper(c->s),t=boolean.True,z=boolean.False;
  ThmBody call=view(rhs,upper);
  Symbol bit=call.x,one=call.y;
  Theorem positive=four_color_natural_order_rule(c->s,c->lt,one,false);
  positive=chain(positive,proof_symm(opened(upper,one,one)));
  Theorem zero=four_color_structural_law(c->s,"nat-normal-zero",unary(c->norm,z),z);
  Theorem lt=opened(c->lt,one,z);
  lt=chain(lt,proof_congruence(sets.In,proof_refl(one),zero));
  lt=chain(lt,set_empty(one));
  Theorem negative=chain(proof_symm(bool_evaluate(no(z))),proof_diagonal_congruence(boolean.Not,proof_symm(lt)));
  negative=chain(negative,proof_symm(opened(upper,z,one)));
  Theorem one_value=four_color_ordinal_literal_next(c->s,0);
  Symbol h=both(t,bit),l=both(t,no(bit));
  Theorem high=logic_eq_transitive(scalar_boolean_value(h,bit,true),under(h,proof_symm(one_value)));
  Theorem low=scalar_boolean_value(l,bit,false);
  Symbol test=term(upper,context.Bvar0,ctx_lift(one));
  Theorem yes=fol_eq_rewrite_bounded(logic_from_truth(h,positive),
    fol_object_congruence(logic_eq_symmetry(high),test),NULL);
  Theorem no_case=fol_eq_rewrite_bounded(logic_from_truth(l,negative),
    fol_object_congruence(logic_eq_symmetry(low),test),NULL);
  Theorem cases=logic_from_truth(t,proof_symm(bool_or_complement(bit)));
  return logic_close(logic_or_cases(cases,yes,no_case));
}

static Theorem scalar_add_zero_side(const Charge *c,Symbol a,Symbol b,Theorem na,Theorem nb) {
  bool left=a==boolean.False;
  Symbol value=left?b:a;
  Theorem addition=sum_view(c,a,b,na,nb);
  Theorem reduced=exact(named(c,left?"int-add-zero-left":"int-add-zero-right",value,Y,true));
  Symbol g=get_thm(na)->x;
  Theorem integer=use(named(c,"int-natural",value,Y,true),left?nb:na);
  Theorem normal=use(named(c,"to-int-identity",value,Y,true),integer);
  return logic_eq_transitive(addition,logic_eq_transitive(under(g,reduced),normal));
}

static Theorem scalar_exclusive_case(const Charge *c,Symbol ambient,Symbol a,Symbol b,Symbol value,
                                    bool first,bool second,Theorem zero,Theorem one) {
  Symbol t=boolean.True,z=boolean.False,joined=both(a,b);
  Symbol g=both(both(ambient,first?a:no(a)),second?b:no(b));
  Symbol result=eq_value(value,term(c->add,a,b));
  if(first&&second) {
    Theorem both_bits=bool_implications_conjoin(logic_extract(g,a),logic_extract(g,b));
    return logic_contradiction(both_bits,logic_extract(g,no(joined)),result);
  }
  Symbol x=first?t:z,y=second?t:z;
  Theorem av=scalar_boolean_value(g,a,first),bv=scalar_boolean_value(g,b,second);
  Theorem sides=two_values(c->add,av,bv);
  Theorem normal=scalar_add_zero_side(c,x,y,logic_from_truth(g,first?one:zero),
    logic_from_truth(g,second?one:zero));
  Theorem sum=logic_eq_transitive(sides,normal);
  Theorem either=two_values(boolean.Or,av,bv);
  Theorem literal=bool_evaluate(term(boolean.Or,x,y));
  return logic_eq_transitive(logic_eq_transitive(either,under(g,literal)),logic_eq_symmetry(sum));
}

static Theorem scalar_exclusive_sum(const Charge *c,Symbol lhs,Symbol rhs) {
  Symbol a=unary(conditional.RoundBool,X),b=unary(conditional.RoundBool,Y);
  Symbol joined=both(a,b),g=no(joined),value=term(boolean.Or,a,b);
  Theorem zero=four_color_ordinal_literal_natural(c->s,0),one=four_color_ordinal_literal_natural(c->s,1);
  Theorem both_cases[2];
  for(unsigned first=0;first<2;++first) {
    Symbol h=both(g,first?a:no(a));
    Theorem yes=scalar_exclusive_case(c,g,a,b,value,first,true,zero,one);
    Theorem no_case=scalar_exclusive_case(c,g,a,b,value,first,false,zero,one);
    both_cases[first]=logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(b))),yes,no_case);
  }
  Theorem condition=logic_from_truth(g,proof_symm(bool_or_complement(a)));
  Theorem selected=proof_symm(proof_equation(eq_conditional_select(logic_or_cases(condition,both_cases[1],both_cases[0]))));
  selected=chain(selected,ite_swap(joined,value,lhs));
  ThmBody goal=view(rhs,conditional.Ite),branches=view(goal.y,boolean.Pair);
  Theorem x=ite_round_definition(X),y=ite_round_definition(Y);
  Theorem tested=chain(proof_congruence(boolean.And,x,y),proof_symm(ite_round_boolean(boolean.And,X,Y)));
  Symbol either=term(boolean.Or,X,Y);
  Theorem output=chain(proof_congruence(boolean.Or,x,y),proof_symm(ite_round_boolean(boolean.Or,X,Y)));
  output=chain(output,proof_symm(ite_round_definition(either)));
  output=chain(output,fol_equal(get_thm(output)->f,branches.y));
  selected=chain(selected,ite_rewrite(tested,proof_refl(lhs),output));
  return chain(selected,ite_round_condition(goal.x,lhs,branches.y));
}

static Theorem scalar_sum_natural(const Charge *c,Symbol a,Symbol b,Theorem na,Theorem nb) {
  Theorem sum=sum_view(c,a,b,na,nb);
  Theorem natural_value=sum_natural(c,a,b,na,nb);
  Theorem to_native=fol_object_congruence(logic_eq_symmetry(sum),unary(c->nat,context.Bvar0));
  return fol_eq_rewrite_bounded(natural_value,to_native,NULL);
}

static Theorem scalar_upper_sum(const Charge *c,Symbol result,Symbol g,Theorem first,Theorem second) {
  Symbol upper=require_pattern_count_upper(c->s);
  ThmBody left=view(get_thm(first)->y,upper),right=view(get_thm(second)->y,upper);
  Symbol a=left.x,b=right.x,k=left.y,l=right.y;
  Theorem types=logic_and_left(logic_assume(g));
  Theorem counts=logic_and_left(types),limits=logic_and_right(types);
  Theorem na=logic_and_left(counts),nb=logic_and_right(counts);
  Theorem nk=logic_and_left(limits),nl=logic_and_right(limits);
  first=integer_bound(c,a,k,na,nk,fol_rewrite(first,opened(upper,a,k)));
  second=integer_bound(c,b,l,nb,nl,fol_rewrite(second,opened(upper,b,l)));
  Theorem order=use(integer_le_add(c->s,a,k,b,l),bool_implications_conjoin(first,second));
  Symbol int_sum=term(c->int_add,a,b),int_limit=term(c->int_add,k,l);
  Theorem count=sum_view(c,a,b,na,nb),limit=sum_view(c,k,l,nk,nl);
  Theorem count_nat=sum_natural(c,a,b,na,nb),limit_nat=sum_natural(c,k,l,nk,nl);
  Theorem comparison=equal_sum_compare(c,int_sum,int_limit,count,limit,count_nat,limit_nat);
  Theorem value=fol_eq_rewrite_bounded(order,logic_eq_symmetry(comparison),NULL);
  ThmBody applied=view(result,upper);
  return fol_rewrite_reverse(value,opened(applied.f,applied.x,applied.y));
}

static Theorem scalar_sum_composition(const Charge *c,ThmBody whole,Theorem na,Theorem nb,
                                      Theorem other_nat,bool left) {
  ThmBody inner=view(left?whole.x:whole.y,c->add);
  Symbol other=left?whole.y:whole.x;
  Theorem inner_nat=scalar_sum_natural(c,inner.x,inner.y,na,nb);
  Theorem outer=sum_view(c,whole.x,whole.y,left?inner_nat:other_nat,left?other_nat:inner_nat);
  Theorem change=fol_object_congruence(sum_view(c,inner.x,inner.y,na,nb),left?
    term(c->int_add,context.Bvar0,ctx_lift(other)):term(c->int_add,ctx_lift(other),context.Bvar0));
  return logic_eq_transitive(outer,change);
}

static Theorem scalar_sum_equation(const Charge *c,Symbol lhs,ThmBody selected,ThmBody branches,bool associate) {
  Symbol g=selected.x;
  ThmBody before=view(branches.x,c->add),after=view(lhs,c->add);
  Theorem types=logic_assume(g);
  Theorem a,b;
  if(associate) {
    Theorem first=logic_and_left(types),z=logic_and_right(types);
    Theorem x=logic_and_left(first),y=logic_and_right(first);
    a=scalar_sum_composition(c,before,x,y,z,true);
    b=scalar_sum_composition(c,after,y,z,x,false);
  } else {
    Theorem nx=logic_and_left(types),ny=logic_and_right(types);
    a=sum_view(c,before.x,before.y,nx,ny);
    b=sum_view(c,after.x,after.y,ny,nx);
  }
  Symbol ar=view(get_thm(a)->y,equality_axioms.Eq).y,br=view(get_thm(b)->y,equality_axioms.Eq).y;
  Theorem balance=under(g,integer_additive_equation(c->s,ar,br));
  Theorem equality=logic_eq_transitive(a,logic_eq_transitive(balance,logic_eq_symmetry(b)));
  return proof_symm(proof_equation(eq_conditional_select(equality)));
}

static Theorem scalar_guarded_mask(ThmBody selected,ThmBody branches,Theorem checked) {
  Symbol g=selected.x,left=branches.y,h=get_thm(checked)->x,value=get_thm(checked)->y;
  Theorem absorb=bool_implies_meet(checked);
  /* The caller's guard can be a raw Boolean value. Use the Boolean-algebra
   * equality on the masked conjunction while keeping that value opaque. */
  Theorem round=logic_proposition(g);
  Theorem expansion=ite_boolean_selection(g,branches.x,left);
  ThmBody disj=view(get_thm(expansion)->f,boolean.Or);
  Theorem masks=proof_congruence(boolean.And,proof_symm(round),proof_refl(branches.x));
  Symbol mask=both(h,value),atoms[]={g,left,value};
  masks=chain(masks,boolean_equation(get_thm(masks)->f,mask,3,atoms));
  masks=chain(masks,absorb);
  Theorem disjoin=proof_congruence(boolean.Or,masks,proof_refl(disj.y));
  Theorem negative=proof_diagonal_congruence(boolean.Not,proof_symm(round));
  negative=proof_congruence(boolean.And,negative,proof_refl(left));
  disjoin=chain(disjoin,proof_congruence(boolean.Or,proof_refl(h),negative));
  Theorem end=boolean_equation(get_thm(disjoin)->f,left,2,atoms);
  return proof_symm(chain(expansion,chain(disjoin,end)));
}

static Theorem scalar_guarded_sum(const Charge *c,ThmBody selected,ThmBody branches,bool weaken) {
  Symbol left=branches.y,h=both(selected.x,left);
  ThmBody step=view(branches.x,boolean.And),assumptions=view(left,boolean.And);
  Theorem checked;
  if(weaken) {
    Symbol z=boolean.False,upper=require_pattern_count_upper(c->s);
    ThmBody given=view(assumptions.y,upper),limit=view(view(step.y,upper).y,c->add);
    Theorem empty=four_color_structural_law(c->s,"nat-normal-zero",unary(c->norm,z),z);
    Theorem outside=opened(c->lt,limit.y,z);
    outside=chain(outside,proof_congruence(sets.In,proof_refl(limit.y),empty));
    outside=chain(outside,set_empty(limit.y));
    Theorem at_zero=chain(proof_symm(bool_evaluate(no(z))),proof_diagonal_congruence(boolean.Not,proof_symm(outside)));
    at_zero=chain(at_zero,proof_symm(opened(upper,z,limit.y)));
    Theorem one=logic_extract(h,assumptions.y),two=logic_from_truth(h,at_zero);
    Symbol sum=term(c->add,given.x,z),bound=term(c->add,limit.x,limit.y);
    checked=scalar_upper_sum(c,term(upper,sum,bound),h,one,two);
    Theorem counts=logic_and_left(logic_and_left(logic_assume(h)));
    Theorem unchanged=scalar_add_zero_side(c,given.x,z,logic_and_left(counts),logic_and_right(counts));
    Theorem change=fol_object_congruence(unchanged,term(upper,context.Bvar0,ctx_lift(bound)));
    checked=fol_eq_rewrite_bounded(checked,change,NULL);
  } else {
    ThmBody first=view(assumptions.x,boolean.And);
    checked=scalar_upper_sum(c,step.y,h,logic_extract(h,first.y),logic_extract(h,assumptions.y));
  }
  return scalar_guarded_mask(selected,branches,fol_align_conclusion(checked,step.y));
}

Theorem four_color_native_scalar(DefinitionState *s,const char *name,Symbol lhs,Symbol rhs) {
  ScratchMark mark=theory_scratch_mark();
  Charge c={.s=s,.nat=require_natural(s),.norm=require_to_nat(s),.add=four_color_structure_require(s,SC_ADD),
    .lt=four_color_structure_require(s,SC_LT),.int_add=require_integer_add(s),.int_le=require_integer_le(s),
    .int_lt=require_integer_less(s)};
  Symbol upper=require_pattern_count_upper(s);
  bool indicator=!strcmp(name,"count indicator upper (global)");
  bool exclusive=!strcmp(name,"count exclusive sum (global)");
  bool weaken=!strcmp(name,"guard-count-weaken");
  Theorem zero=0,next=0;
  if(!strcmp(name,"count rounded natural (global)")) {
    zero=four_color_ordinal_literal_natural(s,0);
    next=four_color_ordinal_literal_natural(s,1);
  } else if(!strcmp(name,"count normalized natural (global)")) {
    Theorem result=named(&c,"to-nat-closed",X,Y,true);
    return theory_scratch_return(mark,chain(result,fol_equal(get_thm(result)->f,rhs)));
  } else if(indicator) {
    (void)four_color_natural_order_rule(s,c.lt,X,false);
    (void)four_color_ordinal_literal_next(s,0);
  } else {
    (void)named(&c,"to-nat-identity",X,Y,true);
    (void)four_color_add_natural(s,X,Y);
    if(exclusive||weaken) {
      if(exclusive)(void)four_color_ordinal_literal_natural(s,1);
      (void)named(&c,"int-add-zero-left",X,Y,true);
      (void)named(&c,"int-add-zero-right",X,Y,true);
      (void)named(&c,"int-natural",X,Y,true);
      (void)named(&c,"to-int-identity",X,Y,true);
    }
    if(!exclusive) {
      (void)named(&c,"natural-add-interval",X,Y,true);
      (void)named(&c,"int-less-natural",X,Y,true);
      (void)integer_le_add(s,X,Y,X,Y);
    }
  }
  FolOperator operators[]={{c.nat,0,1},{c.norm,0,1},{c.add,0,2},{c.lt,0,2},{c.int_add,0,2},
    {c.int_le,0,2},{c.int_lt,0,2},{upper,0,2},{require_natural_successor(s),0,1}};
  FolFold folds[sizeof operators/sizeof *operators];
  fol_operators_begin(folds,sizeof folds/sizeof *folds,operators);
  Theorem result;
  if(zero) {
    result=scalar_bit_natural(&c,rhs,zero,next);
  } else if(indicator) {
    result=scalar_bit_upper(&c,rhs);
  } else if(exclusive) {
    result=proof_symm(scalar_exclusive_sum(&c,rhs,lhs));
  } else if(!strcmp(name,"count addition natural (global)")) {
    ThmBody rule=view(rhs,boolean.Impl);Theorem givens=logic_assume(rule.x);
    result=scalar_sum_natural(&c,X,Y,logic_and_left(givens),logic_and_right(givens));
  } else {
    ThmBody selected=view(rhs,conditional.Ite),branches=view(selected.y,boolean.Pair);
    if(!strcmp(name,"count sum upper (global)")) {
      Theorem facts=logic_and_right(logic_assume(selected.x));
      Theorem bound=scalar_upper_sum(&c,lhs,selected.x,logic_and_left(facts),logic_and_right(facts));
      ThmBody call=view(lhs,upper);
      Theorem def=opened(upper,call.x,call.y);
      Theorem at=fol_rewrite(bound,def);
      Symbol formula=get_thm(at)->y;
      Theorem backward=boolean_tautology(term(boolean.Impl,formula,boolean.True),1,&formula);
      Theorem conditional=logic_equivalence(logic_curry(logic_under(boolean.True,at)),logic_from_truth(selected.x,backward));
      conditional=logic_eq_transitive(conditional,under(selected.x,proof_symm(def)));
      result=proof_symm(proof_equation(eq_conditional_select(conditional)));
    } else if(weaken||!strcmp(name,"guard-count-add")) {
      result=scalar_guarded_sum(&c,selected,branches,weaken);
    } else {
      result=scalar_sum_equation(&c,lhs,selected,branches,!strcmp(name,"count sum associativity (global)"));
    }
  }
  result=proof_equation(result);
  result=chain(fol_equal(lhs,get_thm(result)->out),result);
  result=chain(result,fol_equal(get_thm(result)->f,rhs));
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return theory_scratch_return(mark,result);
}
