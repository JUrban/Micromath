static Matching matching_natural_view(DefinitionState *s,Symbol n,Symbol m,Theorem natural,Theorem match){
  Symbol g=get_thm(natural)->x,on=require_noncrossing_matching_on(s),b=context.Bvar0;
  Theorem law=cycle_truth(s,"matching-carrier",n,m,g);
  Theorem named=cycle_rewrite(match,law);
  Theorem normal=apply(logic_from_truth(g,arithmetic_fact(s,"to-nat-identity",n,Y)),natural);
  Theorem move=fol_object_congruence(normal,term(on,b,ctx_lift(m)));
  Theorem physical=cycle_rewrite(named,move);
  return matching_parts_for(s,aligned(physical,term(on,n,m)),on,n);
}

static Theorem zero_in_one(Symbol g){
  Symbol z=boolean.False;
  Theorem member=fol_rewrite_reverse(logic_from_truth(g,proof_equation(eq_reflexive(z))),set_singleton_membership(z,z));
  return fol_rewrite_reverse(member,proof_congruence(sets.In,proof_refl(z),set_truth()));
}

static Theorem first_mates_apart(DefinitionState *s,Symbol a,Symbol b,Symbol m,Theorem to0,Theorem to1){
  Symbol g=get_thm(to0)->x,equal=eq_value(a,b),h=term(boolean.And,g,equal),at=require_graph_apply(s);
  Theorem equation=logic_and_right(logic_assume(h));
  Theorem read=fol_object_congruence(equation,term(at,ctx_lift(m),context.Bvar0));
  Theorem witness=cycle_chain(cycle_chain(logic_eq_symmetry(logic_weaken(h,to0)),read),logic_weaken(h,to1));
  Theorem law=proof_diagonal_congruence(boolean.Not,four_color_digit_equal(s,0,1));
  law=proof_trans(law,bool_evaluate(unary(boolean.Not,boolean.False)));
  Theorem denied=logic_from_truth(h,proof_symm(law));
  return cycle_reject(equal,cycle_contradiction(witness,denied,boolean.False));
}

static Theorem opposite_mate(const Matching *v,Symbol a,Symbol b,Theorem zeroBack,Theorem oneBack){
  Symbol g=get_thm(zeroBack)->x,z=boolean.False,one=boolean.True,m=v->m;
  Symbol tests[]={eq_value(a,one),eq_value(b,z)};
  Theorem ret[]={zeroBack,oneBack},rows[2];
  for(unsigned k=0;k<2;++k){
    Symbol h=term(boolean.And,g,tests[k]);
    Theorem replace=fol_object_congruence(logic_and_right(logic_assume(h)),term(v->at,ctx_lift(m),context.Bvar0));
    Theorem step=cycle_chain(logic_eq_symmetry(replace),logic_weaken(h,ret[k]));
    rows[k]=logic_curry(aligned(step,tests[1-k]));
  }
  return logic_equivalence(rows[0],rows[1]);
}

static Theorem above_ordinal_one(DefinitionState *s,Symbol x,Theorem ordinal,Theorem nonzero,Theorem different){
  Symbol g=get_thm(ordinal)->x,z=boolean.False,one=boolean.True;
  Theorem oneOrd=from_natural_ordinal(s,one,prepend_one_natural(s,g));
  Theorem compared=compare(s,ordinal,oneOrd,x,one);
  ThmBody alternatives=view(get_thm(compared)->y,boolean.Or),rest=view(alternatives.y,boolean.Or);
  Symbol first=term(boolean.And,g,alternatives.x),other=term(boolean.And,g,alternatives.y);
  Theorem toZero=logic_and_right(logic_assume(first));
  Theorem oneSet=proof_congruence(sets.In,proof_refl(x),set_truth());
  toZero=fol_rewrite(fol_rewrite(toZero,oneSet),set_singleton_membership(x,z));
  Symbol goal=rest.y;
  Theorem small=cycle_contradiction(toZero,logic_weaken(first,nonzero),goal);
  Symbol same=term(boolean.And,other,rest.x),larger=term(boolean.And,other,rest.y);
  Theorem equal=cycle_contradiction(logic_and_right(logic_assume(same)),logic_weaken(same,different),goal);
  Theorem final=logic_or_cases(logic_and_right(logic_assume(other)),equal,logic_and_right(logic_assume(larger)));
  return logic_or_cases(compared,small,final);
}

static Theorem mate_order(const Matching *v,Symbol a,Symbol b,Theorem distinct,Theorem pairFlag,
                          Theorem zero,Theorem one,Theorem aMember,Theorem bMember,
                          Theorem aNonzero,Theorem bNotOne,Theorem number){
  DefinitionState *s=v->s;Symbol n=v->n,z=boolean.False,o=boolean.True;
  Symbol g=get_thm(distinct)->x,other=unary(boolean.Not,eq_value(a,o)),h=term(boolean.And,g,other);
  Theorem notPaired=logic_and_right(logic_assume(h));
  Theorem neverZero=cycle_rewrite(notPaired,fol_object_congruence(logic_weaken(h,pairFlag),unary(boolean.Not,context.Bvar0)));
  Theorem iOrd=from_natural_ordinal(s,n,logic_weaken(h,number));
  Theorem aOrd=ordinal_member(s,iOrd,logic_weaken(h,aMember),n,a);
  Theorem bOrd=ordinal_member(s,iOrd,logic_weaken(h,bMember),n,b);
  Theorem boundA=above_ordinal_one(s,a,aOrd,logic_weaken(h,aNonzero),notPaired);
  Theorem boundB=above_ordinal_one(s,b,bOrd,neverZero,logic_weaken(h,bNotOne));
  Theorem order=compare(s,aOrd,bOrd,a,b);
  ThmBody byOrder=view(get_thm(order)->y,boolean.Or),tail=view(byOrder.y,boolean.Or);
  Symbol bad=term(boolean.And,h,byOrder.x),rest=term(boolean.And,h,byOrder.y),equal=term(boolean.And,rest,tail.x),
    correct=term(boolean.And,rest,tail.y);
  Theorem cross=bool_implications_conjoin(zero_in_one(bad),bool_implications_conjoin(logic_weaken(bad,boundA),
    logic_and_right(logic_assume(bad))));
  Theorem denied=noncross(v,logic_weaken(bad,zero),logic_weaken(bad,one),z,o);
  Theorem first=cycle_contradiction(cross,denied,tail.y);
  Theorem second=cycle_contradiction(logic_and_right(logic_assume(equal)),logic_weaken(equal,distinct),tail.y);
  Theorem result=logic_or_cases(order,first,logic_or_cases(logic_and_right(logic_assume(rest)),second,
    logic_and_right(logic_assume(correct))));
  return logic_curry(bool_implications_conjoin(boundB,result));
}

Theorem four_color_matching_leading_mates(DefinitionState *s,Symbol target){
  ScratchMark mark=theory_scratch_mark();
  (void)four_color_finitary_fact(s,"matching-carrier",X,Y);
  (void)four_color_digit_equal(s,0,1);
  const char *const ord[]={"ordinal-member","ordinal-comparison"};
  for(unsigned k=0;k<sizeof(ord)/sizeof(*ord);++k)(void)set_fact(s,ord[k],X,Y);
  (void)arithmetic_fact(s,"to-nat-identity",X,Y);
  (void)set_fact(s,"nat-zero",X,Y);(void)set_fact(s,"nat-successor",X,Y);
  (void)arithmetic_successor_zero(s);
  FolFold folds[12];size_t nf=prepare(s,folds);
  fol_fold_begin(folds+nf++,require_noncrossing_matching_on(s));
  ThmBody law=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol g=law.x,z=boolean.False,one=boolean.True,n=X,at=require_graph_apply(s),a=term(at,Y,z),b=term(at,Y,one);
  Theorem given=logic_assume(g),natural=logic_and_left(given),condition=logic_and_right(given);
  Theorem oneMember=logic_and_right(condition);
  Matching v=matching_natural_view(s,n,Y,natural,logic_and_left(condition));
  Theorem transitive=ordinal_transitive_raw(s,n,ordinal_is_transitive(s,n,from_natural_ordinal(s,n,natural)));
  Theorem zero=set_theory_transitive_member(n,one,z,transitive,oneMember,zero_in_one(g));
  Theorem aMember=mate_member(&v,zero),bMember=mate_member(&v,oneMember);
  Theorem aData=apply(fol_all_eliminate(v.involution,z),zero);
  Theorem bData=apply(fol_all_eliminate(v.involution,one),oneMember);
  Theorem back0=logic_and_right(aData),back1=logic_and_right(bData);
  Theorem separate=first_mates_apart(s,a,b,Y,back0,back1);
  Theorem together=opposite_mate(&v,a,b,back0,back1);
  Theorem ordered=mate_order(&v,a,b,separate,together,zero,oneMember,aMember,bMember,
    logic_and_left(aData),logic_and_left(bData),natural);
  Theorem values=bool_implications_conjoin(zero,bool_implications_conjoin(aMember,bMember));
  Theorem back=bool_implications_conjoin(back0,back1);
  Theorem result=bool_implications_conjoin(values,bool_implications_conjoin(back,
    bool_implications_conjoin(separate,bool_implications_conjoin(together,ordered))));
  result=aligned(result,law.y);
  fol_operators_end(folds,nf);
  return theory_scratch_return(mark,result);
}
