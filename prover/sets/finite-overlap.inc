static Theorem overlap_truth(Symbol guard,Theorem value){
  return logic_from_truth(guard,proof_equation(value));
}

static Theorem overlap_fact(const char *name,Symbol a,Symbol b,Symbol guard){
  return overlap_truth(guard,cardinal_truth(state,name,a,b));
}

static ThmBody overlap_equality(Theorem value){
  ThmBody eq=*get_thm(theory_node(get_thm(value)->y).definition);
  theory_require(eq.f==equality_axioms.Eq,"finite count equality");
  return eq;
}

static Theorem overlap_chain(Theorem lhs,Theorem rhs){
  ThmBody a=overlap_equality(lhs),b=overlap_equality(rhs);
  return logic_eq_transitive(lhs,fol_align_conclusion(rhs,eq_value(a.y,b.y)));
}

static Theorem overlap_rewrite(Theorem input,Theorem cast){
  ThmBody v=overlap_equality(cast);
  return logic_eq_rewrite(fol_align_conclusion(input,v.x),cast);
}

static Theorem overlap_sum(Symbol add,Theorem left,Theorem right){
  Symbol b=context.Bvar0;
  ThmBody l=overlap_equality(left),r=overlap_equality(right);
  return overlap_chain(fol_object_congruence(left,term(add,b,ctx_lift(r.x))),
    fol_object_congruence(right,term(add,ctx_lift(l.y),b)));
}

static Theorem overlap_difference_cover(Symbol a,Symbol b,Symbol g){
  Symbol meet=set_intersect2(a,b),v=set_subset_witness(meet,a);
  Symbol row=and(g,set_in(v,meet));
  Theorem data=fol_rewrite(logic_and_right(logic_assume(row)),set_intersection_membership(v,a,b));
  return set_subset_intro(meet,a,logic_curry(logic_and_left(data)));
}

static Theorem overlap_disjoint_blocks(Symbol d,Symbol a,Symbol g){
  Symbol meet=set_intersect2(d,a),tail=set_difference(d,a);
  Theorem def=set_disjoint_definition(meet,tail);
  Symbol all=get_thm(def)->f,x=fol_witness(all,false),h=and(g,set_in(x,meet)),test=set_in(x,tail),k=and(h,test);
  Theorem first=fol_rewrite(logic_and_right(logic_assume(h)),set_intersection_membership(x,d,a));
  Theorem second=fol_rewrite(logic_and_right(logic_assume(k)),set_difference_membership(x,d,a));
  Theorem impossible=logic_contradiction(logic_weaken(k,logic_and_right(first)),logic_and_right(second),boolean.False);
  Theorem notTail=fol_rewrite(logic_curry(impossible),boolean_equation(term(boolean.Impl,test,boolean.False),not(test),1,&test));
  return fol_rewrite_reverse(fol_all_intro(all,logic_curry(notTail)),def);
}

static Theorem overlap_partition(Symbol d,Symbol a,Symbol g,Theorem meetBelow,Theorem tailBelow){
  Symbol meet=set_intersect2(d,a),tail=set_difference(d,a),u=set_union2(meet,tail);
  Symbol x=set_subset_witness(d,u),h=and(g,set_in(x,d)),test=set_in(x,a);
  Symbol on=and(h,test),off=and(h,not(test));
  Theorem current=logic_and_right(logic_assume(h));
  Theorem first=bool_implications_conjoin(logic_weaken(on,current),logic_and_right(logic_assume(on)));
  Theorem second=bool_implications_conjoin(logic_weaken(off,current),logic_and_right(logic_assume(off)));
  first=fol_rewrite_reverse(first,set_intersection_membership(x,d,a));
  second=fol_rewrite_reverse(second,set_difference_membership(x,d,a));
  first=logic_or_intro(first,set_in(x,tail),false);
  second=logic_or_intro(second,set_in(x,meet),true);
  Theorem cases=logic_or_cases(overlap_truth(h,proof_symm(bool_or_complement(test))),first,second);
  Theorem to=set_subset_intro(d,u,logic_curry(fol_rewrite_reverse(cases,set_union2_membership(x,meet,tail))));
  Theorem from=apply(overlap_truth(g,set_union_subset(meet,tail,d)),bool_implications_conjoin(meetBelow,tailBelow));
  return fol_rewrite(bool_implications_conjoin(from,to),set_extensionality(u,d));
}

static Theorem finite_union_intersection_count(void){
  Symbol a=X,d=Y,finite=require_finite(state),add=require_integer_add(state),card=require_cardinality(state),
    b=context.Bvar0,g=and(unary(finite,a),unary(finite,d)),meet=set_intersect2(d,a),tail=set_difference(d,a),
    nc=require_nat_cardinality(state),combined=set_union2(a,d),ca=unary(card,a),ct=unary(card,tail),cm=unary(card,meet);
  FolOperator ops[]={{finite,0,1},{card,0,1},{add,0,2},{nc,0,1},{require_intersection(state),0,2},
    {require_select(state),2,2},{sets.Union2,0,2},{sets.Disjoint,0,2}};
  FolFold folds[sizeof(ops)/sizeof(*ops)];
  fol_operators_begin(folds,sizeof(ops)/sizeof(*ops),ops);
  Theorem assume=logic_assume(g),aFinite=logic_and_left(assume),dFinite=logic_and_right(assume);
  Theorem difference=overlap_truth(g,set_difference_subset(d,a));
  Theorem tailFinite=apply(overlap_fact("finite-subset",tail,d,g),bool_implications_conjoin(dFinite,difference));
  Theorem meetBelow=overlap_difference_cover(d,a,g);
  Theorem meetFinite=apply(overlap_fact("finite-subset",meet,d,g),bool_implications_conjoin(dFinite,meetBelow));
  Theorem all=overlap_truth(g,set_disjoint_difference(a,d));
  Theorem unionLaw=apply(overlap_fact("finite-disjoint-union",a,tail,g),
    bool_implications_conjoin(aFinite,bool_implications_conjoin(tailFinite,all)));
  Theorem unionEq=overlap_truth(g,eq_introduce(set_union_difference(a,d)));
  Theorem unionCount=overlap_chain(fol_object_congruence(logic_eq_symmetry(unionEq),unary(card,b)),logic_and_right(unionLaw));
  Theorem unionFinite=overlap_rewrite(logic_and_left(unionLaw),fol_object_congruence(unionEq,unary(finite,b)));

  Theorem apart=overlap_disjoint_blocks(d,a,g);
  Theorem dLaw=apply(overlap_fact("finite-disjoint-union",meet,tail,g),
    bool_implications_conjoin(meetFinite,bool_implications_conjoin(tailFinite,apart)));
  Theorem partition=overlap_partition(d,a,g,meetBelow,difference);
  Theorem dCount=overlap_chain(fol_object_congruence(logic_eq_symmetry(partition),unary(card,b)),logic_and_right(dLaw));

  Theorem an=apply(overlap_fact("finite-cardinality",a,Y,g),aFinite);
  Theorem dn=apply(overlap_fact("finite-cardinality",d,Y,g),dFinite);
  Theorem un=apply(overlap_fact("finite-cardinality",combined,Y,g),unionFinite);
  Theorem mn=apply(overlap_fact("finite-cardinality",meet,Y,g),meetFinite);
  Theorem start=overlap_sum(add,an,overlap_chain(dn,dCount));
  Theorem switchOrder=overlap_truth(g,eq_introduce(integer_equation(state,"int-add-comm",cm,ct)));
  Theorem inner=fol_object_congruence(switchOrder,term(add,ctx_lift(ca),b));
  Theorem group=overlap_truth(g,eq_introduce(proof_symm(integer_equation(state,"int-add-assoc",term(boolean.Pair,ca,ct),cm))));
  Theorem finish=overlap_sum(add,logic_eq_symmetry(overlap_chain(un,unionCount)),logic_eq_symmetry(mn));
  Theorem result=overlap_chain(overlap_chain(start,inner),overlap_chain(group,finish));
  Theorem change=overlap_truth(g,eq_introduce(set_lattice_commutative(false,d,a)));
  Theorem swap=fol_object_congruence(change,term(add,ctx_lift(unary(nc,combined)),unary(nc,b)));
  result=overlap_chain(result,swap);
  fol_operators_end(folds,sizeof(ops)/sizeof(*ops));
  return result;
}
