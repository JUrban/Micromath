/* The total native constructor view uses the same width test as the
 * original lookup. Inside it, use the checked natural-index readback. */
static Theorem normalized_range_at(const Part *p,Symbol box,Symbol raw) {
  Symbol n=unary(p->norm,raw),length=unary(p->len,box);
  Symbol zero=pair(boolean.False,boolean.False);
  Theorem norm=kernel_eq(named(p,"to-nat-idempotent",raw,Y,true));
  Theorem guard=proof_congruence(p->lt,norm,proof_refl(length));
  Theorem value=normalized_at(p,box,raw);
  Theorem body=ite_rewrite(guard,value,proof_refl(zero));
  Theorem before=opened(p->read,box,n),after=opened(p->read,box,raw);
  return chain(before,chain(body,proof_symm(after)));
}

static Theorem meet_total_at(const Part *p,Symbol left,Symbol right,Symbol raw) {
  Symbol meet=four_color_local_bound_require(p->s,LB_MEET),range=four_color_parts_require(p->s,PT_MEET);
  Symbol box=term(meet,left,right),n=unary(p->norm,raw),width=unary(p->len,left),z=boolean.False;
  Symbol condition=term(p->lt,n,width),value=term(range,term(p->read,left,raw),term(p->read,right,raw));
  Theorem width_eq=kernel_eq(logic_close(meet_length(p,left,right,boolean.True)));
  Theorem normal=kernel_eq(logic_close(normalize(p,width,length_natural(p,left,boolean.True))));
  Theorem comparison=chain(opened(p->lt,n,width),proof_congruence(sets.In,proof_refl(n),normal));
  Theorem set_bound=proof_congruence(sets.In,proof_refl(n),width_eq);
  set_bound=chain(set_bound,proof_symm(comparison));
  Theorem def=opened(p->at,box,raw);
  ThmBody actual=view(get_thm(def)->f,conditional.Ite),branches=view(actual.y,boolean.Pair);
  Symbol entry=branches.x;
  Theorem dispatch=chain(def,ite_rewrite(set_bound,proof_refl(entry),proof_refl(z)));
  Theorem present=fol_rewrite(logic_assume(condition),comparison);
  Theorem point=then(present,four_color_finitary_fact(p->s,"part-fit-meet-at",pair(left,right),n));
  Theorem input=under(condition,proof_symm(normalized_at(p,box,raw)));
  point=logic_eq_transitive(input,point);
  Theorem output=proof_congruence(range,normalized_range_at(p,left,raw),normalized_range_at(p,right,raw));
  point=logic_eq_transitive(point,under(condition,output));
  Theorem selected=select_branch(logic_assume(condition),condition,entry,z,true);
  Theorem old_read=logic_eq_transitive(under(condition,dispatch),selected);
  Theorem correct=logic_eq_transitive(logic_eq_symmetry(old_read),point);
  Theorem branch=eq_conditional_select(correct);
  Theorem swap=proof_symm(ite_same_then(condition,entry,value,z));
  return chain(dispatch,chain(swap,ite_rewrite(proof_refl(condition),branch,proof_refl(z))));
}

static Theorem meet_range_at(const Part *p,Symbol left,Symbol right,Symbol raw) {
  Symbol meet=four_color_local_bound_require(p->s,LB_MEET),range=four_color_parts_require(p->s,PT_MEET);
  Symbol box=term(meet,left,right),n=unary(p->norm,raw),z=boolean.False,universal=pair(z,z);
  Symbol guard=term(p->lt,n,unary(p->len,left)),value=term(range,term(p->read,left,raw),term(p->read,right,raw));
  Theorem width=kernel_eq(logic_close(meet_length(p,left,right,boolean.True)));
  Theorem bound=proof_congruence(p->lt,proof_refl(n),width);
  Theorem raw_read=kernel_eq(four_color_finitary_fact(p->s,"box-meet-at",pair(left,right),raw));
  Theorem actual=opened(p->read,box,raw);
  Theorem show=ite_rewrite(bound,raw_read,proof_refl(universal));
  return chain(actual,chain(show,ite_same_then(guard,value,z,universal)));
}

static Symbol normalized_range(const Part *p,Symbol range) {
  return pair(unary(p->norm,p0(range)),unary(p->norm,p1(range)));
}

static Theorem unrestricted_meet_at(const Part *p,Symbol left,Symbol right,Symbol raw,Symbol g) {
  Symbol range=four_color_parts_require(p->s,PT_MEET),n=unary(p->norm,raw);
  Symbol z=boolean.False,universal=pair(z,z);
  Symbol a=term(p->read,left,raw),b=term(p->read,right,raw),combined=term(range,a,b);
  Symbol guard=term(p->lt,n,unary(p->len,left)),negative=no(guard);
  Symbol positive_case=both(g,guard),negative_case=both(g,negative);
  Theorem range_eq=kernel_eq(four_color_finitary_fact(p->s,"box-meet-range",pair(left,right),raw));
  Theorem facts=under(positive_case,range_eq);
  Theorem selected=select_branch(logic_extract(positive_case,guard),guard,combined,universal,true);
  Theorem yes=logic_eq_transitive(facts,selected);
  Theorem is_universal=fol_align_conclusion(logic_extract(positive_case,g),eq_value(b,universal));
  Theorem no_constraint=fol_object_congruence(is_universal,term(range,ctx_lift(a),context.Bvar0));
  Theorem normalize=kernel_eq(four_color_finitary_fact(p->s,"degree-range-meet-universal",a,Y));
  yes=logic_eq_transitive(logic_eq_transitive(yes,no_constraint),under(positive_case,normalize));

  Theorem absent=logic_extract(negative_case,negative);
  Theorem left_read=opened(p->read,left,raw);
  Symbol entry=term(p->at,left,raw);
  Theorem left_absent=logic_eq_transitive(under(negative_case,left_read),select_branch(absent,guard,entry,universal,false));
  Theorem joint_absent=logic_eq_transitive(under(negative_case,range_eq),
    select_branch(absent,guard,combined,universal,false));
  Symbol normalized=normalized_range(p,context.Bvar0);
  Theorem reset=fol_object_congruence(left_absent,normalized);
  Theorem both_zero=four_color_structural_law(p->s,"nat-normal-zero",unary(p->norm,z),z);
  Theorem padding=proof_congruence(boolean.Pair,both_zero,both_zero);
  reset=logic_eq_transitive(reset,under(negative_case,padding));
  Theorem no_case=logic_eq_transitive(joint_absent,logic_eq_symmetry(reset));
  no_case=fol_align_conclusion(no_case,get_thm(yes)->y);
  return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(guard))),yes,no_case);
}
