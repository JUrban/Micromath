static Theorem meet_length(const Part *p,Symbol left,Symbol right,Symbol guard) {
  Theorem shape=logic_from_truth(guard,four_color_finitary_fact(p->s,"part-fit-meet-shape",left,right));
  return logic_and_right(shape);
}

/* On natural lengths, the native non-strict comparison gives inclusion of
 * their ordinal index sets. */
static Theorem width_inclusion(const Part *p,Symbol left,Symbol right,Theorem width) {
  Symbol a=unary(p->len,left),b=unary(p->len,right),g=get_thm(width)->x;
  Theorem a_nat=length_natural(p,left,g),b_nat=length_natural(p,right,g);
  Theorem b_ord=logic_and_left(fol_rewrite(b_nat,opened(p->nat,b,b)));
  Theorem a_ord=logic_and_left(fol_rewrite(a_nat,opened(p->nat,a,a)));
  Theorem ords=bool_implications_conjoin(b_ord,a_ord);
  Theorem total=then(ords,named(p,"ordinal-comparison",b,a,false));
  Theorem test=fol_rewrite(width,proof_diagonal_congruence(boolean.Not,opened(p->lt,a,b)));
  Theorem norm=fol_object_congruence(normalize(p,b,b_nat),no(set_in(ctx_lift(a),context.Bvar0)));
  Theorem exclude=fol_eq_rewrite_bounded(test,norm,NULL);
  Symbol lower=set_in(b,a),same=eq_value(b,a),greater=set_in(a,b),union_value=either(lower,same);
  Symbol premise=both(either(lower,either(same,greater)),no(greater));
  const Symbol atoms[]={lower,same,greater};
  Theorem cases=boolean_tautology(term(boolean.Impl,premise,union_value),3,atoms);
  Theorem order=then(bool_implications_conjoin(total,exclude),cases);
  Theorem subset=then(ords,named(p,"ordinal-subset-order",b,a,false));
  return fol_eq_rewrite_bounded(order,logic_eq_symmetry(subset),NULL);
}

static Theorem meet_fit(const Part *p,const char *name,ThmBody rule) {
  Symbol left=p0(X),right=p1(X),obs=Y,b=context.Bvar0;
  Symbol op=four_color_local_bound_require(p->s,LB_MEET);
  Symbol box=term(op,left,right),fit_row=four_color_parts_require(p->s,PT_FIT_ROW);
  bool construct=!strcmp(name,"part-fit-meet-both"),use_right=!strcmp(name,"part-fit-meet-right");
  Symbol target=construct?box:use_right?right:left;
  Symbol all=expected_rows(p,target,obs),index=fol_witness(all,false),member=set_in(index,unary(p->len,target));
  Symbol g=both(rule.x,member);
  Theorem given=logic_extract(g,rule.x),in_target=logic_extract(g,member);
  Theorem size=meet_length(p,left,right,g),in_left=in_target,in_meet=in_target;
  if(construct)in_left=fol_eq_rewrite_bounded(in_target,fol_object_congruence(size,set_in(ctx_lift(index),b)),NULL);
  else {
    if(use_right) {
      Theorem smaller=width_inclusion(p,left,right,logic_and_left(given));
      Theorem include=set_subset_eliminate(index,unary(p->len,right),unary(p->len,left));
      in_left=apply(then(smaller,include),in_target);
    }
    in_meet=fol_eq_rewrite_bounded(in_left,fol_object_congruence(logic_eq_symmetry(size),set_in(ctx_lift(index),b)),NULL);
  }
  Symbol a=term(p->read,left,index),d=term(p->read,right,index),value=term(p->at,obs,index);
  Theorem at=then(in_left,four_color_finitary_fact(p->s,"part-fit-meet-at",X,index));
  Theorem ranges=kernel_eq(four_color_finitary_fact(p->s,"degree-range-meet-fits",pair(a,d),value));
  Theorem measured=fol_object_congruence(at,term(p->contains,b,ctx_lift(value))),fit;
  if(construct) {
    Theorem a_fit=then(logic_and_left(given),four_color_finitary_fact(p->s,"part-fit-at",left,pair(obs,index)));
    Theorem d_fit=then(logic_and_right(given),four_color_finitary_fact(p->s,"part-fit-at",right,pair(obs,index)));
    Theorem intersection=fol_rewrite_reverse(bool_implications_conjoin(a_fit,d_fit),ranges);
    fit=fol_eq_rewrite_bounded(intersection,logic_eq_symmetry(measured),NULL);
  } else {
    Theorem source=use_right?logic_and_right(given):given;
    fit=raw_fit_at(p,box,obs,index,source,in_meet);
    fit=fol_rewrite(fol_eq_rewrite_bounded(fit,measured,NULL),ranges);
    fit=use_right?logic_and_right(fit):logic_and_left(fit);
    Theorem unpadded=read_present(p,target,index,in_target);
    fit=fol_eq_rewrite_bounded(fit,fol_object_congruence(unpadded,term(p->contains,b,ctx_lift(value))),NULL);
  }
  fit=fol_rewrite_reverse(fit,opened(fit_row,index,pair(target,obs)));
  return fit_from_rows(p,target,obs,all,logic_curry(fit));
}
