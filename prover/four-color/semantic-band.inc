/* A table band is a bounded conjunction of the actual padded range tests. */
static Theorem table_band_rows(const Pointwise *p) {
  Symbol end=unary(p->len,X),index=context.Bvar0,table=require_local_table_within(p->s);
  Symbol within=require_local_range_within(p->s),box=term(p->at,ctx_lift(X),index),constraint=ctx_lift(Y);
  Symbol body=term(within,box,constraint);
  Theorem view=opened(within,box,constraint);
  Symbol relation=get_thm(view)->f;
  Theorem round=chain(view,logic_proposition(relation));
  round=chain(round,proof_symm(ite_round_definition(relation)));
  round=chain(round,proof_diagonal_congruence(conditional.RoundBool,proof_symm(view)));
  round=chain(fol_equal(body,get_thm(round)->out),round);
  Theorem number=logic_from_truth(boolean.True,list_truth(p->s,"list-length-natural",X,Y));
  Theorem equality=four_color_bounded_conjunction_law(p->s,table,X,Y,end,body,number,round);
  return proof_equation(logic_close(equality));
}

static Theorem band_zero(const Pointwise *p,ThmBody rule) {
  Symbol same=require_local_count_equivalent(p->s),within=require_local_range_within(p->s);
  Symbol state=X,box=p0(state),table=p0(Y),constraint=p1(Y),column=p0(constraint),band=p1(constraint);
  Theorem definition=opened(same,state,pair(table,boolean.False));
  Symbol all=get_thm(definition)->f,obs=fol_witness(all,false);
  ThmBody point=view(get_thm(fol_evaluate(obs,fol_body(all,false)))->f,boolean.Impl);
  Symbol g=both(rule.x,point.x),of_box=term(p->read,box,column),value=term(p->at,obs,column);
  Theorem fields=allow_fields(p,state,obs,logic_extract(g,point.x));
  Theorem observations=logic_and_left(logic_and_right(fields));
  Theorem source_fit=use(four_color_finitary_fact(p->s,"part-fit-at",box,pair(obs,column)),observations);
  Theorem witness=logic_extract(g,rule.x);
  Theorem apart=use(four_color_finitary_fact(p->s,"degree-range-disjoint-fits",pair(of_box,band),value),logic_and_right(witness));
  Theorem readback=exact(four_color_finitary_fact(p->s,"local-table-band-rows",table,constraint));
  Theorem tested=fol_rewrite(logic_and_left(witness),readback);
  Theorem empty=exact(four_color_finitary_fact(p->s,"local-fit-count-zero",table,obs));
  Symbol none=get_thm(empty)->f,j=fol_witness(none,false);
  ThmBody row=view(get_thm(fol_evaluate(j,fol_body(none,false)))->f,boolean.Impl);
  Symbol h=both(g,row.x),entry=term(p->at,table,j),fits=term(p->fit,entry,obs),test=both(h,fits);
  Theorem inclusion=apply(fol_all_eliminate(logic_weaken(test,tested),j),logic_extract(test,row.x));
  inclusion=fol_align_conclusion(inclusion,term(within,entry,constraint));
  inclusion=fol_rewrite(inclusion,opened(within,entry,constraint));
  Theorem matches=use(four_color_finitary_fact(p->s,"part-fit-at",entry,pair(obs,column)),logic_extract(test,fits));
  Symbol from=term(p->read,entry,column);
  Theorem into=use(four_color_finitary_fact(p->s,"degree-range-subset-fits",pair(from,band),value),
    bool_implications_conjoin(inclusion,matches));
  Theorem both_fit=bool_implications_conjoin(logic_weaken(test,source_fit),into);
  Theorem absent=refute_fit(h,fits,both_fit,logic_weaken(test,apart));
  Theorem row_meaning=opened(p->row,j,pair(table,obs));
  row_meaning=chain(row_meaning,fol_equal(get_thm(row_meaning)->f,fits));
  Theorem view=proof_symm(row_meaning);
  if(!fol_match(no(get_thm(row_meaning)->out),row.y)) {
    Theorem rounded=proof_congruence(conditional.Ite,view,proof_refl(pair(boolean.True,boolean.False)));
    view=chain(fit_round(p,entry,obs),rounded);
  }
  absent=fol_rewrite(absent,proof_diagonal_congruence(boolean.Not,view));
  Theorem checked=fol_all_intro(none,logic_curry(fol_align_conclusion(absent,row.y)));
  Theorem zero=fol_rewrite_reverse(checked,empty);
  Theorem empty_table=logic_from_truth(g,four_color_finitary_fact(p->s,"local-fit-count-empty",X,obs));
  Theorem equal=logic_eq_transitive(zero,logic_eq_symmetry(empty_table));
  equal=fol_align_conclusion(equal,point.y);
  return proof_equation(fol_rewrite_reverse(fol_all_intro(all,logic_curry(equal)),definition));
}
