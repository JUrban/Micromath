/* The selected source count plus its miss count gives the selected length.
 * Add the negative allowance to the mixed bound, then cancel the same miss
 * count on both sides before enlarging the selected source count. */
static Theorem pattern_comparison(const Charge *c,Symbol count,Symbol limit,Theorem fact) {
  Symbol upper=require_pattern_count_upper(c->s);
  Theorem def=opened(upper,count,limit);
  if(!fol_match(get_thm(fact)->y,get_thm(def)->out))return fol_rewrite(fact,logic_round_result(def));
  return fol_rewrite(fact,def);
}

static Theorem source_count_order(const Charge *c,Symbol left,Symbol right,Symbol obs,Theorem subtable) {
  Symbol full=require_local_pattern_count(c->s),below=require_local_pattern_count_below(c->s);
  Symbol g=get_thm(subtable)->x;
  FolFold counts;fol_fold_begin(&counts,full);
  subtable=fol_rewrite(subtable,opened(below,left,right));
  Theorem order=apply(fol_all_eliminate(subtable,obs),logic_from_truth(g,proof_refl(boolean.True)));
  order=pattern_comparison(c,term(full,left,obs),term(full,right,obs),order);
  Theorem count_views=proof_congruence(c->lt,opened(full,right,obs),opened(full,left,obs));
  fol_fold_end(&counts);
  return fol_rewrite(order,proof_diagonal_congruence(boolean.Not,count_views));
}

static Theorem selected_length_bound(const Charge *c,Symbol state,Symbol selected,Symbol obs,Symbol width,
                                     Theorem allowed,Theorem state_round,Theorem count_nat,Theorem width_nat) {
  Symbol g=get_thm(allowed)->x;
  Theorem natural_upper=logic_from_truth(g,four_color_finitary_fact(c->s,"semantic-upper-default",state,selected));
  Theorem inequality=state_at(c->upper,state,pair(selected,width),obs,natural_upper,allowed,state_round);
  Symbol counted=fit_count(c,selected,obs),body=no(term(c->lt,context.Bvar0,ctx_lift(counted)));
  inequality=fol_eq_rewrite_bounded(inequality,fol_object_congruence(normalize(c,width,width_nat),body),NULL);
  return integer_bound(c,counted,width,count_nat,width_nat,inequality);
}

static Theorem to_int_natural(const Charge *c,Symbol value,Theorem natural) {
  Theorem integer=use(named(c,"int-natural",value,Y,true),natural);
  return use(named(c,"to-int-identity",value,Y,true),integer);
}

static Theorem missed_sources(const Charge *c,Symbol selected,Symbol obs,Symbol size,Symbol count,Symbol gap,
                              Theorem size_restore,Theorem count_nat,Theorem gap_nat) {
  Symbol sub=four_color_structure_require(c->s,SC_SUB),miss=require_local_pattern_miss_count(c->s);
  Symbol g=get_thm(size_restore)->x;
  Theorem formula=opened(miss,selected,obs);
  formula=chain(formula,fol_equal(get_thm(formula)->f,term(sub,size,count)));
  Theorem cancelled=use(four_color_subtract_sum(c->s,count,gap),bool_implications_conjoin(gap_nat,count_nat));
  Symbol body=term(sub,context.Bvar0,ctx_lift(count));
  Theorem value=logic_eq_transitive(under(g,formula),fol_object_congruence(logic_eq_symmetry(size_restore),body));
  return logic_eq_transitive(value,cancelled);
}

static Theorem mixed_charge(const Charge *c,Symbol data,Symbol node,Symbol obs,Theorem allowed,Theorem assumptions) {
  Symbol g=get_thm(allowed)->x,state=p0(node),limits=p1(node),residual=p0(Y),selected=p0(p1(Y));
  Symbol limit_raw=p1(p1(Y)),limit=unary(c->norm,limit_raw),positive=p0(limits),negative=p1(limits);
  Symbol pos=unary(c->norm,positive),neg=unary(c->norm,negative),same=require_local_count_equivalent(c->s);
  Symbol targets=unary(c->targets,data),sources=unary(c->sources,data),size=unary(c->length,selected);
  Symbol rt=fit_count(c,residual,obs),sc=fit_count(c,selected,obs),tc=fit_count(c,targets,obs),all_sc=fit_count(c,sources,obs);
  Symbol sub=require_integer_sub(c->s),gap=term(sub,size,sc),b=context.Bvar0;
  Symbol pair_tables=pair(residual,selected),mixed=require_local_mixed_pattern_count(c->s),value=term(mixed,pair_tables,obs);
  Symbol op=require_local_mixed_count_upper(c->s);
  Symbol miss=term(require_local_pattern_miss_count(c->s),selected,obs);
  Symbol add=c->int_add,le=c->int_le;
  Theorem state_round=rounded(c,state,obs);
  Theorem size_nat=logic_from_truth(g,list_truth(c->s,"list-length-natural",selected,Y));
  Theorem rt_nat=counted_natural(c,residual,obs,g),sc_nat=counted_natural(c,selected,obs,g);
  Theorem tc_nat=counted_natural(c,targets,obs,g),all_sc_nat=counted_natural(c,sources,obs,g);
  Theorem k_nat=norm_natural(c,limit_raw,g),pos_nat=norm_natural(c,positive,g),neg_nat=norm_natural(c,negative,g);
  Theorem within=selected_length_bound(c,state,selected,obs,size,allowed,state_round,sc_nat,size_nat);
  Theorem no_over=fol_rewrite(within,opened(le,sc,size));
  Theorem diff=arithmetic_natural_difference_bounds(c->s,size,sc);
  Theorem gap_nat=logic_and_left(use(diff,bool_implications_conjoin(size_nat,bool_implications_conjoin(sc_nat,no_over))));
  Theorem restore=under(g,arithmetic_difference_restore(c->s,size,sc));
  restore=logic_eq_transitive(restore,to_int_natural(c,size,size_nat));
  Theorem missed=missed_sources(c,selected,obs,size,sc,gap,restore,sc_nat,gap_nat);
  Theorem miss_nat=fol_eq_rewrite_bounded(gap_nat,fol_object_congruence(logic_eq_symmetry(missed),unary(c->nat,b)),NULL);
  Theorem mix_def=opened(mixed,pair_tables,obs);
  mix_def=chain(mix_def,fol_equal(get_thm(mix_def)->f,term(c->add,rt,miss)));
  Theorem mix_int=logic_eq_transitive(under(g,mix_def),sum_view(c,rt,miss,rt_nat,miss_nat));
  mix_int=logic_eq_transitive(mix_int,fol_object_congruence(missed,term(add,ctx_lift(rt),b)));
  Theorem natural_mix=sum_natural(c,rt,gap,rt_nat,gap_nat);
  natural_mix=fol_eq_rewrite_bounded(natural_mix,fol_object_congruence(logic_eq_symmetry(mix_int),unary(c->nat,b)),NULL);

  Theorem facts=logic_and_right(assumptions),subtable=logic_and_left(facts),tail=logic_and_right(facts);
  Theorem bounded=state_at(op,state,pair(pair_tables,limit),obs,logic_and_left(tail),allowed,state_round);
  Theorem compare=pattern_comparison(c,value,limit,bounded);
  compare=integer_bound(c,value,limit,natural_mix,k_nat,compare);
  compare=fol_eq_rewrite_bounded(compare,fol_object_congruence(mix_int,term(le,b,ctx_lift(limit))),NULL);
  Symbol plus_gap=term(add,rt,gap);
  Theorem translated=shifted(c,plus_gap,limit,neg,compare);

  Theorem lhs_sum=sum_view(c,limit,negative,k_nat,0),rhs_sum=sum_view(c,size,positive,size_nat,0);
  Theorem limit_eq=fol_eq_rewrite_bounded(logic_and_right(tail),two_values(equality_axioms.Eq,lhs_sum,rhs_sum),NULL);
  Symbol rhs=term(add,sc,pos),lhs=term(add,rt,neg);
  Theorem src_value=fol_object_congruence(logic_eq_symmetry(restore),term(add,b,ctx_lift(pos)));
  Theorem factor=under(g,integer_additive_equation(c->s,term(add,term(add,sc,gap),pos),term(add,rhs,gap)));
  src_value=logic_eq_transitive(src_value,factor);
  Theorem right=logic_eq_transitive(limit_eq,src_value);
  Theorem left=under(g,integer_additive_equation(c->s,term(add,plus_gap,neg),term(add,lhs,gap)));
  translated=fol_eq_rewrite_bounded(translated,two_values(le,left,right),NULL);
  Theorem selected_bound=fol_rewrite(translated,integer_le_translate(c->s,lhs,rhs,gap));

  Theorem comparison=source_count_order(c,selected,sources,obs,subtable);
  comparison=integer_bound(c,sc,all_sc,sc_nat,all_sc_nat,comparison);
  comparison=shifted(c,sc,all_sc,pos,comparison);
  Symbol total=term(add,all_sc,pos),chain_ends[]={lhs,rhs,total};
  Theorem chain_pieces[]={fol_align_conclusion(selected_bound,term(le,lhs,rhs)),fol_align_conclusion(comparison,term(le,rhs,total))};
  Theorem bound=integer_le_chain_many(c->s,2,chain_ends,chain_pieces);
  Theorem targets_equal=state_at(same,state,pair(targets,residual),obs,logic_and_left(assumptions),allowed,state_round);
  Symbol observer=term(le,term(add,b,ctx_lift(neg)),ctx_lift(total));
  bound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_eq_symmetry(targets_equal),observer),NULL);
  Symbol native_lhs=term(add,tc,neg);
  Theorem left_view=sum_view(c,tc,neg,tc_nat,neg_nat),right_view=sum_view(c,all_sc,pos,all_sc_nat,pos_nat);
  Theorem left_nat=sum_natural(c,tc,neg,tc_nat,neg_nat),right_nat=sum_natural(c,all_sc,pos,all_sc_nat,pos_nat);
  Theorem native=equal_sum_compare(c,native_lhs,total,left_view,right_view,left_nat,right_nat);
  return fol_eq_rewrite_bounded(bound,logic_eq_symmetry(native),NULL);
}
