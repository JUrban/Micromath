static Symbol range_fits_implication(const Ranges *r,Symbol inner,Symbol outer) {
  Symbol b=context.Bvar0;
  return quant_all_implies(term(r->contains,ctx_lift(inner),b),term(r->contains,ctx_lift(outer),b));
}

static Theorem range_fit_value(const Ranges *r,Symbol range,Symbol value,Theorem lower,Theorem upper) {
  Symbol g=get_thm(lower)->x,b=context.Bvar0;
  Theorem normal=then(natural(r,value,g),named(r,"to-nat-identity",value,Y,true));
  Symbol body=both(no(term(r->lt,b,ctx_lift(lo(r,range)))),
    either(ctx_lift(infinity(r,range)),term(r->lt,b,ctx_lift(hi(r,range)))));
  Theorem transport=fol_object_congruence(logic_eq_symmetry(normal),body);
  Theorem fit=fol_eq_rewrite_bounded(bool_implications_conjoin(lower,upper),transport,NULL);
  Theorem definition=opened(r->contains,range,value);
  return fol_rewrite_reverse(fol_align_conclusion(fit,get_thm(definition)->f),definition);
}

static Theorem range_transfer_fit(const Ranges *r,Symbol all,Symbol inner,Symbol outer,Symbol value,Theorem fit) {
  Symbol g=get_thm(fit)->x;
  Theorem apply=fol_all_eliminate(logic_extract(g,all),value);
  Symbol antecedent=view(get_thm(apply)->y,boolean.Impl).x;
  Symbol left=term(r->contains,inner,value),right=term(r->contains,outer,value);
  if(!fol_match(get_thm(fit)->y,antecedent))fit=fol_rewrite(fit,logic_proposition(left));
  Theorem result=logic_apply(apply,fol_align_conclusion(fit,antecedent));
  if(!fol_match(get_thm(result)->y,right))result=fol_rewrite_reverse(result,logic_proposition(right));
  return fol_align_conclusion(result,right);
}

static Theorem range_observation_index(const Ranges *r,Symbol value) {
  ThmBody cast=view(value,r->norm);
  return range_exact(named(r,"to-nat-idempotent",cast.x,Y,true));
}

static Theorem range_subset_finite(const Ranges *r,Symbol all,Symbol inner,Symbol outer,Theorem low_fit,Symbol guard) {
  Symbol a=lo(r,inner),b=hi(r,outer),c=hi(r,inner);
  Symbol infinite=infinity(r,inner),overflow=term(r->lt,b,c),bad=either(infinite,overflow);
  Symbol h=both(guard,bad);
  Theorem absent=logic_extract(h,no(infinity(r,outer)));
  Theorem less=finite_upper(r,outer,a,logic_weaken(h,low_fit),absent);
  less=fol_rewrite(less,proof_congruence(r->lt,range_observation_index(r,a),proof_refl(b)));
  Theorem low=weak_of_strict(r,a,b,less);
  Theorem witness=range_fit_value(r,inner,b,low,logic_extract(h,bad));
  Theorem fit=range_transfer_fit(r,all,inner,outer,b,witness);
  Theorem exceeds=finite_upper(r,outer,b,fit,absent);
  exceeds=fol_rewrite(exceeds,proof_congruence(r->lt,range_observation_index(r,b),proof_refl(b)));
  Theorem impossible=logic_from_truth(h,four_color_natural_order_rule(r->s,r->lt,b,false));
  Theorem deny=negative(exceeds,impossible);
  return fol_rewrite(deny,bool_not_or(infinite,overflow));
}

static Theorem build_range_containment(void *input) {
  const Ranges *r=input;
  DefinitionState *s=r->s;
  (void)named(r,"to-nat-identity",X,Y,true);
  (void)named(r,"to-nat-closed",X,Y,true);
  (void)named(r,"to-nat-idempotent",X,Y,true);
  (void)named(r,"membership-asymmetric",X,Y,false);
  (void)four_color_natural_order_rule(s,r->lt,X,false);
  FolOperator operators[]={{r->norm,0,1},{r->natural,0,1},{r->lt,0,2},
    {r->contains,0,2},{r->subset,0,2},{r->empty,0,1}};
  FolFold folds[sizeof operators/sizeof *operators];
  fol_operators_begin(folds,sizeof folds/sizeof *folds,operators);
  Symbol all=range_fits_implication(r,X,Y),a=lo(r,X),ax=infinity(r,X),bx=infinity(r,Y);
  Symbol empty=unary(r->empty,X),nonempty=both(all,no(empty)),lower=term(r->lt,a,hi(r,X));
  Theorem definition=opened(r->subset,X,Y);
  ThmBody shape=view(get_thm(definition)->f,boolean.Or);
  ThmBody needs=view(shape.y,boolean.And),upper=view(needs.y,boolean.Or);
  Theorem empty_case=logic_or_intro(logic_extract(both(all,empty),empty),shape.y,false);
  Theorem no_empty=fol_rewrite(logic_extract(nonempty,no(empty)),proof_diagonal_congruence(boolean.Not,opened(r->empty,X,X)));
  Symbol atoms[]={ax,lower};
  Theorem choice=boolean_equation(get_thm(no_empty)->y,either(ax,lower),2,atoms);
  Theorem in_range=fol_rewrite(no_empty,choice);
  Theorem irreflexive=logic_from_truth(nonempty,four_color_natural_order_rule(s,r->lt,a,false));
  Theorem low=range_fit_value(r,X,a,irreflexive,in_range);
  Theorem hit=range_transfer_fit(r,all,X,Y,a,low);
  Theorem low_bound=logic_and_left(fol_rewrite(hit,opened(r->contains,Y,a)));
  Theorem normal=proof_congruence(r->lt,range_observation_index(r,a),proof_refl(lo(r,Y)));
  low_bound=fol_rewrite(low_bound,proof_diagonal_congruence(boolean.Not,normal));
  Symbol unbounded=both(nonempty,bx),bounded=both(nonempty,no(bx));
  Theorem yes=logic_or_intro(logic_extract(unbounded,bx),upper.y,false);
  Theorem finite=range_subset_finite(r,all,X,Y,hit,bounded);
  Theorem no_case=logic_or_intro(fol_align_conclusion(finite,upper.y),bx,true);
  Theorem high=range_cases(nonempty,bx,yes,no_case);
  Theorem limits=bool_implications_conjoin(fol_align_conclusion(low_bound,needs.x),high);
  Theorem fits=logic_or_intro(limits,shape.x,true);
  Theorem result=range_cases(all,empty,empty_case,fol_align_conclusion(fits,shape.out));
  result=fol_rewrite_reverse(result,definition);
  fol_operators_end(folds,sizeof folds/sizeof *folds);
  return proof_equation(result);
}

Theorem four_color_range_containment_from_fits(DefinitionState *s,Symbol inner,Symbol outer) {
  Ranges r={s,require_to_nat(s),require_natural(s),four_color_structure_require(s,SC_LT),
    four_color_parts_require(s,PT_EMPTY),four_color_parts_require(s,PT_CONTAINS),
    four_color_parts_require(s,PT_SUBSET),four_color_parts_require(s,PT_DISJOINT)};
  Symbol premise=range_fits_implication(&r,X,Y);
  ThmBody shape={boolean.True,imp(premise,term(r.subset,X,Y)),X,Y};
  Theorem rule=lemma_require("lemma.fourcolor.degree-range.subset-from-fits.v1",shape,build_range_containment,&r);
  return proof_equation(proof_template_instantiate(rule,inner,outer));
}
