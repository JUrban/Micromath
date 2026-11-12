/* Carrier size uses only universe closure and the encoder's two cases.
 * The rational carrier is already a subset of univ(0) by definition. */
static Theorem carrier_universe_fact(const char *name,Symbol x,Symbol y) {
  return universe_truth(state,name,x,y);
}
static Theorem carrier_universe_use(const char *name,Symbol x,Symbol y,Theorem premise) {
  return universe_apply(state,name,x,y,premise);
}
static Theorem carrier_transitive(Symbol index) {
  Symbol u=unary(require_universe_index(state),index);
  return real_chain(carrier_universe_fact("univ-transitive",index,index),opened(sets.IsTransitiveSet,u,u));
}
static Theorem carrier_kuratowski(Symbol index,Symbol a,Symbol b,Theorem ma,Theorem mb) {
  return universe_kuratowski_member(state,index,a,b,ma,mb);
}
static Theorem carrier_selected_subset(Symbol carrier) {
  Theorem def=opened(carrier,X,Y);ThmBody body=real_application(get_thm(def)->f,require_select(state));
  Theorem sub=proof_equation(set_select_subset(body.x,body.y));
  return real_chain(sub,proof_congruence(sets.Subset,proof_symm(def),proof_refl(body.x)));
}
static Theorem real_carrier_universe_schema(Symbol index,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  Symbol u=unary(require_universe_index(state),index),q=require_rational_set(state),cuts=require_dedekind_cuts(state),enc=require_real_encode(state),valid=require_dedekind_cut(state),israt=require_cut_rational(state),carrier=require_real_set(state);
  Symbol g=set_in(q,u),power=set_powerset(q);
  Theorem qmember=logic_assume(g),pmember=carrier_universe_use("univ-powerset",q,index,qmember);
  Theorem cmember=carrier_universe_use("univ-subset",term(boolean.Pair,cuts,power),index,bool_implications_conjoin(pmember,logic_from_truth(g,carrier_selected_subset(cuts))));
  Symbol body=unary(enc,context.Bvar0),every=quant_all_implies(set_in(context.Bvar0,ctx_lift(cuts)),set_in(body,ctx_lift(u)));
  Symbol d=fol_witness(every,false),h=and(g,set_in(d,cuts));
  Theorem typed=logic_rewrite(logic_extract(h,set_in(d,cuts)),real_exact("dedekind-cuts-membership",d,d));
  Theorem subset=logic_and_left(logic_rewrite(typed,opened(valid,d,d)));
  Theorem dm=carrier_universe_use("univ-subset",term(boolean.Pair,d,q),index,bool_implications_conjoin(logic_extract(h,g),subset));
  Theorem def=opened(enc,d,d);ThmBody outer=real_application(get_thm(def)->f,conditional.Ite),items=real_application(outer.y,boolean.Pair),inner=real_application(items.x,conditional.Ite),choices=real_application(inner.y,boolean.Pair);
  Symbol c=inner.x,yes=and(h,c),no=and(h,unary(boolean.Not,c));
  Theorem exists=logic_rewrite(logic_extract(yes,c),opened(israt,d,d));
  Symbol w=fol_witness(get_thm(exists)->y,true);Theorem witness=fol_exists_eliminate(exists);
  Theorem chosen=set_theory_transitive_member(u,q,w,logic_from_truth(yes,carrier_transitive(index)),logic_extract(yes,g),matched(logic_and_left(witness),set_in(w,q)));
  chosen=matched(chosen,set_in(choices.x,u));
  Theorem tag=carrier_kuratowski(index,q,d,logic_extract(no,g),logic_weaken(no,dm));
  tag=matched(tag,set_in(choices.y,u));
  Theorem branches[2],values[]={chosen,tag};Symbol guards[]={yes,no};
  for(unsigned i=0;i<2;++i) {
    Theorem selected=selected_under(c,choices.x,choices.y,logic_extract(guards[i],i?unary(boolean.Not,c):c),!i);
    Theorem change=fol_object_congruence(logic_eq_symmetry(selected),set_in(context.Bvar0,ctx_lift(u)));
    branches[i]=logic_eq_rewrite(values[i],change);
  }
  Theorem member=logic_or_cases(logic_from_truth(h,proof_symm(bool_or_complement(c))),branches[0],branches[1]);
  Theorem selected=equal_chain(exact_under(h,def),selected_under(outer.x,items.x,items.y,typed,true));
  Theorem change=fol_object_congruence(logic_eq_symmetry(selected),set_in(context.Bvar0,ctx_lift(u)));
  member=logic_eq_rewrite(matched(member,real_application(get_thm(change)->y,equality_axioms.Eq).x),change);
  Theorem all=fol_all_intro(every,logic_curry(member));
  Theorem image=carrier_universe_use("univ-image",term(boolean.Pair,cuts,body),index,bool_implications_conjoin(cmember,all));
  def=proof_congruence(sets.In,opened(carrier,X,Y),proof_refl(u));
  return logic_rewrite_reverse(matched(image,get_thm(def)->f),def);
}
static Theorem carrier_positive_universe(void) {
  const char *deps[]={"univ-order","univ-subset","univ-transitive","univ-upair","univ-powerset","univ-image"};
  for(unsigned i=0;i<6;++i)require_universe_theorem(state,universe_challenge(deps[i]));
  require_real_theorem(state,real_challenge("dedekind-cuts-membership"));
  Symbol univ=require_universe_index(state),defined=require_universe_index_defined(state),q=require_rational_set(state),u=unary(univ,X),u0=definition_universe_zero(state);
  Symbol ops[]={univ,defined,require_real_encode(state),require_dedekind_cut(state),require_cut_rational(state),require_kuratowski_pair(state),require_rational_cut(state)};
  for(unsigned i=0;i<7;++i){proof_recipes_add_constructor(ops[i]);if(i!=5)fol_prove_unary(ops[i]);}
  fol_prove_constant(q);fol_prove_constant(require_dedekind_cuts(state));fol_prove_constant(require_real_set(state));
  FolFold folds[7];for(unsigned i=0;i<7;++i)fol_fold_begin(folds+i,ops[i]);
  Symbol g=and(unary(defined,X),set_in(boolean.False,X));
  Theorem ordered=carrier_universe_use("univ-order",boolean.False,X,logic_assume(g));
  Theorem previous=matched(logic_and_right(ordered),set_in(u0,u));
  Theorem rational=carrier_universe_use("univ-subset",term(boolean.Pair,q,u0),X,bool_implications_conjoin(previous,logic_from_truth(g,carrier_selected_subset(q))));
  const ProofRecipe recipe={.library=true,.name="real carrier universe from rational carrier.v1",.arity=3,.derive=real_carrier_universe_schema};
  Theorem law=proof_recipe_apply(&recipe,X,Y,Y);
  Theorem result=bool_implication_transitive(matched(rational,get_thm(law)->x),law);
  for(int i=6;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}

static Theorem carrier_in_universe(void) {
  (void)definition_universe_one(state);
  Theorem valid=carrier_universe_fact("univ-one-defined",X,Y);
  Theorem general=carrier_positive_universe();
  general=proof_equation(proof_template_instantiate(general,boolean.True,boolean.True));
  ThmBody rule=real_application(get_thm(general)->f,boolean.Impl);
  Theorem zero=proof_symm(set_singleton_contains(boolean.False));
  Theorem single=real_chain(set_truth(),proof_symm(opened(sets.Singleton,boolean.False,boolean.False)));
  zero=real_chain(zero,proof_congruence(sets.In,proof_refl(boolean.False),proof_symm(single)));
  Theorem facts=bool_implications_conjoin(logic_from_truth(boolean.True,valid),logic_from_truth(boolean.True,zero));
  return logic_close(bool_implication_transitive(matched(facts,rule.x),proof_as_application(general,boolean.Impl,rule.x,rule.y)));
}
