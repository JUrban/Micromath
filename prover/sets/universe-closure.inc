/* Reusable closure interfaces for libraries whose carriers live in a universe. */
static Theorem closure_fact(const char *name,Symbol a,Symbol b) {
  const DefinitionChallenge *c=universe_challenge(name);
  Symbol statement=definition_require(state,&c->recipe);
  Theorem t=proof_equation(require_universe_theorem(state,c));
  t=proof_trans(t,opened(statement,X,Y));
  return proof_equation(proof_template_instantiate(t,a,b));
}
static Theorem closure_use(const char *name,Symbol a,Symbol b,Theorem premise) {
  Theorem t=closure_fact(name,a,b);ThmBody d=*get_thm(theory_node(get_thm(t)->f).definition);
  theory_require(d.f==boolean.Impl,"universe closure implication");
  return bool_implication_transitive(matched(premise,d.x),proof_as_application(t,boolean.Impl,d.x,d.y));
}
Theorem universe_truth(DefinitionState *s,const char *name,Symbol a,Symbol b) {
  DefinitionState *previous=state;state=s;Theorem t=closure_fact(name,a,b);state=previous;return t;
}
Theorem universe_apply(DefinitionState *s,const char *name,Symbol a,Symbol b,Theorem premise) {
  DefinitionState *previous=state;state=s;Theorem t=closure_use(name,a,b,premise);state=previous;return t;
}
static Theorem closure_transitive(Symbol index,Symbol a,Symbol b,Theorem outer,Theorem inner) {
  Symbol u=unary(require_universe_index(state),index),g=get_thm(outer)->x;
  return set_theory_transitive_member(u,a,b,logic_from_truth(g,indexed_transitivity(index)),outer,inner);
}
Theorem universe_transitive_member(DefinitionState *s,Symbol index,Symbol a,Symbol b,Theorem outer,Theorem inner) {
  DefinitionState *previous=state;state=s;Theorem t=closure_transitive(index,a,b,outer,inner);state=previous;return t;
}
static Theorem closure_upair(Symbol index,Symbol a,Symbol b,Theorem ma,Theorem mb) {
  return closure_use("univ-upair",term(boolean.Pair,a,b),index,bool_implications_conjoin(ma,mb));
}
static Theorem closure_kuratowski_schema(Symbol index,Symbol a,Symbol b) {
  Symbol u=unary(require_universe_index(state),index),k=require_kuratowski_pair(state),g=and(set_in(a,u),set_in(b,u));
  Theorem ma=logic_and_left(logic_assume(g)),mb=logic_and_right(logic_assume(g));
  Theorem single=closure_upair(index,a,a,ma,ma);
  Theorem def=proof_congruence(sets.In,opened(sets.Singleton,a,a),proof_refl(u));
  single=logic_rewrite_reverse(matched(single,get_thm(def)->f),def);
  Theorem both=closure_upair(index,a,b,ma,mb);
  Theorem result=closure_upair(index,set_singleton(a),set_upair(a,b),single,both);
  def=proof_congruence(sets.In,opened(k,a,b),proof_refl(u));
  return logic_rewrite_reverse(matched(result,get_thm(def)->f),def);
}
Theorem universe_kuratowski_member(DefinitionState *s,Symbol index,Symbol a,Symbol b,Theorem ma,Theorem mb) {
  DefinitionState *previous=state;state=s;
  require_universe_theorem(s,universe_challenge("univ-upair"));
  proof_recipes_add_constructor(require_universe_index(s));proof_recipes_add_constructor(require_kuratowski_pair(s));
  const ProofRecipe r={.library=true,.name="universe Kuratowski pair closure.v1",.arity=3,.derive=closure_kuratowski_schema};
  Theorem law=proof_recipe_apply(&r,index,a,b);
  Theorem t=bool_implication_transitive(matched(bool_implications_conjoin(ma,mb),get_thm(law)->x),law);
  state=previous;return t;
}
static Theorem closure_product_schema(Symbol index,Symbol a,Symbol b) {
  Symbol u=unary(require_universe_index(state),index),g=and(set_in(a,u),set_in(b,u));
  Symbol map=term(boolean.Pair,ctx_lift(context.Bvar0),context.Bvar0),body=set_image(ctx_lift(b),map);
  Symbol every=quant_all_implies(set_in(context.Bvar0,ctx_lift(a)),set_in(body,ctx_lift(u)));
  Symbol x=fol_witness(every,false),h=and(g,set_in(x,a));
  Theorem xm=closure_transitive(index,a,x,logic_extract(h,set_in(a,u)),logic_extract(h,set_in(x,a)));
  Symbol row=term(boolean.Pair,ctx_lift(x),context.Bvar0);
  Symbol inside=quant_all_implies(set_in(context.Bvar0,ctx_lift(b)),set_in(row,ctx_lift(u)));
  Symbol y=fol_witness(inside,false),local=and(h,set_in(y,b));
  Theorem ym=closure_transitive(index,b,y,logic_extract(local,set_in(b,u)),logic_extract(local,set_in(y,b)));
  Theorem pair=closure_use("univ-pair",term(boolean.Pair,x,y),index,bool_implications_conjoin(logic_weaken(local,xm),ym));
  Theorem all=fol_all_intro(inside,logic_curry(pair));
  Theorem image=closure_use("univ-image",term(boolean.Pair,b,row),index,bool_implications_conjoin(logic_extract(h,set_in(b,u)),all));
  Theorem outer=fol_all_intro(every,logic_curry(image));
  Theorem result=closure_use("univ-iunion",term(boolean.Pair,a,body),index,bool_implications_conjoin(logic_extract(g,set_in(a,u)),outer));
  Theorem def=proof_congruence(sets.In,opened(sets.CartProd,a,b),proof_refl(u));
  return logic_rewrite_reverse(matched(result,get_thm(def)->f),def);
}
Theorem universe_product_member(DefinitionState *s,Symbol index,Symbol a,Symbol b,Theorem ma,Theorem mb) {
  DefinitionState *previous=state;state=s;
  const char *deps[]={"univ-transitive","univ-pair","univ-image","univ-iunion"};
  for(unsigned i=0;i<4;++i)require_universe_theorem(s,universe_challenge(deps[i]));
  Symbol univ=require_universe_index(s);fol_prove_unary(univ);proof_recipes_add_constructor(univ);
  FolFold fold;fol_fold_begin(&fold,univ);
  const ProofRecipe r={.library=true,.name="universe Cartesian product closure.v1",.arity=3,.derive=closure_product_schema};
  Theorem law=proof_recipe_apply(&r,index,a,b);
  Theorem result=bool_implication_transitive(matched(bool_implications_conjoin(ma,mb),get_thm(law)->x),law);
  fol_fold_end(&fold);state=previous;return result;
}
