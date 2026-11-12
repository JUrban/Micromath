/* A cut has adjacent inside/outside points on every positive rational grid.
 * Select the first natural index outside; no induction over cuts is needed. */
static Theorem boundary_set_fact(const char *name,Symbol x,Symbol y) {
  const DefinitionChallenge *c=set_theory_challenge(name);
  Symbol statement=definition_require(state,&c->recipe);
  Theorem t=proof_equation(require_set_theory_theorem(state,c));
  return proof_equation(proof_template_instantiate(proof_trans(t,opened(statement,X,Y)),x,y));
}
static Theorem boundary_set_use(const char *name,Symbol x,Symbol y,Theorem premise) {
  Theorem t=boundary_set_fact(name,x,y);ThmBody d=real_application(get_thm(t)->f,boolean.Impl);
  return bool_implication_transitive(matched(premise,d.x),proof_as_application(t,boolean.Impl,d.x,d.y));
}
static Theorem boundary_refute(Symbol p,Theorem positive,Theorem negative) {
  Theorem t=logic_curry(logic_contradiction(positive,negative,boolean.False));
  Theorem simplify=proof_trans(proof_expand(boolean.Impl,p,boolean.False),bool_or_false(unary(boolean.Not,p)));
  return logic_rewrite(t,simplify);
}
static Theorem cut_step_boundary(void) {
  const char *rdeps[]={"rat-progression-bound","rat-progression-successor","rat-mul-zero","rat-add-zero","to-rat-identity"};
  for(unsigned i=0;i<5;++i)require_rational_theorem(state,rational_challenge(rdeps[i]));
  const char *sdeps[]={"membership-minimum","nat-predecessor","successor-membership"};
  for(unsigned i=0;i<3;++i)require_set_theory_theorem(state,set_theory_challenge(sdeps[i]));
  Symbol valid=require_dedekind_cut(state),rat=require_rational(state),add=require_rational_add(state),mul=require_rational_mul(state);
  Symbol less=require_rational_less(state),natural=require_natural(state),succ=require_successor(state),minimum=require_membership_minimum(state);
  Symbol ops[]={valid,rat,natural,succ,minimum,require_to_rat(state),add,mul,less,require_rational_le(state),require_rational_set(state)};
  for(unsigned i=0;i<6;++i)fol_prove_unary(ops[i]);
  fol_prove_constant(require_rational_set(state));
  for(unsigned i=0;i<11;++i)proof_recipes_add_constructor(ops[i]);
  FolFold folds[11];for(unsigned i=0;i<11;++i)fol_fold_begin(folds+i,ops[i]);
  Symbol g=and(unary(valid,X),term(less,boolean.False,Y));
  Theorem typed=logic_extract(g,unary(valid,X)),positive=logic_extract(g,term(less,boolean.False,Y));
  Symbol a=set_nonempty_witness(X),w=set_subset_witness(require_rational_set(state),X);
  Theorem inside=bool_implication_transitive(cut_property(typed,1),set_nonempty_member(X));
  Theorem arat=cut_member_rational(X,a,typed,inside),outside=cut_outside(X,typed);
  Theorem bound=fol_exists_eliminate(rat_use("rat-progression-bound",term(boolean.Pair,a,w),Y,positive));
  Symbol k=real_application(get_thm(logic_and_left(bound))->y,natural).x;
  Symbol ak=term(add,a,term(mul,Y,k)),local=and(g,set_in(ak,X));
  Theorem upper=cut_upper(X,ak,w,logic_weaken(local,typed),logic_extract(local,set_in(ak,X)),logic_weaken(local,outside));
  Theorem lower=logic_rewrite(logic_weaken(local,logic_and_right(bound)),opened(less,w,ak));
  Theorem excluded=boundary_refute(set_in(ak,X),upper,lower);
  /* Predicate: a natural index whose grid point is outside. */
  Symbol grid=term(add,ctx_lift(a),term(mul,ctx_lift(Y),context.Bvar0));
  Symbol predicate=and(unary(natural,context.Bvar0),unary(boolean.Not,set_in(grid,ctx_lift(X))));
  Theorem exists=fol_exists_intro(quant_exists(predicate),k,bool_implications_conjoin(logic_and_left(bound),excluded));
  Theorem parts=boundary_set_use("membership-minimum",predicate,predicate,exists);
  Symbol n=unary(minimum,predicate),an=term(add,a,term(mul,Y,n));
  Theorem evaluated=proof_trans(ite_round_definition(ctx_let(n,predicate)),fol_evaluate(n,predicate));
  Theorem selected=matched(logic_rewrite(logic_and_left(parts),evaluated),and(unary(natural,n),unary(boolean.Not,set_in(an,X))));
  /* The first outside index cannot be zero. */
  Symbol zero=eq_value(n,boolean.False),h=and(g,zero);
  Theorem atzero=fol_object_congruence(logic_extract(h,zero),term(add,ctx_lift(a),term(mul,ctx_lift(Y),context.Bvar0)));
  Theorem simplify=proof_congruence(add,proof_refl(a),exact_truth(rat_fact("rat-mul-zero",Y,Y)));
  simplify=real_chain(simplify,exact_truth(rat_fact("rat-add-zero",a,a)));
  atzero=equal_chain(atzero,exact_under(h,simplify));
  atzero=equal_chain(atzero,rat_use("to-rat-identity",a,a,logic_weaken(h,arat)));
  Theorem change=fol_object_congruence(atzero,set_in(context.Bvar0,ctx_lift(X)));
  Theorem bad=logic_eq_rewrite(logic_weaken(h,logic_and_right(selected)),unary_equality(boolean.Not,change));
  Theorem nonzero=boundary_refute(zero,logic_weaken(h,inside),bad);
  Theorem predecessor=boundary_set_use("nat-predecessor",n,n,bool_implications_conjoin(logic_and_left(selected),nonzero));
  Symbol m=set_bigunion(n),am=term(add,a,term(mul,Y,m));
  Theorem successor=logic_and_right(predecessor);
  Theorem self=logic_from_truth(g,proof_equation(eq_reflexive(m)));
  self=logic_or_intro(self,set_in(m,m),true);
  self=logic_rewrite_reverse(self,exact_truth(boundary_set_fact("successor-membership",m,m)));
  self=logic_eq_rewrite(self,fol_object_congruence(successor,set_in(ctx_lift(m),context.Bvar0)));
  Theorem earlier=fol_all_eliminate(logic_and_right(parts),m);
  earlier=logic_apply(earlier,self);
  earlier=matched(earlier,unary(boolean.Not,and(unary(natural,m),unary(boolean.Not,set_in(am,X)))));
  Symbol missing=and(g,unary(boolean.Not,set_in(am,X)));
  Theorem failed=bool_implications_conjoin(logic_weaken(missing,logic_and_left(predecessor)),logic_extract(missing,unary(boolean.Not,set_in(am,X))));
  Theorem member=classical(g,set_in(am,X),failed,logic_weaken(missing,earlier));
  Theorem step=rat_use("rat-progression-successor",term(boolean.Pair,a,Y),m,logic_and_left(predecessor));
  Theorem shifted=fol_object_congruence(successor,term(add,ctx_lift(a),term(mul,ctx_lift(Y),context.Bvar0)));
  shifted=equal_chain(logic_eq_symmetry(step),shifted);
  change=fol_object_congruence(shifted,unary(boolean.Not,set_in(context.Bvar0,ctx_lift(X))));
  Theorem next=logic_eq_rewrite(logic_and_right(selected),logic_eq_symmetry(change));
  Symbol statement=definition_require(state,&real_challenge("cut-step-boundary")->recipe);
  Symbol target=real_application(get_thm(opened(statement,X,Y))->f,boolean.Impl).y;
  Theorem result=fol_exists_intro(target,am,bool_implications_conjoin(member,next));
  for(int i=10;i>=0;--i)fol_fold_end(folds+i);
  return proof_equation(result);
}
