/* Signed discharge bounds cancel the outgoing count and the negative
 * allowance from both sides of a comparison between natural sums. */
typedef struct {
 DefinitionState *s;
 Symbol natural,normal,add,native,difference,le,lt,neg;
 Theorem identity,int_less,interval,irreflexive;
} ScoreArithmetic;

static Theorem score_arithmetic_sum(const ScoreArithmetic *v,Symbol a,Symbol b,Theorem na,Theorem nb){
 Theorem add=use(four_color_add_natural(v->s,a,b),na);
 Theorem cast=use(discharge_template_at(v->identity,b,Y),nb);
 return logic_eq_transitive(add,fol_object_congruence(cast,term(v->add,ctx_lift(a),context.Bvar0)));
}
static Theorem score_sum_natural(const ScoreArithmetic *v,Symbol a,Symbol b,Theorem na,Theorem nb){
 Theorem sum=use(discharge_template_at(v->interval,a,b),bool_implications_conjoin(na,nb));
 return logic_and_left(sum);
}
static Theorem score_subset_le(const ScoreArithmetic *v,Symbol a,Symbol b,Theorem na,Theorem nb,Theorem subset){
 Symbol g=get_thm(subset)->x,test=set_in(b,a),h=both(g,test);
 Theorem eliminate=use(set_subset_eliminate(b,a,b),logic_weaken(h,subset));
 Theorem self=fol_apply_bounded(eliminate,logic_and_right(logic_assume(h)),NULL);
 Theorem impossible=logic_contradiction(self,logic_from_truth(h,discharge_template_at(v->irreflexive,b,Y)),boolean.False);
 Theorem bound=discharge_reject(impossible,test);
 Theorem compare=use(discharge_template_at(v->int_less,b,a),bool_implications_conjoin(nb,na));
 bound=fol_eq_rewrite_bounded(bound,fol_object_congruence(logic_eq_symmetry(compare),unary(boolean.Not,context.Bvar0)),NULL);
 return fol_rewrite_reverse(bound,opened(v->le,a,b));
}
static Theorem score_natural_comparison(const ScoreArithmetic *v,Symbol a,Symbol b,Theorem na,Theorem nb,Theorem native){
 Symbol g=get_thm(native)->x,x=context.Bvar0;
 Theorem lhs=under(g,opened(v->lt,b,a));
 Theorem cast=use(discharge_template_at(v->identity,a,Y),na);
 lhs=logic_eq_transitive(lhs,fol_object_congruence(cast,set_in(ctx_lift(b),x)));
 Theorem rhs=use(discharge_template_at(v->int_less,b,a),bool_implications_conjoin(nb,na));
 Theorem same=fol_object_congruence(logic_eq_transitive(lhs,logic_eq_symmetry(rhs)),unary(boolean.Not,x));
 native=fol_eq_rewrite_bounded(native,same,NULL);
 return fol_rewrite_reverse(native,opened(v->le,a,b));
}
static Theorem score_cancel_difference(const ScoreArithmetic *v,Theorem bound,Symbol incoming,Symbol outgoing,Symbol positive,Symbol negative){
 Symbol left=term(v->add,incoming,negative),right=term(v->add,outgoing,positive);
 Symbol shift=unary(v->neg,term(v->add,outgoing,negative));
 Theorem translate=integer_le_translate(v->s,left,right,shift);
 Theorem shifted=fol_rewrite_reverse(bound,translate);
 Symbol wanted=term(v->difference,incoming,outgoing),limit=term(v->difference,positive,negative);
 Theorem a=integer_additive_equation(v->s,term(v->add,left,shift),wanted);
 Theorem b=integer_additive_equation(v->s,term(v->add,right,shift),limit);
 return fol_rewrite(shifted,proof_congruence(v->le,a,b));
}
static Theorem discharge_score_count_bound(DefinitionState *s,Symbol target){
 (void)four_color_add_natural(s,X,Y);
 (void)arithmetic_template(s,"to-nat-closed");
 ScoreArithmetic v={.s=s,.natural=require_natural(s),.normal=require_to_nat(s),
  .add=require_integer_add(s),.native=four_color_structure_require(s,SC_ADD),
  .difference=require_integer_sub(s),.le=require_integer_le(s),.lt=four_color_structure_require(s,SC_LT),
  .neg=require_integer_neg(s),.identity=arithmetic_template(s,"to-nat-identity"),
  .interval=arithmetic_template(s,"natural-add-interval"),.int_less=arithmetic_template(s,"int-less-natural"),
  .irreflexive=discharge_set_template(s,"membership-irreflexive")};
 FolOperator ops[]={{v.natural,0,1},{v.normal,0,1},{v.add,0,2},{v.native,0,2},{v.difference,0,2},
  {v.le,0,2},{v.lt,0,2},{v.neg,0,1}};
 FolFold scopes[sizeof ops/sizeof *ops];fol_operators_begin(scopes,sizeof scopes/sizeof *scopes,ops);
 ThmBody goal=view(get_thm(opened(target,X,Y))->f,boolean.Impl);
 Symbol g=goal.x,b=context.Bvar0,incoming=score_p0(X),outgoing=score_p0(score_p1(X)),upper=score_p1(score_p1(X));
 Symbol positive=unary(v.normal,score_p0(Y)),negative=unary(v.normal,score_p1(Y));
 Symbol left=term(v.add,upper,negative),right=term(v.add,outgoing,positive);
 Symbol lower_left=term(v.add,incoming,negative);
 Theorem input=logic_assume(g),types=logic_and_left(input),facts=logic_and_right(input);
 Theorem ni=logic_and_left(types),no=logic_and_left(logic_and_right(types)),nu=logic_and_right(logic_and_right(types));
 Theorem np=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"to-nat-closed"),score_p0(Y),Y));
 Theorem nn=logic_from_truth(g,discharge_template_at(arithmetic_template(s,"to-nat-closed"),score_p1(Y),Y));
 Theorem smaller=score_subset_le(&v,incoming,upper,ni,nu,logic_and_left(facts));
 Theorem increase=fol_rewrite_reverse(smaller,integer_le_translate(s,incoming,upper,negative));
 Theorem left_sum=score_arithmetic_sum(&v,upper,negative,nu,nn),right_sum=score_arithmetic_sum(&v,outgoing,positive,no,np);
 Theorem compare=logic_and_right(facts);
 compare=discharge_move(compare,left_sum,unary(boolean.Not,term(v.lt,ctx_lift(term(v.native,outgoing,positive)),b)));
 compare=discharge_move(compare,right_sum,unary(boolean.Not,term(v.lt,b,ctx_lift(left))));
 Theorem nl=score_sum_natural(&v,upper,negative,nu,nn),nr=score_sum_natural(&v,outgoing,positive,no,np);
 compare=score_natural_comparison(&v,left,right,nl,nr,compare);
 Symbol endpoints[]={lower_left,left,right};Theorem steps[]={increase,compare};
 Theorem result=integer_le_chain_many(s,2,endpoints,steps);
 result=fol_align_conclusion(score_cancel_difference(&v,result,incoming,outgoing,positive,negative),goal.y);
 fol_operators_end(scopes,sizeof scopes/sizeof *scopes);return result;
}
