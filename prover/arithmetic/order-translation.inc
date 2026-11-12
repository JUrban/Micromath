static Theorem sum_equality_cancel_derive(Symbol a,Symbol b,Symbol c) {
  Symbol add=require_integer_add(state),minus=require_integer_neg(state),eq=equality_axioms.Eq,nc=un(minus,c);
  Symbol left=term(add,a,c),right=term(add,b,c),p=eq_value(left,right),q=eq_value(un(to_int,a),un(to_int,b));
  Theorem forward=argument_first(add,logic_assume(p),nc);
  forward=logic_eq_transitive(guarded_exact(p,proof_symm(group_equal(term(add,left,nc),un(to_int,a)))),forward);
  forward=logic_eq_transitive(forward,guarded_exact(p,group_equal(term(add,right,nc),un(to_int,b))));
  Theorem back=argument_first(add,logic_assume(q),c);
  Theorem endpoints=proof_congruence(eq,normalized_argument(add,a,c,false),normalized_argument(add,b,c,false));
  back=logic_rewrite(back,endpoints);
  Theorem equivalence=logic_equivalence(logic_from_truth(boolean.True,proof_equation(forward)),logic_from_truth(boolean.True,proof_equation(back)));
  return positive_exact(logic_close(equivalence));
}
static Theorem sum_equality_cancel(Symbol a,Symbol b,Symbol c) {
  static const ProofRecipe r={.library=true,.name="integer sum equality cancellation.v1",.arity=3,.equation=true,.derive=sum_equality_cancel_derive};
  return proof_recipe_apply(&r,a,b,c);
}
static Theorem less_translate(void) {
  Symbol a=boolean.P0,b=boolean.P1,c=Y,add=require_integer_add(state),min=require_integer_min(state);
  Symbol ac=term(add,a,c),bc=term(add,b,c),m=term(min,a,b);
  Theorem t=canonical_less(ac,bc);
  Theorem e=proof_congruence(equality_axioms.Eq,minimum_law("int-min-translate",term(boolean.Pair,a,b),c),known_integer_normalized(bc));
  e=proof_trans(e,sum_equality_cancel(m,b,c));
  e=proof_trans(e,proof_congruence(equality_axioms.Eq,known_integer_normalized(m),proof_refl(un(to_int,b))));
  t=proof_trans(t,proof_congruence(boolean.Not,e,e));
  return eq_introduce(proof_trans(t,proof_symm(canonical_less(a,b))));
}

static Theorem less_translate_at(Symbol a,Symbol b,Symbol c) {
  Symbol less=require_integer_less(state);
  Theorem result=exact_arithmetic("int-less-translate",term(boolean.Pair,a,b),c),fold=proof_symm(opened(less,a,b));
  return proof_trans(result,simplify(get_thm(result)->f,1,&fold));
}
static Theorem less_successor(void) {
  Symbol less=require_integer_less(state),one=un(require_successor(state),boolean.False);
  Theorem t=proof_congruence(less,proof_symm(sum_one(X)),proof_symm(sum_one(Y)));
  return eq_introduce(proof_trans(t,less_translate_at(X,Y,one)));
}
/* a -(a+b) = -b, with all normalization already absorbed by addition. */
static Theorem cancel_total_left(Symbol a,Symbol b) {
  Symbol add=require_integer_add(state),minus=require_integer_neg(state),sum=term(add,a,b);
  Theorem result=sum_commute(a,un(minus,sum)),commuted=sum_commute(a,b);
  commuted=proof_congruence(minus,commuted,commuted);
  result=proof_trans(result,proof_congruence(add,commuted,proof_refl(a)));
  return proof_trans(result,sum_negative_cancel(b,a));
}
static Theorem less_negate(void) {
  Symbol add=require_integer_add(state),minus=require_integer_neg(state),less=require_integer_less(state);
  Symbol c=un(minus,term(add,Y,X));
  Theorem first=cancel_total_left(Y,X);
  Theorem second=proof_trans(sum_commute(X,c),sum_negative_cancel(Y,X));
  Theorem result=proof_symm(proof_congruence(less,first,second));
  return eq_introduce(proof_trans(result,less_translate_at(Y,X,c)));
}
static Theorem less_negate_at(Symbol a,Symbol b) {
  Symbol less=require_integer_less(state);
  Theorem result=exact_arithmetic("int-less-negate",a,b),fold=proof_symm(opened(less,b,a));
  return proof_trans(result,simplify(get_thm(result)->f,1,&fold));
}
static Theorem maximum_translate(void) {
  Symbol max=require_integer_max(state),min=require_integer_min(state),minus=require_integer_neg(state),add=require_integer_add(state);
  Symbol a=boolean.P0,b=boolean.P1,c=Y,na=un(minus,a),nb=un(minus,b),nc=un(minus,c);
  Theorem t=opened(max,term(add,a,c),term(add,b,c));
  Theorem inner=proof_congruence(min,negated_sum(a,c),negated_sum(b,c));
  inner=proof_trans(inner,minimum_law("int-min-translate",term(boolean.Pair,na,nb),nc));
  t=proof_trans(t,negate_equation(inner));
  t=proof_trans(t,negated_sum(term(min,na,nb),nc));
  t=proof_trans(t,proof_congruence(add,proof_symm(opened(max,a,b)),exact_arithmetic("int-neg-involution",c,c)));
  return eq_introduce(proof_trans(t,normalized_argument(add,term(max,a,b),c,true)));
}
static Theorem nonstrict_total(void) {
  Symbol less=require_integer_less(state),ab=term(less,X,Y),ba=term(less,Y,X);
  return proof_trans(less_pair_law("int-less-asymmetric",Y,X),bool_not_and(ba,ab));
}
static Theorem nonstrict_antisymmetric(void) {
  Symbol less=require_integer_less(state),ab=term(less,X,Y),ba=term(less,Y,X),equal=eq_value(un(to_int,X),un(to_int,Y));
  Symbol guard=and(neg(ab),neg(ba)),tail=term(boolean.Or,equal,ba);
  Symbol g1=and(guard,ab),g2=and(guard,tail),g3=and(g2,equal),g4=and(g2,ba);
  Theorem first=logic_contradiction(logic_extract(g1,ab),logic_extract(g1,neg(ab)),equal);
  Theorem last=logic_contradiction(logic_extract(g4,ba),logic_extract(g4,neg(ba)),equal);
  Theorem rest=logic_or_cases(logic_extract(g2,tail),logic_extract(g3,equal),last);
  return logic_or_cases(logic_from_truth(guard,less_pair_law("int-less-comparison",X,Y)),first,rest);
}
static Theorem nonstrict_translate(bool left) {
  Symbol less=require_integer_less(state),a=boolean.P0,b=boolean.P1;
  Symbol p=neg(term(less,b,a));
  Theorem equality=less_translate_at(b,a,Y);
  equality=proof_congruence(boolean.Not,equality,equality);
  Theorem result=logic_rewrite_reverse(logic_assume(p),equality);
  if (left) {
    Theorem commuted=proof_congruence(less,sum_commute(b,Y),sum_commute(a,Y));
    result=logic_rewrite(result,proof_congruence(boolean.Not,commuted,commuted));
  }
  return result;
}
