/* Transport lattice operations through the rational order embedding. */
static Theorem minimum_rational(void) {
  const char *deps[]={"real-le-min","real-min-comm","rational-cut-order","real-rational","real-normalize"};
  for(unsigned i=0;i<5;++i)require_real_theorem(state,real_challenge(deps[i]));
  require_rational_theorem(state,rational_challenge("rat-le-total"));
  require_rational_theorem(state,rational_challenge("rat-min-comm"));
  Symbol to=require_to_rat(state),le=require_rational_le(state),rle=require_real_le(state);
  Theorem cases=logic_from_truth(boolean.True,rat_fact("rat-le-total",X,Y)),branches[2];
  cases=matched(cases,term(boolean.Or,term(le,X,Y),term(le,Y,X)));
  for(unsigned i=0;i<2;++i) {
    Symbol a=i?Y:X,b=i?X:Y,ta=unary(to,a),tb=unary(to,b),order=term(le,a,b),g=and(boolean.True,order);
    Theorem embedding=comparison_cuts(rle,ta,tb);
    embedding=real_chain(embedding,proof_congruence(sets.Subset,decode_rational(a),decode_rational(b)));
    embedding=real_chain(embedding,real_exact("rational-cut-order",a,b));
    Theorem real=minimum_selected(ta,tb,logic_rewrite_reverse(matched(logic_extract(g,order),get_thm(embedding)->f),embedding));
    if(i)real=equal_chain(exact_under(g,real_exact("real-min-comm",unary(to,X),unary(to,Y))),real);
    Theorem normal=real_use("real-normalize",ta,ta,logic_from_truth(g,real_fact("real-rational",a,a)));
    real=equal_chain(real,normal);
    Theorem rational=logic_rewrite(logic_extract(g,order),opened(le,a,b));
    if(i)rational=equal_chain(exact_under(g,rational_equation(state,"rat-min-comm",X,Y)),rational);
    branches[i]=matched(equal_chain(real,logic_eq_symmetry(rational)),eq_value(term(require_real_min(state),unary(to,X),unary(to,Y)),term(require_rational_min(state),X,Y)));
  }
  return logic_close(logic_or_cases(cases,branches[0],branches[1]));
}
static Theorem maximum_rational(void) {
  Symbol min=require_real_min(state),neg=require_real_neg(state),to=require_to_rat(state);
  Symbol old=require_rational_max(state),oldneg=require_rational_neg(state);
  fol_prove_unary(to);fol_prove_unary(neg);fol_prove_unary(oldneg);
  Theorem t=real_exact("real-max-dual",unary(to,X),unary(to,Y));
  Theorem inner=proof_congruence(min,real_exact("real-neg-rational",X,X),real_exact("real-neg-rational",Y,Y));
  t=real_chain(t,proof_diagonal_congruence(neg,inner));
  inner=proof_congruence(min,proof_symm(rational_operation_normalized(state,oldneg,X,X)),proof_symm(rational_operation_normalized(state,oldneg,Y,Y)));
  t=real_chain(t,proof_diagonal_congruence(neg,inner));
  inner=real_exact("real-min-rational",unary(oldneg,X),unary(oldneg,Y));
  t=real_chain(t,proof_diagonal_congruence(neg,inner));
  Symbol oldmin=require_rational_min(state),a=unary(oldneg,X),b=unary(oldneg,Y);
  t=real_chain(t,proof_diagonal_congruence(neg,proof_symm(rational_operation_normalized(state,oldmin,a,b))));
  t=real_chain(t,real_exact("real-neg-rational",term(oldmin,a,b),Y));
  Theorem end=opened(old,X,Y);t=real_chain(t,fol_equal(get_thm(t)->f,get_thm(end)->f));
  return eq_introduce(real_chain(t,proof_symm(end)));
}
static Theorem positive_part_rational(void) {
  Symbol op=require_real_pos(state),max=require_real_max(state),to=require_to_rat(state);
  fol_prove_unary(op);fol_prove_unary(to);
  RationalCalculator *calculator=rational_calculator_begin(state);
  Theorem z=rational_number_normalized(calculator,(RationalNumber){boolean.False,boolean.True});
  Theorem t=opened(op,unary(to,X),unary(to,X));
  t=real_chain(t,proof_congruence(max,proof_refl(unary(to,X)),proof_symm(z)));
  rational_calculator_end(calculator);
  t=real_chain(t,real_exact("real-max-rational",X,boolean.False));
  t=real_chain(t,rational_maximum_zero(state,X));return eq_introduce(t);
}

static Theorem real_sum_monotone(Symbol a,Symbol b,Symbol c,Theorem order);
static Theorem real_add_normalized_first(Symbol a,Symbol b);
static Theorem minimum_translate(void) {
  const char *deps[]={"real-le-linear","real-le-min","real-min-comm","real-add-valid","real-normalize"};
  for(unsigned i=0;i<5;++i)require_real_theorem(state,real_challenge(deps[i]));
  Symbol add=require_real_add(state),min=require_real_min(state),le=require_real_le(state);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y;
  Symbol ops[]={add,min,le,require_to_real(state)};FolFold folds[4];
  for(unsigned i=0;i<4;++i){proof_recipes_add_constructor(ops[i]);fol_fold_begin(folds+i,ops[i]);}
  Theorem cases=logic_from_truth(boolean.True,real_fact("real-le-linear",a,b)),branches[2];
  for(unsigned i=0;i<2;++i) {
    Symbol small=i?b:a,large=i?a:b,order=term(le,small,large),g=and(boolean.True,order),sc=term(add,small,c),lc=term(add,large,c);
    Theorem input=logic_extract(g,order),shifted=real_sum_monotone(small,large,c,input);
    Theorem left=logic_rewrite(shifted,real_exact("real-le-min",sc,lc));
    if(i)left=equal_chain(exact_under(g,real_exact("real-min-comm",term(add,a,c),term(add,b,c))),left);
    Theorem typed=logic_from_truth(g,real_fact("real-add-valid",small,c));
    left=equal_chain(left,real_use("real-normalize",sc,sc,typed));
    Theorem selected=logic_rewrite(input,real_exact("real-le-min",small,large));
    if(i)selected=equal_chain(exact_under(g,real_exact("real-min-comm",a,b)),selected);
    Theorem right=fol_object_congruence(selected,term(add,context.Bvar0,ctx_lift(c)));
    right=equal_chain(right,exact_under(g,real_add_normalized_first(small,c)));
    branches[i]=equal_chain(left,logic_eq_symmetry(right));
  }
  Theorem result=logic_close(logic_or_cases(cases,branches[0],branches[1]));
  for(int i=3;i>=0;--i)fol_fold_end(folds+i);
  return result;
}

static Theorem direct_real_sum_monotone(Symbol a,Symbol b,Symbol c);
static Theorem real_sum_monotone_schema(Symbol a,Symbol b,Symbol c) {
  return direct_real_sum_monotone(a,b,c);
}
static Theorem real_sum_monotone(Symbol a,Symbol b,Symbol c,Theorem order) {
  const ProofRecipe r={.library=true,.name="real sum monotone.v1",.arity=3,.derive=real_sum_monotone_schema};
  Theorem law=proof_recipe_apply(&r,a,b,c);return bool_implication_transitive(matched(order,get_thm(law)->x),law);
}
