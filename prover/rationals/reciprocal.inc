/* Reciprocal preparation isolates zero and moves the numerator's sign to
 * the new numerator. Its validity and coordinates are retained together. */
static Theorem rational_inverse_data_build(Symbol x,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  proof_profile_enter("raw reciprocal coordinate preparation");
  Symbol valid=require_rational_pair_valid(state),num=require_rational_numerator(state),den=require_rational_denominator(state);
  Symbol raw=require_rational_pair_inv(state),n=un(num,x),d=un(den,x),nz=un(boolean.Not,eq_value(n,boolean.False));
  Symbol guard=and(un(valid,x),nz),natural=un(require_natural(state),n),minus=un(require_integer_neg(state),d);
  Symbol sn=ite(natural,d,minus),sd=un(require_integer_abs(state),n),code=term(require_rational_pair(state),sn,sd);
  Theorem vx=logic_extract(guard,un(valid,x)),components=rational_components(vx),ni=logic_and_left(components);
  Theorem di=rational_denominator_integer(vx),integer_minus=logic_from_truth(guard,arithmetic_fact("int-neg-closed",d,d,un(require_integer(state),minus)));
  Theorem branches[2];
  for(unsigned i=0;i<2;++i) {
    bool yes=i==0;Symbol local=and(guard,yes?natural:un(boolean.Not,natural));
    Theorem selection=logic_weaken(local,rational_ite_selection(natural,d,minus,yes));
    Theorem known=logic_weaken(local,yes?di:integer_minus);
    branches[i]=logic_eq_rewrite(known,logic_eq_symmetry(folded_argument(require_integer(state),selection)));
  }
  Theorem integer=logic_or_cases(logic_from_truth(guard,proof_symm(bool_or_complement(natural))),branches[0],branches[1]);
  Theorem magnitude=logic_from_truth(guard,arithmetic_fact("int-abs-natural",n,n,un(require_natural(state),sd)));
  Theorem nonzero=arithmetic_absolute_nonzero(state,ni,logic_extract(guard,nz));
  Theorem positive=matched(bool_implications_conjoin(magnitude,nonzero),un(require_positive_natural(state),sd));
  Theorem typed=bool_implications_conjoin(integer,positive);
  Theorem encoded_valid=use(rational_rule("rat-pair-valid",sn,sd),typed);
  Theorem selected=logic_weaken(guard,rational_ite_case(raw,x,x,false));
  selected=matched(selected,eq_value(un(raw,x),code));
  Theorem result_valid=logic_eq_rewrite(matched(encoded_valid,un(valid,code)),logic_eq_symmetry(folded_argument(valid,selected)));
  Theorem decoded=use(rational_rule("rat-pair-unpair",sn,sd),typed);
  Theorem numerator=matched(logic_eq_argument(boolean.P0,decoded,sn,false),eq_value(un(num,code),sn));
  Theorem denominator=matched(logic_eq_argument(boolean.P1,decoded,sd,false),eq_value(un(den,code),sd));
  numerator=logic_eq_transitive(folded_argument(num,selected),numerator);
  denominator=logic_eq_transitive(folded_argument(den,selected),denominator);
  Theorem result=bool_implications_conjoin(result_valid,bool_implications_conjoin(numerator,denominator));
  proof_profile_leave();return result;
}
static RawFraction rational_inverse_data(Theorem valid,Theorem nonzero) {
  Symbol x=app(get_thm(valid)->y,require_rational_pair_valid(state)).x;
  const ProofRecipe recipe={.library=true,.name="rational raw reciprocal coordinates.v1",.arity=1,.derive=rational_inverse_data_build};
  proof_recipe_library_template(&recipe);
  Theorem data=use(proof_recipe_apply(&recipe,x,Y,Y),bool_implications_conjoin(valid,nonzero));
  Theorem pair=logic_and_right(data),n=logic_and_left(pair),d=logic_and_right(pair);
  return (RawFraction){un(require_rational_pair_inv(state),x),app(get_thm(n)->y,equality_axioms.Eq).y,
    app(get_thm(d)->y,equality_axioms.Eq).y,logic_and_left(data),n,d};
}
static Theorem rational_inverse_valid(void) {
  Symbol valid=require_rational_pair_valid(state),guard=un(valid,X),raw=require_rational_pair_inv(state);
  Symbol zero=eq_value(un(require_rational_numerator(state),X),boolean.False),yesguard=and(guard,zero),noguard=and(guard,un(boolean.Not,zero));
  Theorem zero_valid=logic_and_left(rational_integer_data(logic_from_truth(yesguard,rational_integer_constant(boolean.False))));
  Theorem selection=logic_weaken(yesguard,rational_ite_case(raw,X,X,true));
  Theorem yes=logic_eq_rewrite(zero_valid,logic_eq_symmetry(folded_argument(valid,selection)));
  Theorem no=rational_inverse_data(logic_extract(noguard,guard),logic_extract(noguard,un(boolean.Not,zero))).valid;
  return proof_equation(logic_or_cases(logic_from_truth(guard,proof_symm(bool_or_complement(zero))),yes,no));
}
static Theorem rational_inv_closed(void) {
  Symbol a=un(require_to_rat(state),X),raw=require_rational_pair_inv(state),op=require_rational_inv(state);
  Theorem valid=use(rational_rule("rat-pair-inv-valid",a,a),rational_canonical_valid(rational_totalized(X)));
  Theorem result=use(rational_rule("rat-normalize-closed",un(raw,a),un(raw,a)),valid);
  Theorem fold=proof_symm(opened(op,X,X));
  return logic_close(logic_rewrite(result,proof_congruence(require_rational(state),fold,fold)));
}
static Theorem rational_div_closed(void) {
  Symbol inv=un(require_rational_inv(state),Y);
  Theorem closed=rational_fact("rat-mul-closed",X,inv,un(require_rational(state),term(require_rational_mul(state),X,inv)));
  Theorem fold=proof_symm(opened(require_rational_div(state),X,Y));
  return proof_trans(closed,proof_congruence(require_rational(state),fold,fold));
}
static Theorem rational_div_normalize(void) {
  Symbol div=require_rational_div(state),mul=require_rational_mul(state),inv=require_rational_inv(state),to=require_to_rat(state);
  Theorem left=opened(div,X,Y),right=opened(div,un(to,X),un(to,Y));
  Theorem inverse=proof_symm(rational_exact("rat-inv-normalize",Y,Y));
  right=proof_trans(right,rational_rewrite(get_thm(right)->f,1,&inverse));
  right=rational_chain(right,rational_totalize_first(mul,X,un(inv,Y)));
  return eq_introduce(rational_chain(left,proof_symm(right)));
}
static Theorem rational_inverse_product_coordinates(RawFraction a,RawFraction inverse) {
  Symbol guard=get_thm(a.valid)->x,mul=require_integer_mul(state),nat=require_natural(state);
  Symbol negative=un(require_integer_neg(state),a.d),absolute=un(require_integer_abs(state),a.n);
  Theorem id=rational_integer_identity(logic_and_left(rational_components(a.valid)));
  Theorem condition=folded_argument(nat,id);
  Theorem choice=logic_eq_congruence(conditional.Ite,condition,reflexive(guard,term(boolean.Pair,a.d,negative)));
  Theorem change=folded_binary_argument(mul,choice,a.n,true);
  Theorem result=logic_eq_transitive(logic_eq_symmetry(change),guarded_exact(guard,arithmetic_signed_product(state,a.n,a.d)));
  result=logic_eq_transitive(result,guarded_exact(guard,rational_product_commute(absolute,a.d)));
  return matched(result,eq_value(term(mul,a.n,inverse.n),term(mul,a.d,inverse.d)));
}
/* Equal numerator and denominator give the canonical integer one. */
static Theorem rational_one_coordinates(Theorem valid,Theorem equal) {
  Symbol value=app(get_thm(valid)->y,require_rational_pair_valid(state)).x,guard=get_thm(valid)->x,one=boolean.True;
  Symbol den=un(require_rational_denominator(state),value);
  RawFraction a={value,den,den,valid,equal,reflexive(guard,den)};
  Theorem data=rational_integer_data(logic_from_truth(guard,rational_integer_constant(one)));
  RawFraction b={one,one,one,logic_and_left(data),logic_and_left(logic_and_right(data)),logic_and_right(logic_and_right(data))};
  Theorem eqv=rational_raw_equivalence(a,b,guarded_exact(guard,rational_product_commute(den,one)));
  Theorem normalized=use(rational_rule("rat-normalize-unique",value,one),eqv);
  return logic_eq_transitive(normalized,guarded_exact(guard,rational_constant_normal(one)));
}
static Theorem rational_raw_mul_inv(void) {
  Symbol valid=un(require_rational_pair_valid(state),X),n=un(require_rational_numerator(state),X);
  Symbol nz=un(boolean.Not,eq_value(n,boolean.False)),guard=and(valid,nz);
  RawFraction a=rational_coordinates(logic_extract(guard,valid));
  RawFraction inverse=rational_inverse_data(a.valid,logic_extract(guard,nz));
  RawFraction product=rational_raw_composed(false,a,inverse);
  Theorem calculation=rational_inverse_product_coordinates(a,inverse);
  Theorem equal=logic_eq_transitive(logic_eq_transitive(product.num,calculation),logic_eq_symmetry(product.den));
  return proof_equation(rational_one_coordinates(product.valid,equal));
}
static Theorem rational_deny(Theorem contradiction) {
  Symbol atom=app(get_thm(contradiction)->x,boolean.And).y;
  Theorem result=logic_curry(contradiction);
  Theorem negate=proof_trans(opened(boolean.Impl,atom,boolean.False),bool_or_false(un(boolean.Not,atom)));
  return logic_rewrite(result,negate);
}
static Theorem rational_nonzero_numerator(Theorem canonical,Theorem nonzero) {
  Symbol value=app(get_thm(canonical)->y,require_rational(state)).x,guard=get_thm(canonical)->x;
  Symbol zero=eq_value(un(require_rational_numerator(state),value),boolean.False),local=and(guard,zero);
  Theorem valid=logic_weaken(local,rational_canonical_valid(canonical));
  Theorem eq=rational_zero_numerator(valid,logic_extract(local,zero));
  eq=logic_eq_transitive(logic_eq_symmetry(logic_weaken(local,rational_canonical_fixed(canonical))),eq);
  return rational_deny(logic_contradiction(eq,logic_weaken(local,nonzero),boolean.False));
}
static Theorem rational_inv_totalized(Symbol x) {
  Symbol op=require_rational_inv(state),value=un(op,x);
  Theorem closed=rational_fact("rat-inv-closed",x,x,un(require_rational(state),value));
  Theorem total=positive_exact(bool_apply_implication(rational_rule("to-rat-identity",value,value),closed));
  return proof_trans(total,opened(op,x,x));
}
static Theorem rational_mul_inv(void) {
  Symbol a=un(require_to_rat(state),X),raw=require_rational_pair_inv(state),b=un(raw,a);
  Symbol inv=require_rational_inv(state),mul=require_rational_mul(state),guard=un(boolean.Not,eq_value(a,boolean.False));
  Theorem canonical=rational_totalized(X),valid=rational_canonical_valid(canonical);
  Theorem vb=use(rational_rule("rat-pair-inv-valid",a,a),valid);
  Theorem collapse=positive_exact(logic_close(use(rational_rule("rat-pair-mul-normalize",a,b),bool_implications_conjoin(valid,vb))));
  Theorem na=positive_exact(logic_close(rational_canonical_fixed(canonical)));
  collapse=proof_trans(collapse,rational_rewrite(get_thm(collapse)->f,1,&na));
  Theorem result=opened(mul,X,un(inv,X)),total=rational_inv_totalized(X);
  result=proof_trans(result,rational_rewrite(get_thm(result)->f,1,&total));
  result=proof_trans(result,proof_symm(collapse));
  Theorem nz=rational_nonzero_numerator(logic_from_truth(guard,logic_close(canonical)),logic_assume(guard));
  Theorem one=use(rational_rule("rat-pair-mul-inv",a,a),bool_implications_conjoin(logic_from_truth(guard,logic_close(valid)),nz));
  one=matched(one,eq_value(get_thm(result)->f,boolean.True));
  return proof_equation(logic_eq_transitive(guarded_exact(guard,result),one));
}
static Theorem rational_div_self(void) {
  Symbol inv=require_rational_inv(state),mul=require_rational_mul(state),div=require_rational_div(state);
  Symbol a=un(require_to_rat(state),X),zero=eq_value(a,boolean.False),negative=un(boolean.Not,zero);
  Theorem inverse=guarded_exact(zero,rational_exact("rat-inv-normalize",X,X));
  inverse=logic_eq_transitive(inverse,folded_argument(inv,logic_assume(zero)));
  inverse=logic_eq_transitive(inverse,guarded_exact(zero,rational_exact("rat-inv-zero",X,X)));
  Theorem yes=folded_binary_argument(mul,inverse,X,true);
  yes=logic_eq_transitive(yes,guarded_exact(zero,rational_exact("rat-mul-zero",X,X)));
  yes=logic_eq_transitive(guarded_exact(zero,opened(div,X,X)),yes);
  yes=logic_eq_transitive(yes,logic_eq_symmetry(rational_ite_selection(zero,boolean.False,boolean.True,true)));
  Theorem no=rational_rule("rat-mul-inv",X,X);
  no=logic_eq_transitive(guarded_exact(negative,opened(div,X,X)),no);
  no=logic_eq_transitive(no,logic_eq_symmetry(rational_ite_selection(zero,boolean.False,boolean.True,false)));
  return logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(zero))),
    logic_weaken(and(boolean.True,zero),yes),logic_weaken(and(boolean.True,negative),no)));
}
