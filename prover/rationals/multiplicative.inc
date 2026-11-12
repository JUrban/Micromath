/* Multiplicative consequences of the rational ring laws. These proofs use
 * normalized arithmetic only; fraction encodings remain closed. */
static Theorem rational_guarded_chain(Theorem first,Theorem second) {
  ThmBody a=app(get_thm(first)->y,equality_axioms.Eq),b=app(get_thm(second)->y,equality_axioms.Eq);
  if(a.y!=b.x) second=matched(second,eq_value(a.y,b.y));
  return logic_eq_transitive(first,second);
}
static Theorem rational_unit_nonzero(void) {
  Symbol mul=require_rational_mul(state),a=un(require_to_rat(state),X);
  Symbol product=term(mul,X,Y),guard=eq_value(product,boolean.True),zero=eq_value(a,boolean.False),local=and(guard,zero);
  Theorem reduced=guarded_exact(local,proof_symm(rational_totalize_first(mul,X,Y)));
  reduced=rational_guarded_chain(reduced,folded_binary_argument(mul,logic_extract(local,zero),Y,false));
  Theorem end=rational_chain(rational_exact("rat-mul-comm",boolean.False,Y),rational_exact("rat-mul-zero",Y,Y));
  reduced=rational_guarded_chain(reduced,guarded_exact(local,end));
  Theorem impossible=rational_guarded_chain(logic_eq_symmetry(logic_extract(local,guard)),reduced);
  Theorem contradiction=logic_eq_rewrite(logic_from_truth(local,proof_refl(boolean.True)),impossible);
  return proof_equation(rational_deny(contradiction));
}
static Theorem rational_inverse_unique(void) {
  Symbol x=un(boolean.P0,X),y=un(boolean.P1,X),z=Y,mul=require_rational_mul(state);
  Symbol first=eq_value(term(mul,x,y),boolean.True),second=eq_value(term(mul,x,z),boolean.True),guard=and(first,second);
  /* toRat(y) = y*1 = y*(x*z) = (y*x)*z = (x*y)*z = 1*z. */
  Theorem result=guarded_exact(guard,proof_symm(rational_exact("rat-mul-one",y,y)));
  result=rational_guarded_chain(result,folded_binary_argument(mul,logic_eq_symmetry(logic_extract(guard,second)),y,true));
  Theorem middle=proof_symm(rational_exact("rat-mul-assoc",term(boolean.Pair,y,x),z));
  middle=rational_chain(middle,proof_congruence(mul,rational_exact("rat-mul-comm",y,x),proof_refl(z)));
  result=rational_guarded_chain(result,guarded_exact(guard,middle));
  result=rational_guarded_chain(result,folded_binary_argument(mul,logic_extract(guard,first),z,false));
  Theorem end=rational_chain(rational_exact("rat-mul-comm",boolean.True,z),rational_exact("rat-mul-one",z,z));
  return proof_equation(rational_guarded_chain(result,guarded_exact(guard,end)));
}
static Theorem rational_product_exchange(Symbol a,Symbol b,Symbol c) {
  Symbol mul=require_rational_mul(state);
  Theorem t=rational_exact("rat-mul-assoc",term(boolean.Pair,a,b),c);
  t=rational_chain(t,proof_congruence(mul,proof_refl(a),rational_exact("rat-mul-comm",b,c)));
  return rational_chain(t,proof_symm(rational_exact("rat-mul-assoc",term(boolean.Pair,a,c),b)));
}
static Theorem rational_product_shuffle_build(const Symbol *v) {
  Symbol a=v[0],b=v[1],c=v[2],d=v[3],mul=require_rational_mul(state);
  Theorem t=proof_symm(rational_exact("rat-mul-assoc",term(boolean.Pair,term(mul,a,b),c),d));
  t=rational_chain(t,proof_congruence(mul,rational_product_exchange(a,b,c),proof_refl(d)));
  return rational_chain(t,rational_exact("rat-mul-assoc",term(boolean.Pair,term(mul,a,c),b),d));
}
static Theorem rational_product_shuffle(Symbol a,Symbol b,Symbol c,Symbol d) {
  const ProofRecipe recipe={.library=true,.name="rational four factor shuffle.v1",.arity=4,.equation=true,.derive_many=rational_product_shuffle_build};
  proof_recipe_library_template(&recipe);
  const Symbol args[]={a,b,c,d};return proof_recipe_apply_many(&recipe,args);
}
/* Operation closure supplies the exact toRat identity, independently of a
 * caller's guard. This also keeps repeated conditional proofs short. */
static Theorem rational_closed_identity(const char *law,Symbol op,Symbol x,Symbol y) {
  Symbol value=term(op,x,y);
  Theorem closed=rational_fact(law,x,y,un(require_rational(state),value));
  return positive_exact(bool_apply_implication(rational_rule("to-rat-identity",value,value),closed));
}
static Theorem rational_inverse_at_zero(Theorem zero) {
  Symbol a=app(get_thm(zero)->y,equality_axioms.Eq).x,x=app(a,require_to_rat(state)).x;
  Symbol guard=get_thm(zero)->x,inv=require_rational_inv(state);
  Theorem t=guarded_exact(guard,rational_exact("rat-inv-normalize",x,x));
  t=rational_guarded_chain(t,folded_argument(inv,zero));
  return rational_guarded_chain(t,guarded_exact(guard,rational_exact("rat-inv-zero",x,x)));
}
static Theorem rational_cases(Symbol condition,Theorem yes,Theorem no) {
  no=matched(no,get_thm(yes)->y);
  return logic_close(logic_or_cases(logic_from_truth(boolean.True,proof_symm(bool_or_complement(condition))),
    logic_weaken(and(boolean.True,condition),yes),logic_weaken(and(boolean.True,un(boolean.Not,condition)),no)));
}
static Theorem rational_inverse_involution(void) {
  Symbol inv=require_rational_inv(state),to=require_to_rat(state);
  Symbol a=un(to,X),b=un(inv,X),c=un(inv,b),zero=eq_value(a,boolean.False),guard=un(boolean.Not,zero);
  Theorem yes=folded_argument(inv,rational_inverse_at_zero(logic_assume(zero)));
  yes=rational_guarded_chain(yes,guarded_exact(zero,rational_exact("rat-inv-zero",X,X)));
  yes=rational_guarded_chain(yes,logic_eq_symmetry(logic_assume(zero)));
  Theorem first=rational_rule("rat-mul-inv",X,X);
  first=rational_guarded_chain(guarded_exact(guard,rational_exact("rat-mul-comm",b,X)),first);
  Theorem nonzero=use(rational_rule("rat-unit-nonzero",b,X),first);
  Theorem second=use(rational_rule("rat-mul-inv",b,b),nonzero);
  Theorem no=use(rational_rule("rat-inverse-unique",term(boolean.Pair,b,c),X),bool_implications_conjoin(second,first));
  Theorem canonical=rational_closed_identity("rat-inv-closed",inv,b,b);
  no=rational_guarded_chain(guarded_exact(guard,proof_symm(canonical)),no);
  return rational_cases(zero,yes,no);
}
static Theorem rational_inverse_product_zero(Symbol x,Symbol y,Theorem zero,bool second) {
  Symbol inv=require_rational_inv(state),mul=require_rational_mul(state),guard=get_thm(zero)->x;
  Symbol ix=un(inv,x),iy=un(inv,y);
  Theorem product;
  if(!second) product=guarded_exact(guard,proof_symm(rational_totalize_first(mul,x,y)));
  else {
    Theorem t=rational_chain(rational_exact("rat-mul-comm",x,y),proof_symm(rational_totalize_first(mul,y,x)));
    product=guarded_exact(guard,t);
  }
  Symbol other=second?x:y;
  product=rational_guarded_chain(product,folded_binary_argument(mul,zero,other,false));
  Theorem end=rational_chain(rational_exact("rat-mul-comm",boolean.False,other),rational_exact("rat-mul-zero",other,other));
  product=rational_guarded_chain(product,guarded_exact(guard,end));
  Theorem left=folded_argument(inv,product);
  left=rational_guarded_chain(left,guarded_exact(guard,rational_exact("rat-inv-zero",x,x)));
  Theorem right=folded_binary_argument(mul,rational_inverse_at_zero(zero),second?ix:iy,second);
  end=second?rational_exact("rat-mul-zero",ix,ix):rational_chain(rational_exact("rat-mul-comm",boolean.False,iy),rational_exact("rat-mul-zero",iy,iy));
  right=rational_guarded_chain(right,guarded_exact(guard,end));
  return rational_guarded_chain(left,logic_eq_symmetry(right));
}
static Theorem rational_inverse_product_nonzero(Symbol x,Symbol y,Symbol guard) {
  Symbol mul=require_rational_mul(state),inv=require_rational_inv(state),to=require_to_rat(state);
  Symbol ix=un(inv,x),iy=un(inv,y),p=term(mul,x,y),q=term(mul,ix,iy),ip=un(inv,p);
  Theorem first=use(rational_rule("rat-mul-inv",x,x),logic_extract(guard,un(boolean.Not,eq_value(un(to,x),boolean.False))));
  Theorem second=use(rational_rule("rat-mul-inv",y,y),logic_extract(guard,un(boolean.Not,eq_value(un(to,y),boolean.False))));
  Theorem unit=rational_guarded_chain(guarded_exact(guard,rational_product_shuffle(x,y,ix,iy)),rational_binary_congruence(mul,first,second));
  Theorem one=rational_chain(rational_exact("rat-mul-one",boolean.True,boolean.True),rational_constant_totalized(boolean.True));
  unit=rational_guarded_chain(unit,guarded_exact(guard,one));
  Theorem nonzero=use(rational_rule("rat-unit-nonzero",p,q),unit);
  Theorem inverse=use(rational_rule("rat-mul-inv",p,p),nonzero);
  Theorem result=use(rational_rule("rat-inverse-unique",term(boolean.Pair,p,ip),q),bool_implications_conjoin(inverse,unit));
  Theorem ci=rational_closed_identity("rat-inv-closed",inv,p,p),cq=rational_closed_identity("rat-mul-closed",mul,ix,iy);
  result=rational_guarded_chain(guarded_exact(guard,proof_symm(ci)),result);
  return rational_guarded_chain(result,guarded_exact(guard,cq));
}
static Theorem rational_inverse_product(void) {
  Symbol to=require_to_rat(state),zx=eq_value(un(to,X),boolean.False),zy=eq_value(un(to,Y),boolean.False);
  Symbol nx=un(boolean.Not,zx),ny=un(boolean.Not,zy);
  Theorem yes=rational_inverse_product_zero(X,Y,logic_assume(zx),false);
  Theorem yzero=rational_inverse_product_zero(X,Y,logic_extract(and(nx,zy),zy),true);
  Theorem neither=rational_inverse_product_nonzero(X,Y,and(nx,ny));
  neither=matched(neither,get_thm(yzero)->y);
  Theorem no=logic_or_cases(logic_from_truth(nx,proof_symm(bool_or_complement(zy))),yzero,neither);
  return rational_cases(zx,yes,no);
}

/* Move a minus sign through reciprocal by factoring out the numeral -1. */
static Theorem rational_negative_unit_product(Symbol a,Theorem minus) {
  Symbol mul=require_rational_mul(state),neg=require_rational_neg(state);
  Theorem t=proof_congruence(mul,proof_symm(minus),proof_refl(a));
  t=rational_chain(t,proof_symm(rational_negative_product(state,boolean.True,a)));
  Theorem unit=rational_chain(rational_exact("rat-mul-comm",boolean.True,a),rational_exact("rat-mul-one",a,a));
  t=rational_chain(t,proof_diagonal_congruence(neg,unit));
  return rational_chain(t,proof_symm(rational_exact("rat-neg-normalize",a,a)));
}
static Theorem rational_inverse_negated(void) {
  Symbol inv=require_rational_inv(state),mul=require_rational_mul(state);
  RationalCalculator *calculator=rational_calculator_begin(state);RationalNumber minus,back;
  Theorem negative=rational_calculate_negate(calculator,(RationalNumber){boolean.True,boolean.True},&minus);
  Symbol n=rational_number_value(calculator,minus);
  Theorem t=proof_diagonal_congruence(inv,proof_symm(rational_negative_unit_product(X,negative)));
  t=rational_chain(t,rational_exact("rat-inv-mul",n,X));
  t=rational_chain(t,proof_congruence(mul,rational_calculate_inverse(calculator,minus,&back),proof_refl(un(inv,X))));
  t=rational_chain(t,rational_negative_unit_product(un(inv,X),negative));
  rational_calculator_end(calculator);return eq_introduce(t);
}
