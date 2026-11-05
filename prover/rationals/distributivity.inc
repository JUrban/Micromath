/* Distribution changes the raw denominator. Its two coordinates acquire
 * the same factor; cross multiplication proves equivalence without division. */
static Theorem rational_scaled_product(Symbol a,Symbol b,Symbol c,Symbol d) {
  Theorem t=arithmetic_product_shuffle(state,a,b,c,d);
  return proof_trans(t,arithmetic_product_exchange(state,a,c,term(require_integer_mul(state),b,d)));
}
static Theorem rational_raw_distributive(void) {
  Symbol a=un(boolean.P0,X),b=un(boolean.P1,X),c=Y,valid=require_rational_pair_valid(state);
  Symbol va=un(valid,a),vb=un(valid,b),vc=un(valid,c),guard=and(and(va,vb),vc);
  RawFraction x=rational_coordinates(logic_extract(guard,va)),y=rational_coordinates(logic_extract(guard,vb)),z=rational_coordinates(logic_extract(guard,vc));
  RawFraction yz=rational_raw_composed(true,y,z),xy=rational_raw_composed(false,x,y),xz=rational_raw_composed(false,x,z);
  RawFraction left=rational_raw_composed(false,x,yz),right=rational_raw_composed(true,xy,xz);
  Symbol add=require_integer_add(state),mul=require_integer_mul(state);
  Theorem nr=proof_congruence(add,rational_scaled_product(x.n,y.n,x.d,z.d),rational_scaled_product(x.n,z.n,x.d,y.d));
  Symbol first=term(mul,x.n,term(mul,y.n,z.d)),second=term(mul,x.n,term(mul,z.n,y.d));
  nr=proof_trans(nr,proof_symm(arithmetic_product_distribute_right(state,first,second,x.d)));
  Theorem distribution=rational_arithmetic_exact("int-distributive",term(boolean.Pair,x.n,term(mul,y.n,z.d)),term(mul,z.n,y.d),left.n,term(add,first,second));
  nr=proof_trans(nr,proof_congruence(mul,proof_symm(distribution),proof_refl(x.d)));
  Theorem dr=rational_scaled_product(x.d,y.d,x.d,z.d);
  Theorem cross=proof_congruence(mul,proof_refl(left.n),dr);
  cross=proof_trans(cross,proof_symm(rational_integer_associate(left.n,left.d,x.d,true)));
  cross=proof_trans(cross,arithmetic_product_exchange(state,left.n,left.d,x.d));
  cross=proof_trans(cross,proof_congruence(mul,proof_symm(nr),proof_refl(left.d)));
  return proof_equation(rational_raw_equivalence(left,right,guarded_exact(guard,cross)));
}
static Theorem rational_distributive(void) {
  Symbol x=un(boolean.P0,X),y=un(boolean.P1,X),z=Y,to=require_to_rat(state);
  Symbol a=un(to,x),b=un(to,y),c=un(to,z);
  Symbol add=require_rational_add(state),mul=require_rational_mul(state);
  Symbol rawadd=require_rational_pair_add(state),rawmul=require_rational_pair_mul(state);
  Symbol bc=term(rawadd,b,c),ab=term(rawmul,a,b),ac=term(rawmul,a,c);
  Theorem ca=rational_totalized(x),va=rational_canonical_valid(ca);
  Theorem vb=rational_canonical_valid(rational_totalized(y)),vc=rational_canonical_valid(rational_totalized(z));
  Theorem vbc=use(rational_rule("rat-pair-add-valid",b,c),bool_implications_conjoin(vb,vc));
  Theorem vab=use(rational_rule("rat-pair-mul-valid",a,b),bool_implications_conjoin(va,vb));
  Theorem vac=use(rational_rule("rat-pair-mul-valid",a,c),bool_implications_conjoin(va,vc));
  Theorem lc=positive_exact(logic_close(use(rational_rule("rat-pair-mul-normalize",a,bc),bool_implications_conjoin(va,vbc))));
  Theorem na=positive_exact(logic_close(rational_canonical_fixed(ca)));
  lc=proof_trans(lc,rational_rewrite(get_thm(lc)->f,1,&na));
  Theorem rc=positive_exact(logic_close(use(rational_rule("rat-pair-add-normalize",ab,ac),bool_implications_conjoin(vab,vac))));
  Theorem left=opened(mul,x,term(add,y,z)),total=rational_operation_totalized(add,y,z,true);
  left=proof_trans(left,rational_rewrite(get_thm(left)->f,1,&total));
  left=proof_trans(left,proof_symm(lc));
  Theorem right=opened(add,term(mul,x,y),term(mul,x,z));
  Theorem totals[]={rational_operation_totalized(mul,x,y,false),rational_operation_totalized(mul,x,z,false)};
  right=proof_trans(right,rational_rewrite(get_thm(right)->f,2,totals));
  right=proof_trans(right,proof_symm(rc));
  Theorem eqv=use(rational_rule("rat-pair-distributive",term(boolean.Pair,a,b),c),bool_implications_conjoin(bool_implications_conjoin(va,vb),vc));
  Theorem middle=positive_exact(logic_close(use(rational_rule("rat-normalize-unique",term(rawmul,a,bc),term(rawadd,ab,ac)),eqv)));
  left=proof_trans(left,fol_equal(get_thm(left)->f,get_thm(middle)->out));
  right=proof_trans(right,fol_equal(get_thm(right)->f,get_thm(middle)->f));
  return eq_introduce(proof_trans(proof_trans(left,middle),proof_symm(right)));
}
