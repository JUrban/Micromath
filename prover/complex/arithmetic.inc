/* Arithmetic is transported through the coordinate interface. */
static Theorem coordinate_normalized(bool imaginary,Symbol x) {
  Symbol op=imaginary?require_complex_imag_part(state):require_complex_real_part(state),v=unary(op,x);
  Theorem typed=logic_from_truth(boolean.True,cpx_fact(imaginary?"cpx-imag-valid":"cpx-real-valid",x,x));
  return exact_truth(logic_close(real_use("real-normalize",v,v,typed)));
}
static Theorem operation_projection_derive(Symbol op,Symbol a,Symbol b,bool imaginary) {
  Symbol projection=imaginary?require_complex_imag_part(state):require_complex_real_part(state),pair=require_complex_pair(state);
  require_complex_theorem(state,complex_challenge(imaginary?"cpx-pair-imag":"cpx-pair-real"));
  fol_prove_unary(projection);proof_recipes_add_constructor(pair);proof_recipes_add_constructor(projection);proof_recipes_add_constructor(op);
  Theorem def=opened(op,a,b);ThmBody body=application(get_thm(def)->f,pair);
  Theorem t=chain(proof_diagonal_congruence(projection,def),exact_truth(cpx_fact(imaginary?"cpx-pair-imag":"cpx-pair-real",body.x,body.y)));
  if(op==require_complex_conj(state) && !imaginary)return chain(t,coordinate_normalized(false,a));
  Symbol raw=op==require_complex_add(state)?require_real_add(state):
    op==require_complex_neg(state)||op==require_complex_conj(state)?require_real_neg(state):
    op==require_complex_mul(state)?(imaginary?require_real_add(state):require_real_sub(state)):
    op==require_complex_inv(state)?(imaginary?require_real_neg(state):require_real_div(state)):0;
  theory_require(raw!=0,"complex arithmetic projection operation");
  ThmBody component=application(imaginary?body.y:body.x,raw);
  return chain(t,real_operation_normalized(state,raw,component.x,component.y));
}
static Theorem operation_real_schema(Symbol op,Symbol a,Symbol b,Symbol unused){(void)unused;return operation_projection_derive(op,a,b,false);}
static Theorem operation_imag_schema(Symbol op,Symbol a,Symbol b,Symbol unused){(void)unused;return operation_projection_derive(op,a,b,true);}
static Theorem operation_projection(Symbol op,bool imaginary,Symbol a,Symbol b) {
  const ProofRecipe r={.library=true,.name=imaginary?"complex arithmetic imaginary projection.v1":"complex arithmetic real projection.v1",.arity=3,.parameter=op,.equation=true,.derive_for=imaginary?operation_imag_schema:operation_real_schema};
  return proof_recipe_apply(&r,a,b,Y);
}
static Theorem projection_zero(bool imaginary) {
  Symbol op=imaginary?require_complex_imag_part(state):require_complex_real_part(state);
  Theorem t=proof_diagonal_congruence(op,proof_symm(real_zero_normalized()));
  t=chain(t,exact_truth(cpx_fact(imaginary?"cpx-real-imag-zero":"cpx-real-projection",boolean.False,boolean.False)));
  return imaginary?t:chain(t,real_zero_normalized());
}
static Theorem add_associative(void) {
  Symbol op=require_complex_add(state),pair=require_complex_pair(state),add=require_real_add(state),re=require_complex_real_part(state),im=require_complex_imag_part(state);
  Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),c=Y;
  Theorem parts[2];
  for(unsigned i=0;i<2;++i) {
    Symbol p=i?im:re,pa=unary(p,a),pb=unary(p,b),pc=unary(p,c);
    parts[i]=proof_congruence(add,operation_projection(op,i,a,b),proof_refl(pc));
    parts[i]=chain(parts[i],real_equation(state,"real-add-assoc",term(boolean.Pair,pa,pb),pc));
    parts[i]=chain(parts[i],proof_congruence(add,proof_refl(pa),proof_symm(operation_projection(op,i,b,c))));
  }
  Theorem t=chain(opened(op,term(op,a,b),c),proof_congruence(pair,parts[0],parts[1]));
  return eq_introduce(chain(t,proof_symm(opened(op,a,term(op,b,c)))));
}
static Theorem add_zero(void) {
  Symbol op=require_complex_add(state),pair=require_complex_pair(state),add=require_real_add(state),re=require_complex_real_part(state),im=require_complex_imag_part(state);
  Theorem parts[2];
  for(unsigned i=0;i<2;++i) {
    Symbol p=i?im:re,v=unary(p,X);
    parts[i]=proof_congruence(add,proof_refl(v),projection_zero(i));
    parts[i]=chain(parts[i],real_equation(state,"real-add-zero",v,v));
    parts[i]=chain(parts[i],coordinate_normalized(i,X));
  }
  Theorem t=chain(opened(op,X,boolean.False),proof_congruence(pair,parts[0],parts[1]));
  return eq_introduce(chain(t,exact_truth(cpx_fact("cpx-pair-roundtrip",X,X))));
}
static Theorem add_inverse(void) {
  Symbol op=require_complex_add(state),neg=require_complex_neg(state),pair=require_complex_pair(state),add=require_real_add(state),re=require_complex_real_part(state),im=require_complex_imag_part(state);
  Theorem parts[2];
  for(unsigned i=0;i<2;++i) {
    Symbol v=unary(i?im:re,X);
    parts[i]=proof_congruence(add,proof_refl(v),operation_projection(neg,i,X,X));
    parts[i]=chain(parts[i],real_equation(state,"real-add-inverse",v,v));
  }
  Theorem t=chain(opened(op,X,unary(neg,X)),proof_congruence(pair,parts[0],parts[1]));
  t=chain(t,exact_truth(cpx_fact("cpx-pair-zero",boolean.False,boolean.False)));
  return eq_introduce(chain(t,real_zero_normalized()));
}
static Theorem mul_commutative(void) {
  Symbol op=require_complex_mul(state),pair=require_complex_pair(state),mul=require_real_mul(state),add=require_real_add(state),sub=require_real_sub(state),re=require_complex_real_part(state),im=require_complex_imag_part(state);
  Symbol a=unary(re,X),b=unary(im,X),c=unary(re,Y),d=unary(im,Y);
  Theorem first=proof_congruence(sub,real_equation(state,"real-mul-comm",a,c),real_equation(state,"real-mul-comm",b,d));
  Theorem second=proof_congruence(add,real_equation(state,"real-mul-comm",a,d),real_equation(state,"real-mul-comm",b,c));
  second=chain(second,real_equation(state,"real-add-comm",term(mul,d,a),term(mul,c,b)));
  Theorem t=chain(opened(op,X,Y),proof_congruence(pair,first,second));
  return eq_introduce(chain(t,proof_symm(opened(op,Y,X))));
}
static Theorem conjugate_involution(void) {
  Symbol op=require_complex_conj(state),pair=require_complex_pair(state),neg=require_real_neg(state),im=require_complex_imag_part(state),v=unary(im,X);
  Theorem first=operation_projection(op,false,X,X),second=proof_diagonal_congruence(neg,operation_projection(op,true,X,X));
  second=chain(second,real_negation_twice(state,v));second=chain(second,coordinate_normalized(true,X));
  Theorem t=chain(opened(op,unary(op,X),unary(op,X)),proof_congruence(pair,first,second));
  return eq_introduce(chain(t,exact_truth(cpx_fact("cpx-pair-roundtrip",X,X))));
}
static Theorem conjugate_add(void) {
  Symbol conj=require_complex_conj(state),add=require_complex_add(state),pair=require_complex_pair(state),ra=require_real_add(state),neg=require_real_neg(state),im=require_complex_imag_part(state);
  Theorem first=operation_projection(add,false,X,Y),second=proof_diagonal_congruence(neg,operation_projection(add,true,X,Y));
  second=chain(second,real_equation(state,"real-neg-add",unary(im,X),unary(im,Y)));
  Theorem t=chain(opened(conj,term(add,X,Y),term(add,X,Y)),proof_congruence(pair,first,second));
  first=proof_congruence(ra,operation_projection(conj,false,X,X),operation_projection(conj,false,Y,Y));
  second=proof_congruence(ra,operation_projection(conj,true,X,X),operation_projection(conj,true,Y,Y));
  Theorem other=chain(opened(add,unary(conj,X),unary(conj,Y)),proof_congruence(pair,first,second));
  return eq_introduce(chain(t,proof_symm(other)));
}
static Theorem mul_zero(void) {
  Symbol op=require_complex_mul(state),pair=require_complex_pair(state),mul=require_real_mul(state),add=require_real_add(state),sub=require_real_sub(state),neg=require_real_neg(state),re=require_complex_real_part(state),im=require_complex_imag_part(state),z=boolean.False;
  Theorem zre=projection_zero(false),zim=projection_zero(true),products[4];
  products[0]=proof_congruence(mul,proof_refl(unary(re,X)),zre);
  products[1]=proof_congruence(mul,proof_refl(unary(im,X)),zim);
  products[2]=proof_congruence(mul,proof_refl(unary(re,X)),zim);
  products[3]=proof_congruence(mul,proof_refl(unary(im,X)),zre);
  for(unsigned i=0;i<4;++i)products[i]=chain(products[i],real_equation(state,"real-mul-zero",unary(i%2?im:re,X),z));
  Theorem sum=chain(real_equation(state,"real-add-zero",z,z),real_zero_normalized());
  Theorem difference=chain(opened(sub,z,z),proof_congruence(add,proof_refl(z),real_negative_zero(state)));
  difference=chain(difference,sum);(void)neg;
  Theorem first=chain(proof_congruence(sub,products[0],products[1]),difference),second=chain(proof_congruence(add,products[2],products[3]),sum);
  Theorem t=chain(opened(op,X,z),proof_congruence(pair,first,second));
  t=chain(t,exact_truth(cpx_fact("cpx-pair-zero",z,z)));
  return eq_introduce(chain(t,real_zero_normalized()));
}

static Theorem real_embedding_arithmetic(bool negative) {
  Symbol op=negative?require_complex_neg(state):require_complex_add(state);
  Symbol raw=negative?require_real_neg(state):require_real_add(state);
  Symbol pair=require_complex_pair(state),to=require_to_real(state),a=unary(to,X),b=unary(to,Y);
  Theorem parts[2];
  for(unsigned i=0;i<2;++i) {
    const char *name=i?"cpx-real-imag-zero":"cpx-real-projection";
    Theorem first=exact_truth(cpx_fact(name,X,X));
    parts[i]=negative?proof_diagonal_congruence(raw,first):proof_congruence(raw,first,exact_truth(cpx_fact(name,Y,Y)));
    Theorem end=i?(negative?real_negative_zero(state):chain(real_equation(state,"real-add-zero",boolean.False,boolean.False),real_zero_normalized())):
      (negative?real_neg_input_normalized(state,X):real_add_inputs_normalized(state,X,Y));
    parts[i]=chain(parts[i],end);
  }
  Symbol value=negative?unary(raw,X):term(raw,X,Y);
  Theorem t=chain(opened(op,a,negative?a:b),proof_congruence(pair,parts[0],parts[1]));
  t=chain(t,exact_truth(cpx_fact("cpx-pair-zero",value,value)));
  return eq_introduce(chain(t,real_operation_normalized(state,raw,X,negative?X:Y)));
}
static Theorem add_real(void){return real_embedding_arithmetic(false);}
static Theorem neg_real(void){return real_embedding_arithmetic(true);}
static Theorem sub_real(void) {
  Symbol sub=require_complex_sub(state),add=require_complex_add(state),to=require_to_real(state),neg=require_real_neg(state);
  Symbol a=unary(to,X),b=unary(to,Y),nb=unary(neg,Y);
  Theorem t=opened(sub,a,b);
  t=chain(t,proof_congruence(add,proof_refl(a),exact_truth(cpx_fact("cpx-neg-real",Y,Y))));
  t=chain(t,proof_congruence(add,proof_refl(a),proof_symm(real_operation_normalized(state,neg,Y,Y))));
  t=chain(t,exact_truth(cpx_fact("cpx-add-real",X,nb)));
  return eq_introduce(chain(t,proof_symm(opened(require_real_sub(state),X,Y))));
}
static Theorem mul_real(void) {
  Symbol op=require_complex_mul(state),mul=require_real_mul(state),sub=require_real_sub(state),add=require_real_add(state),pair=require_complex_pair(state),to=require_to_real(state);
  Symbol a=unary(to,X),b=unary(to,Y),v=term(mul,X,Y);
  Theorem ax=exact_truth(cpx_fact("cpx-real-projection",X,X)),ay=exact_truth(cpx_fact("cpx-real-projection",Y,Y));
  Theorem zx=exact_truth(cpx_fact("cpx-real-imag-zero",X,X)),zy=exact_truth(cpx_fact("cpx-real-imag-zero",Y,Y));
  Theorem first=chain(proof_congruence(mul,ax,ay),real_mul_inputs_normalized(state,X,Y));
  Theorem zeros=chain(proof_congruence(mul,zx,zy),real_equation(state,"real-mul-zero",boolean.False,boolean.False));
  first=chain(proof_congruence(sub,first,zeros),real_subtract_zero(state,v));
  first=chain(first,real_operation_normalized(state,mul,X,Y));
  Theorem left=chain(proof_congruence(mul,ax,zy),real_equation(state,"real-mul-zero",a,a));
  Theorem right=chain(proof_congruence(mul,zx,ay),real_equation(state,"real-mul-comm",boolean.False,b));
  right=chain(right,real_equation(state,"real-mul-zero",b,b));
  Theorem second=chain(proof_congruence(add,left,right),real_equation(state,"real-add-zero",boolean.False,boolean.False));
  second=chain(second,real_zero_normalized());
  Theorem t=chain(opened(op,a,b),proof_congruence(pair,first,second));
  t=chain(t,exact_truth(cpx_fact("cpx-pair-zero",v,v)));
  return eq_introduce(chain(t,real_operation_normalized(state,mul,X,Y)));
}
static Theorem projection_one(bool imaginary) {
  Symbol op=imaginary?require_complex_imag_part(state):require_complex_real_part(state);
  Theorem t=proof_diagonal_congruence(op,proof_symm(real_one_normalized(state)));
  t=chain(t,exact_truth(cpx_fact(imaginary?"cpx-real-imag-zero":"cpx-real-projection",boolean.True,boolean.True)));
  return imaginary?t:chain(t,real_one_normalized(state));
}
static Theorem mul_one(void) {
  Symbol op=require_complex_mul(state),mul=require_real_mul(state),sub=require_real_sub(state),add=require_real_add(state),pair=require_complex_pair(state);
  Symbol a=unary(require_complex_real_part(state),X),b=unary(require_complex_imag_part(state),X);
  Theorem first=chain(proof_congruence(mul,proof_refl(a),projection_one(false)),real_equation(state,"real-mul-one",a,a));
  first=chain(first,coordinate_normalized(false,X));
  Theorem zero=chain(proof_congruence(mul,proof_refl(b),projection_one(true)),real_equation(state,"real-mul-zero",b,b));
  first=chain(proof_congruence(sub,first,zero),real_subtract_zero(state,a));
  first=chain(first,coordinate_normalized(false,X));
  Theorem left=chain(proof_congruence(mul,proof_refl(a),projection_one(true)),real_equation(state,"real-mul-zero",a,a));
  Theorem right=chain(proof_congruence(mul,proof_refl(b),projection_one(false)),real_equation(state,"real-mul-one",b,b));
  right=chain(right,coordinate_normalized(true,X));
  Theorem second=chain(proof_congruence(add,left,right),real_equation(state,"real-add-comm",boolean.False,b));
  second=chain(second,real_equation(state,"real-add-zero",b,b));second=chain(second,coordinate_normalized(true,X));
  Theorem t=chain(opened(op,X,boolean.True),proof_congruence(pair,first,second));
  return eq_introduce(chain(t,exact_truth(cpx_fact("cpx-pair-roundtrip",X,X))));
}
static Theorem imaginary_projection(bool imaginary) {
  Symbol unit=require_imaginary_unit(state),op=imaginary?require_complex_imag_part(state):require_complex_real_part(state);
  Theorem t=proof_diagonal_congruence(op,opened(unit,X,Y));
  t=chain(t,exact_truth(cpx_fact(imaginary?"cpx-pair-imag":"cpx-pair-real",boolean.False,boolean.True)));
  return chain(t,imaginary?real_one_normalized(state):real_zero_normalized());
}
static Theorem imaginary_square(void) {
  Symbol unit=require_imaginary_unit(state),op=require_complex_mul(state),mul=require_real_mul(state),sub=require_real_sub(state),add=require_real_add(state),neg=require_real_neg(state),pair=require_complex_pair(state),n=unary(neg,boolean.True);
  Theorem zero=imaginary_projection(false),one=imaginary_projection(true);
  Theorem first=chain(proof_congruence(mul,zero,zero),real_equation(state,"real-mul-zero",boolean.False,boolean.False));
  Theorem second=chain(proof_congruence(mul,one,one),real_equation(state,"real-mul-one",boolean.True,boolean.True));
  second=chain(second,real_one_normalized(state));
  first=chain(proof_congruence(sub,first,second),opened(sub,boolean.False,boolean.True));
  first=chain(first,real_equation(state,"real-add-comm",boolean.False,n));
  first=chain(first,real_equation(state,"real-add-zero",n,n));
  first=chain(first,real_operation_normalized(state,neg,boolean.True,boolean.True));
  Theorem left=chain(proof_congruence(mul,zero,one),real_equation(state,"real-mul-comm",boolean.False,boolean.True));
  left=chain(left,real_equation(state,"real-mul-zero",boolean.True,boolean.True));
  Theorem right=chain(proof_congruence(mul,one,zero),real_equation(state,"real-mul-zero",boolean.True,boolean.True));
  second=chain(proof_congruence(add,left,right),real_equation(state,"real-add-zero",boolean.False,boolean.False));
  second=chain(second,real_zero_normalized());
  Theorem t=chain(opened(op,unit,unit),proof_congruence(pair,first,second));
  t=chain(t,exact_truth(cpx_fact("cpx-pair-zero",n,n)));
  return eq_introduce(chain(t,real_operation_normalized(state,neg,boolean.True,boolean.True)));
}
/* Zero in the numerator is enough; no norm evaluation is needed. */
static Theorem real_div_zero(Symbol denominator) {
  Symbol inv=require_real_inv(state),v=unary(inv,denominator);
  Theorem t=opened(require_real_div(state),boolean.False,denominator);
  t=chain(t,real_equation(state,"real-mul-comm",boolean.False,v));
  return chain(t,real_equation(state,"real-mul-zero",v,v));
}
static Theorem inverse_zero(void) {
  Symbol op=require_complex_inv(state),div=require_real_div(state),neg=require_real_neg(state),pair=require_complex_pair(state),norm=unary(require_complex_norm_squared(state),boolean.False);
  Theorem a=chain(proof_congruence(div,projection_zero(false),proof_refl(norm)),real_div_zero(norm));
  Theorem b=chain(proof_congruence(div,projection_zero(true),proof_refl(norm)),real_div_zero(norm));
  b=chain(proof_diagonal_congruence(neg,b),real_negative_zero(state));
  Theorem t=chain(opened(op,boolean.False,boolean.False),proof_congruence(pair,a,b));
  t=chain(t,exact_truth(cpx_fact("cpx-pair-zero",boolean.False,boolean.False)));
  return eq_introduce(chain(t,real_zero_normalized()));
}
