/* Coordinate expansion stops at input projections; the real ring prover
 * supplies all arithmetic rearrangements beyond that boundary. */
static bool complex_head(Symbol value,Symbol op,ThmBody *d) {
  if(value==op){*d=(ThmBody){value,op,X,theory_node(op).unary?X:Y};return true;}
  Theorem def=theory_node(value).definition;
  if(def && get_thm(def)->f==op){*d=*get_thm(def);return true;}
  return false;
}
static Theorem coordinate_expand(Symbol value) {
  Symbol re=require_complex_real_part(state),im=require_complex_imag_part(state);ThmBody d;
  if(complex_head(value,re,&d)||complex_head(value,im,&d)) {
    bool imaginary=d.f==im;Symbol arg=d.x;
    if(arg==boolean.False)return projection_zero(imaginary);
    Symbol ops[]={require_complex_add(state),require_complex_neg(state),require_complex_mul(state),require_complex_conj(state),require_complex_inv(state)};
    for(unsigned i=0;i<5;++i) {
      ThmBody body;
      if(complex_head(arg,ops[i],&body)) {
        Theorem t=operation_projection(ops[i],imaginary,body.x,body.y);
        return chain(t,coordinate_expand(get_thm(t)->f));
      }
    }
    return proof_refl(value);
  }
  Symbol div=require_real_div(state);
  if(complex_head(value,div,&d)){Theorem t=opened(div,d.x,d.y);return chain(t,coordinate_expand(get_thm(t)->f));}
  Symbol ops[]={require_real_add(state),require_real_sub(state),require_real_mul(state),require_real_neg(state)};
  for(unsigned i=0;i<4;++i)if(complex_head(value,ops[i],&d)) {
    Theorem first=coordinate_expand(d.x),second=d.x==d.y?first:coordinate_expand(d.y);
    return proof_congruence(ops[i],first,second);
  }
  return proof_refl(value);
}
static void coordinate_prepare(void) {
  fol_prove_unary(require_complex_real_part(state));
  fol_prove_unary(require_complex_imag_part(state));
}
static Theorem expand_complex(Symbol op,Symbol a,Symbol b) {
  coordinate_prepare();
  Symbol pair=require_complex_pair(state);Theorem def=opened(op,a,b);ThmBody body=application(get_thm(def)->f,pair);
  return chain(def,proof_congruence(pair,coordinate_expand(body.x),coordinate_expand(body.y)));
}
static Theorem coordinate_polynomials(Theorem left,Theorem right,size_t count,const Symbol *inputs) {
  Symbol re=require_complex_real_part(state),im=require_complex_imag_part(state),pair=require_complex_pair(state);
  theory_require(count<=3,"complex polynomial input count");Symbol atoms[6];Theorem normal[6];
  for(size_t i=0;i<count;++i) {
    atoms[2*i]=unary(re,inputs[i]);atoms[2*i+1]=unary(im,inputs[i]);
    normal[2*i]=coordinate_normalized(false,inputs[i]);normal[2*i+1]=coordinate_normalized(true,inputs[i]);
  }
  ThmBody a=application(get_thm(left)->f,pair),b=application(get_thm(right)->f,pair);
  Theorem first=real_polynomial_equal(state,a.x,b.x,2*count,atoms,normal);
  Theorem second=real_polynomial_equal(state,a.y,b.y,2*count,atoms,normal);
  return chain(chain(left,proof_congruence(pair,first,second)),proof_symm(right));
}
static Theorem mul_associative(void) {
  Symbol op=require_complex_mul(state),v[]={unary(boolean.P0,X),unary(boolean.P1,X),Y};
  Theorem left=expand_complex(op,term(op,v[0],v[1]),v[2]);
  Theorem right=expand_complex(op,v[0],term(op,v[1],v[2]));
  return eq_introduce(coordinate_polynomials(left,right,3,v));
}
static Theorem distributive(void) {
  Symbol mul=require_complex_mul(state),add=require_complex_add(state),v[]={unary(boolean.P0,X),unary(boolean.P1,X),Y};
  Theorem left=expand_complex(mul,v[0],term(add,v[1],v[2]));
  Theorem right=expand_complex(add,term(mul,v[0],v[1]),term(mul,v[0],v[2]));
  return eq_introduce(coordinate_polynomials(left,right,3,v));
}
static Theorem conjugate_mul(void) {
  Symbol conj=require_complex_conj(state),mul=require_complex_mul(state),v[]={X,Y};
  Theorem left=expand_complex(conj,term(mul,X,Y),term(mul,X,Y));
  Theorem right=expand_complex(mul,unary(conj,X),unary(conj,Y));
  return eq_introduce(coordinate_polynomials(left,right,2,v));
}
static Theorem norm_product(void) {
  coordinate_prepare();
  Symbol mul=require_complex_mul(state),conj=require_complex_conj(state),norm=require_complex_norm_squared(state),pair=require_complex_pair(state),v=unary(norm,X),to=require_to_real(state);
  Theorem def=opened(norm,X,X);ThmBody body=application(get_thm(def)->f,require_real_add(state));
  Theorem normalized=chain(proof_diagonal_congruence(to,def),real_operation_normalized(state,body.f,body.x,body.y));
  normalized=chain(normalized,proof_symm(def));
  Theorem encoded=chain(exact_truth(cpx_fact("cpx-pair-zero",v,v)),normalized);
  encoded=proof_symm(encoded);encoded=chain(encoded,proof_congruence(pair,def,proof_refl(boolean.False)));
  Symbol inputs[]={X};return eq_introduce(coordinate_polynomials(expand_complex(mul,X,unary(conj,X)),encoded,1,inputs));
}
static Theorem norm_mul(void) {
  coordinate_prepare();
  Symbol norm=require_complex_norm_squared(state),mul=require_complex_mul(state),rm=require_real_mul(state);
  Theorem left=opened(norm,term(mul,X,Y),term(mul,X,Y));left=chain(left,coordinate_expand(get_thm(left)->f));
  Theorem right=proof_congruence(rm,opened(norm,X,X),opened(norm,Y,Y));
  Symbol atoms[]={unary(require_complex_real_part(state),X),unary(require_complex_imag_part(state),X),unary(require_complex_real_part(state),Y),unary(require_complex_imag_part(state),Y)};
  Theorem normal[]={coordinate_normalized(false,X),coordinate_normalized(true,X),coordinate_normalized(false,Y),coordinate_normalized(true,Y)};
  Theorem same=real_polynomial_equal(state,get_thm(left)->f,get_thm(right)->f,4,atoms,normal);
  return eq_introduce(chain(chain(left,same),proof_symm(right)));
}

static Theorem norm_positive(void) {
  coordinate_prepare();
  Symbol norm=require_complex_norm_squared(state),pos=require_real_pos(state),mul=require_real_mul(state),add=require_real_add(state);
  Symbol a=unary(require_complex_real_part(state),X),b=unary(require_complex_imag_part(state),X),aa=term(mul,a,a),bb=term(mul,b,b);
  Theorem sums=proof_congruence(add,real_square_positive_part(state,a),real_square_positive_part(state,b));
  Theorem t=proof_diagonal_congruence(pos,opened(norm,X,X));
  t=chain(t,proof_diagonal_congruence(pos,proof_symm(sums)));
  t=chain(t,real_positive_sum_fixed(state,aa,bb));
  t=chain(t,sums);return eq_introduce(chain(t,proof_symm(opened(norm,X,X))));
}
static Theorem norm_zero(void) {
  coordinate_prepare();
  Symbol norm=require_complex_norm_squared(state),mul=require_real_mul(state),add=require_real_add(state),pair=require_complex_pair(state),to=require_to_cpx(state),re=require_complex_real_part(state),im=require_complex_imag_part(state),zero=boolean.False;
  Symbol a=unary(re,X),b=unary(im,X),aa=term(mul,a,a),bb=term(mul,b,b),v=unary(norm,X),tx=unary(to,X),g=eq_value(v,zero),h=eq_value(tx,zero);
  Theorem sum=logic_rewrite(logic_assume(g),proof_congruence(equality_axioms.Eq,opened(norm,X,X),proof_refl(zero)));
  Theorem law=real_sum_squares_zero_first(state,a,b);
  Theorem first=bool_implication_transitive(matched(sum,get_thm(law)->x),law);
  law=real_sum_squares_zero_first(state,b,a);
  Theorem swapped=logic_rewrite(sum,proof_congruence(equality_axioms.Eq,real_equation(state,"real-add-comm",aa,bb),proof_refl(zero)));
  Theorem second=bool_implication_transitive(matched(swapped,get_thm(law)->x),law);
  first=logic_rewrite(first,proof_congruence(equality_axioms.Eq,coordinate_normalized(false,X),proof_refl(zero)));
  second=logic_rewrite(second,proof_congruence(equality_axioms.Eq,coordinate_normalized(true,X),proof_refl(zero)));
  Theorem reconstruction=exact_truth(cpx_fact("cpx-pair-roundtrip",X,X));
  projection_normalized(re,X);projection_normalized(im,X);projection_zero(false);projection_zero(true);
  Symbol folded[]={pair,mul,add,re,im,to};FolFold folds[6];
  for(unsigned i=0;i<6;++i){proof_recipes_add_constructor(folded[i]);fol_fold_begin(folds+i,folded[i]);}
  Theorem forward=equal_chain(exact_under(g,proof_symm(reconstruction)),binary_equality(pair,first,second));
  Theorem pairzero=chain(exact_truth(cpx_fact("cpx-pair-zero",zero,zero)),real_zero_normalized());
  forward=equal_chain(forward,exact_under(g,pairzero));
  Theorem coords[2];Symbol ops[]={re,im};
  for(unsigned i=0;i<2;++i) {
    coords[i]=equal_chain(exact_under(h,proof_symm(projection_normalized(ops[i],X))),fol_object_congruence(logic_assume(h),unary(ops[i],context.Bvar0)));
    coords[i]=equal_chain(coords[i],exact_under(h,projection_zero(i)));
    coords[i]=binary_equality(mul,coords[i],coords[i]);
    coords[i]=equal_chain(coords[i],exact_under(h,real_equation(state,"real-mul-zero",zero,zero)));
  }
  Theorem backward=equal_chain(exact_under(h,opened(norm,X,X)),binary_equality(add,coords[0],coords[1]));
  Theorem sumzero=chain(real_equation(state,"real-add-zero",zero,zero),real_zero_normalized());
  backward=equal_chain(backward,exact_under(h,sumzero));
  Theorem result=eq_introduce(bool_implies_antisymm(matched(forward,h),matched(backward,g)));
  for(int i=5;i>=0;--i)fol_fold_end(folds+i);
  return result;
}
