/* Statements only: no axioms or proofs. V0,V1,Y pack three objects. */
#define LAW(name,setup,expression) \
static Symbol challenge_##name(DefinitionState *s) { \
  definition_require_universe(s);Operations o=operations(s);(void)o; \
  setup return E(expression); \
}
LAW(cpx_pair_valid,
  Symbol pair=require_complex_pair(s);Symbol p=require_complex(s);
  ,U(p,A(pair,R(X),R(Y))))
LAW(cpx_pair_real,
  Symbol pair=require_complex_pair(s);Symbol re=require_complex_real_part(s);Symbol t=require_to_real(s);
  ,EQ(U(re,A(pair,R(X),R(Y))),U(t,R(X))))
LAW(cpx_pair_imag,
  Symbol pair=require_complex_pair(s);Symbol im=require_complex_imag_part(s);Symbol t=require_to_real(s);
  ,EQ(U(im,A(pair,R(X),R(Y))),U(t,R(Y))))
LAW(cpx_pair_zero,
  Symbol pair=require_complex_pair(s);Symbol t=require_to_real(s);
  ,EQ(A(pair,R(X),ZERO),U(t,R(X))))
LAW(cpx_pair_roundtrip,
  Symbol pair=require_complex_pair(s);Symbol re=require_complex_real_part(s);Symbol im=require_complex_imag_part(s);Symbol t=require_to_cpx(s);
  ,EQ(A(pair,U(re,R(X)),U(im,R(X))),U(t,R(X))))
LAW(cpx_pair_injective,
  Symbol pair=require_complex_pair(s);Symbol t=require_to_real(s);
  ,EQ(EQ(A(pair,V0,V1),A(pair,P0(R(Y)),P1(R(Y)))),AND(EQ(U(t,V0),U(t,P0(R(Y)))),EQ(U(t,V1),U(t,P1(R(Y)))))))
LAW(cpx_real,
  Symbol t=require_to_real(s);Symbol p=require_complex(s);
  ,U(p,U(t,R(X))))
LAW(cpx_real_valid,
  Symbol op=require_complex_real_part(s);Symbol p=require_real(s);
  ,U(p,U(op,R(X))))
LAW(cpx_imag_valid,
  Symbol op=require_complex_imag_part(s);Symbol p=require_real(s);
  ,U(p,U(op,R(X))))
LAW(cpx_set_membership,
  Symbol set=require_complex_set(s);Symbol p=require_complex(s);
  ,EQ(IN(R(X),R(set)),U(p,R(X))))
LAW(cpx_normalize,
  Symbol p=require_complex(s);Symbol t=require_to_cpx(s);
  ,IMP(U(p,R(X)),EQ(U(t,R(X)),R(X))))
LAW(cpx_normalize_valid,
  Symbol p=require_complex(s);Symbol t=require_to_cpx(s);
  ,U(p,U(t,R(X))))
LAW(cpx_normalize_idempotent,
  Symbol t=require_to_cpx(s);
  ,EQ(U(t,U(t,R(X))),U(t,R(X))))
LAW(cpx_add_valid,
  Symbol op=require_complex_add(s);Symbol p=require_complex(s);
  ,U(p,A(op,R(X),R(Y))))
LAW(cpx_add_real,
  Symbol op=require_complex_add(s);Symbol old=require_real_add(s);Symbol t=require_to_real(s);
  ,EQ(A(op,U(t,R(X)),U(t,R(Y))),A(old,R(X),R(Y))))
LAW(cpx_sub_valid,
  Symbol op=require_complex_sub(s);Symbol p=require_complex(s);
  ,U(p,A(op,R(X),R(Y))))
LAW(cpx_sub_real,
  Symbol op=require_complex_sub(s);Symbol old=require_real_sub(s);Symbol t=require_to_real(s);
  ,EQ(A(op,U(t,R(X)),U(t,R(Y))),A(old,R(X),R(Y))))
LAW(cpx_mul_valid,
  Symbol op=require_complex_mul(s);Symbol p=require_complex(s);
  ,U(p,A(op,R(X),R(Y))))
LAW(cpx_mul_real,
  Symbol op=require_complex_mul(s);Symbol old=require_real_mul(s);Symbol t=require_to_real(s);
  ,EQ(A(op,U(t,R(X)),U(t,R(Y))),A(old,R(X),R(Y))))
LAW(cpx_div_valid,
  Symbol op=require_complex_div(s);Symbol p=require_complex(s);
  ,U(p,A(op,R(X),R(Y))))
LAW(cpx_div_real,
  Symbol op=require_complex_div(s);Symbol old=require_real_div(s);Symbol t=require_to_real(s);
  ,EQ(A(op,U(t,R(X)),U(t,R(Y))),A(old,R(X),R(Y))))
LAW(cpx_neg_valid,
  Symbol op=require_complex_neg(s);Symbol p=require_complex(s);
  ,U(p,U(op,R(X))))
LAW(cpx_neg_real,
  Symbol op=require_complex_neg(s);Symbol old=require_real_neg(s);Symbol t=require_to_real(s);
  ,EQ(U(op,U(t,R(X))),U(old,R(X))))
LAW(cpx_inv_valid,
  Symbol op=require_complex_inv(s);Symbol p=require_complex(s);
  ,U(p,U(op,R(X))))
LAW(cpx_inv_real,
  Symbol op=require_complex_inv(s);Symbol old=require_real_inv(s);Symbol t=require_to_real(s);
  ,EQ(U(op,U(t,R(X))),U(old,R(X))))
LAW(cpx_add_comm,
  Symbol op=require_complex_add(s);
  ,EQ(A(op,R(X),R(Y)),A(op,R(Y),R(X))))
LAW(cpx_add_assoc,
  Symbol op=require_complex_add(s);
  ,EQ(A(op,A(op,V0,V1),R(Y)),A(op,V0,A(op,V1,R(Y)))))
LAW(cpx_mul_comm,
  Symbol op=require_complex_mul(s);
  ,EQ(A(op,R(X),R(Y)),A(op,R(Y),R(X))))
LAW(cpx_mul_assoc,
  Symbol op=require_complex_mul(s);
  ,EQ(A(op,A(op,V0,V1),R(Y)),A(op,V0,A(op,V1,R(Y)))))
LAW(cpx_add_zero,
  Symbol op=require_complex_add(s);Symbol t=require_to_cpx(s);
  ,EQ(A(op,R(X),ZERO),U(t,R(X))))
LAW(cpx_add_inverse,
  Symbol op=require_complex_add(s);Symbol neg=require_complex_neg(s);
  ,EQ(A(op,R(X),U(neg,R(X))),ZERO))
LAW(cpx_mul_one,
  Symbol op=require_complex_mul(s);Symbol t=require_to_cpx(s);
  ,EQ(A(op,R(X),ONE),U(t,R(X))))
LAW(cpx_mul_zero,
  Symbol op=require_complex_mul(s);
  ,EQ(A(op,R(X),ZERO),ZERO))
LAW(cpx_distributive,
  Symbol mul=require_complex_mul(s);Symbol add=require_complex_add(s);
  ,EQ(A(mul,V0,A(add,V1,R(Y))),A(add,A(mul,V0,V1),A(mul,V0,R(Y)))))
LAW(cpx_inverse_zero,
  Symbol inv=require_complex_inv(s);
  ,EQ(U(inv,ZERO),ZERO))
LAW(cpx_mul_inverse,
  Symbol inv=require_complex_inv(s);Symbol mul=require_complex_mul(s);Symbol t=require_to_cpx(s);
  ,EQ(A(mul,R(X),U(inv,R(X))),ITE(EQ(U(t,R(X)),ZERO),ZERO,ONE)))
LAW(cpx_inverse_involution,
  Symbol inv=require_complex_inv(s);Symbol t=require_to_cpx(s);
  ,EQ(U(inv,U(inv,R(X))),U(t,R(X))))
LAW(cpx_i_square,
  Symbol i=require_imaginary_unit(s);Symbol mul=require_complex_mul(s);Symbol neg=require_real_neg(s);
  ,EQ(A(mul,R(i),R(i)),U(neg,ONE)))
LAW(cpx_conjugate_involution,
  Symbol conj=require_complex_conj(s);Symbol t=require_to_cpx(s);
  ,EQ(U(conj,U(conj,R(X))),U(t,R(X))))
LAW(cpx_conjugate_add,
  Symbol conj=require_complex_conj(s);Symbol op=require_complex_add(s);
  ,EQ(U(conj,A(op,R(X),R(Y))),A(op,U(conj,R(X)),U(conj,R(Y)))))
LAW(cpx_conjugate_mul,
  Symbol conj=require_complex_conj(s);Symbol op=require_complex_mul(s);
  ,EQ(U(conj,A(op,R(X),R(Y))),A(op,U(conj,R(X)),U(conj,R(Y)))))
LAW(cpx_norm_product,
  Symbol norm=require_complex_norm_squared(s);Symbol conj=require_complex_conj(s);Symbol mul=require_complex_mul(s);
  ,EQ(A(mul,R(X),U(conj,R(X))),U(norm,R(X))))
LAW(cpx_norm_positive,
  Symbol norm=require_complex_norm_squared(s);Symbol pos=require_real_pos(s);
  ,EQ(U(pos,U(norm,R(X))),U(norm,R(X))))
LAW(cpx_norm_zero,
  Symbol norm=require_complex_norm_squared(s);Symbol t=require_to_cpx(s);
  ,EQ(EQ(U(norm,R(X)),ZERO),EQ(U(t,R(X)),ZERO)))
LAW(cpx_norm_mul,
  Symbol norm=require_complex_norm_squared(s);Symbol mul=require_complex_mul(s);Symbol rm=require_real_mul(s);
  ,EQ(U(norm,A(mul,R(X),R(Y))),A(rm,U(norm,R(X)),U(norm,R(Y)))))
LAW(cpx_real_projection,
  Symbol re=require_complex_real_part(s);Symbol t=require_to_real(s);
  ,EQ(U(re,U(t,R(X))),U(t,R(X))))
LAW(cpx_real_imag_zero,
  Symbol im=require_complex_imag_part(s);Symbol t=require_to_real(s);
  ,EQ(U(im,U(t,R(X))),ZERO))
LAW(cpx_set_in_universe,
  Symbol set=require_complex_set(s);Symbol u=definition_universe_one(s);
  ,IN(R(set),R(u)))
static const DefinitionChallenge challenges[]={
  {"cpx-set-in-universe","The carrier belongs to univ(1), requiring at least two universes",{"challenge.complex.cpx-set-in-universe.v2",NULL,0,0,challenge_cpx_set_in_universe,NULL}},
  {"cpx-pair-valid","The pair builder always returns a complex",{"challenge.complex.cpx-pair-valid.v1",NULL,2,0,challenge_cpx_pair_valid,NULL}},
  {"cpx-pair-real","Real projection of the pair builder",{"challenge.complex.cpx-pair-real.v1",NULL,2,0,challenge_cpx_pair_real,NULL}},
  {"cpx-pair-imag","Imaginary projection of the pair builder",{"challenge.complex.cpx-pair-imag.v1",NULL,2,0,challenge_cpx_pair_imag,NULL}},
  {"cpx-pair-zero","Zero imaginary coordinate preserves the real",{"challenge.complex.cpx-pair-zero.v1",NULL,2,0,challenge_cpx_pair_zero,NULL}},
  {"cpx-pair-roundtrip","Rebuilding the projections normalizes",{"challenge.complex.cpx-pair-roundtrip.v1",NULL,2,0,challenge_cpx_pair_roundtrip,NULL}},
  {"cpx-pair-injective","Normalized coordinates uniquely determine a complex",{"challenge.complex.cpx-pair-injective.v1",NULL,2,0,challenge_cpx_pair_injective,NULL}},
  {"cpx-real","Normalized reals are complex",{"challenge.complex.cpx-real.v1",NULL,2,0,challenge_cpx_real,NULL}},
  {"cpx-real-valid","Projection returns a real",{"challenge.complex.cpx-real-valid.v1",NULL,2,0,challenge_cpx_real_valid,NULL}},
  {"cpx-imag-valid","Projection returns a real",{"challenge.complex.cpx-imag-valid.v1",NULL,2,0,challenge_cpx_imag_valid,NULL}},
  {"cpx-set-membership","Membership characterizes complex numbers",{"challenge.complex.cpx-set-membership.v1",NULL,2,0,challenge_cpx_set_membership,NULL}},
  {"cpx-normalize","Normalization fixes valid numbers",{"challenge.complex.cpx-normalize.v1",NULL,2,0,challenge_cpx_normalize,NULL}},
  {"cpx-normalize-valid","Normalization always returns a valid number",{"challenge.complex.cpx-normalize-valid.v1",NULL,2,0,challenge_cpx_normalize_valid,NULL}},
  {"cpx-normalize-idempotent","Normalization is idempotent",{"challenge.complex.cpx-normalize-idempotent.v1",NULL,2,0,challenge_cpx_normalize_idempotent,NULL}},
  {"cpx-add-valid","Arithmetic closure",{"challenge.complex.cpx-add-valid.v1",NULL,2,0,challenge_cpx_add_valid,NULL}},
  {"cpx-add-real","Compatibility with real arithmetic",{"challenge.complex.cpx-add-real.v1",NULL,2,0,challenge_cpx_add_real,NULL}},
  {"cpx-sub-valid","Arithmetic closure",{"challenge.complex.cpx-sub-valid.v1",NULL,2,0,challenge_cpx_sub_valid,NULL}},
  {"cpx-sub-real","Compatibility with real arithmetic",{"challenge.complex.cpx-sub-real.v1",NULL,2,0,challenge_cpx_sub_real,NULL}},
  {"cpx-mul-valid","Arithmetic closure",{"challenge.complex.cpx-mul-valid.v1",NULL,2,0,challenge_cpx_mul_valid,NULL}},
  {"cpx-mul-real","Compatibility with real arithmetic",{"challenge.complex.cpx-mul-real.v1",NULL,2,0,challenge_cpx_mul_real,NULL}},
  {"cpx-div-valid","Arithmetic closure",{"challenge.complex.cpx-div-valid.v1",NULL,2,0,challenge_cpx_div_valid,NULL}},
  {"cpx-div-real","Compatibility with real arithmetic",{"challenge.complex.cpx-div-real.v1",NULL,2,0,challenge_cpx_div_real,NULL}},
  {"cpx-neg-valid","Arithmetic closure",{"challenge.complex.cpx-neg-valid.v1",NULL,2,0,challenge_cpx_neg_valid,NULL}},
  {"cpx-neg-real","Compatibility with real arithmetic",{"challenge.complex.cpx-neg-real.v1",NULL,2,0,challenge_cpx_neg_real,NULL}},
  {"cpx-inv-valid","Arithmetic closure",{"challenge.complex.cpx-inv-valid.v1",NULL,2,0,challenge_cpx_inv_valid,NULL}},
  {"cpx-inv-real","Compatibility with real arithmetic",{"challenge.complex.cpx-inv-real.v1",NULL,2,0,challenge_cpx_inv_real,NULL}},
  {"cpx-add-comm","Commutativity",{"challenge.complex.cpx-add-comm.v1",NULL,2,0,challenge_cpx_add_comm,NULL}},
  {"cpx-add-assoc","Associativity",{"challenge.complex.cpx-add-assoc.v1",NULL,2,0,challenge_cpx_add_assoc,NULL}},
  {"cpx-mul-comm","Commutativity",{"challenge.complex.cpx-mul-comm.v1",NULL,2,0,challenge_cpx_mul_comm,NULL}},
  {"cpx-mul-assoc","Associativity",{"challenge.complex.cpx-mul-assoc.v1",NULL,2,0,challenge_cpx_mul_assoc,NULL}},
  {"cpx-add-zero","Additive identity",{"challenge.complex.cpx-add-zero.v1",NULL,2,0,challenge_cpx_add_zero,NULL}},
  {"cpx-add-inverse","Additive inverse",{"challenge.complex.cpx-add-inverse.v1",NULL,2,0,challenge_cpx_add_inverse,NULL}},
  {"cpx-mul-one","Multiplicative identity",{"challenge.complex.cpx-mul-one.v1",NULL,2,0,challenge_cpx_mul_one,NULL}},
  {"cpx-mul-zero","Multiplication by zero",{"challenge.complex.cpx-mul-zero.v1",NULL,2,0,challenge_cpx_mul_zero,NULL}},
  {"cpx-distributive","Multiplication distributes over addition",{"challenge.complex.cpx-distributive.v1",NULL,2,0,challenge_cpx_distributive,NULL}},
  {"cpx-inverse-zero","Zero reciprocal is zero",{"challenge.complex.cpx-inverse-zero.v1",NULL,2,0,challenge_cpx_inverse_zero,NULL}},
  {"cpx-mul-inverse","Totalized inverse law",{"challenge.complex.cpx-mul-inverse.v1",NULL,2,0,challenge_cpx_mul_inverse,NULL}},
  {"cpx-inverse-involution","Reciprocal twice normalizes",{"challenge.complex.cpx-inverse-involution.v1",NULL,2,0,challenge_cpx_inverse_involution,NULL}},
  {"cpx-i-square","The imaginary unit squares to minus one",{"challenge.complex.cpx-i-square.v1",NULL,2,0,challenge_cpx_i_square,NULL}},
  {"cpx-conjugate-involution","Conjugating twice normalizes",{"challenge.complex.cpx-conjugate-involution.v1",NULL,2,0,challenge_cpx_conjugate_involution,NULL}},
  {"cpx-conjugate-add","Conjugation preserves add",{"challenge.complex.cpx-conjugate-add.v1",NULL,2,0,challenge_cpx_conjugate_add,NULL}},
  {"cpx-conjugate-mul","Conjugation preserves mul",{"challenge.complex.cpx-conjugate-mul.v1",NULL,2,0,challenge_cpx_conjugate_mul,NULL}},
  {"cpx-norm-product","Conjugate product equals squared norm",{"challenge.complex.cpx-norm-product.v1",NULL,2,0,challenge_cpx_norm_product,NULL}},
  {"cpx-norm-positive","Squared norm is nonnegative",{"challenge.complex.cpx-norm-positive.v1",NULL,2,0,challenge_cpx_norm_positive,NULL}},
  {"cpx-norm-zero","Squared norm vanishes exactly at normalized zero",{"challenge.complex.cpx-norm-zero.v1",NULL,2,0,challenge_cpx_norm_zero,NULL}},
  {"cpx-norm-mul","Squared norm is multiplicative",{"challenge.complex.cpx-norm-mul.v1",NULL,2,0,challenge_cpx_norm_mul,NULL}},
  {"cpx-real-projection","Real projection fixes normalized reals",{"challenge.complex.cpx-real-projection.v1",NULL,2,0,challenge_cpx_real_projection,NULL}},
  {"cpx-real-imag-zero","Reals have zero imaginary part",{"challenge.complex.cpx-real-imag-zero.v1",NULL,2,0,challenge_cpx_real_imag_zero,NULL}},
};
const DefinitionChallenge *complex_challenges(size_t *count) { *count=sizeof(challenges)/sizeof(*challenges);return challenges; }
const DefinitionChallenge *complex_challenge(const char *name) {
  size_t count;const DefinitionChallenge *list=complex_challenges(&count);
  for(size_t i=0;i<count;++i)if(!strcmp(name,list[i].name))return list+i;
  return NULL;
}
