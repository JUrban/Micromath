/* Statements only: no axioms or proofs. V0,V1,Y pack three objects. */
#define LAW(name,setup,expression) \
static Symbol challenge_##name(DefinitionState *s) { \
  definition_require_universe(s);Operations o=operations(s);(void)o; \
  setup return E(expression); \
}
LAW(cut_positive_mul_inverse,
  Symbol valid=require_dedekind_cut(s);Symbol mul=require_real_product_lower_set(s);Symbol inv=require_real_inverse_lower_set(s);Symbol rc=require_rational_cut(s);
  ,IMP(AND(U(valid,R(X)),NOT(SUBSET(R(X),U(rc,ZERO)))),EQ(A(mul,R(X),U(inv,R(X))),U(rc,ONE))))
LAW(cut_inverse_product_upper,
  Symbol valid=require_dedekind_cut(s);Symbol mul=require_real_product_lower_set(s);Symbol inv=require_real_inverse_lower_set(s);Symbol rc=require_rational_cut(s);
  ,IMP(U(valid,R(X)),SUBSET(A(mul,R(X),U(inv,R(X))),U(rc,ONE))))
LAW(real_mul_neg,
  Symbol mul=require_real_mul(s);Symbol neg=require_real_neg(s);
  ,EQ(A(mul,U(neg,R(X)),R(Y)),U(neg,A(mul,R(X),R(Y)))))
LAW(real_neg_add,
  Symbol add=require_real_add(s);Symbol neg=require_real_neg(s);
  ,EQ(U(neg,A(add,R(X),R(Y))),A(add,U(neg,R(X)),U(neg,R(Y)))))
LAW(real_positive_mul_assoc,
  Symbol op=require_real_positive_mul(s);
  ,EQ(A(op,A(op,V0,V1),R(Y)),A(op,V0,A(op,V1,R(Y)))))
LAW(real_positive_distributive,
  Symbol pos=require_real_pos(s);Symbol mul=require_real_positive_mul(s);Symbol add=require_real_add(s);
  ,EQ(A(mul,R(Y),A(add,U(pos,V0),U(pos,V1))),A(add,A(mul,R(Y),V0),A(mul,R(Y),V1))))
LAW(cut_nonnegative_distributive,
  Symbol valid=require_dedekind_cut(s);Symbol rc=require_rational_cut(s);Symbol mul=require_real_product_lower_set(s);Symbol add=require_real_sum_lower_set(s);
  const DefinitionExpr *c0=U(rc,ZERO);
  ,IMP(AND(AND(U(valid,V0),AND(U(valid,V1),U(valid,R(Y)))),AND(SUBSET(c0,V0),AND(SUBSET(c0,V1),SUBSET(c0,R(Y))))),
    EQ(A(mul,R(Y),A(add,V0,V1)),A(add,A(mul,R(Y),V0),A(mul,R(Y),V1)))))
LAW(cut_positive_distributive,
  Symbol valid=require_dedekind_cut(s);Symbol rc=require_rational_cut(s);Symbol mul=require_real_product_lower_set(s);Symbol add=require_real_sum_lower_set(s);
  const DefinitionExpr *c0=U(rc,ZERO);
  ,IMP(AND(AND(U(valid,V0),AND(U(valid,V1),U(valid,R(Y)))),AND(NOT(SUBSET(V0,c0)),AND(NOT(SUBSET(V1,c0)),NOT(SUBSET(R(Y),c0))))),
    EQ(A(mul,R(Y),A(add,V0,V1)),A(add,A(mul,R(Y),V0),A(mul,R(Y),V1)))))
LAW(cut_max_member,
  Symbol valid=require_dedekind_cut(s);Symbol max=require_rational_max(s);Symbol le=require_rational_le(s);
  ,IMP(AND(U(valid,V0),AND(IN(V1,V0),IN(R(Y),V0))),
    AND(IN(A(max,V1,R(Y)),V0),AND(A(le,V1,A(max,V1,R(Y))),A(le,R(Y),A(max,V1,R(Y)))))))
LAW(cut_add_member,
  Symbol op=require_real_sum_lower_set(s);Symbol valid=require_dedekind_cut(s);Symbol add=require_rational_add(s);
  ,IMP(AND(U(valid,V0),AND(IN(P0(R(Y)),V0),IN(P1(R(Y)),V1))),
    IN(A(add,P0(R(Y)),P1(R(Y))),A(op,V0,V1))))
LAW(cut_positive_mul_member,
  Symbol op=require_real_product_lower_set(s);Symbol valid=require_dedekind_cut(s);Symbol less=require_rational_less(s);Symbol mul=require_rational_mul(s);
  ,IMP(AND(U(valid,V0),AND(AND(IN(P0(R(Y)),V0),IN(P1(R(Y)),V1)),
    AND(A(less,ZERO,P0(R(Y))),A(less,ZERO,P1(R(Y)))))),
    IN(A(mul,P0(R(Y)),P1(R(Y))),A(op,V0,V1))))
LAW(cut_step_boundary,
  Symbol valid=require_dedekind_cut(s);Symbol less=require_rational_less(s);Symbol add=require_rational_add(s);
  ,IMP(AND(U(valid,R(X)),A(less,ZERO,R(Y))),
    EX(AND(IN(B,L(R(X))),NOT(IN(A(add,B,L(R(Y))),L(R(X))))))))
LAW(set_tag_outside,
  Symbol k=require_kuratowski_pair(s);
  ,NOT(IN(A(k,R(X),R(Y)),R(X))))
LAW(natural_set_membership,
  Symbol set=require_natural_set(s);Symbol p=require_natural(s);
  ,EQ(IN(R(X),R(set)),U(p,R(X))))
LAW(integer_set_membership,
  Symbol set=require_integer_set(s);Symbol p=require_integer(s);
  ,EQ(IN(R(X),R(set)),U(p,R(X))))
LAW(rational_set_membership,
  Symbol set=require_rational_set(s);Symbol p=require_rational(s);
  ,EQ(IN(R(X),R(set)),U(p,R(X))))
LAW(rational_cut_membership,
  Symbol c=require_rational_cut(s);Symbol p=require_rational(s);Symbol less=require_rational_less(s);
  ,EQ(IN(R(X),U(c,R(Y))),AND(U(p,R(X)),A(less,R(X),R(Y)))))
LAW(rational_cut_order,
  Symbol c=require_rational_cut(s);Symbol le=require_rational_le(s);
  ,EQ(SUBSET(U(c,R(X)),U(c,R(Y))),A(le,R(X),R(Y))))
LAW(rational_cut_valid,
  Symbol c=require_rational_cut(s);Symbol p=require_dedekind_cut(s);
  ,U(p,U(c,R(X))))
LAW(rational_cut_injective,
  Symbol c=require_rational_cut(s);Symbol t=require_to_rat(s);
  ,EQ(EQ(U(c,R(X)),U(c,R(Y))),EQ(U(t,R(X)),U(t,R(Y)))))
LAW(dedekind_cuts_membership,
  Symbol set=require_dedekind_cuts(s);Symbol p=require_dedekind_cut(s);
  ,EQ(IN(R(X),R(set)),U(p,R(X))))
LAW(real_encode_rational,
  Symbol c=require_rational_cut(s);Symbol e=require_real_encode(s);Symbol t=require_to_rat(s);
  ,EQ(U(e,U(c,R(X))),U(t,R(X))))
LAW(real_encode_valid,
  Symbol e=require_real_encode(s);Symbol p=require_real(s);
  ,U(p,U(e,R(X))))
LAW(real_cut_valid,
  Symbol c=require_real_cut(s);Symbol p=require_dedekind_cut(s);
  ,U(p,U(c,R(X))))
LAW(real_cut_encode,
  Symbol c=require_real_cut(s);Symbol e=require_real_encode(s);Symbol p=require_dedekind_cut(s);
  ,IMP(U(p,R(X)),EQ(U(c,U(e,R(X))),R(X))))
LAW(real_encode_cut,
  Symbol c=require_real_cut(s);Symbol e=require_real_encode(s);Symbol t=require_to_real(s);
  ,EQ(U(e,U(c,R(X))),U(t,R(X))))
LAW(real_cut_injective,
  Symbol c=require_real_cut(s);Symbol t=require_to_real(s);
  ,EQ(EQ(U(c,R(X)),U(c,R(Y))),EQ(U(t,R(X)),U(t,R(Y)))))
LAW(real_set_membership,
  Symbol set=require_real_set(s);Symbol p=require_real(s);
  ,EQ(IN(R(X),R(set)),U(p,R(X))))
LAW(real_rational,
  Symbol t=require_to_rat(s);Symbol p=require_real(s);
  ,U(p,U(t,R(X))))
LAW(cut_add_valid,
  Symbol op=require_real_sum_lower_set(s);Symbol p=require_dedekind_cut(s);
  ,IMP(AND(U(p,R(X)),U(p,R(Y))),U(p,A(op,R(X),R(Y)))))
LAW(cut_neg_valid,
  Symbol op=require_real_neg_lower_set(s);Symbol p=require_dedekind_cut(s);
  ,IMP(U(p,R(X)),U(p,U(op,R(X)))))
LAW(cut_positive_mul_valid,
  Symbol op=require_real_product_lower_set(s);Symbol p=require_dedekind_cut(s);Symbol z=require_rational_cut(s);
  ,IMP(AND(AND(U(p,R(X)),U(p,R(Y))),AND(SUBSET(U(z,ZERO),R(X)),SUBSET(U(z,ZERO),R(Y)))),U(p,A(op,R(X),R(Y)))))
LAW(cut_positive_inv_valid,
  Symbol op=require_real_inverse_lower_set(s);Symbol p=require_dedekind_cut(s);Symbol z=require_rational_cut(s);
  ,IMP(AND(U(p,R(X)),AND(SUBSET(U(z,ZERO),R(X)),NOT(EQ(U(z,ZERO),R(X))))),U(p,U(op,R(X)))))
LAW(real_normalize,
  Symbol p=require_real(s);Symbol t=require_to_real(s);
  ,IMP(U(p,R(X)),EQ(U(t,R(X)),R(X))))
LAW(real_normalize_valid,
  Symbol p=require_real(s);Symbol t=require_to_real(s);
  ,U(p,U(t,R(X))))
LAW(real_normalize_idempotent,
  Symbol t=require_to_real(s);
  ,EQ(U(t,U(t,R(X))),U(t,R(X))))
LAW(real_add_valid,
  Symbol op=require_real_add(s);Symbol p=require_real(s);
  ,U(p,A(op,R(X),R(Y))))
LAW(real_add_rational,
  Symbol op=require_real_add(s);Symbol old=require_rational_add(s);Symbol t=require_to_rat(s);
  ,EQ(A(op,U(t,R(X)),U(t,R(Y))),A(old,R(X),R(Y))))
LAW(real_sub_valid,
  Symbol op=require_real_sub(s);Symbol p=require_real(s);
  ,U(p,A(op,R(X),R(Y))))
LAW(real_sub_rational,
  Symbol op=require_real_sub(s);Symbol old=require_rational_sub(s);Symbol t=require_to_rat(s);
  ,EQ(A(op,U(t,R(X)),U(t,R(Y))),A(old,R(X),R(Y))))
LAW(real_mul_valid,
  Symbol op=require_real_mul(s);Symbol p=require_real(s);
  ,U(p,A(op,R(X),R(Y))))
LAW(real_mul_rational,
  Symbol op=require_real_mul(s);Symbol old=require_rational_mul(s);Symbol t=require_to_rat(s);
  ,EQ(A(op,U(t,R(X)),U(t,R(Y))),A(old,R(X),R(Y))))
LAW(real_div_valid,
  Symbol op=require_real_div(s);Symbol p=require_real(s);
  ,U(p,A(op,R(X),R(Y))))
LAW(real_div_rational,
  Symbol op=require_real_div(s);Symbol old=require_rational_div(s);Symbol t=require_to_rat(s);
  ,EQ(A(op,U(t,R(X)),U(t,R(Y))),A(old,R(X),R(Y))))
LAW(real_neg_valid,
  Symbol op=require_real_neg(s);Symbol p=require_real(s);
  ,U(p,U(op,R(X))))
LAW(real_neg_rational,
  Symbol op=require_real_neg(s);Symbol old=require_rational_neg(s);Symbol t=require_to_rat(s);
  ,EQ(U(op,U(t,R(X))),U(old,R(X))))
LAW(real_inv_valid,
  Symbol op=require_real_inv(s);Symbol p=require_real(s);
  ,U(p,U(op,R(X))))
LAW(real_inv_rational,
  Symbol op=require_real_inv(s);Symbol old=require_rational_inv(s);Symbol t=require_to_rat(s);
  ,EQ(U(op,U(t,R(X))),U(old,R(X))))
LAW(real_add_comm,
  Symbol op=require_real_add(s);
  ,EQ(A(op,R(X),R(Y)),A(op,R(Y),R(X))))
LAW(real_add_assoc,
  Symbol op=require_real_add(s);
  ,EQ(A(op,A(op,V0,V1),R(Y)),A(op,V0,A(op,V1,R(Y)))))
LAW(real_mul_comm,
  Symbol op=require_real_mul(s);
  ,EQ(A(op,R(X),R(Y)),A(op,R(Y),R(X))))
LAW(real_mul_assoc,
  Symbol op=require_real_mul(s);
  ,EQ(A(op,A(op,V0,V1),R(Y)),A(op,V0,A(op,V1,R(Y)))))
LAW(real_add_zero,
  Symbol op=require_real_add(s);Symbol t=require_to_real(s);
  ,EQ(A(op,R(X),ZERO),U(t,R(X))))
LAW(real_add_inverse,
  Symbol op=require_real_add(s);Symbol neg=require_real_neg(s);
  ,EQ(A(op,R(X),U(neg,R(X))),ZERO))
LAW(real_mul_one,
  Symbol op=require_real_mul(s);Symbol t=require_to_real(s);
  ,EQ(A(op,R(X),ONE),U(t,R(X))))
LAW(real_mul_zero,
  Symbol op=require_real_mul(s);
  ,EQ(A(op,R(X),ZERO),ZERO))
LAW(real_distributive,
  Symbol mul=require_real_mul(s);Symbol add=require_real_add(s);
  ,EQ(A(mul,V0,A(add,V1,R(Y))),A(add,A(mul,V0,V1),A(mul,V0,R(Y)))))
LAW(cut_positive_inv_positive,
  Symbol valid=require_dedekind_cut(s);Symbol op=require_real_inverse_lower_set(s);Symbol less=require_rational_less(s);Symbol rc=require_rational_cut(s);
  ,IMP(AND(U(valid,R(X)),AND(IN(R(Y),R(X)),A(less,ZERO,R(Y)))),NOT(SUBSET(U(op,R(X)),U(rc,ZERO)))))
LAW(cut_positive_inv_involution,
  Symbol valid=require_dedekind_cut(s);Symbol op=require_real_inverse_lower_set(s);Symbol less=require_rational_less(s);
  ,IMP(AND(U(valid,R(X)),AND(IN(R(Y),R(X)),A(less,ZERO,R(Y)))),EQ(U(op,U(op,R(X))),R(X))))
LAW(real_inverse_positive,
  Symbol inv=require_real_inv(s);Symbol less=require_real_less(s);
  ,IMP(A(less,ZERO,R(X)),A(less,ZERO,U(inv,R(X)))))
LAW(real_inverse_zero,
  Symbol inv=require_real_inv(s);
  ,EQ(U(inv,ZERO),ZERO))
LAW(real_mul_inverse,
  Symbol inv=require_real_inv(s);Symbol mul=require_real_mul(s);Symbol t=require_to_real(s);
  ,EQ(A(mul,R(X),U(inv,R(X))),ITE(EQ(U(t,R(X)),ZERO),ZERO,ONE)))
LAW(real_inverse_involution,
  Symbol inv=require_real_inv(s);Symbol t=require_to_real(s);
  ,EQ(U(inv,U(inv,R(X))),U(t,R(X))))
LAW(real_min_valid,
  Symbol op=require_real_min(s);Symbol p=require_real(s);
  ,U(p,A(op,R(X),R(Y))))
LAW(real_min_rational,
  Symbol op=require_real_min(s);Symbol old=require_rational_min(s);Symbol t=require_to_rat(s);
  ,EQ(A(op,U(t,R(X)),U(t,R(Y))),A(old,R(X),R(Y))))
LAW(real_max_valid,
  Symbol op=require_real_max(s);Symbol p=require_real(s);
  ,U(p,A(op,R(X),R(Y))))
LAW(real_max_rational,
  Symbol op=require_real_max(s);Symbol old=require_rational_max(s);Symbol t=require_to_rat(s);
  ,EQ(A(op,U(t,R(X)),U(t,R(Y))),A(old,R(X),R(Y))))
LAW(real_pos_valid,
  Symbol op=require_real_pos(s);Symbol p=require_real(s);
  ,U(p,U(op,R(X))))
LAW(real_pos_rational,
  Symbol op=require_real_pos(s);Symbol old=require_rational_pos(s);Symbol t=require_to_rat(s);
  ,EQ(U(op,U(t,R(X))),U(old,R(X))))
LAW(cut_intersection_valid,
  Symbol valid=require_dedekind_cut(s);Symbol op=require_intersection(s);
  ,IMP(AND(U(valid,R(X)),U(valid,R(Y))),U(valid,A(op,R(X),R(Y)))))
LAW(cut_union_valid,
  Symbol valid=require_dedekind_cut(s);Symbol op=definition_symbol(s,"set.Union2");
  ,IMP(AND(U(valid,R(X)),U(valid,R(Y))),U(valid,A(op,R(X),R(Y)))))
LAW(dedekind_cut_linear,
  Symbol valid=require_dedekind_cut(s);
  ,IMP(AND(U(valid,R(X)),U(valid,R(Y))),OR(SUBSET(R(X),R(Y)),SUBSET(R(Y),R(X)))))
LAW(real_le_linear,
  Symbol le=require_real_le(s);
  ,OR(A(le,R(X),R(Y)),A(le,R(Y),R(X))))
LAW(real_le_antisymmetric,
  Symbol le=require_real_le(s);Symbol t=require_to_real(s);
  ,EQ(AND(A(le,R(X),R(Y)),A(le,R(Y),R(X))),EQ(U(t,R(X)),U(t,R(Y)))))
LAW(real_le_cut,
  Symbol le=require_real_le(s);Symbol cut=require_real_cut(s);
  ,EQ(A(le,R(X),R(Y)),SUBSET(U(cut,R(X)),U(cut,R(Y)))))
LAW(real_le_transitive,
  Symbol le=require_real_le(s);
  ,IMP(AND(A(le,V0,V1),A(le,V1,R(Y))),A(le,V0,R(Y))))
LAW(real_le_min,
  Symbol le=require_real_le(s);Symbol min=require_real_min(s);Symbol t=require_to_real(s);
  ,EQ(A(le,R(X),R(Y)),EQ(A(min,R(X),R(Y)),U(t,R(X)))))
LAW(real_min_translate,
  Symbol min=require_real_min(s);Symbol add=require_real_add(s);
  ,EQ(A(min,A(add,V0,R(Y)),A(add,V1,R(Y))),A(add,A(min,V0,V1),R(Y))))
LAW(real_min_mul_nonnegative,
  Symbol min=require_real_min(s);Symbol mul=require_real_mul(s);Symbol pos=require_real_pos(s);
  ,EQ(A(min,A(mul,V0,U(pos,R(Y))),A(mul,V1,U(pos,R(Y)))),A(mul,A(min,V0,V1),U(pos,R(Y)))))
LAW(real_max_dual,
  Symbol min=require_real_min(s);Symbol max=require_real_max(s);Symbol neg=require_real_neg(s);
  ,EQ(A(max,R(X),R(Y)),U(neg,A(min,U(neg,R(X)),U(neg,R(Y))))))
LAW(real_sup_over_valid,
  Symbol sup=require_real_sup_over(s);Symbol p=require_real(s);
  ,U(p,A(sup,R(X),R(Y))))
LAW(real_add_lower,
  Symbol add=require_real_add(s);Symbol cut=require_real_cut(s);Symbol rat=require_rational(s);Symbol plus=require_rational_add(s);Symbol less=require_rational_less(s);
  ,EQ(IN(V0,U(cut,A(add,V1,R(Y)))),AND(U(rat,V0),EA(AND(IN(P0(B),U(cut,L(V1))),IN(P1(B),U(cut,L(R(Y))))),A(less,L(V0),A(plus,P0(B),P1(B)))))))
LAW(real_add_cut,
  Symbol add=require_real_add(s);Symbol cut=require_real_cut(s);Symbol enc=require_real_encode(s);Symbol raw=require_real_sum_lower_set(s);
  ,EQ(A(add,R(X),R(Y)),U(enc,A(raw,U(cut,R(X)),U(cut,R(Y))))))
LAW(real_sup_valid,
  Symbol sup=require_real_sup(s);Symbol p=require_real(s);
  ,U(p,U(sup,R(X))))
LAW(real_sup_upper,
  Symbol valid=require_real_sup_defined(s);Symbol sup=require_real_sup(s);Symbol upper=require_real_upper_bound(s);
  ,IMP(U(valid,R(X)),A(upper,R(X),U(sup,R(X)))))
LAW(real_sup_rational_approximation,
  Symbol sup=require_real_sup(s);Symbol cut=require_real_cut(s);Symbol to=require_to_real(s);
  ,EQ(U(sup,U(cut,R(X))),U(to,R(X))))
LAW(real_sup_upper_characterization,
  Symbol valid=require_real_sup_defined(s);Symbol sup=require_real_sup(s);Symbol upper=require_real_upper_bound(s);Symbol le=require_real_le(s);
  ,IMP(U(valid,R(X)),EQ(A(upper,R(X),R(Y)),A(le,U(sup,R(X)),R(Y)))))
LAW(real_sup_monotone,
  Symbol valid=require_real_sup_defined(s);Symbol sup=require_real_sup(s);Symbol le=require_real_le(s);
  ,IMP(AND(AND(U(valid,R(X)),U(valid,R(Y))),SUBSET(R(X),R(Y))),A(le,U(sup,R(X)),U(sup,R(Y)))))
LAW(real_sup_over_image,
  Symbol sup=require_real_sup(s);Symbol over=require_real_sup_over(s);Symbol image=definition_symbol(s,"set.Image");
  ,EQ(A(over,R(X),R(Y)),U(sup,A(image,R(X),R(Y)))))
LAW(real_sup_approximation,
  Symbol defined=require_real_sup_defined(s);Symbol sup=require_real_sup(s);Symbol lt=require_real_less(s);
  ,IMP(AND(U(defined,R(X)),A(lt,R(Y),U(sup,R(X)))),EA(IN(B,L(R(X))),A(lt,L(R(Y)),B))))
LAW(real_sup_least,
  Symbol valid=require_real_sup_defined(s);Symbol sup=require_real_sup(s);Symbol upper=require_real_upper_bound(s);Symbol le=require_real_le(s);
  ,IMP(AND(U(valid,R(X)),A(upper,R(X),R(Y))),A(le,U(sup,R(X)),R(Y))))
LAW(real_archimedean,
  Symbol natural=require_natural(s);Symbol less=require_real_less(s);
  ,EA(U(natural,B),A(less,L(R(X)),B)))
LAW(real_rational_density,
  Symbol rat=require_rational(s);Symbol less=require_real_less(s);
  ,IMP(A(less,R(X),R(Y)),EA(U(rat,B),AND(A(less,L(R(X)),B),A(less,B,L(R(Y)))))))
LAW(real_min_comm,
  Symbol op=require_real_min(s);
  ,EQ(A(op,R(X),R(Y)),A(op,R(Y),R(X))))
LAW(real_min_assoc,
  Symbol op=require_real_min(s);
  ,EQ(A(op,A(op,V0,V1),R(Y)),A(op,V0,A(op,V1,R(Y)))))
LAW(real_min_idempotent,
  Symbol op=require_real_min(s);Symbol t=require_to_real(s);
  ,EQ(A(op,R(X),R(X)),U(t,R(X))))
LAW(real_min_absorption,
  Symbol op=require_real_min(s);Symbol other=require_real_max(s);Symbol t=require_to_real(s);
  ,EQ(A(op,R(X),A(other,R(X),R(Y))),U(t,R(X))))
LAW(real_max_comm,
  Symbol op=require_real_max(s);
  ,EQ(A(op,R(X),R(Y)),A(op,R(Y),R(X))))
LAW(real_max_assoc,
  Symbol op=require_real_max(s);
  ,EQ(A(op,A(op,V0,V1),R(Y)),A(op,V0,A(op,V1,R(Y)))))
LAW(real_max_idempotent,
  Symbol op=require_real_max(s);Symbol t=require_to_real(s);
  ,EQ(A(op,R(X),R(X)),U(t,R(X))))
LAW(real_max_absorption,
  Symbol op=require_real_max(s);Symbol other=require_real_min(s);Symbol t=require_to_real(s);
  ,EQ(A(op,R(X),A(other,R(X),R(Y))),U(t,R(X))))
LAW(real_positive_decomposition,
  Symbol pos=require_real_pos(s);Symbol neg=require_real_neg(s);Symbol sub=require_real_sub(s);Symbol t=require_to_real(s);
  ,EQ(A(sub,U(pos,R(X)),U(pos,U(neg,R(X)))),U(t,R(X))))
LAW(real_cut_add_rational,
  Symbol cut=require_rational_cut(s);Symbol op=require_real_sum_lower_set(s);Symbol rat=require_rational_add(s);
  ,EQ(A(op,U(cut,R(X)),U(cut,R(Y))),U(cut,A(rat,R(X),R(Y)))))
LAW(real_cut_neg_rational,
  Symbol cut=require_rational_cut(s);Symbol op=require_real_neg_lower_set(s);Symbol rat=require_rational_neg(s);
  ,EQ(U(op,U(cut,R(X))),U(cut,U(rat,R(X)))))
LAW(real_sup_maximum,
  Symbol upper=require_real_upper_bound(s);Symbol sup=require_real_sup(s);Symbol to=require_to_real(s);
  ,IMP(AND(A(upper,R(X),R(Y)),IN(R(Y),R(X))),EQ(U(sup,R(X)),U(to,R(Y)))))
LAW(real_sup_pair,
  Symbol sup=require_real_sup(s);Symbol to=require_to_real(s);Symbol max=require_real_max(s);Symbol pair=definition_symbol(s,"set.Upair");
  ,EQ(U(sup,A(pair,U(to,R(X)),U(to,R(Y)))),A(max,R(X),R(Y))))
LAW(real_sup_singleton,
  Symbol sup=require_real_sup(s);Symbol t=require_to_real(s);Symbol single=definition_symbol(s,"set.Singleton");
  ,EQ(U(sup,U(single,U(t,R(X)))),U(t,R(X))))
LAW(real_set_in_universe,
  Symbol u=definition_universe_one(s);Symbol set=require_real_set(s);
  ,IN(R(set),R(u)))
LAW(dedekind_cut_context,
  Symbol op=require_dedekind_cut(s);Symbol comp=definition_symbol(s,"context.Comp");
  ,EQ(A(comp,U(op,R(X)),R(Y)),U(op,A(comp,R(X),R(Y)))))
LAW(real_context,
  Symbol op=require_real(s);Symbol comp=definition_symbol(s,"context.Comp");
  ,EQ(A(comp,U(op,R(X)),R(Y)),U(op,A(comp,R(X),R(Y)))))
LAW(real_less_rational,
  Symbol to=require_to_rat(s);Symbol less=require_real_less(s);Symbol old=require_rational_less(s);
  ,EQ(A(less,U(to,R(X)),U(to,R(Y))),A(old,R(X),R(Y))))
LAW(real_natural,
  Symbol nat=require_natural(s);Symbol real=require_real(s);
  ,IMP(U(nat,R(X)),U(real,R(X))))
LAW(real_natural_successor,
  Symbol nat=require_natural(s);Symbol succ=require_successor(s);Symbol add=require_real_add(s);
  ,IMP(U(nat,R(X)),EQ(U(succ,R(X)),A(add,R(X),ONE))))
LAW(real_natural_less,
  Symbol nat=require_natural(s);Symbol less=require_real_less(s);
  ,IMP(AND(U(nat,R(X)),U(nat,R(Y))),EQ(A(less,R(X),R(Y)),IN(R(X),R(Y)))))
static const DefinitionChallenge challenges[]={
  {"real-less-rational","Real and rational strict order agree",{"challenge.real.real-less-rational.v1",NULL,2,0,challenge_real_less_rational,NULL}},
  {"real-natural","Natural numbers are real",{"challenge.real.real-natural.v1",NULL,2,0,challenge_real_natural,NULL}},
  {"real-natural-successor","Natural successor is real addition of one",{"challenge.real.real-natural-successor.v1",NULL,2,0,challenge_real_natural_successor,NULL}},
  {"real-natural-less","Strict real order on naturals is membership",{"challenge.real.real-natural-less.v1",NULL,2,0,challenge_real_natural_less,NULL}},
  {"real-mul-neg","Negation commutes with multiplication",{"challenge.real.real-mul-neg.v1",NULL,2,0,challenge_real_mul_neg,NULL}},
  {"real-neg-add","Negation distributes over addition",{"challenge.real.real-neg-add.v1",NULL,2,0,challenge_real_neg_add,NULL}},
  {"real-positive-mul-assoc","Associativity of multiplication of positive parts",{"challenge.real.real-positive-mul-assoc.v1",NULL,2,0,challenge_real_positive_mul_assoc,NULL}},
  {"real-positive-distributive","Positive multiplication distributes over sums of positive parts",{"challenge.real.real-positive-distributive.v1",NULL,2,0,challenge_real_positive_distributive,NULL}},
  {"cut-nonnegative-distributive","Nonnegative cut multiplication distributes over addition",{"challenge.real.cut-nonnegative-distributive.v2",NULL,2,0,challenge_cut_nonnegative_distributive,NULL}},
  {"cut-positive-mul-inverse","A positive cut times its reciprocal is the unit cut",{"challenge.real.cut-positive-mul-inverse.v2",NULL,1,0,challenge_cut_positive_mul_inverse,NULL}},
  {"cut-inverse-product-upper","A cut times its positive reciprocal is below the unit cut",{"challenge.real.cut-inverse-product-upper.v2",NULL,1,0,challenge_cut_inverse_product_upper,NULL}},
  {"cut-positive-distributive","Positive cut multiplication distributes over addition",{"challenge.real.cut-positive-distributive.v2",NULL,2,0,challenge_cut_positive_distributive,NULL}},
  {"cut-max-member","A maximum is a common upper member of a cut",{"challenge.real.cut-max-member.v1",NULL,2,0,challenge_cut_max_member,NULL}},
  {"cut-add-member","Sums of cut members belong to the sum cut",{"challenge.real.cut-add-member.v1",NULL,2,0,challenge_cut_add_member,NULL}},
  {"cut-positive-mul-member","Products of positive cut members belong to the product cut",{"challenge.real.cut-positive-mul-member.v2",NULL,2,0,challenge_cut_positive_mul_member,NULL}},
  {"cut-step-boundary","A positive rational step crosses every cut",{"challenge.real.cut-step-boundary.v1",NULL,2,0,challenge_cut_step_boundary,NULL}},
  {"dedekind-cut-context","Predicate context propagation",{"challenge.real.dedekind-cut-context.v1",NULL,2,0,challenge_dedekind_cut_context,NULL}},
  {"real-context","Predicate context propagation",{"challenge.real.real-context.v1",NULL,2,0,challenge_real_context,NULL}},

  {"real-set-in-universe","The real carrier belongs to univ(1), requiring at least two universes",{"challenge.real.real-set-in-universe.v4",NULL,0,0,challenge_real_set_in_universe,NULL}},
  {"set-tag-outside","Kuratowski tagging by a set avoids that set",{"challenge.real.set-tag-outside.v1",NULL,2,0,challenge_set_tag_outside,NULL}},
  {"natural-set-membership","Membership characterizes natural numbers",{"challenge.real.natural-set-membership.v1",NULL,2,0,challenge_natural_set_membership,NULL}},
  {"integer-set-membership","Membership characterizes integer numbers",{"challenge.real.integer-set-membership.v1",NULL,2,0,challenge_integer_set_membership,NULL}},
  {"rational-set-membership","Membership characterizes rational numbers",{"challenge.real.rational-set-membership.v1",NULL,2,0,challenge_rational_set_membership,NULL}},
  {"rational-cut-membership","Membership in a rational lower cut",{"challenge.real.rational-cut-membership.v1",NULL,2,0,challenge_rational_cut_membership,NULL}},
  {"rational-cut-order","Rational lower cuts preserve and reflect order",{"challenge.real.rational-cut-order.v1",NULL,2,0,challenge_rational_cut_order,NULL}},
  {"rational-cut-valid","Every normalized rational determines a cut",{"challenge.real.rational-cut-valid.v1",NULL,2,0,challenge_rational_cut_valid,NULL}},
  {"rational-cut-injective","Rational cuts distinguish normalized rationals",{"challenge.real.rational-cut-injective.v1",NULL,2,0,challenge_rational_cut_injective,NULL}},
  {"dedekind-cuts-membership","The cut set characterizes cuts",{"challenge.real.dedekind-cuts-membership.v1",NULL,2,0,challenge_dedekind_cuts_membership,NULL}},
  {"real-encode-rational","Rational cuts encode as existing rationals",{"challenge.real.real-encode-rational.v1",NULL,2,0,challenge_real_encode_rational,NULL}},
  {"real-encode-valid","Cut encoding always returns a real",{"challenge.real.real-encode-valid.v1",NULL,2,0,challenge_real_encode_valid,NULL}},
  {"real-cut-valid","Real decoding always returns a cut",{"challenge.real.real-cut-valid.v1",NULL,2,0,challenge_real_cut_valid,NULL}},
  {"real-cut-encode","Decode a valid cut encoding",{"challenge.real.real-cut-encode.v1",NULL,2,0,challenge_real_cut_encode,NULL}},
  {"real-encode-cut","Encoding the decoded cut normalizes",{"challenge.real.real-encode-cut.v1",NULL,2,0,challenge_real_encode_cut,NULL}},
  {"real-cut-injective","Decoded cuts distinguish normalized reals",{"challenge.real.real-cut-injective.v1",NULL,2,0,challenge_real_cut_injective,NULL}},
  {"real-set-membership","Membership characterizes reals",{"challenge.real.real-set-membership.v1",NULL,2,0,challenge_real_set_membership,NULL}},
  {"real-rational","Normalized rationals are reals",{"challenge.real.real-rational.v1",NULL,2,0,challenge_real_rational,NULL}},
  {"cut-add-valid","Cut arithmetic closure",{"challenge.real.cut-add-valid.v1",NULL,2,0,challenge_cut_add_valid,NULL}},
  {"cut-neg-valid","Cut arithmetic closure",{"challenge.real.cut-neg-valid.v1",NULL,2,0,challenge_cut_neg_valid,NULL}},
  {"cut-positive-mul-valid","Nonnegative cut product is a cut",{"challenge.real.cut-positive-mul-valid.v2",NULL,2,0,challenge_cut_positive_mul_valid,NULL}},
  {"cut-positive-inv-positive","Positive cut reciprocal is strictly above zero",{"challenge.real.cut-positive-inv-positive.v1",NULL,2,0,challenge_cut_positive_inv_positive,NULL}},
  {"cut-positive-inv-involution","Positive cut reciprocal is involutive",{"challenge.real.cut-positive-inv-involution.v1",NULL,2,0,challenge_cut_positive_inv_involution,NULL}},
  {"cut-positive-inv-valid","Positive cut reciprocal is a cut",{"challenge.real.cut-positive-inv-valid.v1",NULL,2,0,challenge_cut_positive_inv_valid,NULL}},
  {"real-normalize","Normalization fixes valid numbers",{"challenge.real.real-normalize.v1",NULL,2,0,challenge_real_normalize,NULL}},
  {"real-normalize-valid","Normalization always returns a valid number",{"challenge.real.real-normalize-valid.v1",NULL,2,0,challenge_real_normalize_valid,NULL}},
  {"real-normalize-idempotent","Normalization is idempotent",{"challenge.real.real-normalize-idempotent.v1",NULL,2,0,challenge_real_normalize_idempotent,NULL}},
  {"real-add-valid","Arithmetic closure",{"challenge.real.real-add-valid.v1",NULL,2,0,challenge_real_add_valid,NULL}},
  {"real-add-rational","Compatibility with rational arithmetic",{"challenge.real.real-add-rational.v1",NULL,2,0,challenge_real_add_rational,NULL}},
  {"real-sub-valid","Arithmetic closure",{"challenge.real.real-sub-valid.v1",NULL,2,0,challenge_real_sub_valid,NULL}},
  {"real-sub-rational","Compatibility with rational arithmetic",{"challenge.real.real-sub-rational.v1",NULL,2,0,challenge_real_sub_rational,NULL}},
  {"real-mul-valid","Arithmetic closure",{"challenge.real.real-mul-valid.v1",NULL,2,0,challenge_real_mul_valid,NULL}},
  {"real-mul-rational","Compatibility with rational arithmetic",{"challenge.real.real-mul-rational.v1",NULL,2,0,challenge_real_mul_rational,NULL}},
  {"real-div-valid","Arithmetic closure",{"challenge.real.real-div-valid.v1",NULL,2,0,challenge_real_div_valid,NULL}},
  {"real-div-rational","Compatibility with rational arithmetic",{"challenge.real.real-div-rational.v1",NULL,2,0,challenge_real_div_rational,NULL}},
  {"real-neg-valid","Arithmetic closure",{"challenge.real.real-neg-valid.v1",NULL,2,0,challenge_real_neg_valid,NULL}},
  {"real-neg-rational","Compatibility with rational arithmetic",{"challenge.real.real-neg-rational.v1",NULL,2,0,challenge_real_neg_rational,NULL}},
  {"real-inv-valid","Arithmetic closure",{"challenge.real.real-inv-valid.v1",NULL,2,0,challenge_real_inv_valid,NULL}},
  {"real-inv-rational","Compatibility with rational arithmetic",{"challenge.real.real-inv-rational.v1",NULL,2,0,challenge_real_inv_rational,NULL}},
  {"real-add-comm","Commutativity",{"challenge.real.real-add-comm.v1",NULL,2,0,challenge_real_add_comm,NULL}},
  {"real-add-assoc","Associativity",{"challenge.real.real-add-assoc.v1",NULL,2,0,challenge_real_add_assoc,NULL}},
  {"real-mul-comm","Commutativity",{"challenge.real.real-mul-comm.v1",NULL,2,0,challenge_real_mul_comm,NULL}},
  {"real-mul-assoc","Associativity",{"challenge.real.real-mul-assoc.v1",NULL,2,0,challenge_real_mul_assoc,NULL}},
  {"real-add-zero","Additive identity",{"challenge.real.real-add-zero.v1",NULL,2,0,challenge_real_add_zero,NULL}},
  {"real-add-inverse","Additive inverse",{"challenge.real.real-add-inverse.v1",NULL,2,0,challenge_real_add_inverse,NULL}},
  {"real-mul-one","Multiplicative identity",{"challenge.real.real-mul-one.v1",NULL,2,0,challenge_real_mul_one,NULL}},
  {"real-mul-zero","Multiplication by zero",{"challenge.real.real-mul-zero.v1",NULL,2,0,challenge_real_mul_zero,NULL}},
  {"real-distributive","Multiplication distributes over addition",{"challenge.real.real-distributive.v1",NULL,2,0,challenge_real_distributive,NULL}},
  {"real-inverse-positive","Reciprocal preserves strict positivity",{"challenge.real.real-inverse-positive.v1",NULL,1,0,challenge_real_inverse_positive,NULL}},
  {"real-inverse-zero","Zero reciprocal is zero",{"challenge.real.real-inverse-zero.v1",NULL,2,0,challenge_real_inverse_zero,NULL}},
  {"real-mul-inverse","Totalized inverse law",{"challenge.real.real-mul-inverse.v1",NULL,2,0,challenge_real_mul_inverse,NULL}},
  {"real-inverse-involution","Reciprocal twice normalizes",{"challenge.real.real-inverse-involution.v1",NULL,2,0,challenge_real_inverse_involution,NULL}},
  {"real-min-valid","Order operation closure",{"challenge.real.real-min-valid.v1",NULL,2,0,challenge_real_min_valid,NULL}},
  {"real-min-rational","Compatibility with rationals",{"challenge.real.real-min-rational.v1",NULL,2,0,challenge_real_min_rational,NULL}},
  {"real-max-valid","Order operation closure",{"challenge.real.real-max-valid.v1",NULL,2,0,challenge_real_max_valid,NULL}},
  {"real-max-rational","Compatibility with rationals",{"challenge.real.real-max-rational.v1",NULL,2,0,challenge_real_max_rational,NULL}},
  {"real-pos-valid","Order operation closure",{"challenge.real.real-pos-valid.v1",NULL,2,0,challenge_real_pos_valid,NULL}},
  {"real-pos-rational","Compatibility with rationals",{"challenge.real.real-pos-rational.v1",NULL,2,0,challenge_real_pos_rational,NULL}},
  {"cut-intersection-valid","The intersection of two cuts is a cut",{"challenge.real.cut-intersection-valid.v1",NULL,2,0,challenge_cut_intersection_valid,NULL}},
  {"cut-union-valid","The union of two cuts is a cut",{"challenge.real.cut-union-valid.v1",NULL,2,0,challenge_cut_union_valid,NULL}},
  {"dedekind-cut-linear","Cuts are linearly ordered by inclusion",{"challenge.real.dedekind-cut-linear.v1",NULL,2,0,challenge_dedekind_cut_linear,NULL}},
  {"real-le-linear","Totalized order is linear",{"challenge.real.real-le-linear.v1",NULL,2,0,challenge_real_le_linear,NULL}},
  {"real-le-antisymmetric","Antisymmetry compares normalized values",{"challenge.real.real-le-antisymmetric.v1",NULL,2,0,challenge_real_le_antisymmetric,NULL}},
  {"real-le-cut","Max-based order agrees with cut inclusion",{"challenge.real.real-le-cut.v1",NULL,2,0,challenge_real_le_cut,NULL}},
  {"real-le-transitive","Order transitivity",{"challenge.real.real-le-transitive.v1",NULL,2,0,challenge_real_le_transitive,NULL}},
  {"real-le-min","Order is characterized by min",{"challenge.real.real-le-min.v1",NULL,2,0,challenge_real_le_min,NULL}},
  {"real-min-translate","Min commutes with translation",{"challenge.real.real-min-translate.v1",NULL,2,0,challenge_real_min_translate,NULL}},
  {"real-min-mul-nonnegative","Min commutes with multiplication by a positive part",{"challenge.real.real-min-mul-nonnegative.v1",NULL,2,0,challenge_real_min_mul_nonnegative,NULL}},
  {"real-max-dual","Max is negated min of negatives",{"challenge.real.real-max-dual.v1",NULL,2,0,challenge_real_max_dual,NULL}},
  {"real-sup-over-valid","Indexed supremum is always real",{"challenge.real.real-sup-over-valid.v1",NULL,2,2,challenge_real_sup_over_valid,NULL}},
  {"real-add-lower","Lower rational approximations to a sum",{"challenge.real.real-add-lower.v1",NULL,2,0,challenge_real_add_lower,NULL}},
  {"real-add-cut","Supremum addition agrees with cut addition",{"challenge.real.real-add-cut.v1",NULL,2,0,challenge_real_add_cut,NULL}},
  {"real-sup-valid","Supremum is always a real",{"challenge.real.real-sup-valid.v1",NULL,2,0,challenge_real_sup_valid,NULL}},
  {"real-sup-upper","A bounded nonempty real set has its supremum as upper bound",{"challenge.real.real-sup-upper.v1",NULL,2,0,challenge_real_sup_upper,NULL}},
  {"real-sup-rational-approximation","A real is the supremum of its rational lower approximations",{"challenge.real.real-sup-rational-approximation.v1",NULL,2,0,challenge_real_sup_rational_approximation,NULL}},
  {"real-sup-upper-characterization","Upper bounds are precisely the values above the supremum",{"challenge.real.real-sup-upper-characterization.v1",NULL,2,0,challenge_real_sup_upper_characterization,NULL}},
  {"real-sup-monotone","Supremum preserves inclusion of bounded nonempty real sets",{"challenge.real.real-sup-monotone.v1",NULL,2,0,challenge_real_sup_monotone,NULL}},
  {"real-sup-over-image","Indexed supremum is supremum of the image",{"challenge.real.real-sup-over-image.v1",NULL,2,2,challenge_real_sup_over_image,NULL}},
  {"real-sup-approximation","Below a supremum lies a larger member of the set",{"challenge.real.real-sup-approximation.v1",NULL,2,0,challenge_real_sup_approximation,NULL}},
  {"real-sup-least","Supremum is the least upper bound",{"challenge.real.real-sup-least.v1",NULL,2,0,challenge_real_sup_least,NULL}},
  {"real-archimedean","Every real is below some natural",{"challenge.real.real-archimedean.v1",NULL,2,0,challenge_real_archimedean,NULL}},
  {"real-rational-density","A rational lies strictly between any two distinct ordered reals",{"challenge.real.real-rational-density.v1",NULL,2,0,challenge_real_rational_density,NULL}},
  {"real-min-comm","Commutativity",{"challenge.real.real-min-comm.v1",NULL,2,0,challenge_real_min_comm,NULL}},
  {"real-min-assoc","Associativity",{"challenge.real.real-min-assoc.v1",NULL,2,0,challenge_real_min_assoc,NULL}},
  {"real-min-idempotent","Repeated arguments normalize",{"challenge.real.real-min-idempotent.v1",NULL,2,0,challenge_real_min_idempotent,NULL}},
  {"real-min-absorption","Lattice absorption",{"challenge.real.real-min-absorption.v1",NULL,2,0,challenge_real_min_absorption,NULL}},
  {"real-max-comm","Commutativity",{"challenge.real.real-max-comm.v1",NULL,2,0,challenge_real_max_comm,NULL}},
  {"real-max-assoc","Associativity",{"challenge.real.real-max-assoc.v1",NULL,2,0,challenge_real_max_assoc,NULL}},
  {"real-max-idempotent","Repeated arguments normalize",{"challenge.real.real-max-idempotent.v1",NULL,2,0,challenge_real_max_idempotent,NULL}},
  {"real-max-absorption","Lattice absorption",{"challenge.real.real-max-absorption.v1",NULL,2,0,challenge_real_max_absorption,NULL}},
  {"real-positive-decomposition","A real is its positive part minus its negative part",{"challenge.real.real-positive-decomposition.v1",NULL,2,0,challenge_real_positive_decomposition,NULL}},
  {"real-cut-add-rational","Raw addition agrees with rational cuts",{"challenge.real.real-cut-add-rational.v1",NULL,2,0,challenge_real_cut_add_rational,NULL}},
  {"real-cut-neg-rational","Raw negation agrees with rational cuts",{"challenge.real.real-cut-neg-rational.v1",NULL,2,0,challenge_real_cut_neg_rational,NULL}},
  {"real-sup-maximum","A greatest member is the supremum",{"challenge.real.real-sup-maximum.v1",NULL,2,0,challenge_real_sup_maximum,NULL}},
  {"real-sup-pair","Maximum is the supremum of a pair of normalized reals",{"challenge.real.real-sup-pair.v1",NULL,2,0,challenge_real_sup_pair,NULL}},
  {"real-sup-singleton","A singleton supremum normalizes its member",{"challenge.real.real-sup-singleton.v1",NULL,2,0,challenge_real_sup_singleton,NULL}},
};
const DefinitionChallenge *real_challenges(size_t *count) { *count=sizeof(challenges)/sizeof(*challenges);return challenges; }
const DefinitionChallenge *real_challenge(const char *name) {
  size_t count;const DefinitionChallenge *list=real_challenges(&count);
  for(size_t i=0;i<count;++i)if(!strcmp(name,list[i].name))return list+i;
  return NULL;
}
