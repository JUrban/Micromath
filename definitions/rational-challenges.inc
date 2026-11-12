/* Statements only: this catalog adds definitions, never axioms or proofs.
 * V0,V1,Y encode three independent objects with one logical pair. */
#define V0 P0(R(X))
#define V1 P1(R(X))
#define DIV(x,y) A(div,x,y)
#define LE(x,y) A(le,x,y)
#define LESS(x,y) A(less,x,y)
#define LAW(name,setup,expression) \
  static Symbol challenge_##name(DefinitionState *s) { \
    Operations o=operations(s);(void)o;setup return E(expression); \
  }
LAW(rat_relative_gap,
  Symbol less=require_rational_less(s);Symbol le=require_rational_le(s);Symbol mul=require_rational_mul(s);Symbol sub=require_rational_sub(s);Symbol inv=require_rational_inv(s);Symbol mid=require_rational_midpoint(s);
  const DefinitionExpr *delta=MUL(SUB(ONE,V1),A(mid,ZERO,V0));
  ,IMP(AND(LESS(ZERO,V0),AND(AND(LE(ZERO,V1),LESS(V1,ONE)),LE(V0,R(Y)))),
    AND(LESS(ZERO,delta),AND(LESS(ZERO,R(Y)),AND(LESS(ZERO,SUB(R(Y),delta)),LESS(V1,MUL(SUB(R(Y),delta),INV(R(Y)))))))))
LAW(kuratowski_unpair,
  Symbol k=require_kuratowski_pair(s);Symbol unpair=require_kuratowski_unpair(s);
  ,EQ(U(unpair,A(k,R(X),R(Y))),PAIR(R(X),R(Y))))
LAW(kuratowski_injective,
  Symbol k=require_kuratowski_pair(s);
  ,EQ(EQ(A(k,V0,V1),A(k,P0(R(Y)),P1(R(Y)))),AND(EQ(V0,P0(R(Y))),EQ(V1,P1(R(Y))))))
LAW(kuratowski_not_natural,
  Symbol natural=require_natural(s);Symbol k=require_kuratowski_pair(s);
  ,NOT(U(natural,A(k,R(X),R(Y)))))
LAW(kuratowski_not_integer,
  Symbol integer=require_integer(s);Symbol k=require_kuratowski_pair(s);
  ,IMP(NOT(EQ(R(Y),ZERO)),NOT(INT(A(k,R(X),R(Y))))))
LAW(rat_pair_one,
  Symbol code=require_rational_pair(s);
  ,EQ(CODE(R(X),ONE),R(X)))
LAW(rat_pair_unpair,
  Symbol integer=require_integer(s);Symbol positive=require_positive_natural(s);Symbol code=require_rational_pair(s);Symbol unpair=require_rational_unpair(s);
  ,IMP(AND(INT(R(X)),POS(R(Y))),EQ(U(unpair,CODE(R(X),R(Y))),PAIR(R(X),R(Y)))))
LAW(rat_pair_injective,
  Symbol integer=require_integer(s);Symbol positive=require_positive_natural(s);Symbol code=require_rational_pair(s);
  ,IMP(AND(AND(INT(V0),POS(V1)),AND(INT(P0(R(Y))),POS(P1(R(Y))))),EQ(EQ(CODE(V0,V1),CODE(P0(R(Y)),P1(R(Y)))),AND(EQ(V0,P0(R(Y))),EQ(V1,P1(R(Y)))))))
LAW(rat_pair_valid,
  Symbol integer=require_integer(s);Symbol positive=require_positive_natural(s);Symbol code=require_rational_pair(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(AND(INT(R(X)),POS(R(Y))),VALID(CODE(R(X),R(Y)))))
LAW(rat_pair_roundtrip,
  Symbol num=require_rational_numerator(s);Symbol den=require_rational_denominator(s);Symbol code=require_rational_pair(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(VALID(R(X)),EQ(CODE(NUM(R(X)),DEN(R(X))),R(X))))
LAW(rat_pair_components,
  Symbol integer=require_integer(s);Symbol positive=require_positive_natural(s);Symbol num=require_rational_numerator(s);Symbol den=require_rational_denominator(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(VALID(R(X)),AND(INT(NUM(R(X))),POS(DEN(R(X))))))
LAW(rat_equivalent_reflexive,
  Symbol valid=require_rational_pair_valid(s);Symbol equiv=require_rational_equivalent(s);
  ,IMP(VALID(R(X)),EQUIV(R(X),R(X))))
LAW(rat_equivalent_symmetric,
  Symbol equiv=require_rational_equivalent(s);
  ,EQ(EQUIV(R(X),R(Y)),EQUIV(R(Y),R(X))))
LAW(rat_equivalent_transitive,
  Symbol equiv=require_rational_equivalent(s);
  ,IMP(AND(EQUIV(V0,V1),EQUIV(V1,R(Y))),EQUIV(V0,R(Y))))
LAW(rat_pair_add_valid,
  Symbol op=require_rational_pair_add(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(AND(VALID(R(X)),VALID(R(Y))),VALID(A(op,R(X),R(Y)))))
LAW(rat_pair_add_congruence,
  Symbol op=require_rational_pair_add(s);Symbol equiv=require_rational_equivalent(s);
  ,IMP(AND(EQUIV(V0,V1),EQUIV(P0(R(Y)),P1(R(Y)))),EQUIV(A(op,V0,P0(R(Y))),A(op,V1,P1(R(Y))))))
LAW(rat_pair_add_normalize,
  Symbol op=require_rational_pair_add(s);Symbol valid=require_rational_pair_valid(s);Symbol normal=require_rational_normalize(s);
  ,IMP(AND(VALID(R(X)),VALID(R(Y))),EQ(NORM(A(op,R(X),R(Y))),NORM(A(op,NORM(R(X)),NORM(R(Y)))))))
LAW(rat_pair_mul_valid,
  Symbol op=require_rational_pair_mul(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(AND(VALID(R(X)),VALID(R(Y))),VALID(A(op,R(X),R(Y)))))
LAW(rat_pair_mul_congruence,
  Symbol op=require_rational_pair_mul(s);Symbol equiv=require_rational_equivalent(s);
  ,IMP(AND(EQUIV(V0,V1),EQUIV(P0(R(Y)),P1(R(Y)))),EQUIV(A(op,V0,P0(R(Y))),A(op,V1,P1(R(Y))))))
LAW(rat_pair_mul_normalize,
  Symbol op=require_rational_pair_mul(s);Symbol valid=require_rational_pair_valid(s);Symbol normal=require_rational_normalize(s);
  ,IMP(AND(VALID(R(X)),VALID(R(Y))),EQ(NORM(A(op,R(X),R(Y))),NORM(A(op,NORM(R(X)),NORM(R(Y)))))))
LAW(rat_pair_add_assoc,
  Symbol op=require_rational_pair_add(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(AND(AND(VALID(V0),VALID(V1)),VALID(R(Y))),EQ(A(op,A(op,V0,V1),R(Y)),A(op,V0,A(op,V1,R(Y))))))
LAW(rat_pair_mul_assoc,
  Symbol op=require_rational_pair_mul(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(AND(AND(VALID(V0),VALID(V1)),VALID(R(Y))),EQ(A(op,A(op,V0,V1),R(Y)),A(op,V0,A(op,V1,R(Y))))))
LAW(rat_pair_neg_valid,
  Symbol op=require_rational_pair_neg(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(VALID(R(X)),VALID(U(op,R(X)))))
LAW(rat_pair_neg_congruence,
  Symbol op=require_rational_pair_neg(s);Symbol equiv=require_rational_equivalent(s);
  ,IMP(EQUIV(R(X),R(Y)),EQUIV(U(op,R(X)),U(op,R(Y)))))
LAW(rat_pair_neg_normalize,
  Symbol op=require_rational_pair_neg(s);Symbol valid=require_rational_pair_valid(s);Symbol normal=require_rational_normalize(s);
  ,IMP(VALID(R(X)),EQ(NORM(U(op,R(X))),NORM(U(op,NORM(R(X)))))))
LAW(rat_pair_add_neg,
  Symbol add=require_rational_pair_add(s);Symbol neg=require_rational_pair_neg(s);Symbol valid=require_rational_pair_valid(s);Symbol normal=require_rational_normalize(s);
  ,IMP(VALID(R(X)),EQ(NORM(ADD(R(X),NEG(R(X)))),ZERO)))
LAW(rat_pair_neg_involution,
  Symbol op=require_rational_pair_neg(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(VALID(R(X)),EQ(U(op,U(op,R(X))),R(X))))
LAW(rat_pair_distributive,
  Symbol add=require_rational_pair_add(s);Symbol mul=require_rational_pair_mul(s);Symbol valid=require_rational_pair_valid(s);Symbol equiv=require_rational_equivalent(s);
  ,IMP(AND(AND(VALID(V0),VALID(V1)),VALID(R(Y))),EQUIV(MUL(V0,ADD(V1,R(Y))),ADD(MUL(V0,V1),MUL(V0,R(Y))))))
LAW(rat_pair_inv_valid,
  Symbol op=require_rational_pair_inv(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(VALID(R(X)),VALID(U(op,R(X)))))
LAW(rat_pair_mul_inv,
  Symbol mul=require_rational_pair_mul(s);Symbol inv=require_rational_pair_inv(s);Symbol valid=require_rational_pair_valid(s);Symbol num=require_rational_numerator(s);Symbol normal=require_rational_normalize(s);
  ,IMP(AND(VALID(R(X)),NOT(EQ(NUM(R(X)),ZERO))),EQ(NORM(MUL(R(X),INV(R(X)))),ONE)))
LAW(rat_pair_pos_valid,
  Symbol op=require_rational_pair_pos(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(VALID(R(X)),VALID(U(op,R(X)))))
LAW(rat_pair_pos_congruence,
  Symbol op=require_rational_pair_pos(s);Symbol equiv=require_rational_equivalent(s);
  ,IMP(EQUIV(R(X),R(Y)),EQUIV(U(op,R(X)),U(op,R(Y)))))
LAW(rat_pair_pos_normalize,
  Symbol op=require_rational_pair_pos(s);Symbol valid=require_rational_pair_valid(s);Symbol normal=require_rational_normalize(s);
  ,IMP(VALID(R(X)),EQ(NORM(U(op,R(X))),NORM(U(op,NORM(R(X)))))))
LAW(rat_pair_pos_idempotent,
  Symbol op=require_rational_pair_pos(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(VALID(R(X)),EQ(U(op,U(op,R(X))),U(op,R(X)))))
LAW(rat_add_raw,
  Symbol operation=require_rational_add(s);Symbol raw=require_rational_pair_add(s);Symbol normal=require_rational_normalize(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(AND(VALID(R(X)),VALID(R(Y))),EQ(A(operation,NORM(R(X)),NORM(R(Y))),NORM(A(raw,R(X),R(Y))))))
LAW(rat_mul_raw,
  Symbol operation=require_rational_mul(s);Symbol raw=require_rational_pair_mul(s);Symbol normal=require_rational_normalize(s);Symbol valid=require_rational_pair_valid(s);
  ,IMP(AND(VALID(R(X)),VALID(R(Y))),EQ(A(operation,NORM(R(X)),NORM(R(Y))),NORM(A(raw,R(X),R(Y))))))
LAW(rat_least_denominator_positive,
  Symbol positive=require_positive_natural(s);Symbol valid=require_rational_pair_valid(s);Symbol least=require_rational_least_denominator(s);
  ,IMP(VALID(R(X)),POS(U(least,R(X)))))
LAW(rat_normalize_equivalent,
  Symbol valid=require_rational_pair_valid(s);Symbol equiv=require_rational_equivalent(s);Symbol normal=require_rational_normalize(s);
  ,IMP(VALID(R(X)),EQUIV(R(X),NORM(R(X)))))
LAW(rat_normalize_minimal,
  Symbol den=require_rational_denominator(s);Symbol equiv=require_rational_equivalent(s);Symbol normal=require_rational_normalize(s);
  ,IMP(EQUIV(R(X),R(Y)),NOT(IN(DEN(R(Y)),DEN(NORM(R(X)))))))
LAW(rat_normalize_unique,
  Symbol equiv=require_rational_equivalent(s);Symbol normal=require_rational_normalize(s);
  ,IMP(EQUIV(R(X),R(Y)),EQ(NORM(R(X)),NORM(R(Y)))))
LAW(rat_normalize_idempotent,
  Symbol valid=require_rational_pair_valid(s);Symbol normal=require_rational_normalize(s);
  ,IMP(VALID(R(X)),EQ(NORM(NORM(R(X))),NORM(R(X)))))
LAW(rat_normalize_closed,
  Symbol valid=require_rational_pair_valid(s);Symbol normal=require_rational_normalize(s);Symbol rational=require_rational(s);
  ,IMP(VALID(R(X)),RAT(NORM(R(X)))))
LAW(rational_minimal,
  Symbol den=require_rational_denominator(s);Symbol equiv=require_rational_equivalent(s);Symbol rational=require_rational(s);
  ,IMP(AND(RAT(R(X)),EQUIV(R(X),R(Y))),NOT(IN(DEN(R(Y)),DEN(R(X))))))
LAW(rational_unique,
  Symbol equiv=require_rational_equivalent(s);Symbol rational=require_rational(s);
  ,IMP(AND(AND(RAT(R(X)),RAT(R(Y))),EQUIV(R(X),R(Y))),EQ(R(X),R(Y))))
LAW(rational_integer,
  Symbol integer=require_integer(s);Symbol rational=require_rational(s);
  ,IMP(INT(R(X)),RAT(R(X))))
LAW(to_rat_closed,
  Symbol rational=require_rational(s);Symbol to=require_to_rat(s);
  ,RAT(T(R(X))))
LAW(to_rat_identity,
  Symbol rational=require_rational(s);Symbol to=require_to_rat(s);
  ,IMP(RAT(R(X)),EQ(T(R(X)),R(X))))
LAW(to_rat_outside,
  Symbol rational=require_rational(s);Symbol to=require_to_rat(s);
  ,IMP(NOT(RAT(R(X))),EQ(T(R(X)),ZERO)))
LAW(to_rat_idempotent,
  Symbol to=require_to_rat(s);
  ,EQ(T(T(R(X))),T(R(X))))
LAW(to_rat_integer,
  Symbol integer=require_integer(s);Symbol to=require_to_rat(s);
  ,IMP(INT(R(X)),EQ(T(R(X)),R(X))))
LAW(rat_neg_closed,
  Symbol rational=require_rational(s);Symbol neg=require_rational_neg(s);
  ,RAT(NEG(R(X))))
LAW(rat_neg_normalize,
  Symbol to=require_to_rat(s);Symbol neg=require_rational_neg(s);
  ,EQ(NEG(R(X)),NEG(T(R(X)))))
LAW(rat_add_closed,
  Symbol rational=require_rational(s);Symbol add=require_rational_add(s);
  ,RAT(ADD(R(X),R(Y))))
LAW(rat_add_normalize,
  Symbol to=require_to_rat(s);Symbol add=require_rational_add(s);
  ,EQ(ADD(R(X),R(Y)),ADD(T(R(X)),T(R(Y)))))
LAW(rat_sub_closed,
  Symbol rational=require_rational(s);Symbol sub=require_rational_sub(s);
  ,RAT(SUB(R(X),R(Y))))
LAW(rat_sub_normalize,
  Symbol to=require_to_rat(s);Symbol sub=require_rational_sub(s);
  ,EQ(SUB(R(X),R(Y)),SUB(T(R(X)),T(R(Y)))))
LAW(rat_mul_closed,
  Symbol rational=require_rational(s);Symbol mul=require_rational_mul(s);
  ,RAT(MUL(R(X),R(Y))))
LAW(rat_mul_normalize,
  Symbol to=require_to_rat(s);Symbol mul=require_rational_mul(s);
  ,EQ(MUL(R(X),R(Y)),MUL(T(R(X)),T(R(Y)))))
LAW(rat_inv_closed,
  Symbol rational=require_rational(s);Symbol inv=require_rational_inv(s);
  ,RAT(INV(R(X))))
LAW(rat_inv_normalize,
  Symbol to=require_to_rat(s);Symbol inv=require_rational_inv(s);
  ,EQ(INV(R(X)),INV(T(R(X)))))
LAW(rat_div_closed,
  Symbol rational=require_rational(s);Symbol div=require_rational_div(s);
  ,RAT(DIV(R(X),R(Y))))
LAW(rat_div_normalize,
  Symbol to=require_to_rat(s);Symbol div=require_rational_div(s);
  ,EQ(DIV(R(X),R(Y)),DIV(T(R(X)),T(R(Y)))))
LAW(rat_pos_closed,
  Symbol rational=require_rational(s);Symbol part=require_rational_pos(s);
  ,RAT(PART(R(X))))
LAW(rat_pos_normalize,
  Symbol to=require_to_rat(s);Symbol part=require_rational_pos(s);
  ,EQ(PART(R(X)),PART(T(R(X)))))
LAW(rat_min_closed,
  Symbol rational=require_rational(s);Symbol min=require_rational_min(s);
  ,RAT(MIN(R(X),R(Y))))
LAW(rat_min_normalize,
  Symbol to=require_to_rat(s);Symbol min=require_rational_min(s);
  ,EQ(MIN(R(X),R(Y)),MIN(T(R(X)),T(R(Y)))))
LAW(rat_max_closed,
  Symbol rational=require_rational(s);Symbol max=require_rational_max(s);
  ,RAT(MAX(R(X),R(Y))))
LAW(rat_max_normalize,
  Symbol to=require_to_rat(s);Symbol max=require_rational_max(s);
  ,EQ(MAX(R(X),R(Y)),MAX(T(R(X)),T(R(Y)))))
LAW(rat_add_zero,
  Symbol to=require_to_rat(s);Symbol add=require_rational_add(s);
  ,EQ(ADD(R(X),ZERO),T(R(X))))
LAW(rat_add_comm,
  Symbol add=require_rational_add(s);
  ,EQ(ADD(R(X),R(Y)),ADD(R(Y),R(X))))
LAW(rat_add_assoc,
  Symbol add=require_rational_add(s);
  ,EQ(ADD(ADD(V0,V1),R(Y)),ADD(V0,ADD(V1,R(Y)))))
LAW(rat_add_neg,
  Symbol add=require_rational_add(s);Symbol neg=require_rational_neg(s);
  ,EQ(ADD(R(X),NEG(R(X))),ZERO))
LAW(rat_neg_involution,
  Symbol to=require_to_rat(s);Symbol neg=require_rational_neg(s);
  ,EQ(NEG(NEG(R(X))),T(R(X))))
LAW(rat_neg_add,
  Symbol add=require_rational_add(s);Symbol neg=require_rational_neg(s);
  ,EQ(NEG(ADD(R(X),R(Y))),ADD(NEG(R(X)),NEG(R(Y)))))
LAW(rat_sub_self,
  Symbol sub=require_rational_sub(s);
  ,EQ(SUB(R(X),R(X)),ZERO))
LAW(rat_sub_add,
  Symbol to=require_to_rat(s);Symbol add=require_rational_add(s);Symbol sub=require_rational_sub(s);
  ,EQ(ADD(SUB(R(X),R(Y)),R(Y)),T(R(X))))
LAW(rat_mul_zero,
  Symbol mul=require_rational_mul(s);
  ,EQ(MUL(R(X),ZERO),ZERO))
LAW(rat_mul_one,
  Symbol to=require_to_rat(s);Symbol mul=require_rational_mul(s);
  ,EQ(MUL(R(X),ONE),T(R(X))))
LAW(rat_mul_comm,
  Symbol mul=require_rational_mul(s);
  ,EQ(MUL(R(X),R(Y)),MUL(R(Y),R(X))))
LAW(rat_mul_assoc,
  Symbol mul=require_rational_mul(s);
  ,EQ(MUL(MUL(V0,V1),R(Y)),MUL(V0,MUL(V1,R(Y)))))
LAW(rat_distributive,
  Symbol add=require_rational_add(s);Symbol mul=require_rational_mul(s);
  ,EQ(MUL(V0,ADD(V1,R(Y))),ADD(MUL(V0,V1),MUL(V0,R(Y)))))
LAW(rat_unit_nonzero,
  Symbol mul=require_rational_mul(s);Symbol to=require_to_rat(s);
  ,IMP(EQ(MUL(R(X),R(Y)),ONE),NOT(EQ(T(R(X)),ZERO))))
LAW(rat_inverse_unique,
  Symbol mul=require_rational_mul(s);Symbol to=require_to_rat(s);
  ,IMP(AND(EQ(MUL(V0,V1),ONE),EQ(MUL(V0,R(Y)),ONE)),EQ(T(V1),T(R(Y)))))
LAW(rat_max_cases,
  Symbol max=require_rational_max(s);Symbol to=require_to_rat(s);Symbol either=definition_symbol(s,"bool.Or");
  ,A(either,EQ(A(max,R(X),R(Y)),T(R(X))),EQ(A(max,R(X),R(Y)),T(R(Y)))))
LAW(rat_nonnegative_nonzero_positive,
  Symbol less=require_rational_less(s);Symbol le=require_rational_le(s);Symbol to=require_to_rat(s);
  ,IMP(AND(LE(ZERO,R(X)),NOT(EQ(T(R(X)),ZERO))),LESS(ZERO,R(X))))
LAW(rat_positive_product,
  Symbol less=require_rational_less(s);Symbol mul=require_rational_mul(s);
  ,IMP(AND(LESS(ZERO,R(X)),LESS(ZERO,R(Y))),LESS(ZERO,MUL(R(X),R(Y)))))
LAW(rat_signed_product,
  Symbol part=require_rational_pos(s);Symbol neg=require_rational_neg(s);Symbol mul=require_rational_mul(s);Symbol add=require_rational_add(s);Symbol sub=require_rational_sub(s);
  const DefinitionExpr *a=PART(R(X));const DefinitionExpr *b=PART(NEG(R(X)));const DefinitionExpr *c=PART(R(Y));const DefinitionExpr *d=PART(NEG(R(Y)));
  ,EQ(SUB(ADD(MUL(a,c),MUL(b,d)),ADD(MUL(a,d),MUL(b,c))),MUL(R(X),R(Y))))
LAW(rat_positive_add,
  Symbol less=require_rational_less(s);Symbol add=require_rational_add(s);
  ,IMP(AND(LESS(ZERO,R(X)),LESS(ZERO,R(Y))),LESS(ZERO,ADD(R(X),R(Y)))))
LAW(rat_positive_scale,
  Symbol less=require_rational_less(s);Symbol mul=require_rational_mul(s);
  ,IMP(AND(LESS(V0,V1),LESS(ZERO,R(Y))),LESS(MUL(V0,R(Y)),MUL(V1,R(Y)))))
LAW(rat_add_dense,
  Symbol less=require_rational_less(s);Symbol add=require_rational_add(s);Symbol rational=require_rational(s);
  ,IMP(LESS(R(Y),ADD(V0,V1)),
    EX(AND(AND(U(rational,P0(B)),U(rational,P1(B))),
      AND(LESS(P0(B),L(V0)),AND(LESS(P1(B),L(V1)),LESS(L(R(Y)),ADD(P0(B),P1(B)))))))))
LAW(rat_product_dense,
  Symbol less=require_rational_less(s);Symbol mul=require_rational_mul(s);Symbol rational=require_rational(s);
  ,IMP(AND(AND(LESS(ZERO,V0),LESS(ZERO,V1)),LESS(R(Y),MUL(V0,V1))),
    EX(AND(AND(U(rational,P0(B)),U(rational,P1(B))),
      AND(AND(LESS(ZERO,P0(B)),LESS(P0(B),L(V0))),
        AND(AND(LESS(ZERO,P1(B)),LESS(P1(B),L(V1))),LESS(L(R(Y)),MUL(P0(B),P1(B)))))))))
LAW(rat_inv_neg,
  Symbol inv=require_rational_inv(s);Symbol neg=require_rational_neg(s);
  ,EQ(INV(NEG(R(X))),NEG(INV(R(X)))))
LAW(rat_less_le_transitive,
  Symbol less=require_rational_less(s);Symbol le=require_rational_le(s);
  ,IMP(AND(LESS(V0,V1),LE(V1,R(Y))),LESS(V0,R(Y))))
LAW(rat_le_less_transitive,
  Symbol less=require_rational_less(s);Symbol le=require_rational_le(s);
  ,IMP(AND(LE(V0,V1),LESS(V1,R(Y))),LESS(V0,R(Y))))
LAW(rat_less_integer,
  Symbol to=require_to_int(s);Symbol less=require_rational_less(s);Symbol op=require_integer_less(s);
  ,EQ(LESS(U(to,R(X)),U(to,R(Y))),A(op,R(X),R(Y))))
LAW(rat_le_integer,
  Symbol to=require_to_int(s);Symbol le=require_rational_le(s);Symbol op=require_integer_le(s);
  ,EQ(LE(U(to,R(X)),U(to,R(Y))),A(op,R(X),R(Y))))
LAW(rat_positive_natural_bound,
  Symbol positive=require_positive_natural(s);Symbol le=require_rational_le(s);
  ,IMP(POS(R(X)),LE(ONE,R(X))))
LAW(rat_natural_upper,
  Symbol to=require_to_rat(s);Symbol num=require_rational_numerator(s);Symbol nat=require_to_nat(s);Symbol le=require_rational_le(s);
  ,LE(R(X),U(nat,NUM(T(R(X))))))
LAW(rat_natural_successor,
  Symbol natural=require_natural(s);Symbol succ=require_successor(s);Symbol add=require_rational_add(s);
  ,IMP(U(natural,R(X)),EQ(U(succ,R(X)),ADD(R(X),ONE))))
LAW(rat_progression_successor,
  Symbol natural=require_natural(s);Symbol succ=require_successor(s);Symbol add=require_rational_add(s);Symbol mul=require_rational_mul(s);
  ,IMP(U(natural,R(Y)),EQ(ADD(V0,MUL(V1,U(succ,R(Y)))),ADD(ADD(V0,MUL(V1,R(Y))),V1))))
LAW(rat_progression_bound,
  Symbol natural=require_natural(s);Symbol less=require_rational_less(s);Symbol add=require_rational_add(s);Symbol mul=require_rational_mul(s);
  ,IMP(LESS(ZERO,R(Y)),EX(AND(U(natural,B),LESS(L(V1),ADD(L(V0),MUL(L(R(Y)),B)))))))
LAW(rat_natural_bound,
  Symbol to=require_to_rat(s);Symbol num=require_rational_numerator(s);Symbol nat=require_to_nat(s);Symbol succ=require_successor(s);Symbol less=require_rational_less(s);Symbol natural=require_natural(s);
  ,AND(U(natural,U(succ,U(nat,NUM(T(R(X)))))),LESS(R(X),U(succ,U(nat,NUM(T(R(X))))))))
LAW(rat_numerator_product,
  Symbol to=require_to_rat(s);Symbol mul=require_rational_mul(s);Symbol num=require_rational_numerator(s);Symbol den=require_rational_denominator(s);
  ,EQ(MUL(T(R(X)),DEN(T(R(X)))),NUM(T(R(X)))))
LAW(rat_inv_positive,
  Symbol less=require_rational_less(s);Symbol inv=require_rational_inv(s);
  ,IMP(LESS(ZERO,R(X)),LESS(ZERO,INV(R(X)))))
LAW(rat_inv_strict_antitone,
  Symbol less=require_rational_less(s);Symbol inv=require_rational_inv(s);
  ,IMP(AND(AND(LESS(ZERO,R(X)),LESS(ZERO,R(Y))),LESS(R(X),R(Y))),LESS(INV(R(Y)),INV(R(X)))))
LAW(rat_inv_antitone,
  Symbol less=require_rational_less(s);Symbol le=require_rational_le(s);Symbol inv=require_rational_inv(s);
  ,IMP(AND(AND(LESS(ZERO,R(X)),LESS(ZERO,R(Y))),LE(R(X),R(Y))),LE(INV(R(Y)),INV(R(X)))))
LAW(rat_inv_zero,
  Symbol inv=require_rational_inv(s);
  ,EQ(INV(ZERO),ZERO))
LAW(rat_inv_involution,
  Symbol to=require_to_rat(s);Symbol inv=require_rational_inv(s);
  ,EQ(INV(INV(R(X))),T(R(X))))
LAW(rat_inv_mul,
  Symbol mul=require_rational_mul(s);Symbol inv=require_rational_inv(s);
  ,EQ(INV(MUL(R(X),R(Y))),MUL(INV(R(X)),INV(R(Y)))))
LAW(rat_mul_inv,
  Symbol to=require_to_rat(s);Symbol mul=require_rational_mul(s);Symbol inv=require_rational_inv(s);
  ,IMP(NOT(EQ(T(R(X)),ZERO)),EQ(MUL(R(X),INV(R(X))),ONE)))
LAW(rat_div_self,
  Symbol to=require_to_rat(s);Symbol div=require_rational_div(s);
  ,EQ(DIV(R(X),R(X)),ITE(EQ(T(R(X)),ZERO),ZERO,ONE)))
LAW(rat_div_zero,
  Symbol div=require_rational_div(s);
  ,EQ(DIV(R(X),ZERO),ZERO))
LAW(rat_pos_idempotent,
  Symbol part=require_rational_pos(s);
  ,EQ(PART(PART(R(X))),PART(R(X))))
LAW(rat_pos_decompose,
  Symbol to=require_to_rat(s);Symbol sub=require_rational_sub(s);Symbol neg=require_rational_neg(s);Symbol part=require_rational_pos(s);
  ,EQ(SUB(PART(R(X)),PART(NEG(R(X)))),T(R(X))))
LAW(rat_pos_disjoint,
  Symbol neg=require_rational_neg(s);Symbol mul=require_rational_mul(s);Symbol part=require_rational_pos(s);
  ,EQ(MUL(PART(R(X)),PART(NEG(R(X)))),ZERO))
LAW(rat_pos_add,
  Symbol add=require_rational_add(s);Symbol part=require_rational_pos(s);
  ,EQ(PART(ADD(PART(R(X)),PART(R(Y)))),ADD(PART(R(X)),PART(R(Y)))))
LAW(rat_pos_nonnegative,
  Symbol part=require_rational_pos(s);Symbol min=require_rational_min(s);
  ,EQ(MIN(ZERO,PART(R(X))),ZERO))
LAW(rat_min_idempotent,
  Symbol to=require_to_rat(s);Symbol min=require_rational_min(s);
  ,EQ(MIN(R(X),R(X)),T(R(X))))
LAW(rat_min_cases,
  Symbol to=require_to_rat(s);Symbol min=require_rational_min(s);Symbol either=definition_symbol(s,"bool.Or");
  ,A(either,EQ(MIN(R(X),R(Y)),T(R(X))),EQ(MIN(R(X),R(Y)),T(R(Y)))))
LAW(rat_le_reflexive,
  Symbol le=require_rational_le(s);
  ,LE(R(X),R(X)))
LAW(rat_le_total,
  Symbol le=require_rational_le(s);Symbol either=definition_symbol(s,"bool.Or");
  ,A(either,LE(R(X),R(Y)),LE(R(Y),R(X))))
LAW(rat_le_antisymmetric,
  Symbol le=require_rational_le(s);Symbol to=require_to_rat(s);
  ,IMP(AND(LE(R(X),R(Y)),LE(R(Y),R(X))),EQ(T(R(X)),T(R(Y)))))
LAW(rat_le_transitive,
  Symbol le=require_rational_le(s);
  ,IMP(AND(LE(V0,V1),LE(V1,R(Y))),LE(V0,R(Y))))
LAW(rat_le_translate,
  Symbol le=require_rational_le(s);Symbol add=require_rational_add(s);
  ,EQ(LE(ADD(V0,R(Y)),ADD(V1,R(Y))),LE(V0,V1)))
LAW(rat_le_add,
  Symbol le=require_rational_le(s);Symbol add=require_rational_add(s);
  ,IMP(AND(LE(V0,V1),LE(P0(R(Y)),P1(R(Y)))),LE(ADD(V0,P0(R(Y))),ADD(V1,P1(R(Y))))))
LAW(rat_le_scale,
  Symbol le=require_rational_le(s);Symbol mul=require_rational_mul(s);Symbol part=require_rational_pos(s);
  ,IMP(LE(V0,V1),LE(MUL(V0,PART(R(Y))),MUL(V1,PART(R(Y))))))
LAW(rat_less_le,
  Symbol le=require_rational_le(s);Symbol less=require_rational_less(s);
  ,IMP(LESS(R(X),R(Y)),LE(R(X),R(Y))))
LAW(rat_mul_cancel,
  Symbol to=require_to_rat(s);Symbol mul=require_rational_mul(s);
  ,IMP(AND(NOT(EQ(T(R(Y)),ZERO)),EQ(MUL(V0,R(Y)),MUL(V1,R(Y)))),EQ(T(V0),T(V1))))
LAW(rat_less_add,
  Symbol le=require_rational_le(s);Symbol less=require_rational_less(s);Symbol add=require_rational_add(s);
  ,IMP(AND(LESS(V0,V1),LE(P0(R(Y)),P1(R(Y)))),LESS(ADD(V0,P0(R(Y))),ADD(V1,P1(R(Y))))))
LAW(rat_less_scale,
  Symbol less=require_rational_less(s);Symbol mul=require_rational_mul(s);Symbol part=require_rational_pos(s);
  ,IMP(AND(LESS(V0,V1),NOT(EQ(PART(R(Y)),ZERO))),LESS(MUL(V0,PART(R(Y))),MUL(V1,PART(R(Y))))))
LAW(rat_eq_order,
  Symbol le=require_rational_le(s);Symbol to=require_to_rat(s);
  ,EQ(EQ(T(R(X)),T(R(Y))),AND(LE(R(X),R(Y)),LE(R(Y),R(X)))))
LAW(rat_less_translate,
  Symbol less=require_rational_less(s);Symbol add=require_rational_add(s);
  ,EQ(LESS(ADD(V0,R(Y)),ADD(V1,R(Y))),LESS(V0,V1)))
LAW(rat_le_difference,
  Symbol le=require_rational_le(s);Symbol sub=require_rational_sub(s);
  ,EQ(LE(R(X),R(Y)),LE(SUB(R(X),R(Y)),ZERO)))
LAW(rat_less_difference,
  Symbol less=require_rational_less(s);Symbol sub=require_rational_sub(s);
  ,EQ(LESS(R(X),R(Y)),LESS(SUB(R(X),R(Y)),ZERO)))
LAW(rat_less_transitive,
  Symbol less=require_rational_less(s);
  ,IMP(AND(LESS(V0,V1),LESS(V1,R(Y))),LESS(V0,R(Y))))
LAW(rat_predecessor_less,
  Symbol less=require_rational_less(s);Symbol sub=require_rational_sub(s);
  ,LESS(SUB(R(X),ONE),R(X)))
LAW(rat_midpoint_closed,
  Symbol rational=require_rational(s);Symbol mid=require_rational_midpoint(s);
  ,RAT(A(mid,R(X),R(Y))))
LAW(rat_midpoint_double,
  Symbol mid=require_rational_midpoint(s);Symbol add=require_rational_add(s);
  ,EQ(ADD(A(mid,R(X),R(Y)),A(mid,R(X),R(Y))),ADD(R(X),R(Y))))
LAW(rat_midpoint_between,
  Symbol less=require_rational_less(s);Symbol mid=require_rational_midpoint(s);
  ,IMP(LESS(R(X),R(Y)),AND(LESS(R(X),A(mid,R(X),R(Y))),LESS(A(mid,R(X),R(Y)),R(Y)))))
LAW(rat_less_irreflexive,
  Symbol less=require_rational_less(s);
  ,NOT(LESS(R(X),R(X))))
LAW(rat_min_comm,
  Symbol min=require_rational_min(s);
  ,EQ(MIN(R(X),R(Y)),MIN(R(Y),R(X))))
LAW(rat_min_assoc,
  Symbol min=require_rational_min(s);
  ,EQ(MIN(MIN(V0,V1),R(Y)),MIN(V0,MIN(V1,R(Y)))))
LAW(rat_min_absorption,
  Symbol to=require_to_rat(s);Symbol min=require_rational_min(s);Symbol max=require_rational_max(s);
  ,EQ(MIN(R(X),MAX(R(X),R(Y))),T(R(X))))
LAW(rat_min_translate,
  Symbol add=require_rational_add(s);Symbol min=require_rational_min(s);
  ,EQ(MIN(ADD(V0,R(Y)),ADD(V1,R(Y))),ADD(MIN(V0,V1),R(Y))))
LAW(rat_max_idempotent,
  Symbol to=require_to_rat(s);Symbol max=require_rational_max(s);
  ,EQ(MAX(R(X),R(X)),T(R(X))))
LAW(rat_max_comm,
  Symbol max=require_rational_max(s);
  ,EQ(MAX(R(X),R(Y)),MAX(R(Y),R(X))))
LAW(rat_max_assoc,
  Symbol max=require_rational_max(s);
  ,EQ(MAX(MAX(V0,V1),R(Y)),MAX(V0,MAX(V1,R(Y)))))
LAW(rat_max_absorption,
  Symbol to=require_to_rat(s);Symbol min=require_rational_min(s);Symbol max=require_rational_max(s);
  ,EQ(MAX(R(X),MIN(R(X),R(Y))),T(R(X))))
LAW(rat_max_translate,
  Symbol add=require_rational_add(s);Symbol max=require_rational_max(s);
  ,EQ(MAX(ADD(V0,R(Y)),ADD(V1,R(Y))),ADD(MAX(V0,V1),R(Y))))
LAW(rat_min_mul_nonnegative,
  Symbol mul=require_rational_mul(s);Symbol part=require_rational_pos(s);Symbol min=require_rational_min(s);
  ,EQ(MIN(MUL(V0,PART(R(Y))),MUL(V1,PART(R(Y)))),MUL(MIN(V0,V1),PART(R(Y)))))
LAW(rat_add_integer,
  Symbol to_int=require_to_int(s);Symbol add=require_rational_add(s);Symbol iop=require_integer_add(s);
  ,EQ(ADD(U(to_int,R(X)),U(to_int,R(Y))),A(iop,R(X),R(Y))))
LAW(rat_sub_integer,
  Symbol to_int=require_to_int(s);Symbol sub=require_rational_sub(s);Symbol iop=require_integer_sub(s);
  ,EQ(SUB(U(to_int,R(X)),U(to_int,R(Y))),A(iop,R(X),R(Y))))
LAW(rat_mul_integer,
  Symbol to_int=require_to_int(s);Symbol mul=require_rational_mul(s);Symbol iop=require_integer_mul(s);
  ,EQ(MUL(U(to_int,R(X)),U(to_int,R(Y))),A(iop,R(X),R(Y))))
LAW(rat_min_integer,
  Symbol to_int=require_to_int(s);Symbol min=require_rational_min(s);Symbol iop=require_integer_min(s);
  ,EQ(MIN(U(to_int,R(X)),U(to_int,R(Y))),A(iop,R(X),R(Y))))
LAW(rat_max_integer,
  Symbol to_int=require_to_int(s);Symbol max=require_rational_max(s);Symbol iop=require_integer_max(s);
  ,EQ(MAX(U(to_int,R(X)),U(to_int,R(Y))),A(iop,R(X),R(Y))))
LAW(rat_neg_integer,
  Symbol to_int=require_to_int(s);Symbol neg=require_rational_neg(s);Symbol iop=require_integer_neg(s);
  ,EQ(NEG(U(to_int,R(X))),U(iop,R(X))))
LAW(rat_pos_integer,
  Symbol to_int=require_to_int(s);Symbol part=require_rational_pos(s);Symbol to_nat=require_to_nat(s);
  ,EQ(PART(U(to_int,R(X))),U(to_nat,R(X))))
LAW(rat_half_add,
  Symbol div=require_rational_div(s);Symbol add=require_rational_add(s);Symbol two=definition_symbol(s,"set.Two");
  ,EQ(ADD(DIV(ONE,R(two)),DIV(ONE,R(two))),ONE))
LAW(rat_reduce_one,
  Symbol div=require_rational_div(s);Symbol two=definition_symbol(s,"set.Two");
  ,EQ(DIV(R(two),R(two)),ONE))

static const DefinitionChallenge challenges[]={
  {"kuratowski-unpair","Set pair decoding returns both logical coordinates",{"challenge.rational.kuratowski-unpair.v1",NULL,2,0,challenge_kuratowski_unpair,NULL}},
  {"kuratowski-injective","Set pairs are injective without logical pair eta",{"challenge.rational.kuratowski-injective.v1",NULL,2,0,challenge_kuratowski_injective,NULL}},
  {"kuratowski-not-natural","A set pair is never a natural ordinal",{"challenge.rational.kuratowski-not-natural.v1",NULL,2,0,challenge_kuratowski_not_natural,NULL}},
  {"kuratowski-not-integer","A set pair with nonzero second coordinate is not an integer",{"challenge.rational.kuratowski-not-integer.v1",NULL,2,0,challenge_kuratowski_not_integer,NULL}},
  {"rat-pair-one","Denominator one is the numerator itself",{"challenge.rational.rat-pair-one.v1",NULL,1,0,challenge_rat_pair_one,NULL}},
  {"rat-pair-unpair","Fraction codes decode on integer/positive-natural inputs",{"challenge.rational.rat-pair-unpair.v1",NULL,2,0,challenge_rat_pair_unpair,NULL}},
  {"rat-pair-injective","Fraction coding is injective on its typed domain",{"challenge.rational.rat-pair-injective.v1",NULL,2,0,challenge_rat_pair_injective,NULL}},
  {"rat-pair-valid","Typed fraction codes are valid",{"challenge.rational.rat-pair-valid.v1",NULL,2,0,challenge_rat_pair_valid,NULL}},
  {"rat-pair-roundtrip","Decoding and encoding a valid code returns it",{"challenge.rational.rat-pair-roundtrip.v1",NULL,1,0,challenge_rat_pair_roundtrip,NULL}},
  {"rat-pair-components","Valid fraction coordinates have the required types",{"challenge.rational.rat-pair-components.v1",NULL,1,0,challenge_rat_pair_components,NULL}},
  {"rat-equivalent-reflexive","Fraction equivalence is reflexive on valid codes",{"challenge.rational.rat-equivalent-reflexive.v1",NULL,1,0,challenge_rat_equivalent_reflexive,NULL}},
  {"rat-equivalent-symmetric","Fraction equivalence is symmetric",{"challenge.rational.rat-equivalent-symmetric.v1",NULL,2,0,challenge_rat_equivalent_symmetric,NULL}},
  {"rat-equivalent-transitive","Fraction equivalence is transitive",{"challenge.rational.rat-equivalent-transitive.v1",NULL,2,0,challenge_rat_equivalent_transitive,NULL}},
  {"rat-pair-add-assoc","Raw fraction add is associative on valid codes",{"challenge.rational.rat-pair-add-assoc.v1",NULL,2,0,challenge_rat_pair_add_assoc,NULL}},
  {"rat-pair-mul-assoc","Raw fraction mul is associative on valid codes",{"challenge.rational.rat-pair-mul-assoc.v1",NULL,2,0,challenge_rat_pair_mul_assoc,NULL}},
  {"rat-pair-neg-valid","Raw negation preserves valid codes",{"challenge.rational.rat-pair-neg-valid.v1",NULL,1,0,challenge_rat_pair_neg_valid,NULL}},
  {"rat-pair-neg-congruence","Raw negation preserves equivalence",{"challenge.rational.rat-pair-neg-congruence.v1",NULL,2,0,challenge_rat_pair_neg_congruence,NULL}},
  {"rat-pair-neg-normalize","Normalization commutes with raw negation",{"challenge.rational.rat-pair-neg-normalize.v1",NULL,1,0,challenge_rat_pair_neg_normalize,NULL}},
  {"rat-pair-add-neg","Raw additive inverses normalize to zero",{"challenge.rational.rat-pair-add-neg.v1",NULL,1,0,challenge_rat_pair_add_neg,NULL}},
  {"rat-pair-neg-involution","Raw negation is an involution on valid codes",{"challenge.rational.rat-pair-neg-involution.v1",NULL,1,0,challenge_rat_pair_neg_involution,NULL}},
  {"rat-pair-distributive","Raw distribution preserves fraction equivalence",{"challenge.rational.rat-pair-distributive.v1",NULL,2,0,challenge_rat_pair_distributive,NULL}},
  {"rat-pair-inv-valid","Raw reciprocal preserves valid fraction codes",{"challenge.rational.rat-pair-inv-valid.v1",NULL,1,0,challenge_rat_pair_inv_valid,NULL}},
  {"rat-pair-mul-inv","Nonzero raw fractions multiply by their reciprocal to represent one",{"challenge.rational.rat-pair-mul-inv.v1",NULL,1,0,challenge_rat_pair_mul_inv,NULL}},
  {"rat-pair-pos-valid","Raw positive part preserves validity",{"challenge.rational.rat-pair-pos-valid.v1",NULL,1,0,challenge_rat_pair_pos_valid,NULL}},
  {"rat-pair-pos-congruence","Raw positive part preserves equivalence",{"challenge.rational.rat-pair-pos-congruence.v1",NULL,2,0,challenge_rat_pair_pos_congruence,NULL}},
  {"rat-pair-pos-normalize","Positive part commutes with normalization",{"challenge.rational.rat-pair-pos-normalize.v1",NULL,1,0,challenge_rat_pair_pos_normalize,NULL}},
  {"rat-pair-pos-idempotent","Raw positive part is idempotent",{"challenge.rational.rat-pair-pos-idempotent.v1",NULL,1,0,challenge_rat_pair_pos_idempotent,NULL}},
  {"rat-add-raw","Rational add agrees with raw fraction arithmetic after normalization",{"challenge.rational.rat-add-raw.v2",NULL,2,0,challenge_rat_add_raw,NULL}},
  {"rat-mul-raw","Rational mul agrees with raw fraction arithmetic after normalization",{"challenge.rational.rat-mul-raw.v2",NULL,2,0,challenge_rat_mul_raw,NULL}},

  {"rat-pair-add-valid","Raw fraction add preserves valid fraction codes",{"challenge.rational.rat-pair-add-valid.v1",NULL,2,0,challenge_rat_pair_add_valid,NULL}},
  {"rat-pair-add-congruence","Raw fraction add preserves fraction equivalence",{"challenge.rational.rat-pair-add-congruence.v1",NULL,2,0,challenge_rat_pair_add_congruence,NULL}},
  {"rat-pair-add-normalize","Raw fraction add commutes with normalization of its inputs",{"challenge.rational.rat-pair-add-normalize.v1",NULL,2,0,challenge_rat_pair_add_normalize,NULL}},
  {"rat-pair-mul-valid","Raw fraction mul preserves valid fraction codes",{"challenge.rational.rat-pair-mul-valid.v1",NULL,2,0,challenge_rat_pair_mul_valid,NULL}},
  {"rat-pair-mul-congruence","Raw fraction mul preserves fraction equivalence",{"challenge.rational.rat-pair-mul-congruence.v1",NULL,2,0,challenge_rat_pair_mul_congruence,NULL}},
  {"rat-pair-mul-normalize","Raw fraction mul commutes with normalization of its inputs",{"challenge.rational.rat-pair-mul-normalize.v1",NULL,2,0,challenge_rat_pair_mul_normalize,NULL}},
  {"rat-least-denominator-positive","Least denominator is a positive natural",{"challenge.rational.rat-least-denominator-positive.v1",NULL,1,0,challenge_rat_least_denominator_positive,NULL}},
  {"rat-normalize-equivalent","Normalization preserves the represented fraction",{"challenge.rational.rat-normalize-equivalent.v1",NULL,1,0,challenge_rat_normalize_equivalent,NULL}},
  {"rat-normalize-minimal","Normalized denominator is no greater than any equivalent denominator",{"challenge.rational.rat-normalize-minimal.v1",NULL,2,0,challenge_rat_normalize_minimal,NULL}},
  {"rat-normalize-unique","Equivalent fractions have the same normal form",{"challenge.rational.rat-normalize-unique.v1",NULL,2,0,challenge_rat_normalize_unique,NULL}},
  {"rat-normalize-idempotent","Normalization is idempotent on valid codes",{"challenge.rational.rat-normalize-idempotent.v1",NULL,1,0,challenge_rat_normalize_idempotent,NULL}},
  {"rat-normalize-closed","Normalization of a valid code is rational",{"challenge.rational.rat-normalize-closed.v1",NULL,1,0,challenge_rat_normalize_closed,NULL}},
  {"rational-minimal","A rational has least positive denominator",{"challenge.rational.rational-minimal.v1",NULL,2,0,challenge_rational_minimal,NULL}},
  {"rational-unique","Equivalent canonical rationals are equal",{"challenge.rational.rational-unique.v1",NULL,2,0,challenge_rational_unique,NULL}},
  {"rational-integer","Every integer is already a rational",{"challenge.rational.rational-integer.v1",NULL,1,0,challenge_rational_integer,NULL}},
  {"to-rat-closed","toRat always returns a rational",{"challenge.rational.to-rat-closed.v1",NULL,1,0,challenge_to_rat_closed,NULL}},
  {"to-rat-identity","toRat fixes rationals",{"challenge.rational.to-rat-identity.v1",NULL,1,0,challenge_to_rat_identity,NULL}},
  {"to-rat-outside","toRat is zero outside canonical rationals",{"challenge.rational.to-rat-outside.v1",NULL,1,0,challenge_to_rat_outside,NULL}},
  {"to-rat-idempotent","toRat is idempotent",{"challenge.rational.to-rat-idempotent.v1",NULL,1,0,challenge_to_rat_idempotent,NULL}},
  {"to-rat-integer","toRat fixes integers",{"challenge.rational.to-rat-integer.v1",NULL,1,0,challenge_to_rat_integer,NULL}},
  {"rat-neg-closed","neg returns a rational",{"challenge.rational.rat-neg-closed.v2",NULL,1,0,challenge_rat_neg_closed,NULL}},
  {"rat-neg-normalize","neg depends only on toRat inputs",{"challenge.rational.rat-neg-normalize.v2",NULL,1,0,challenge_rat_neg_normalize,NULL}},
  {"rat-add-closed","add returns a rational",{"challenge.rational.rat-add-closed.v2",NULL,2,0,challenge_rat_add_closed,NULL}},
  {"rat-add-normalize","add depends only on toRat inputs",{"challenge.rational.rat-add-normalize.v2",NULL,2,0,challenge_rat_add_normalize,NULL}},
  {"rat-sub-closed","sub returns a rational",{"challenge.rational.rat-sub-closed.v3",NULL,2,0,challenge_rat_sub_closed,NULL}},
  {"rat-sub-normalize","sub depends only on toRat inputs",{"challenge.rational.rat-sub-normalize.v3",NULL,2,0,challenge_rat_sub_normalize,NULL}},
  {"rat-mul-closed","mul returns a rational",{"challenge.rational.rat-mul-closed.v2",NULL,2,0,challenge_rat_mul_closed,NULL}},
  {"rat-mul-normalize","mul depends only on toRat inputs",{"challenge.rational.rat-mul-normalize.v2",NULL,2,0,challenge_rat_mul_normalize,NULL}},
  {"rat-inv-closed","inv returns a rational",{"challenge.rational.rat-inv-closed.v2",NULL,1,0,challenge_rat_inv_closed,NULL}},
  {"rat-inv-normalize","inv depends only on toRat inputs",{"challenge.rational.rat-inv-normalize.v2",NULL,1,0,challenge_rat_inv_normalize,NULL}},
  {"rat-div-closed","div returns a rational",{"challenge.rational.rat-div-closed.v3",NULL,2,0,challenge_rat_div_closed,NULL}},
  {"rat-div-normalize","div depends only on toRat inputs",{"challenge.rational.rat-div-normalize.v3",NULL,2,0,challenge_rat_div_normalize,NULL}},
  {"rat-pos-closed","pos returns a rational",{"challenge.rational.rat-pos-closed.v2",NULL,1,0,challenge_rat_pos_closed,NULL}},
  {"rat-pos-normalize","pos depends only on toRat inputs",{"challenge.rational.rat-pos-normalize.v2",NULL,1,0,challenge_rat_pos_normalize,NULL}},
  {"rat-min-closed","min returns a rational",{"challenge.rational.rat-min-closed.v3",NULL,2,0,challenge_rat_min_closed,NULL}},
  {"rat-min-normalize","min depends only on toRat inputs",{"challenge.rational.rat-min-normalize.v3",NULL,2,0,challenge_rat_min_normalize,NULL}},
  {"rat-max-closed","max returns a rational",{"challenge.rational.rat-max-closed.v3",NULL,2,0,challenge_rat_max_closed,NULL}},
  {"rat-max-normalize","max depends only on toRat inputs",{"challenge.rational.rat-max-normalize.v3",NULL,2,0,challenge_rat_max_normalize,NULL}},
  {"rat-add-zero","Addition with zero normalizes",{"challenge.rational.rat-add-zero.v2",NULL,1,0,challenge_rat_add_zero,NULL}},
  {"rat-add-comm","Rational addition is commutative",{"challenge.rational.rat-add-comm.v2",NULL,2,0,challenge_rat_add_comm,NULL}},
  {"rat-add-assoc","Rational addition is associative",{"challenge.rational.rat-add-assoc.v2",NULL,2,0,challenge_rat_add_assoc,NULL}},
  {"rat-add-neg","Additive inverse law",{"challenge.rational.rat-add-neg.v3",NULL,1,0,challenge_rat_add_neg,NULL}},
  {"rat-neg-involution","Double negation normalizes",{"challenge.rational.rat-neg-involution.v2",NULL,1,0,challenge_rat_neg_involution,NULL}},
  {"rat-neg-add","Negation preserves addition",{"challenge.rational.rat-neg-add.v3",NULL,2,0,challenge_rat_neg_add,NULL}},
  {"rat-sub-self","Subtracting an object from itself gives zero",{"challenge.rational.rat-sub-self.v3",NULL,1,0,challenge_rat_sub_self,NULL}},
  {"rat-sub-add","Subtraction cancels addition",{"challenge.rational.rat-sub-add.v3",NULL,2,0,challenge_rat_sub_add,NULL}},
  {"rat-mul-zero","Zero annihilates multiplication",{"challenge.rational.rat-mul-zero.v2",NULL,1,0,challenge_rat_mul_zero,NULL}},
  {"rat-mul-one","Multiplication by one normalizes",{"challenge.rational.rat-mul-one.v2",NULL,1,0,challenge_rat_mul_one,NULL}},
  {"rat-mul-comm","Rational multiplication is commutative",{"challenge.rational.rat-mul-comm.v2",NULL,2,0,challenge_rat_mul_comm,NULL}},
  {"rat-mul-assoc","Rational multiplication is associative",{"challenge.rational.rat-mul-assoc.v2",NULL,2,0,challenge_rat_mul_assoc,NULL}},
  {"rat-distributive","Multiplication distributes over addition",{"challenge.rational.rat-distributive.v2",NULL,2,0,challenge_rat_distributive,NULL}},
  {"rat-unit-nonzero","A factor of a product equal to one is nonzero after totalization",{"challenge.rational.rat-unit-nonzero.v1",NULL,2,0,challenge_rat_unit_nonzero,NULL}},
  {"rat-inverse-unique","Multiplicative inverses are unique after totalization",{"challenge.rational.rat-inverse-unique.v1",NULL,2,0,challenge_rat_inverse_unique,NULL}},
  {"rat-max-cases","Maximum selects a normalized endpoint",{"challenge.rational.rat-max-cases.v1",NULL,2,0,challenge_rat_max_cases,NULL}},
  {"rat-nonnegative-nonzero-positive","A nonnegative nonzero value is positive",{"challenge.rational.rat-nonnegative-nonzero-positive.v1",NULL,1,0,challenge_rat_nonnegative_nonzero_positive,NULL}},
  {"rat-positive-product","A product of positive values is positive",{"challenge.rational.rat-positive-product.v1",NULL,2,0,challenge_rat_positive_product,NULL}},
  {"rat-signed-product","Multiplication decomposes into positive-part products",{"challenge.rational.rat-signed-product.v1",NULL,2,0,challenge_rat_signed_product,NULL}},
  {"rat-positive-add","Sums of positive rationals are positive",{"challenge.rational.rat-positive-add.v1",NULL,2,0,challenge_rat_positive_add,NULL}},
  {"rat-positive-scale","Positive multiplication preserves strict comparison",{"challenge.rational.rat-positive-scale.v1",NULL,2,0,challenge_rat_positive_scale,NULL}},
  {"rat-add-dense","Sums can be approximated strictly in both summands",{"challenge.rational.rat-add-dense.v1",NULL,2,0,challenge_rat_add_dense,NULL}},
  {"rat-product-dense","Positive products can be approximated from below",{"challenge.rational.rat-product-dense.v1",NULL,2,0,challenge_rat_product_dense,NULL}},
  {"rat-inv-neg","Reciprocal commutes with negation",{"challenge.rational.rat-inv-neg.v1",NULL,1,0,challenge_rat_inv_neg,NULL}},
  {"rat-less-le-transitive","Strict then weak comparison is strict",{"challenge.rational.rat-less-le-transitive.v1",NULL,2,0,challenge_rat_less_le_transitive,NULL}},
  {"rat-le-less-transitive","Weak then strict comparison is strict",{"challenge.rational.rat-le-less-transitive.v1",NULL,2,0,challenge_rat_le_less_transitive,NULL}},
  {"rat-less-integer","Strict order agrees with integer order",{"challenge.rational.rat-less-integer.v1",NULL,2,0,challenge_rat_less_integer,NULL}},
  {"rat-le-integer","Order agrees with integer order",{"challenge.rational.rat-le-integer.v1",NULL,2,0,challenge_rat_le_integer,NULL}},
  {"rat-positive-natural-bound","A positive natural is at least one",{"challenge.rational.rat-positive-natural-bound.v1",NULL,1,0,challenge_rat_positive_natural_bound,NULL}},
  {"rat-natural-upper","Positive part of the numerator bounds a rational",{"challenge.rational.rat-natural-upper.v1",NULL,1,0,challenge_rat_natural_upper,NULL}},
  {"rat-natural-successor","Natural successor is rational addition of one",{"challenge.rational.rat-natural-successor.v1",NULL,1,0,challenge_rat_natural_successor,NULL}},
  {"rat-progression-successor","A natural successor advances a rational progression by its step",{"challenge.rational.rat-progression-successor.v1",NULL,2,0,challenge_rat_progression_successor,NULL}},
  {"rat-relative-gap","A positive anchor controls relative approximation at larger points",{"challenge.rational.rat-relative-gap.v1",NULL,2,0,challenge_rat_relative_gap,NULL}},
  {"rat-progression-bound","A positive rational progression exceeds any bound",{"challenge.rational.rat-progression-bound.v1",NULL,2,0,challenge_rat_progression_bound,NULL}},
  {"rat-natural-bound","Every rational has an explicit strict natural bound",{"challenge.rational.rat-natural-bound.v1",NULL,1,0,challenge_rat_natural_bound,NULL}},
  {"rat-numerator-product","Multiplication by the denominator gives the numerator",{"challenge.rational.rat-numerator-product.v1",NULL,1,0,challenge_rat_numerator_product,NULL}},
  {"rat-inv-positive","Reciprocals of positive rationals are positive",{"challenge.rational.rat-inv-positive.v1",NULL,1,0,challenge_rat_inv_positive,NULL}},
  {"rat-inv-strict-antitone","Reciprocal strictly reverses positive order",{"challenge.rational.rat-inv-strict-antitone.v1",NULL,2,0,challenge_rat_inv_strict_antitone,NULL}},
  {"rat-inv-antitone","Reciprocal reverses order on positive rationals",{"challenge.rational.rat-inv-antitone.v1",NULL,2,0,challenge_rat_inv_antitone,NULL}},
  {"rat-inv-zero","The total inverse sends zero to zero",{"challenge.rational.rat-inv-zero.v2",NULL,0,0,challenge_rat_inv_zero,NULL}},
  {"rat-inv-involution","Double inversion normalizes",{"challenge.rational.rat-inv-involution.v2",NULL,1,0,challenge_rat_inv_involution,NULL}},
  {"rat-inv-mul","Inverse of a product is the product of inverses",{"challenge.rational.rat-inv-mul.v3",NULL,2,0,challenge_rat_inv_mul,NULL}},
  {"rat-mul-inv","Nonzero rationals have multiplicative inverses",{"challenge.rational.rat-mul-inv.v3",NULL,1,0,challenge_rat_mul_inv,NULL}},
  {"rat-div-self","Self division is one except at normalized zero",{"challenge.rational.rat-div-self.v3",NULL,1,0,challenge_rat_div_self,NULL}},
  {"rat-div-zero","Division by zero is zero",{"challenge.rational.rat-div-zero.v3",NULL,1,0,challenge_rat_div_zero,NULL}},
  {"rat-pos-idempotent","Positive part is idempotent",{"challenge.rational.rat-pos-idempotent.v2",NULL,1,0,challenge_rat_pos_idempotent,NULL}},
  {"rat-pos-decompose","Positive and negative parts reconstruct a rational",{"challenge.rational.rat-pos-decompose.v3",NULL,1,0,challenge_rat_pos_decompose,NULL}},
  {"rat-pos-disjoint","Positive and negative parts have zero product",{"challenge.rational.rat-pos-disjoint.v3",NULL,1,0,challenge_rat_pos_disjoint,NULL}},
  {"rat-pos-add","The sum of positive parts is nonnegative",{"challenge.rational.rat-pos-add.v3",NULL,2,0,challenge_rat_pos_add,NULL}},
  {"rat-pos-nonnegative","Positive parts are nonnegative in the min order",{"challenge.rational.rat-pos-nonnegative.v3",NULL,1,0,challenge_rat_pos_nonnegative,NULL}},
  {"rat-min-idempotent","min of repeated arguments normalizes",{"challenge.rational.rat-min-idempotent.v3",NULL,1,0,challenge_rat_min_idempotent,NULL}},
  {"rat-min-cases","min selects one normalized endpoint",{"challenge.rational.rat-min-cases.v1",NULL,2,0,challenge_rat_min_cases,NULL}},
  {"rat-le-reflexive","Rational non-strict order is reflexive",{"challenge.rational.rat-le-reflexive.v1",NULL,1,0,challenge_rat_le_reflexive,NULL}},
  {"rat-le-total","Rational non-strict order is total",{"challenge.rational.rat-le-total.v1",NULL,2,0,challenge_rat_le_total,NULL}},
  {"rat-le-antisymmetric","Mutual comparison identifies normalized rationals",{"challenge.rational.rat-le-antisymmetric.v1",NULL,2,0,challenge_rat_le_antisymmetric,NULL}},
  {"rat-le-transitive","Rational comparison is transitive",{"challenge.rational.rat-le-transitive.v1",NULL,2,0,challenge_rat_le_transitive,NULL}},
  {"rat-le-translate","Translation preserves and reflects comparison",{"challenge.rational.rat-le-translate.v1",NULL,2,0,challenge_rat_le_translate,NULL}},
  {"rat-le-add","Add two non-strict inequalities",{"challenge.rational.rat-le-add.v1",NULL,2,0,challenge_rat_le_add,NULL}},
  {"rat-le-scale","Scale an inequality by a positive part",{"challenge.rational.rat-le-scale.v1",NULL,2,0,challenge_rat_le_scale,NULL}},
  {"rat-less-le","Strict comparison implies non-strict comparison",{"challenge.rational.rat-less-le.v1",NULL,2,0,challenge_rat_less_le,NULL}},
  {"rat-mul-cancel","Cancel a nonzero rational factor",{"challenge.rational.rat-mul-cancel.v1",NULL,2,0,challenge_rat_mul_cancel,NULL}},
  {"rat-less-add","Add a strict and a non-strict inequality",{"challenge.rational.rat-less-add.v1",NULL,2,0,challenge_rat_less_add,NULL}},
  {"rat-less-scale","Nonzero positive scaling preserves strictness",{"challenge.rational.rat-less-scale.v1",NULL,2,0,challenge_rat_less_scale,NULL}},
  {"rat-eq-order","Equality is mutual comparison of normalized values",{"challenge.rational.rat-eq-order.v1",NULL,2,0,challenge_rat_eq_order,NULL}},
  {"rat-less-translate","Translation preserves strict comparison",{"challenge.rational.rat-less-translate.v1",NULL,2,0,challenge_rat_less_translate,NULL}},
  {"rat-le-difference","Move a weak inequality to a difference against zero",{"challenge.rational.rat-le-difference.v1",NULL,2,0,challenge_rat_le_difference,NULL}},
  {"rat-less-difference","Move a strict inequality to a difference against zero",{"challenge.rational.rat-less-difference.v1",NULL,2,0,challenge_rat_less_difference,NULL}},
  {"rat-less-transitive","Strict rational order is transitive",{"challenge.rational.rat-less-transitive.v1",NULL,2,0,challenge_rat_less_transitive,NULL}},
  {"rat-predecessor-less","Subtracting one strictly decreases a rational",{"challenge.rational.rat-predecessor-less.v1",NULL,1,0,challenge_rat_predecessor_less,NULL}},
  {"rat-midpoint-closed","Midpoints are rational",{"challenge.rational.rat-midpoint-closed.v1",NULL,2,0,challenge_rat_midpoint_closed,NULL}},
  {"rat-midpoint-double","Twice the midpoint is the sum",{"challenge.rational.rat-midpoint-double.v1",NULL,2,0,challenge_rat_midpoint_double,NULL}},
  {"rat-midpoint-between","The midpoint lies strictly between ordered endpoints",{"challenge.rational.rat-midpoint-between.v1",NULL,2,0,challenge_rat_midpoint_between,NULL}},
  {"rat-less-irreflexive","A rational is never strictly less than itself",{"challenge.rational.rat-less-irreflexive.v1",NULL,1,0,challenge_rat_less_irreflexive,NULL}},
  {"rat-min-comm","min is commutative",{"challenge.rational.rat-min-comm.v3",NULL,2,0,challenge_rat_min_comm,NULL}},
  {"rat-min-assoc","min is associative",{"challenge.rational.rat-min-assoc.v3",NULL,2,0,challenge_rat_min_assoc,NULL}},
  {"rat-min-absorption","min absorption",{"challenge.rational.rat-min-absorption.v3",NULL,2,0,challenge_rat_min_absorption,NULL}},
  {"rat-min-translate","min commutes with translation",{"challenge.rational.rat-min-translate.v3",NULL,2,0,challenge_rat_min_translate,NULL}},
  {"rat-max-idempotent","max of repeated arguments normalizes",{"challenge.rational.rat-max-idempotent.v3",NULL,1,0,challenge_rat_max_idempotent,NULL}},
  {"rat-max-comm","max is commutative",{"challenge.rational.rat-max-comm.v3",NULL,2,0,challenge_rat_max_comm,NULL}},
  {"rat-max-assoc","max is associative",{"challenge.rational.rat-max-assoc.v3",NULL,2,0,challenge_rat_max_assoc,NULL}},
  {"rat-max-absorption","max absorption",{"challenge.rational.rat-max-absorption.v3",NULL,2,0,challenge_rat_max_absorption,NULL}},
  {"rat-max-translate","max commutes with translation",{"challenge.rational.rat-max-translate.v3",NULL,2,0,challenge_rat_max_translate,NULL}},
  {"rat-min-mul-nonnegative","Min commutes with multiplication by a positive part",{"challenge.rational.rat-min-mul-nonnegative.v3",NULL,2,0,challenge_rat_min_mul_nonnegative,NULL}},
  {"rat-add-integer","add agrees with integer arithmetic",{"challenge.rational.rat-add-integer.v3",NULL,2,0,challenge_rat_add_integer,NULL}},
  {"rat-sub-integer","sub agrees with integer arithmetic",{"challenge.rational.rat-sub-integer.v4",NULL,2,0,challenge_rat_sub_integer,NULL}},
  {"rat-mul-integer","mul agrees with integer arithmetic",{"challenge.rational.rat-mul-integer.v3",NULL,2,0,challenge_rat_mul_integer,NULL}},
  {"rat-min-integer","min agrees with integer arithmetic",{"challenge.rational.rat-min-integer.v4",NULL,2,0,challenge_rat_min_integer,NULL}},
  {"rat-max-integer","max agrees with integer arithmetic",{"challenge.rational.rat-max-integer.v4",NULL,2,0,challenge_rat_max_integer,NULL}},
  {"rat-neg-integer","Negation agrees with integer negation",{"challenge.rational.rat-neg-integer.v3",NULL,1,0,challenge_rat_neg_integer,NULL}},
  {"rat-pos-integer","Positive part agrees with toNat on integers",{"challenge.rational.rat-pos-integer.v3",NULL,1,0,challenge_rat_pos_integer,NULL}},
  {"rat-half-add","One half plus one half is one",{"challenge.rational.rat-half-add.v3",NULL,0,0,challenge_rat_half_add,NULL}},
  {"rat-reduce-one","Two divided by two is the existing integer one",{"challenge.rational.rat-reduce-one.v2",NULL,0,0,challenge_rat_reduce_one,NULL}},
};
const DefinitionChallenge *rational_challenges(size_t *count) { *count=sizeof(challenges)/sizeof(*challenges);return challenges; }
const DefinitionChallenge *rational_challenge(const char *name) {
  size_t count;const DefinitionChallenge *list=rational_challenges(&count);
  for (size_t i=0;i<count;++i) if (!strcmp(name,list[i].name)) return list+i;
  return NULL;
}
