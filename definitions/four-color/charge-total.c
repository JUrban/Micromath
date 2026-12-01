#include "internal.h"
#include "charge-total.h"
#include "contracts.h"
#include "discharge-score.h"
#include "hubcap-assembly.h"
#include "definitions/numerals.h"

/* For a nonempty face use the ordinary nonemptiness witness. */
static Symbol face_representative(DefinitionState *s){
  Operations o=operations(s);Symbol choice=definition_symbol(s,"quant.Choice");
  return E(U(choice,NOT(IMP(IN(B,L(R(X))),IN(B,L(ZERO))))));
}
GET(require_map_face_representative,"mapFaceRepresentative",1,face_representative)

static Symbol discharge_face_total(DefinitionState *s){
  Operations o=operations(s);
  Symbol darts=require_map_darts(s),face=require_map_face(s),family=require_orbit_family(s),
    sum=require_integer_finite_set_sum(s),charge=require_map_discharge_charge(s),anchor=require_map_face_representative(s);
  const DefinitionExpr *faces=A(family,U(darts,R(X)),U(face,R(X)));
  return E(A(sum,faces,A(charge,L(R(X)),U(anchor,B))));
}
GET(require_map_discharge_face_total,"mapDischargeFaceTotal",1,discharge_face_total)

Symbol four_color_map_face_partition_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol darts=require_map_darts(s),face=require_map_face(s),family=require_orbit_family(s),
    finite=require_finite(s),big=definition_symbol(s,"set.Bigunion"),dis=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *D=U(darts,R(X)),*F=A(family,D,U(face,R(X))),*a=P0(B),*b=P1(B);
  const DefinitionExpr *pairs=AND(IN(a,L(F)),AND(IN(b,L(F)),NOT(EQ(a,b))));
  return E(AND(AND(U(finite,D),U(finite,F)),AND(EQ(U(big,F),D),AI(pairs,A(dis,a,b)))));
}

Symbol four_color_map_face_representative_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol darts=require_map_darts(s),face=require_map_face(s),family=require_orbit_family(s),
    rep=require_map_face_representative(s),orbit=require_map_face_orbit(s);
  const DefinitionExpr *D=U(darts,R(X)),*F=A(family,D,U(face,R(X))),*z=U(rep,R(Y));
  return E(IMP(IN(R(Y),F),AND(IN(z,R(Y)),AND(IN(z,D),EQ(A(orbit,R(X),z),R(Y))))));
}

Symbol four_color_map_discharge_class_charge_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol darts=require_map_darts(s),face=require_map_face(s),family=require_orbit_family(s),
    anchor=require_map_face_representative(s),charge=require_map_discharge_charge(s);
  const DefinitionExpr *D=U(darts,R(X)),*F=A(family,D,U(face,R(X))),*z=P1(R(Y)),*f=P0(R(Y));
  return E(IMP(AND(IN(f,F),IN(z,f)),EQ(A(charge,R(X),z),A(charge,R(X),U(anchor,f)))));
}

Symbol four_color_map_discharge_face_charge_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol darts=require_map_darts(s),face=require_map_face_orbit(s),charge=require_map_discharge_charge(s),
    score=require_map_discharge_score(s),card=require_nat_cardinality(s),sum=require_integer_finite_set_sum(s),
    add=require_integer_add(s),sub=require_integer_sub(s),mul=require_integer_mul(s);
  Symbol ten=definition_numeral_u64(s,10),sixty=definition_numeral_u64(s,60);
  const DefinitionExpr *f=A(face,R(X),R(Y)),*base=A(sub,R(sixty),A(mul,U(card,f),R(ten)));
  return E(IMP(IN(R(Y),U(darts,R(X))),EQ(A(charge,R(X),R(Y)),A(add,base,A(sum,f,A(score,L(R(X)),B))))));
}

Symbol four_color_map_discharge_score_conservation_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol darts=require_map_darts(s),score=require_map_discharge_score(s),sum=require_integer_finite_set_sum(s);
  return E(EQ(A(sum,U(darts,R(X)),A(score,L(R(X)),B)),ZERO));
}

Symbol four_color_map_discharge_face_total_body(DefinitionState *s){
  Operations o=operations(s);
  Symbol darts=require_map_darts(s),face=require_map_face(s),family=require_orbit_family(s),card=require_nat_cardinality(s),
    total=require_map_discharge_face_total(s),sub=require_integer_sub(s),mul=require_integer_mul(s);
  Symbol ten=definition_numeral_u64(s,10),sixty=definition_numeral_u64(s,60);
  const DefinitionExpr *D=U(darts,R(X)),*F=A(family,D,U(face,R(X)));
  return E(EQ(U(total,R(X)),A(sub,A(mul,U(card,F),R(sixty)),A(mul,U(card,D),R(ten)))));
}
