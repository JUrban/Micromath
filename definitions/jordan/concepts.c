#include "internal.h"

static Symbol simple_closed_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),interval=require_real_half_unit_interval(s),apply=require_graph_apply(s);
  const DefinitionExpr *a=P0(B),*b=P1(B),*f=L(R(X));
  const DefinitionExpr *injective=AI(AND(IN(a,R(interval)),IN(b,R(interval))),
    IMP(EQ(A(apply,f,a),A(apply,f,b)),EQ(a,b)));
  return E(AND(U(continuous,R(X)),AND(EQ(A(apply,R(X),ZERO),A(apply,R(X),ONE)),injective)));
}
GET(require_simple_closed_curve,"simpleClosedCurve",1,simple_closed_curve)
static Symbol two_components(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),connected=require_plane_connected(s);
  Symbol disjoint=definition_symbol(s,"set.Disjoint"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  return E(AND(AND(U(open,a),U(open,b)),AND(AND(U(connected,a),U(connected,b)),
    AND(AND(NOT(EQ(a,ZERO)),NOT(EQ(b,ZERO))),AND(A(disjoint,a,b),EQ(A(join,a,b),R(X)))))));
}
GET(require_two_plane_components,"twoComponentsC",2,two_components)
static Symbol two_path_components(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_path_joined(s);
  const DefinitionExpr *p=P0(R(Y)),*q=P1(R(Y));
  const DefinitionExpr *cover=AI(IN(B,L(R(X))),OR(A(joined,PAIR(L(p),B),L(R(X))),A(joined,PAIR(L(q),B),L(R(X)))));
  return E(AND(AND(IN(p,R(X)),IN(q,R(X))),AND(NOT(A(joined,R(Y),R(X))),cover)));
}
GET(require_two_path_components,"twoPathComponentsC",2,two_path_components)
static Symbol jordan_curve(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_simple_closed_curve(s),image=require_curve_image(s);
  Symbol complement=require_plane_complement(s),two=require_two_plane_components(s);
  return E(IMP(U(simple,R(X)),EX(A(two,U(complement,U(image,L(R(X)))),B))));
}

/* Named statements in the public catalogue. */
JORDAN_LAW("jordan-curve","A simple closed curve has exactly two complementary components",jordan_curve);

/* One quantified triple: no three points belong to pairwise distinct path
 * components. This is only an upper bound; nonemptiness/separation is separate. */
static Symbol at_most_two_path_components(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_path_joined(s);
  const DefinitionExpr *p=P0(P0(B)),*q=P1(P0(B)),*z=P1(B),*ambient=L(R(X));
  return E(AI(AND(AND(IN(p,ambient),IN(q,ambient)),IN(z,ambient)),OR(A(joined,PAIR(p,q),ambient),OR(A(joined,PAIR(p,z),ambient),A(joined,PAIR(q,z),ambient)))));
}
GET(require_at_most_two_path_components,"atMostTwoPathComponentsC",1,at_most_two_path_components)
