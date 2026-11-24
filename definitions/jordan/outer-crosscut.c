#include "internal.h"
#include "outer-crosscut.h"

static Symbol outer_crosscut(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),image=require_curve_image(s),at=require_graph_apply(s),im=require_complex_imag_part(s),re=require_complex_real_part(s),lt=require_real_less(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *set=P0(R(X)),*record=P1(R(X)),*hi=U(im,P1(P1(record))),*lo=U(im,P0(P1(record))),*right=U(re,P1(P0(record))),*p=A(at,R(Y),ZERO),*q=A(at,R(Y),ONE),*trace=U(image,R(Y));
  const DefinitionExpr *ends=AND(AND(IN(p,set),IN(q,set)),AND(EQ(U(im,p),hi),EQ(U(im,q),lo)));
  const DefinitionExpr *location=AI(IN(B,L(trace)),OR(OR(EQ(U(im,B),L(hi)),EQ(U(im,B),L(lo))),A(lt,L(right),U(re,B))));
  return E(AND(U(arc,R(Y)),AND(ends,AND(EQ(A(inter,trace,set),A(upair,p,q)),location))));
}
GET(require_outer_crosscut,"outerCrosscutC",2,outer_crosscut)
static Symbol closed_set_outer_crosscut(DefinitionState *s) {
  Operations o=operations(s);Symbol closed=require_plane_closed(s),extrema=require_coordinate_extrema(s),im=require_complex_imag_part(s),lt=require_real_less(s),crosscut=require_outer_crosscut(s);
  const DefinitionExpr *span=A(lt,U(im,P0(P1(R(Y)))),U(im,P1(P1(R(Y)))));
  return E(IMP(AND(U(closed,R(X)),AND(A(extrema,R(X),R(Y)),span)),EX(A(crosscut,PAIR(L(R(X)),L(R(Y))),B))));
}
JORDAN_LAW("closed-set-outer-crosscut","A closed set with attained coordinate bounds and positive vertical span has an outer crosscut",closed_set_outer_crosscut);
static Symbol closed_curve_outer_crosscut(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_simple_closed_curve(s),image=require_curve_image(s),extrema=require_coordinate_extrema(s),crosscut=require_outer_crosscut(s);
  const DefinitionExpr *set=U(image,L(R(X))),*record=P0(B),*arc=P1(B);
  return E(IMP(U(simple,R(X)),EA(A(extrema,set,record),A(crosscut,PAIR(set,record),arc))));
}
JORDAN_LAW("closed-curve-outer-crosscut","A simple closed curve has a top-to-bottom outer crosscut with exact endpoint contacts and coordinate bounds",closed_curve_outer_crosscut);
