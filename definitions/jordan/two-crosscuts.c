#include "internal.h"
#include "two-crosscuts.h"
#include "outer-crosscut.h"
#include "complementary-arcs.h"
#include "arc-surgery.h"

static Symbol two_crosscuts(DefinitionState *s) {
  Operations o=operations(s);
  Symbol outer=require_outer_crosscut(s),decomp=require_arc_decomposition(s),
         contacts=require_arc_target_contacts(s),image=require_curve_image(s),
         at=require_graph_apply(s),inter=require_intersection(s),
         upair=definition_symbol(s,"set.Upair"),
         disjoint=definition_symbol(s,"set.Disjoint"),
         re=require_complex_real_part(s),im=require_complex_imag_part(s),
         add=require_real_add(s),mul=require_real_mul(s),inv=require_real_inv(s),
         horizontal=require_horizontal_segment(s);
  const DefinitionExpr *q=P0(R(X)),*e=P1(R(X)),*ab=P0(R(Y)),
                       *a=P0(ab),*b=P1(ab),*j=P0(P1(R(Y))),*d=P1(P1(R(Y))),
                       *top=A(at,j,ZERO),*bottom=A(at,j,ONE),
                       *ends=A(upair,top,bottom),*d0=A(at,d,ZERO),*d1=A(at,d,ONE),
                       *height=A(mul,A(add,U(im,P0(P1(e))),U(im,P1(P1(e)))),U(inv,A(add,ONE,ONE))),
                       *h=A(horizontal,PAIR(U(re,P0(P0(e))),U(re,P1(P0(e)))),height);
  return E(AND(A(outer,R(X),j),
      AND(A(decomp,q,ab),
      AND(AND(EQ(A(at,a,ZERO),top),EQ(A(at,a,ONE),bottom)),
      AND(A(contacts,d,PAIR(U(image,a),U(image,b))),
      AND(EQ(A(inter,U(image,d),q),A(upair,d0,d1)),
      AND(AND(NOT(IN(d0,ends)),NOT(IN(d1,ends))),
      AND(SUBSET(U(image,d),U(image,h)),A(disjoint,U(image,d),U(image,j))))))))));
}
GET(require_two_crosscuts,"twoCrosscutsC",2,two_crosscuts)
static Symbol closed_curve_two_crosscuts(DefinitionState *s) {
  Operations o=operations(s);
  Symbol simple=require_simple_closed_curve(s),image=require_curve_image(s),
         extrema=require_coordinate_extrema(s),crosscuts=require_two_crosscuts(s);
  const DefinitionExpr *q=U(image,L(R(X))),*e=P0(B),*data=P1(B);
  return E(IMP(U(simple,R(X)),EA(A(extrema,q,e),A(crosscuts,PAIR(q,e),data))));
}
JORDAN_LAW("closed-curve-two-crosscuts",
    "A simple closed curve has disjoint outer and middle crosscuts, complementary boundary arcs, and exact endpoint contacts",
    closed_curve_two_crosscuts);
