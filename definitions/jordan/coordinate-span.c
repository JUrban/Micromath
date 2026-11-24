#include "internal.h"
#include "complementary-arcs.h"

static Symbol halfplane_open_law(DefinitionState *s,unsigned direction) {
  Symbol half=direction==0?require_right_halfplane(s):direction==1?require_left_halfplane(s):direction==2?require_upper_halfplane(s):require_lower_halfplane(s);
  return E(U(require_plane_open(s),U(half,R(X))));
}
static Symbol right_halfplane_open(DefinitionState *s){return halfplane_open_law(s,0);}
static Symbol left_halfplane_open(DefinitionState *s){return halfplane_open_law(s,1);}
static Symbol upper_halfplane_open(DefinitionState *s){return halfplane_open_law(s,2);}
static Symbol lower_halfplane_open(DefinitionState *s){return halfplane_open_law(s,3);}
JORDAN_LAW("right-halfplane-open","The right coordinate half-plane is open",right_halfplane_open);
JORDAN_LAW("left-halfplane-open","The left coordinate half-plane is open",left_halfplane_open);
JORDAN_LAW("upper-halfplane-open","The upper coordinate half-plane is open",upper_halfplane_open);
JORDAN_LAW("lower-halfplane-open","The lower coordinate half-plane is open",lower_halfplane_open);
/* X=set, Y=(level,(lower point,upper point)). */
static Symbol connected_coordinate_intermediate(DefinitionState *s,bool imaginary) {
  Operations o=operations(s);Symbol coord=imaginary?require_complex_imag_part(s):require_complex_real_part(s),lt=require_real_less(s),conn=require_plane_connected(s),real=require_real(s);
  const DefinitionExpr *c=P0(R(Y)),*a=P0(P1(R(Y))),*b=P1(P1(R(Y)));
  return E(IMP(AND(U(conn,R(X)),AND(U(real,c),AND(AND(IN(a,R(X)),IN(b,R(X))),AND(A(lt,U(coord,a),c),A(lt,c,U(coord,b)))))),EA(IN(B,L(R(X))),EQ(U(coord,B),L(c)))));
}
static Symbol connected_real_intermediate(DefinitionState *s){return connected_coordinate_intermediate(s,false);}
static Symbol connected_imag_intermediate(DefinitionState *s){return connected_coordinate_intermediate(s,true);}
JORDAN_LAW("connected-real-intermediate","A connected complex set attains every strict intermediate real coordinate",connected_real_intermediate);
JORDAN_LAW("connected-imag-intermediate","A connected complex set attains every strict intermediate imaginary coordinate",connected_imag_intermediate);
/* X=set, Y=(arc decomposition,constant coordinate). */
static Symbol arc_decomposition_not_flat(DefinitionState *s,bool imaginary) {
  Operations o=operations(s);Symbol coord=imaginary?require_complex_imag_part(s):require_complex_real_part(s),decomp=require_arc_decomposition(s);
  const DefinitionExpr *flat=AI(IN(B,L(R(X))),EQ(U(coord,B),L(P1(R(Y)))));
  return E(IMP(AND(A(decomp,R(X),P0(R(Y))),flat),ZERO));
}
static Symbol arc_decomposition_not_horizontal(DefinitionState *s){return arc_decomposition_not_flat(s,true);}
static Symbol arc_decomposition_not_vertical(DefinitionState *s){return arc_decomposition_not_flat(s,false);}
JORDAN_LAW("arc-decomposition-not-horizontal","Two complementary simple arcs cannot lie on a horizontal line",arc_decomposition_not_horizontal);
JORDAN_LAW("arc-decomposition-not-vertical","Two complementary simple arcs cannot lie on a vertical line",arc_decomposition_not_vertical);
static Symbol closed_curve_positive_span(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_simple_closed_curve(s),image=require_curve_image(s),extrema=require_coordinate_extrema(s),lt=require_real_less(s),re=require_complex_real_part(s),im=require_complex_imag_part(s);
  return E(IMP(AND(U(simple,R(X)),A(extrema,U(image,R(X)),R(Y))),AND(A(lt,U(re,P0(P0(R(Y)))),U(re,P1(P0(R(Y))))),A(lt,U(im,P0(P1(R(Y)))),U(im,P1(P1(R(Y))))))));
}
JORDAN_LAW("closed-curve-positive-span","Both attained coordinate spans of a simple closed curve are strictly positive",closed_curve_positive_span);
