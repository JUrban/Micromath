#include "internal.h"

/* Real-valued observations of a curve. Negation shares attained-minimum
 * reasoning with maxima; the graph domain remains all real parameters. */
static Symbol coordinate_curve(DefinitionState *s,unsigned axis,bool negative) {
  Operations o=operations(s);Symbol coord=axis?require_complex_imag_part(s):require_complex_real_part(s);
  Symbol graph=require_function_graph(s),reals=require_real_set(s),apply=require_graph_apply(s),neg=require_real_neg(s);
  const DefinitionExpr *value=U(coord,A(apply,L(R(X)),B));
  return E(A(graph,R(reals),negative?U(neg,value):value));
}
static Symbol real_coordinate_curve(DefinitionState *s){return coordinate_curve(s,0,false);}
static Symbol negative_real_coordinate_curve(DefinitionState *s){return coordinate_curve(s,0,true);}
static Symbol imag_coordinate_curve(DefinitionState *s){return coordinate_curve(s,1,false);}
static Symbol negative_imag_coordinate_curve(DefinitionState *s){return coordinate_curve(s,1,true);}
GET(require_real_coordinate_curve,"realCoordinateCurve",1,real_coordinate_curve)
GET(require_negative_real_coordinate_curve,"negativeRealCoordinateCurve",1,negative_real_coordinate_curve)
GET(require_imag_coordinate_curve,"imagCoordinateCurve",1,imag_coordinate_curve)
GET(require_negative_imag_coordinate_curve,"negativeImagCoordinateCurve",1,negative_imag_coordinate_curve)

static Symbol continuous_dominated(DefinitionState *s) {
  Operations o=operations(s);Symbol cont=require_real_complex_continuous(s),map=require_real_complex_map(s),real=require_real(s),apply=require_graph_apply(s),dist=require_plane_distance(s),le=require_real_le(s);
  const DefinitionExpr *a=P0(B),*b=P1(B);
  const DefinitionExpr *bound=AI(AND(U(real,a),U(real,b)),A(le,A(dist,A(apply,L(R(Y)),a),A(apply,L(R(Y)),b)),A(dist,A(apply,L(R(X)),a),A(apply,L(R(X)),b))));
  return E(IMP(AND(U(cont,R(X)),AND(U(map,R(Y)),bound)),U(cont,R(Y))));
}
JORDAN_LAW("continuous-dominated","A typed curve whose pairwise distances are dominated by a continuous curve is continuous",continuous_dominated);
static Symbol coordinate_continuous(DefinitionState *s,Symbol op) {
  Operations o=operations(s);Symbol cont=require_real_complex_continuous(s),rr=require_real_continuous(s);
  return E(IMP(U(cont,R(X)),U(rr,U(op,R(X)))));
}
static Symbol continuous_real_coordinate(DefinitionState *s){return coordinate_continuous(s,require_real_coordinate_curve(s));}
static Symbol continuous_negative_real_coordinate(DefinitionState *s){return coordinate_continuous(s,require_negative_real_coordinate_curve(s));}
static Symbol continuous_imag_coordinate(DefinitionState *s){return coordinate_continuous(s,require_imag_coordinate_curve(s));}
static Symbol continuous_negative_imag_coordinate(DefinitionState *s){return coordinate_continuous(s,require_negative_imag_coordinate_curve(s));}
JORDAN_LAW("continuous-real-coordinate","The real coordinate of a continuous curve is real continuous",continuous_real_coordinate);
JORDAN_LAW("continuous-negative-real-coordinate","The negated real coordinate of a continuous curve is real continuous",continuous_negative_real_coordinate);
JORDAN_LAW("continuous-imag-coordinate","The imaginary coordinate of a continuous curve is real continuous",continuous_imag_coordinate);
JORDAN_LAW("continuous-negative-imag-coordinate","The negated imaginary coordinate of a continuous curve is real continuous",continuous_negative_imag_coordinate);
static Symbol compact_real_minimum(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),reals=require_real_set(s),least=require_real_least(s),minimum=require_real_set_minimum(s);
  return E(IMP(AND(U(compact,R(X)),AND(SUBSET(R(X),R(reals)),NOT(EQ(R(X),ZERO)))),A(least,U(minimum,R(X)),R(X))));
}
JORDAN_LAW("compact-real-minimum","Every nonempty compact real set attains its selected minimum",compact_real_minimum);

static Symbol real_curve_minimum(DefinitionState *s) {
  Operations o=operations(s);Symbol rr=require_real_continuous(s),image=require_curve_image(s),minimum=require_real_set_minimum(s),least=require_real_least(s);
  const DefinitionExpr *range=U(image,R(X));
  return E(IMP(U(rr,R(X)),A(least,U(minimum,range),range)));
}
JORDAN_LAW("real-curve-minimum","A real-valued continuous curve attains its selected minimum on the unit interval",real_curve_minimum);

/* Y=((point attaining xmin, point attaining xmax),(ymin point,ymax point)).
 * Keeping points, not just scalar values, makes attainment directly usable. */
static Symbol coordinate_extrema(DefinitionState *s) {
  Operations o=operations(s);Symbol re=require_complex_real_part(s),im=require_complex_imag_part(s),le=require_real_le(s),complexes=require_complex_set(s);
  const DefinitionExpr *p[]={P0(P0(R(Y))),P1(P0(R(Y))),P0(P1(R(Y))),P1(P1(R(Y)))};
  const DefinitionExpr *members=AND(AND(IN(p[0],R(X)),IN(p[1],R(X))),AND(IN(p[2],R(X)),IN(p[3],R(X))));
  const DefinitionExpr *bounds=AI(IN(B,L(R(X))),AND(AND(A(le,U(re,L(p[0])),U(re,B)),A(le,U(re,B),U(re,L(p[1])))),AND(A(le,U(im,L(p[2])),U(im,B)),A(le,U(im,B),U(im,L(p[3]))))));
  return E(AND(SUBSET(R(X),R(complexes)),AND(members,bounds)));
}
GET(require_coordinate_extrema,"coordinateExtremaC",2,coordinate_extrema)
static Symbol curve_coordinate_extrema_build(DefinitionState *s,bool simple) {
  Operations o=operations(s);Symbol given=simple?require_simple_closed_curve(s):require_real_complex_continuous(s),image=require_curve_image(s),extrema=require_coordinate_extrema(s);
  return E(IMP(U(given,R(X)),EX(A(extrema,U(image,L(R(X))),B))));
}
static Symbol curve_coordinate_extrema(DefinitionState *s){return curve_coordinate_extrema_build(s,false);}
static Symbol closed_curve_coordinate_extrema(DefinitionState *s){return curve_coordinate_extrema_build(s,true);}
JORDAN_LAW("curve-coordinate-extrema","Continuous unit-interval curve images attain both extrema of both coordinates",curve_coordinate_extrema);
JORDAN_LAW("closed-curve-coordinate-extrema","A simple closed curve has attained bounds for both coordinates",closed_curve_coordinate_extrema);
