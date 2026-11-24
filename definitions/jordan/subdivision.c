#include "internal.h"
#include "subdivision.h"

/* Reciprocal subdivision lengths can be made arbitrarily small, with a
 * prescribed lower bound on the natural number of pieces. */
static Symbol natural_reciprocal_small(DefinitionState *s) {
  Operations o=operations(s);
  Symbol nat=require_natural(s),inv=require_real_inv(s),lt=require_real_less(s);
  const DefinitionExpr *step=U(inv,B);
  return E(IMP(A(lt,ZERO,R(X)),
    EA(U(nat,B),AND(A(lt,L(R(Y)),B),
      AND(A(lt,ZERO,step),A(lt,step,L(R(X))))))));
}
JORDAN_LAW("natural-reciprocal-small","Natural reciprocal meshes are arbitrarily small beyond any prescribed lower bound",natural_reciprocal_small);

/* X=(curve,domain); Y=(tolerance,lower bound on subdivision count).
 * The weak parameter bound includes both endpoints of each mesh interval. */
static Symbol uniform_subdivision_control(DefinitionState *s) {
  Operations o=operations(s);
  Symbol uniform=require_real_complex_uniform(s),nat=require_natural(s),real=require_real(s),inv=require_real_inv(s),lt=require_real_less(s),le=require_real_le(s),abs=require_real_abs(s),sub=require_real_sub(s),apply=require_graph_apply(s),distance=require_plane_distance(s);
  const DefinitionExpr *f=V0,*domain=V1,*eps=P0(R(Y)),*lower=P1(R(Y)),*a=P0(B),*b=P1(B);
  const DefinitionExpr *close=AI(AND(AND(IN(a,L(L(domain))),IN(b,L(L(domain)))),A(le,U(abs,A(sub,a,b)),U(inv,L(B)))),
    A(lt,A(distance,A(apply,L(L(f)),a),A(apply,L(L(f)),b)),L(L(eps))));
  return E(IMP(AND(A(uniform,f,domain),AND(U(real,eps),A(lt,ZERO,eps))),
    EA(U(nat,B),AND(A(lt,L(lower),B),AND(A(lt,ZERO,U(inv,B)),close)))));
}
JORDAN_LAW("uniform-subdivision-control","A uniformly continuous map admits a natural subdivision controlling all pairs within one closed parameter mesh",uniform_subdivision_control);

static Symbol subdivision_point(DefinitionState *s) {
  Operations o=operations(s);
  return E(A(require_uniform_coordinate(s),R(X),PAIR(ZERO,U(require_real_inv(s),R(Y)))));
}
GET(require_subdivision_point,"subdivisionPointR",2,subdivision_point)
static Symbol subdivision_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol p=require_subdivision_point(s),lt=require_real_less(s);
  return E(IMP(A(lt,ZERO,R(X)),AND(EQ(A(p,ZERO,R(X)),ZERO),EQ(A(p,R(X),R(X)),ONE))));
}
JORDAN_LAW("subdivision-endpoints","Positive subdivisions start at zero and end at one",subdivision_endpoints);
static Symbol subdivision_step(DefinitionState *s) {
  Operations o=operations(s);Symbol p=require_subdivision_point(s),nat=require_natural(s),succ=require_successor(s),add=require_real_add(s),inv=require_real_inv(s);
  return E(IMP(U(nat,R(X)),EQ(A(p,U(succ,R(X)),R(Y)),A(add,R(p),U(inv,R(Y))))));
}
JORDAN_LAW("subdivision-step","Successive subdivision points differ by the reciprocal mesh",subdivision_step);
static Symbol subdivision_order(DefinitionState *s) {
  Operations o=operations(s);Symbol p=require_subdivision_point(s),nat=require_natural(s),lt=require_real_less(s);
  return E(IMP(AND(AND(U(nat,V0),U(nat,V1)),A(lt,ZERO,R(Y))),EQ(A(lt,A(p,V0,R(Y)),A(p,V1,R(Y))),IN(V0,V1))));
}
JORDAN_LAW("subdivision-order","Subdivision points preserve natural index order",subdivision_order);
static Symbol subdivision_cover(DefinitionState *s) {
  Operations o=operations(s);Symbol p=require_subdivision_point(s),nat=require_natural(s),lt=require_real_less(s),succ=require_successor(s),interval=require_real_interval(s),unit=require_real_unit_interval(s);
  return E(IMP(AND(AND(U(nat,R(X)),A(lt,ZERO,R(X))),IN(R(Y),R(unit))),
    EA(IN(B,L(R(X))),IN(L(R(Y)),A(interval,A(p,B,L(R(X))),A(p,U(succ,B),L(R(X))))))));
}
JORDAN_LAW("subdivision-cover","Closed subdivision intervals cover the whole unit interval, including its final endpoint",subdivision_cover);
static Symbol subdivision_index_bounds(DefinitionState *s) {
  Operations o=operations(s);Symbol p=require_subdivision_point(s),nat=require_natural(s),lt=require_real_less(s),succ=require_successor(s),unit=require_real_unit_interval(s);
  return E(IMP(AND(AND(U(nat,R(X)),A(lt,ZERO,R(X))),IN(R(Y),U(succ,R(X)))),IN(A(p,R(Y),R(X)),R(unit))));
}
JORDAN_LAW("subdivision-index-bounds","All subdivision vertices lie in the unit interval",subdivision_index_bounds);
static Symbol subdivision_cell_geometry(DefinitionState *s) {
  Operations o=operations(s);Symbol p=require_subdivision_point(s),nat=require_natural(s),lt=require_real_less(s),le=require_real_le(s),succ=require_successor(s),unit=require_real_unit_interval(s),interval=require_real_interval(s),inv=require_real_inv(s),abs=require_real_abs(s),sub=require_real_sub(s);
  const DefinitionExpr *cell=A(interval,A(p,R(Y),R(X)),A(p,U(succ,R(Y)),R(X))),*a=P0(B),*b=P1(B);
  const DefinitionExpr *diameter=AI(AND(IN(a,L(cell)),IN(b,L(cell))),A(le,U(abs,A(sub,a,b)),U(inv,L(R(X)))));
  return E(IMP(AND(AND(U(nat,R(X)),A(lt,ZERO,R(X))),IN(R(Y),R(X))),AND(SUBSET(cell,R(unit)),diameter)));
}
JORDAN_LAW("subdivision-cell-geometry","Each closed subdivision cell stays in the unit interval and has diameter at most the reciprocal mesh",subdivision_cell_geometry);
static Symbol arc_coarse_subdivision(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),point=require_subdivision_point(s),nat=require_natural(s),lt=require_real_less(s),real=require_real(s),succ=require_successor(s),interval=require_real_interval(s),apply=require_graph_apply(s),distance=require_plane_distance(s);
  const DefinitionExpr *i=P0(B),*a=P0(P1(B)),*b=P1(P1(B)),*n=L(B);
  const DefinitionExpr *cell=A(interval,A(point,i,n),A(point,U(succ,i),n));
  const DefinitionExpr *each=AI(AND(IN(i,n),AND(IN(a,cell),IN(b,cell))),A(lt,A(distance,A(apply,L(L(R(X))),a),A(apply,L(L(R(X))),b)),L(L(R(Y)))));
  return E(IMP(AND(U(arc,R(X)),AND(U(real,R(Y)),A(lt,ZERO,R(Y)))),EA(U(nat,B),AND(A(lt,ONE,B),each))));
}
JORDAN_LAW("arc-coarse-subdivision","An arc has a finite closed subdivision whose pieces all have image diameter below a prescribed positive tolerance",arc_coarse_subdivision);
/* X=(curve,count), Y=(first index,second index). */
static Symbol arc_subdivision_separated(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),point=require_subdivision_point(s),nat=require_natural(s),lt=require_real_less(s),succ=require_successor(s),interval=require_real_interval(s),on=require_curve_image_on(s),sep=require_plane_metric_separated(s);
  const DefinitionExpr *i=P0(R(Y)),*j=P1(R(Y)),*n=V1;
  const DefinitionExpr *left=A(interval,A(point,i,n),A(point,U(succ,i),n)),*right=A(interval,A(point,j,n),A(point,U(succ,j),n));
  const DefinitionExpr *given=AND(U(arc,V0),AND(AND(U(nat,n),A(lt,ZERO,n)),AND(AND(IN(i,n),IN(j,n)),IN(U(succ,i),j))));
  return E(IMP(given,A(sep,A(on,V0,left),A(on,V0,right))));
}
JORDAN_LAW("arc-subdivision-separated","Non-neighboring closed subdivision pieces of an arc have positively separated images",arc_subdivision_separated);
static Symbol arc_subdivision_common_separation(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),point=require_subdivision_point(s),nat=require_natural(s),lt=require_real_less(s),le=require_real_le(s),real=require_real(s),succ=require_successor(s),interval=require_real_interval(s),on=require_curve_image_on(s),distance=require_plane_distance(s);
  const DefinitionExpr *indices=P0(B),*i=P0(indices),*j=P1(indices),*u=P0(P1(B)),*v=P1(P1(B)),*n=L(L(R(Y))),*f=L(L(R(X)));
  const DefinitionExpr *a=A(on,f,A(interval,A(point,i,n),A(point,U(succ,i),n))),*b=A(on,f,A(interval,A(point,j,n),A(point,U(succ,j),n)));
  const DefinitionExpr *given=AND(AND(IN(i,n),IN(j,n)),AND(IN(U(succ,i),j),AND(IN(u,a),IN(v,b))));
  const DefinitionExpr *each=AI(given,A(le,L(B),A(distance,u,v)));
  return E(IMP(AND(U(arc,R(X)),AND(U(nat,R(Y)),A(lt,ZERO,R(Y)))),EA(AND(U(real,B),A(lt,ZERO,B)),each)));
}
JORDAN_LAW("arc-subdivision-common-separation","All non-neighboring closed pieces of a finite arc subdivision share one positive metric separation",arc_subdivision_common_separation);
static Symbol subdivision_sample_near(DefinitionState *s) {
  Operations o=operations(s);Symbol point=require_subdivision_point(s),nat=require_natural(s),lt=require_real_less(s),le=require_real_le(s),abs=require_real_abs(s),sub=require_real_sub(s),inv=require_real_inv(s),unit=require_real_unit_interval(s);
  const DefinitionExpr *sample=A(point,B,L(R(X)));
  return E(IMP(AND(AND(U(nat,R(X)),A(lt,ZERO,R(X))),IN(R(Y),R(unit))),EA(IN(B,L(R(X))),AND(IN(sample,L(R(unit))),A(le,U(abs,A(sub,L(R(Y)),sample)),U(inv,L(R(X))))))));
}
JORDAN_LAW("subdivision-sample-near","Every unit parameter is within one reciprocal mesh of a left subdivision sample",subdivision_sample_near);
