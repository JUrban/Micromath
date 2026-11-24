#include "internal.h"
#include "edge-sets.h"

/* X=polygon, Y=(grid,(p,q)). Points must be off the boundary: parity by
 * itself does not classify boundary points. */
static Symbol polygon_parity_components(DefinitionState *s) {
  Operations o=operations(s);Symbol poly=require_grid_polygon(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),joined=require_path_joined(s),parity=require_polygon_parity(s);
  const DefinitionExpr *grid=P0(R(Y)),*pq=P1(R(Y)),*outside=U(comp,U(trace,R(X)));
  return E(IMP(AND(A(poly,R(X),grid),AND(IN(P0(pq),outside),IN(P1(pq),outside))),EQ(A(joined,PAIR(P0(pq),P1(pq)),outside),EQ(A(parity,R(X),P0(pq)),A(parity,R(X),P1(pq))))));
}
JORDAN_LAW("polygon-parity-components","Two points outside a grid polygon are path joined exactly when their crossing parities agree",polygon_parity_components);

/* X=(C0,(C1,C2)); Y=(grid,((A,(B,C)),(p,q))). The edge families of the
 * cycles are A+B, A+C, B+C. This is the point-separation part of cycle
 * surgery; construction of the three cycles is deliberately separate. */
static Symbol three_cycle_joining(DefinitionState *s) {
  Operations o=operations(s);Symbol poly=require_grid_polygon(s),edges=require_polygon_edge_set(s),trace=require_polygon_trace(s),comp=require_plane_complement(s),joined=require_path_joined(s),finite=require_finite(s),apart=definition_symbol(s,"set.Disjoint"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *w[]={V0,P0(V1),P1(V1)},*grid=P0(R(Y)),*data=P1(R(Y)),*families=P0(data),*pq=P1(data),*e[]={P0(families),P0(P1(families)),P1(P1(families))};
  const DefinitionExpr *polys=AND(A(poly,w[0],grid),AND(A(poly,w[1],grid),A(poly,w[2],grid)));
  const DefinitionExpr *fin=AND(U(finite,e[0]),AND(U(finite,e[1]),U(finite,e[2]))),*disjoint=AND(A(apart,e[0],e[1]),AND(A(apart,e[0],e[2]),A(apart,e[1],e[2])));
  const DefinitionExpr *same=AND(EQ(U(edges,w[0]),A(join,e[0],e[1])),AND(EQ(U(edges,w[1]),A(join,e[0],e[2])),EQ(U(edges,w[2]),A(join,e[1],e[2]))));
  const DefinitionExpr *outside[]={U(comp,U(trace,w[0])),U(comp,U(trace,w[1])),U(comp,U(trace,w[2]))};
  const DefinitionExpr *members=AND(IN(P0(pq),outside[0]),IN(P1(pq),outside[0]));
  const DefinitionExpr *paths=AND(A(joined,PAIR(P0(pq),P1(pq)),outside[1]),A(joined,PAIR(P0(pq),P1(pq)),outside[2]));
  return E(IMP(AND(polys,AND(AND(fin,disjoint),AND(same,AND(members,paths)))),A(joined,PAIR(P0(pq),P1(pq)),outside[0])));
}
JORDAN_LAW("three-cycle-joining","If two pairwise-union cycles do not separate two points then the third does not separate them either",three_cycle_joining);
