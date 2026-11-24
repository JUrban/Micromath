#include "internal.h"
#include "two-connected.h"
#include "arc-complement.h"

/* Exterior membership is deliberately expressed through the existing path
 * component predicate, exactly as in grid-chain-nontrapping. */
/* Expression compound literals must remain in the builder's block. */
#define OUTSIDE(family) U(comp,U(big,(family)))
#define EXTERIOR(point,family) \
  AND(IN((point),OUTSIDE(family)), \
      NOT(U(bounded,A(component,(point),OUTSIDE(family)))))
/* X=(arc image, outside-point pair); Y=((last index,family graph),grid).
 * This records actual families and all geometry required by 2.6. Coverage is
 * exclusion from the exterior of one family, not inclusion in edge support. */
static Symbol neighborhood_chain(DefinitionState *s) {
  Operations o=operations(s);
  Symbol comp=require_plane_complement(s),bounded=require_plane_bounded(s),component=require_path_component(s);
  Symbol apply=require_graph_apply(s),succ=require_successor(s),next=require_natural_successor(s),big=definition_symbol(s,"set.Bigunion"),join=definition_symbol(s,"set.Union2"),apart=definition_symbol(s,"set.Disjoint"),meet=require_intersection(s),conn=require_grid_two_connected(s);
  const DefinitionExpr *chain=P0(R(Y)),*n=P0(chain),*f=P1(chain),*grid=P1(R(Y)),*domain=U(succ,n),*points=A(definition_symbol(s,"set.Upair"),P0(V1),P1(V1));
  const DefinitionExpr *e=A(apply,L(f),B),*after=A(apply,L(f),U(next,B));
  const DefinitionExpr *each=AI(IN(B,L(domain)),A(conn,e,L(grid)));
  const DefinitionExpr *overlap=AI(IN(B,L(n)),NOT(EQ(A(meet,e,after),ZERO)));
  const DefinitionExpr *i=P0(B),*j=P1(B),*ei=A(apply,L(f),i),*ej=A(apply,L(f),j);
  const DefinitionExpr *separate=AI(AND(IN(i,L(domain)),AND(IN(j,L(domain)),IN(U(next,i),j))),A(apart,U(big,ei),U(big,ej)));
  const DefinitionExpr *point=P1(B),*following=A(apply,L(f),U(next,i));
  const DefinitionExpr *exterior=AI(AND(IN(i,L(domain)),IN(point,L(points))),AND(EXTERIOR(point,ei),IMP(IN(i,L(n)),EXTERIOR(point,A(join,ei,following)))));
  const DefinitionExpr *filled=AI(IN(B,L(V0)),EA(IN(B,L(L(domain))),NOT(EXTERIOR(L(B),A(apply,L(L(f)),B)))));
  return E(AND(U(require_natural(s),n),AND(each,AND(overlap,AND(separate,AND(exterior,filled))))));
}
GET(require_arc_neighborhood_chain,"arcNeighborhoodChainC",2,neighborhood_chain)
static Symbol arc_neighborhood_chain(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),image=require_curve_image(s),comp=require_plane_complement(s),chain=require_arc_neighborhood_chain(s);
  const DefinitionExpr *trace=U(image,R(X)),*outside=U(comp,trace);
  const DefinitionExpr *given=AND(U(arc,R(X)),AND(IN(P0(R(Y)),outside),IN(P1(R(Y)),outside)));
  return E(IMP(given,EX(A(chain,PAIR(L(trace),L(R(Y))),B))));
}
JORDAN_LAW("arc-neighborhood-chain","A simple arc has a finite grid neighborhood chain with filled coverage and both outside points exterior to each adjacent union",arc_neighborhood_chain);
