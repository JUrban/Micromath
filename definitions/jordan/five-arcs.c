#include "internal.h"
#include "five-arcs.h"
#include "two-crosscuts.h"
#include "arc-surgery.h"

/* The contact points are the new arc's endpoints, hence do not require
 * additional existential coordinates. Preserve their interior status. */
static Symbol join_contract(DefinitionState *s) {
  Operations o=operations(s);
  Symbol contacts=require_arc_target_contacts(s),image=require_curve_image(s),
         at=require_graph_apply(s),comp=require_plane_complement(s),
         upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *q=P0(R(X)),*arcs=P1(R(X)),*d=P0(arcs),*j=P1(arcs),
                       *dends=A(upair,A(at,d,ZERO),A(at,d,ONE)),
                       *jends=A(upair,A(at,j,ZERO),A(at,j,ONE));
  return E(AND(A(contacts,R(Y),PAIR(U(image,d),U(image,j))),
      AND(SUBSET(U(image,R(Y)),U(comp,q)),
          AND(NOT(IN(A(at,R(Y),ZERO),dends)),
              NOT(IN(A(at,R(Y),ONE),jends))))));
}
GET(require_crosscut_join,"crosscutJoinC",2,join_contract)
static Symbol disjoint_crosscuts_join(DefinitionState *s) {
  Operations o=operations(s);
  Symbol arc=require_plane_arc(s),image=require_curve_image(s),at=require_graph_apply(s),
         open=require_plane_open(s),conn=require_plane_connected(s),
         comp=require_plane_complement(s),inter=require_intersection(s),
         upair=definition_symbol(s,"set.Upair"),disjoint=definition_symbol(s,"set.Disjoint"),
         join=require_crosscut_join(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y)),*out=U(comp,R(X)),
                       *ae=A(upair,A(at,a,ZERO),A(at,a,ONE)),
                       *be=A(upair,A(at,b,ZERO),A(at,b,ONE));
  return E(IMP(AND(AND(U(open,out),U(conn,out)),
                    AND(AND(U(arc,a),U(arc,b)),
                        AND(AND(EQ(A(inter,U(image,a),R(X)),ae),
                                EQ(A(inter,U(image,b),R(X)),be)),
                            A(disjoint,U(image,a),U(image,b))))),
               EX(A(join,PAIR(L(R(X)),L(R(Y))),B))));
}
JORDAN_LAW("disjoint-crosscuts-join",
    "Two disjoint crosscuts of an open connected complement have an interior-to-interior joining arc with exact contacts",
    disjoint_crosscuts_join);
static Symbol five_arcs(DefinitionState *s) {
  Operations o=operations(s);
  Symbol two=require_two_crosscuts(s),join=require_crosscut_join(s);
  const DefinitionExpr *data=P0(R(Y)),*jd=P1(data);
  return E(AND(A(two,R(X),data),
               A(join,PAIR(P0(R(X)),PAIR(P1(jd),P0(jd))),P1(R(Y)))));
}
GET(require_five_arcs,"fiveArcsC",2,five_arcs)
static Symbol connected_complement_five_arcs(DefinitionState *s) {
  Operations o=operations(s);
  Symbol simple=require_simple_closed_curve(s),image=require_curve_image(s),
         comp=require_plane_complement(s),conn=require_plane_connected(s),
         extrema=require_coordinate_extrema(s),five=require_five_arcs(s);
  const DefinitionExpr *q=U(image,R(X));
  return E(IMP(AND(U(simple,R(X)),U(conn,U(comp,q))),
               EA(A(extrema,L(q),P0(B)),A(five,PAIR(L(q),P0(B)),P1(B)))));
}
JORDAN_LAW("connected-complement-five-arcs",
    "A simple closed curve with connected complement supplies all five arcs for the K3,3 construction",
    connected_complement_five_arcs);
