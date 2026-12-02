#include "internal.h"
#include "curve-chains.h"

static Symbol curve_chain_trace(DefinitionState *s) {
  Operations o = operations(s);
  Symbol unionOf = definition_symbol(s,"set.Iunion"), succ = require_successor(s),
         image = require_curve_image(s), at = require_graph_apply(s);
  return E(A(unionOf,U(succ,R(Y)),U(image,A(at,L(R(X)),B))));
}
GET(require_curve_chain_trace,"curveChainTraceC",2,curve_chain_trace)

static Symbol arc_chain_realization(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), image = require_curve_image(s),
         at = require_graph_apply(s), trace = require_curve_chain_trace(s);
  return E(EX(AND(U(arc,B),
      AND(EQ(A(at,B,ZERO),A(at,A(at,L(R(X)),ZERO),ZERO)),
          AND(EQ(A(at,B,ONE),A(at,A(at,L(R(X)),L(R(Y))),ONE)),
              EQ(U(image,B),L(R(trace))))))));
}
GET(require_arc_chain_realization,"arcChainRealizationC",2,arc_chain_realization)

/* Y is the last edge index, so Y=0 gives a single-edge chain. */
static Symbol finite_oriented_arc_chain(DefinitionState *s) {
  Operations o = operations(s);
  Symbol arc = require_plane_arc(s), image = require_curve_image(s),
         at = require_graph_apply(s), succ = require_successor(s),
         next = require_natural_successor(s), natural = require_natural(s),
         trace = require_curve_chain_trace(s), realization = require_arc_chain_realization(s),
         inter = require_intersection(s), singleton = definition_symbol(s,"set.Singleton");
  const DefinitionExpr *old = A(at,L(R(X)),B), *new = A(at,L(R(X)),U(next,B)),
                       *joint = A(at,old,ONE);
  const DefinitionExpr *pieces = AI(IN(B,L(U(succ,R(Y)))),U(arc,old));
  const DefinitionExpr *steps = AI(IN(B,L(R(Y))),
      AND(EQ(joint,A(at,new,ZERO)),
          SUBSET(A(inter,A(trace,L(R(X)),B),U(image,new)),U(singleton,joint))));
  return E(IMP(AND(U(natural,R(Y)),AND(pieces,steps)),R(realization)));
}
JORDAN_LAW("finite-oriented-arc-chain",
           "Successively adjoining endpoint-only arc pieces builds an arc with the chain's endpoints and exact trace",
           finite_oriented_arc_chain);
