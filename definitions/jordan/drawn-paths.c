#include "internal.h"
#include "drawn-paths.h"
#include "definitions/four-color/four-color.h"

static Symbol oriented_drawn_edge(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), reverse = require_reversed_curve(s),
         upair = definition_symbol(s,"set.Upair");
  const DefinitionExpr *left = A(at,V0,P0(R(Y))),
                       *curve = A(at,V1,A(upair,P0(R(Y)),P1(R(Y))));
  return E(ITE(EQ(A(at,curve,ZERO),left),curve,U(reverse,curve)));
}
GET(require_oriented_drawn_edge,"orientedDrawnEdgeC",2,oriented_drawn_edge)

static Symbol drawn_edge_orientation(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), arc = require_plane_arc(s), image = require_curve_image(s),
         oriented = require_oriented_drawn_edge(s), upair = definition_symbol(s,"set.Upair"),
         drawing = require_plane_graph_embedding(s);
  const DefinitionExpr *graph = V0, *embedding = V1, *u = P0(R(Y)), *v = P1(R(Y)),
                       *edge = A(upair,u,v), *pos = P0(embedding),
                       *curve = A(oriented,embedding,R(Y));
  const DefinitionExpr *guard = AND(A(drawing,graph,embedding), AND(IN(edge,P1(graph)),
                              AND(AND(IN(u,P0(graph)),IN(v,P0(graph))),NOT(EQ(u,v)))));
  return E(IMP(guard, AND(U(arc,curve),
      AND(AND(EQ(A(at,curve,ZERO),A(at,pos,u)),EQ(A(at,curve,ONE),A(at,pos,v))),
          EQ(U(image,curve),U(image,A(at,P1(embedding),edge)))))));
}
JORDAN_LAW("drawn-edge-orientation",
           "Orient an edge of the original drawing from its tail to its head, preserving its trace",
           drawn_edge_orientation);

static Symbol drawn_vertex_path(DefinitionState *s) {
  Operations o = operations(s);
  Symbol apply = require_graph_apply(s), injective = require_graph_injective_on(s),
         next = require_natural_successor(s), succ = require_successor(s),
         natural = require_natural(s), upair = definition_symbol(s,"set.Upair");
  const DefinitionExpr *n = P0(R(Y)), *w = P1(R(Y)), *edges = U(succ,n),
                       *vertices = U(succ,edges), *at = A(apply,L(w),B),
                       *nextValue = A(apply,L(w),U(next,B));
  return E(AND(U(natural,n), AND(A(injective,w,vertices),
      AND(AI(IN(B,L(vertices)),IN(at,L(V0))),
          AI(IN(B,L(edges)),IN(A(upair,at,nextValue),L(V1)))))));
}
GET(require_drawn_vertex_path,"drawnVertexPath",2,drawn_vertex_path)

static Symbol drawn_path_edges(DefinitionState *s) {
  Operations o = operations(s);
  Symbol apply = require_graph_apply(s), next = require_natural_successor(s),
         succ = require_successor(s), upair = definition_symbol(s,"set.Upair"),
         image = definition_symbol(s,"set.Image");
  const DefinitionExpr *w = L(V1);
  return E(A(image,U(succ,V0),A(upair,A(apply,w,B),A(apply,w,U(next,B)))));
}
GET(require_drawn_path_edges,"drawnPathEdges",1,drawn_path_edges)

/* X=(graph,path), Y=(earlier index,later index). The later terminal
 * vertex is outside the earlier unoriented edge. */
static Symbol drawn_path_earlier_edge_omits_end(DefinitionState *s) {
  Operations o = operations(s);
  Symbol path = require_drawn_vertex_path(s), at = require_graph_apply(s),
         next = require_natural_successor(s), succ = require_successor(s),
         upair = definition_symbol(s,"set.Upair");
  const DefinitionExpr *n = P0(V1), *w = P1(V1), *i = P0(R(Y)), *j = P1(R(Y));
  const DefinitionExpr *earlier = A(upair,A(at,w,i),A(at,w,U(next,i))),
                       *terminal = A(at,w,U(next,j));
  const DefinitionExpr *given = AND(A(path,V0,V1),AND(IN(i,j),IN(j,U(succ,n))));
  return E(IMP(given,NOT(IN(terminal,earlier))));
}
JORDAN_LAW("drawn-path-earlier-edge-omits-end",
           "Every earlier edge of a simple vertex path omits the terminal vertex of a later edge",
           drawn_path_earlier_edge_omits_end);

/* X=(graph,path), Y=(first index,second index). */
static Symbol drawn_path_edge_index(DefinitionState *s) {
  Operations o = operations(s);
  Symbol path = require_drawn_vertex_path(s), at = require_graph_apply(s),
         next = require_natural_successor(s), succ = require_successor(s),
         upair = definition_symbol(s,"set.Upair");
  const DefinitionExpr *n = P0(V1), *w = P1(V1), *i = P0(R(Y)), *j = P1(R(Y)), *d = U(succ,n);
  const DefinitionExpr *edge1 = A(upair,A(at,w,i),A(at,w,U(next,i))),
                       *edge2 = A(upair,A(at,w,j),A(at,w,U(next,j)));
  const DefinitionExpr *given = AND(A(path,V0,V1),AND(AND(IN(i,d),IN(j,d)),EQ(edge1,edge2)));
  return E(IMP(given,EQ(i,j)));
}
JORDAN_LAW("drawn-path-edge-index",
           "Distinct edge positions along a simple vertex path determine distinct unoriented edges",
           drawn_path_edge_index);

static Symbol drawn_path_trace(DefinitionState *s) {
  Operations o = operations(s);
  Symbol apply = require_graph_apply(s), next = require_natural_successor(s),
         succ = require_successor(s), trace = require_curve_image(s),
         join = definition_symbol(s,"set.Iunion"), upair = definition_symbol(s,"set.Upair");
  const DefinitionExpr *w = L(P1(R(Y))), *edge = A(upair,A(apply,w,B),A(apply,w,U(next,B)));
  return E(A(join,U(succ,P0(R(Y))),U(trace,A(apply,L(V1),edge))));
}
GET(require_drawn_path_trace,"drawnPathTraceC",2,drawn_path_trace)

static Symbol drawn_path_realization(DefinitionState *s) {
  Operations o = operations(s);
  Symbol apply = require_graph_apply(s), path = require_drawn_vertex_path(s),
         drawing = require_plane_graph_embedding(s), arc = require_plane_arc(s),
         trace = require_curve_image(s), originalTrace = require_drawn_path_trace(s),
         next = require_natural_successor(s);
  const DefinitionExpr *positions = L(P0(V1)), *sequence = L(P1(R(Y))),
      *first = A(apply,positions,A(apply,sequence,ZERO)),
      *last = A(apply,positions,A(apply,sequence,L(U(next,P0(R(Y))))));
  return E(IMP(AND(A(drawing,V0,V1),A(path,V0,R(Y))),
      EX(AND(U(arc,B),
          AND(AND(EQ(A(apply,B,ZERO),first),EQ(A(apply,B,ONE),last)),
              EQ(U(trace,B),A(originalTrace,L(V1),L(R(Y)))))))));
}
JORDAN_LAW("drawn-path-realization",
           "The original edge arcs of a finite simple drawn path form an arc with the path endpoints and exact trace",
           drawn_path_realization);
