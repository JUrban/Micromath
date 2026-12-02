#include "internal.h"
#include "drawn-faces.h"
#include "drawn-paths.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/four-color.h"
#include "definitions/graphs.h"

static Symbol drawn_two_connected_cycle_ear(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), two = require_graph_two_connected(s),
         ear = require_drawn_ear(s), singleton = definition_symbol(s,"set.Singleton");
  const DefinitionExpr *e = P0(B), *path = P1(B);
  return E(IMP(AND(U(simple,R(X)),U(two,R(X))),
      EX(AND(IN(e,L(V1)),A(ear,PAIR(L(R(X)),U(singleton,e)),path)))));
}
JORDAN_LAW("drawn-two-connected-cycle-ear",
           "A two-connected graph contains a cycle given by a single retained edge and an external ear",
           drawn_two_connected_cycle_ear);

/* X=(original graph, edge subset), Y=(already retained edges, path). */
static Symbol drawn_ear_supergraph(DefinitionState *s) {
  Operations o = operations(s);
  Symbol ear = require_drawn_ear(s), simple = require_simple_graph(s),
         bigunion = definition_symbol(s,"set.Bigunion"), edges = require_drawn_path_edges(s);
  const DefinitionExpr *graph = V0, *r = V1, *kept = P0(R(Y)), *p = P1(R(Y)),
                       *subgraph = PAIR(U(bigunion,r),r);
  const DefinitionExpr *given = AND(U(simple,graph),
      AND(SUBSET(r,P1(graph)),A(ear,PAIR(subgraph,kept),p)));
  return E(IMP(given,AND(A(ear,PAIR(graph,kept),p),SUBSET(U(edges,p),r))));
}
JORDAN_LAW("drawn-ear-supergraph",
           "A drawn ear in the active edge subgraph is an ear in the original graph and uses only the chosen edges",
           drawn_ear_supergraph);

static Symbol drawn_euler_face_state(DefinitionState *s) {
  Operations o = operations(s);
  Symbol state = require_drawn_face_walk_state(s), count = require_nat_cardinality(s),
         bigunion = definition_symbol(s,"set.Bigunion"), family = require_orbit_family(s),
         add = require_integer_add(s), two = definition_symbol(s,"set.Two");
  const DefinitionExpr *kept = V1, *m = P0(R(Y)), *faces = A(family,P0(m),P1(P1(P1(m))));
  const DefinitionExpr *vertices = U(count,U(bigunion,kept)), *edges = U(count,kept);
  return E(AND(A(state,R(X),R(Y)),EQ(A(add,vertices,U(count,faces)),A(add,edges,R(two)))));
}
GET(require_drawn_euler_face_state,"drawnEulerFaceStateC",2,drawn_euler_face_state)

/* X=(original graph, embedding), Y=edge subset. */
static Symbol drawn_two_connected_face_state(DefinitionState *s) {
  Operations o = operations(s);
  Symbol finite = require_finite_graph(s), embedding = require_plane_graph_embedding(s),
         state = require_drawn_euler_face_state(s), two = require_graph_two_connected(s),
         bigunion = definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *r = R(Y), *active = PAIR(U(bigunion,r),r);
  const DefinitionExpr *given = AND(U(finite,V0),AND(A(embedding,V0,V1),
      AND(SUBSET(r,P1(V0)),U(two,active))));
  return E(IMP(given,EX(A(state,PAIR(L(R(X)),L(r)),B))));
}
JORDAN_LAW("drawn-two-connected-face-state",
           "Every two-connected edge block has the reusable face-state invariant and Euler equality in the original drawing",
           drawn_two_connected_face_state);

/* X=(graph,embedding), Y=(closing edge, open ear path). */
static Symbol drawn_cycle_face_state(DefinitionState *s) {
  Operations o = operations(s);
  Symbol finite = require_finite_graph(s), embedding = require_plane_graph_embedding(s),
         state = require_drawn_face_walk_state(s), ear = require_drawn_ear(s),
         edges = require_drawn_path_edges(s), sum = definition_symbol(s,"set.Union2"),
         singleton = definition_symbol(s,"set.Singleton"), count = require_nat_cardinality(s),
         bigunion = definition_symbol(s,"set.Bigunion"), family = require_orbit_family(s),
         add = require_integer_add(s), two = definition_symbol(s,"set.Two");
  const DefinitionExpr *closing = P0(R(Y)), *path = P1(R(Y)), *kept = U(singleton,closing),
                       *cycle = A(sum,kept,U(edges,path)), *graph = V0, *drawing = V1;
  const DefinitionExpr *given = AND(U(finite,graph),AND(A(embedding,graph,drawing),
      AND(IN(closing,P1(graph)),A(ear,PAIR(graph,kept),path))));
  const DefinitionExpr *duties = A(state,PAIR(L(R(X)),L(cycle)),B);
  const DefinitionExpr *m = P0(B), *faces = A(family,P0(m),P1(P1(P1(m))));
  const DefinitionExpr *num = U(count,L(U(bigunion,cycle))), *k = U(count,L(cycle));
  const DefinitionExpr *euler = EQ(A(add,num,U(count,faces)),A(add,k,R(two)));
  return E(IMP(given,EX(AND(duties,euler))));
}
JORDAN_LAW("drawn-cycle-face-state",
           "A cycle from one edge and an external ear has the reusable face invariant and its initial Euler count",
           drawn_cycle_face_state);

/* The edge and the open ear meet at their respective endpoints. The map
 * stores the two directed orbits on the combined canonical darts. */
static Symbol drawn_cycle_dart_map(DefinitionState *s) {
  Operations o = operations(s);
  Symbol finite = require_finite_graph(s), embedding = require_plane_graph_embedding(s),
         valid = require_is_finite_map(s), ear = require_drawn_ear(s), pathEdges = require_drawn_path_edges(s),
         darts = require_drawn_darts(s), orbit = require_finite_orbit(s), family = require_orbit_family(s),
         next = require_natural_successor(s), indices = require_successor(s), at = require_graph_apply(s),
         singleton = definition_symbol(s,"set.Singleton"), upair = definition_symbol(s,"set.Upair"),
         join = definition_symbol(s,"set.Union2"), range = definition_symbol(s,"set.Image"), select = require_select(s);
  const DefinitionExpr *e = P0(R(Y)), *p = P1(R(Y)), *kept = U(singleton,e), *original = V0, *drawing = V1,
                       *w = P1(p), *n = P0(p);
  const DefinitionExpr *given = AND(U(finite,original),AND(A(embedding,original,drawing),
      AND(IN(e,P1(original)),A(ear,PAIR(original,kept),p))));
  const DefinitionExpr *a = A(at,w,ZERO), *b = A(at,w,U(next,n));
  const DefinitionExpr *carrier = A(darts,P0(original),A(join,kept,U(pathEdges,p)));
  const DefinitionExpr *map = B, *d = P0(map), *rev = P0(P1(map)), *node = P0(P1(P1(map))), *f = P1(P1(P1(map)));
  const DefinitionExpr *tails = SELECT(L(d),EQ(P0(B),P0(L(B))));
  const DefinitionExpr *atDart = AI(IN(B,L(d)),AND(EQ(A(at,L(rev),B),PAIR(P1(B),P0(B))),
      AND(EQ(P0(A(at,L(f),B)),P1(B)),EQ(A(orbit,L(PAIR(d,node)),B),tails))));
  const DefinitionExpr *x = P0(B), *y = P1(B);
  const DefinitionExpr *onFace = A(orbit,L(PAIR(d,f)),x);
  const DefinitionExpr *simple = AI(AND(IN(x,L(d)),IN(y,onFace)),IMP(EQ(P0(x),P0(y)),EQ(x,y)));
  const DefinitionExpr *u = A(at,L(w),B), *v = A(at,L(w),U(next,B)), *ix = U(indices,n);
  const DefinitionExpr *ab = PAIR(a,b), *ba = PAIR(b,a);
  const DefinitionExpr *clockwise = A(join,U(singleton,ab),A(range,ix,PAIR(v,u)));
  const DefinitionExpr *counterclockwise = A(join,U(singleton,ba),A(range,ix,PAIR(u,v)));
  const DefinitionExpr *geometry = AND(EQ(L(e),L(A(upair,a,b))),NOT(EQ(L(a),L(b))));
  const DefinitionExpr *faces = AND(EQ(A(family,d,f),L(A(upair,clockwise,counterclockwise))),
                                     NOT(EQ(L(clockwise),L(counterclockwise))));
  return E(IMP(given,EX(AND(U(valid,map),AND(EQ(d,L(carrier)),AND(atDart,AND(simple,AND(geometry,faces))))))));
}
JORDAN_LAW("drawn-cycle-dart-map",
           "Closing an ear with its original edge produces the two exact opposite simple dart orbits",
           drawn_cycle_dart_map);
