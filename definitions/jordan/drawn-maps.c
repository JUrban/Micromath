#include "internal.h"
#include "drawn-faces.h"
#include "drawn-maps.h"
#include "definitions/graphs.h"
#include "definitions/four-color/assembly.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/four-color.h"
#include "definitions/four-color/occurrence-cone.h"

/* Raw map fields on the graph's original vertices. */
static Symbol drawn_primal_map(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_is_finite_map(s), plain = require_map_plain(s),
         darts = require_drawn_darts(s), orbit = require_finite_orbit(s),
         at = require_graph_apply(s), upair = definition_symbol(s,"set.Upair"),
         big = definition_symbol(s,"set.Bigunion"), select = require_select(s);
  const DefinitionExpr *d = P0(R(Y)), *e = P0(P1(R(Y))),
                       *n = P0(P1(P1(R(Y)))), *f = P1(P1(P1(R(Y))));
  const DefinitionExpr *tail = P0(B), *head = P1(B), *reverse = A(at,L(e),B);
  const DefinitionExpr *nodeSpace = PAIR(d,n);
  const DefinitionExpr *outgoing = SELECT(L(d),EQ(P0(B),P0(L(B))));
  const DefinitionExpr *local = AI(IN(B,L(d)),AND(EQ(reverse,PAIR(head,tail)),
      AND(EQ(P0(A(at,L(f),B)),head),AND(EQ(A(orbit,L(nodeSpace),B),outgoing),
          NOT(EQ(A(orbit,L(nodeSpace),B),A(orbit,L(nodeSpace),reverse)))))));
  const DefinitionExpr *active = U(big,V1);
  const DefinitionExpr *representatives = AI(IN(B,L(active)),EA(IN(B,L(L(d))),EQ(P0(B),L(B))));
  const DefinitionExpr *edge = A(upair,tail,head);
  const DefinitionExpr *oriented = AI(IN(edge,L(V1)),AND(IN(PAIR(tail,head),L(d)),IN(PAIR(head,tail),L(d))));
  return E(AND(U(valid,R(Y)),AND(U(plain,R(Y)),AND(EQ(d,A(darts,V0,V1)),
      AND(local,AND(representatives,oriented))))));
}
Symbol require_drawn_primal_map(DefinitionState *s) {
  static const DefinitionRecipe recipe = {
    "definition.graph.drawnPrimalMap.v1","drawnPrimalMap",2,0,drawn_primal_map,NULL
  };
  return definition_require(s,&recipe);
}

static Symbol drawn_primal_map_from_incidence(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), valid = require_is_finite_map(s), darts = require_drawn_darts(s),
         at = require_graph_apply(s), orbit = require_finite_orbit(s), primal = require_drawn_primal_map(s),
         select = require_select(s);
  const DefinitionExpr *m = R(Y), *d = P0(m), *e = P0(P1(m)), *n = P0(P1(P1(m))), *f = P1(P1(P1(m)));
  const DefinitionExpr *fiber = SELECT(L(d),EQ(P0(B),P0(L(B))));
  const DefinitionExpr *rows = AI(IN(B,L(d)),AND(EQ(A(at,L(e),B),PAIR(P1(B),P0(B))),
      AND(EQ(P0(A(at,L(f),B)),P1(B)),EQ(A(orbit,L(PAIR(d,n)),B),fiber))));
  return E(IMP(AND(U(simple,R(X)),AND(U(valid,m),AND(EQ(d,A(darts,V0,V1)),rows))),
      A(primal,R(X),m)));
}
JORDAN_LAW("drawn-primal-map-from-incidence",
           "A valid map with canonical directed edges and full tail fibers is a loopless primal map",
           drawn_primal_map_from_incidence);

/* X=original graph, Y=(raw primal map, live root dart). */
static Symbol drawn_primal_map_component(DefinitionState *s) {
  Operations o = operations(s);
  Symbol primal = require_drawn_primal_map(s), simple = require_simple_graph(s),
         vertices = require_graph_vertex_component(s), component = require_map_component(s),
         bigunion = definition_symbol(s,"set.Bigunion"), select = require_select(s);
  const DefinitionExpr *m = P0(R(Y)), *root = P1(R(Y)), *d = P0(m), *active = PAIR(U(bigunion,V1),V1);
  const DefinitionExpr *v = A(vertices,active,P0(root)), *from = SELECT(d,IN(P0(B),L(v)));
  return E(IMP(AND(U(simple,R(X)),AND(A(primal,R(X),m),IN(root,d))),EQ(A(component,m,root),from)));
}
JORDAN_LAW("drawn-primal-map-component",
           "A primal map component contains exactly the darts whose tails are in its root vertex component",
           drawn_primal_map_component);

static Symbol drawn_primal_map_connected(DefinitionState *s) {
  Operations o = operations(s);
  Symbol primal = require_drawn_primal_map(s), simple = require_simple_graph(s),
         connected = require_graph_connected(s), components = require_map_components(s),
         bigunion = definition_symbol(s,"set.Bigunion"), singleton = definition_symbol(s,"set.Singleton");
  const DefinitionExpr *d = P0(R(Y)), *active = PAIR(U(bigunion,V1),V1);
  return E(IMP(AND(U(simple,R(X)),AND(A(primal,R(X),R(Y)),
      AND(U(connected,active),NOT(EQ(d,ZERO))))),EQ(U(components,R(Y)),U(singleton,d))));
}
JORDAN_LAW("drawn-primal-map-connected",
           "A nonempty primal map on a connected active graph has one component",
           drawn_primal_map_connected);

static Symbol drawn_primal_map_orbit_counts(DefinitionState *s) {
  Operations o = operations(s);
  Symbol primal = require_drawn_primal_map(s), simple = require_simple_graph(s),
         family = require_orbit_family(s), count = require_nat_cardinality(s),
         bigunion = definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *d = P0(R(Y)), *edge = P0(P1(R(Y))), *node = P0(P1(P1(R(Y))));
  return E(IMP(AND(U(simple,R(X)),A(primal,R(X),R(Y))),
      AND(EQ(U(count,A(family,d,edge)),U(count,V1)),
          EQ(U(count,A(family,d,node)),U(count,U(bigunion,V1))))));
}
JORDAN_LAW("drawn-primal-map-orbit-counts",
           "The edge and node orbit counts of a primal map equal the edge and active vertex counts",
           drawn_primal_map_orbit_counts);

static Symbol drawn_primal_map_euler(DefinitionState *s) {
  Operations o = operations(s);
  Symbol primal = require_drawn_primal_map(s), simple = require_simple_graph(s),
         connected = require_graph_connected(s), planar = require_map_planar(s),
         family = require_orbit_family(s), count = require_nat_cardinality(s),
         bigunion = definition_symbol(s,"set.Bigunion"), two = definition_symbol(s,"set.Two"),
         add = require_integer_add(s);
  const DefinitionExpr *d = P0(R(Y)), *f = P1(P1(P1(R(Y)))), *active = U(bigunion,V1);
  const DefinitionExpr *euler = EQ(A(add,U(count,active),U(count,A(family,d,f))),A(add,U(count,V1),R(two)));
  const DefinitionExpr *input = AND(U(simple,R(X)),AND(A(primal,R(X),R(Y)),
      AND(U(connected,PAIR(active,V1)),AND(NOT(EQ(d,ZERO)),euler))));
  return E(IMP(input,U(planar,R(Y))));
}
JORDAN_LAW("drawn-primal-map-euler",
           "The vertex, edge and face Euler equality gives map planarity for a connected nonempty primal map",
           drawn_primal_map_euler);

/* X=(original graph, embedding), Y=edge block. */
static Symbol drawn_two_connected_primal_map(DefinitionState *s) {
  Operations o = operations(s);
  Symbol finite = require_finite_graph(s), embedding = require_plane_graph_embedding(s),
         two = require_graph_two_connected(s), primal = require_drawn_primal_map(s),
         planar = require_map_planar(s), big = definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *r = R(Y), *g = V0, *active = PAIR(U(big,r),r);
  const DefinitionExpr *given = AND(U(finite,g),AND(A(embedding,g,V1),
      AND(SUBSET(r,P1(g)),U(two,active))));
  const DefinitionExpr *block = PAIR(P0(g),r);
  return E(IMP(given,EX(AND(A(primal,L(block),B),U(planar,B)))));
}
JORDAN_LAW("drawn-two-connected-primal-map",
           "Every two-connected edge block of a finite drawing has an Euler-planar primal map",
           drawn_two_connected_primal_map);

static Symbol drawn_empty_primal_map(DefinitionState *s) {
  Operations o = operations(s);
  Symbol primal = require_drawn_primal_map(s), empty = require_empty_finite_map(s), planar = require_map_planar(s);
  return E(AND(A(primal,PAIR(R(X),ZERO),R(empty)),U(planar,R(empty))));
}
JORDAN_LAW("drawn-empty-primal-map",
           "The empty finite map is the Euler-planar primal map of an edgeless graph",
           drawn_empty_primal_map);

static Symbol drawn_single_edge_primal_map(DefinitionState *s) {
  Operations o = operations(s);
  Symbol primal = require_drawn_primal_map(s), simple = require_simple_graph(s), planar = require_map_planar(s),
         singleton = definition_symbol(s,"set.Singleton");
  const DefinitionExpr *block = PAIR(V0,U(singleton,R(Y)));
  return E(IMP(AND(U(simple,R(X)),IN(R(Y),V1)),EX(AND(A(primal,L(block),B),U(planar,B)))));
}
JORDAN_LAW("drawn-single-edge-primal-map",
           "A one-edge subgraph has an Euler-planar primal map on its two original darts",
           drawn_single_edge_primal_map);

/* X=(vertices,(first edge block,second edge block)), Y=(first map,second map). */
static Symbol drawn_primal_map_disjoint_union(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), primal = require_drawn_primal_map(s), planar = require_map_planar(s),
         join = definition_symbol(s,"set.Union2"), big = definition_symbol(s,"set.Bigunion"),
         disjoint = definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *v = V0, *e0 = P0(V1), *e1 = P1(V1), *graph = PAIR(v,A(join,e0,e1)),
                       *a = P0(R(Y)), *b = P1(R(Y));
  const DefinitionExpr *first = AND(A(primal,PAIR(v,e0),a),U(planar,a));
  const DefinitionExpr *second = AND(A(primal,PAIR(v,e1),b),U(planar,b));
  const DefinitionExpr *separate = AND(A(disjoint,e0,e1),A(disjoint,U(big,e0),U(big,e1)));
  const DefinitionExpr *given = AND(U(simple,graph),AND(separate,AND(first,second)));
  return E(IMP(given,EX(AND(A(primal,L(graph),B),U(planar,B)))));
}
JORDAN_LAW("drawn-primal-map-disjoint-union",
           "Euler-planar primal maps on disjoint vertex supports combine into a primal map of the union graph",
           drawn_primal_map_disjoint_union);

/* X=((vertices,(edge block,edge block)), shared vertex), Y=(map,map). */
static Symbol drawn_primal_map_cut_join(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), primal = require_drawn_primal_map(s), planar = require_map_planar(s),
         connected = require_graph_connected(s), join = definition_symbol(s,"set.Union2"),
         big = definition_symbol(s,"set.Bigunion"), meet = require_intersection(s),
         disjoint = definition_symbol(s,"set.Disjoint"), singleton = definition_symbol(s,"set.Singleton");
  const DefinitionExpr *v = P0(V0), *e0 = P0(P1(V0)), *e1 = P1(P1(V0)), *c = V1;
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y)), *edges = A(join,e0,e1), *graph = PAIR(v,edges);
  const DefinitionExpr *u = U(big,e0), *w = U(big,e1);
  const DefinitionExpr *overlap = AND(EQ(A(meet,u,w),U(singleton,c)),AND(IN(c,u),IN(c,w)));
  const DefinitionExpr *connectedBlocks = AND(U(connected,PAIR(u,e0)),AND(U(connected,PAIR(w,e1)),
      U(connected,PAIR(U(big,edges),edges))));
  const DefinitionExpr *first = AND(A(primal,PAIR(v,e0),a),U(planar,a));
  const DefinitionExpr *second = AND(A(primal,PAIR(v,e1),b),U(planar,b));
  const DefinitionExpr *conditions = AND(overlap,AND(connectedBlocks,AND(first,second)));
  const DefinitionExpr *given = AND(U(simple,graph),AND(A(disjoint,e0,e1),conditions));
  return E(IMP(given,EX(AND(A(primal,L(graph),B),U(planar,B)))));
}
JORDAN_LAW("drawn-primal-map-cut-join",
           "A corner splice at a shared cut vertex combines two connected Euler-planar primal maps",
           drawn_primal_map_cut_join);


/* X=original graph, Y=its embedding. */
static Symbol finite_drawn_graph_euler_map(DefinitionState *s) {
  Operations o = operations(s);
  Symbol graph = require_finite_graph(s), embedding = require_plane_graph_embedding(s),
         primal = require_drawn_primal_map(s), planar = require_map_planar(s),
         component = require_map_component(s), restriction = require_map_restriction(s);
  const DefinitionExpr *m = B;
  const DefinitionExpr *each = AI(IN(B,P0(L(m))),U(planar,A(restriction,L(m),A(component,L(m),B))));
  return E(IMP(AND(U(graph,R(X)),A(embedding,R(X),R(Y))),
      EX(AND(A(primal,L(R(X)),m),AND(U(planar,m),each)))));
}
JORDAN_LAW("finite-drawn-graph-euler-map",
           "A finite plane drawing yields a loopless Euler-planar primal map on the original directed edges",
           finite_drawn_graph_euler_map);

/* X is the original graph. Y pairs the primal map and the dual coloring. */
static Symbol drawn_primal_cone_coloring(DefinitionState *s) {
  Operations o = operations(s);
  Symbol simple = require_simple_graph(s), primal = require_drawn_primal_map(s),
         cone = require_occurrence_cone_dual(s), color = require_map_coloring(s),
         graphColor = require_graph_coloring(s), four = require_four_colors(s);
  const DefinitionExpr *map = P0(R(Y)), *colors = P1(R(Y));
  const DefinitionExpr *guard = AND(U(simple,R(X)),AND(A(primal,R(X),map),A(color,U(cone,map),colors)));
  return E(IMP(guard,EX(A(graphColor,L(R(X)),PAIR(R(four),B)))));
}
JORDAN_LAW("drawn-primal-cone-coloring",
           "A coloring of the occurrence dual gives a four-coloring of the original graph vertices",
           drawn_primal_cone_coloring);

/* Bind the exact public challenge as the consequent of a closed premise. */
static Symbol four_color_from_combinatorial(DefinitionState *s) {
  Operations o = operations(s);
  Symbol theorem = require_combinatorial_four_color(s);
  const DefinitionChallenge *public = four_color_challenge("four-color");
  Symbol goal = definition_require(s,&public->recipe);
  return E(IMP(R(theorem),R(goal)));
}
JORDAN_LAW("four-color-from-combinatorial",
           "The closed combinatorial four-color proposition implies the public plane-graph four-color challenge",
           four_color_from_combinatorial);
