#include "internal.h"
#include "complementary-arcs.h"
#include "drawn-faces.h"
#include "drawn-paths.h"
#include "definitions/four-color/finitary.h"
#include "definitions/four-color/four-color.h"
#include "definitions/four-color/walkup.h"
#include "definitions/lists.h"

static Symbol drawn_darts(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cart = definition_symbol(s,"set.CartProd"), select = require_select(s),
         upair = definition_symbol(s,"set.Upair");
  return E(SELECT(A(cart,R(X),R(X)),IN(A(upair,P0(B),P1(B)),L(R(Y)))));
}
Symbol require_drawn_darts(DefinitionState *s) {
  static const DefinitionRecipe recipe = {
    "definition.jordan.drawnDarts.v2","drawnDarts",2,0,drawn_darts,NULL
  };
  return definition_require(s,&recipe);
}

/* X is the fixed vertex set, and Y contains the two edge sets. */
static Symbol drawn_darts_edge_partition(DefinitionState *s) {
  Operations o = operations(s);
  Symbol darts = require_drawn_darts(s), join = definition_symbol(s,"set.Union2"),
         disjoint = definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y)),
                       *d0 = A(darts,R(X),a), *d1 = A(darts,R(X),b);
  return E(AND(EQ(A(darts,R(X),A(join,a,b)),A(join,d0,d1)),
               IMP(A(disjoint,a,b),A(disjoint,d0,d1))));
}
JORDAN_LAW("drawn-darts-edge-partition",
           "Canonical directed darts distribute over edge union and preserve disjointness of edge sets",
           drawn_darts_edge_partition);

/* X=(graph,path), Y=dart. An edge position supplies both orientations. */
static Symbol drawn_path_darts(DefinitionState *s) {
  Operations o = operations(s);
  Symbol path = require_drawn_vertex_path(s), darts = require_drawn_darts(s), edges = require_drawn_path_edges(s),
         at = require_graph_apply(s), successor = require_successor(s), next = require_natural_successor(s);
  const DefinitionExpr *w = L(P1(V1)), *u = A(at,w,B), *v = A(at,w,U(next,B)),
                       *carrier = A(darts,P0(V0),U(edges,V1));
  const DefinitionExpr *present = EA(IN(B,L(U(successor,P0(V1)))),
                                     OR(EQ(L(R(Y)),PAIR(u,v)),EQ(L(R(Y)),PAIR(v,u))));
  return E(IMP(A(path,V0,V1),EQ(IN(R(Y),carrier),present)));
}
JORDAN_LAW("drawn-path-darts",
           "Every dart of a simple vertex path is a forward or backward dart at an edge position and conversely",
           drawn_path_darts);

/* X=(graph,path), Y=(vertex index,dart). */
static Symbol drawn_path_tail_fiber(DefinitionState *s) {
  Operations o = operations(s);
  Symbol path = require_drawn_vertex_path(s), darts = require_drawn_darts(s), edges = require_drawn_path_edges(s),
         at = require_graph_apply(s), successor = require_successor(s), next = require_natural_successor(s);
  const DefinitionExpr *w = P1(V1), *domain = U(successor,P0(V1)), *j = P0(R(Y)), *dart = P1(R(Y)),
                       *carrier = A(darts,P0(V0),U(edges,V1)), *u = A(at,w,j);
  const DefinitionExpr *fiber = AND(IN(dart,carrier),EQ(P0(dart),u));
  const DefinitionExpr *forward = AND(IN(j,domain),EQ(dart,PAIR(u,A(at,w,U(next,j)))));
  const DefinitionExpr *backward = EA(IN(B,L(domain)),
      AND(EQ(U(next,B),L(j)),EQ(L(dart),PAIR(L(u),A(at,L(w),B)))));
  const DefinitionExpr *given = AND(A(path,V0,V1),IN(j,U(successor,domain)));
  return E(IMP(given,EQ(fiber,OR(forward,backward))));
}
JORDAN_LAW("drawn-path-tail-fiber",
           "The outgoing darts at a vertex of a simple path are exactly the next edge and the reversed preceding edge when present",
           drawn_path_tail_fiber);

/* X=(graph,path), Y=(dart,(first alternative,second alternative)). */
static Symbol drawn_path_tail_degree(DefinitionState *s) {
  Operations o = operations(s);
  Symbol path = require_drawn_vertex_path(s), darts = require_drawn_darts(s), edges = require_drawn_path_edges(s);
  const DefinitionExpr *carrier = A(darts,P0(V0),U(edges,V1)), *d = P0(R(Y)),
                       *x = P0(P1(R(Y))), *y = P1(P1(R(Y))), *tail = P0(d);
  const DefinitionExpr *first = AND(IN(x,carrier),AND(EQ(P0(x),tail),NOT(EQ(x,d)))),
                       *second = AND(IN(y,carrier),AND(EQ(P0(y),tail),NOT(EQ(y,d))));
  const DefinitionExpr *given = AND(A(path,V0,V1),AND(IN(d,carrier),AND(first,second)));
  return E(IMP(given,EQ(x,y)));
}
JORDAN_LAW("drawn-path-tail-degree",
           "Every dart of a simple path has at most one other dart with the same tail",
           drawn_path_tail_degree);

/* X=graph, Y=path. The node permutation fixes endpoint darts and
 * exchanges the two darts at each internal tail. */
static Symbol drawn_path_node_permutation(DefinitionState *s) {
  Operations o = operations(s);
  Symbol path = require_drawn_vertex_path(s), darts = require_drawn_darts(s), edges = require_drawn_path_edges(s),
         perm = require_permutation_on(s), at = require_graph_apply(s), orbit = require_finite_orbit(s),
         select = require_select(s);
  const DefinitionExpr *carrier = A(darts,V0,U(edges,R(Y))), *n = B, *d = B,
                       *tail = P0(d), *f = A(at,L(n),d);
  const DefinitionExpr *fiber = SELECT(L(L(carrier)),EQ(P0(B),L(tail)));
  const DefinitionExpr *neighbours = AI(IN(B,L(L(L(carrier)))),
      IMP(AND(EQ(P0(B),L(tail)),NOT(EQ(B,L(d)))),EQ(L(f),B)));
  const DefinitionExpr *rows = AI(IN(d,L(L(carrier))),
      AND(EQ(P0(f),tail),AND(EQ(A(at,L(n),f),d),
          AND(EQ(A(orbit,PAIR(L(L(carrier)),L(n)),d),fiber),neighbours))));
  return E(IMP(A(path,R(X),R(Y)),EX(AND(A(perm,L(carrier),n),rows))));
}
JORDAN_LAW("drawn-path-node-permutation",
           "Node orbits of the path are its exact outgoing dart fibers, with the other dart as successor when present",
           drawn_path_node_permutation);

/* X=graph, Y=path. The witness stores E,(N,F) on the canonical carrier. */
static Symbol drawn_path_map(DefinitionState *s) {
  Operations o = operations(s);
  Symbol graph = require_finite_graph(s), path = require_drawn_vertex_path(s), darts = require_drawn_darts(s),
         edges = require_drawn_path_edges(s), valid = require_is_finite_map(s), at = require_graph_apply(s),
         orbit = require_finite_orbit(s), select = require_select(s);
  const DefinitionExpr *carrier = A(darts,V0,U(edges,R(Y))), *e = P0(B), *n = P0(P1(B)), *f = P1(P1(B)),
                       *map = PAIR(L(carrier),PAIR(e,PAIR(n,f))), *d = B;
  const DefinitionExpr *tail = P0(d), *head = P1(d), *ep = A(at,L(e),d), *fp = A(at,L(f),d), *np = A(at,L(n),d);
  const DefinitionExpr *fiber = SELECT(L(L(carrier)),EQ(P0(B),L(tail)));
  const DefinitionExpr *other = AI(IN(B,L(L(L(carrier)))),
      IMP(AND(EQ(P0(B),L(tail)),NOT(EQ(B,L(d)))),EQ(L(np),B)));
  const DefinitionExpr *rows = AI(IN(d,L(L(carrier))),AND(EQ(ep,PAIR(head,tail)),
      AND(EQ(fp,A(at,L(n),ep)),AND(EQ(P0(fp),head),
          AND(EQ(A(orbit,PAIR(L(L(carrier)),L(n)),d),fiber),other)))));
  return E(IMP(AND(U(graph,R(X)),A(path,R(X),R(Y))),EX(AND(U(valid,map),rows))));
}
JORDAN_LAW("drawn-path-map",
           "A finite simple path has a valid map on its original darts with exact edge reversal and node fibers",
           drawn_path_map);

/* Exact face successor operations around a simple path before splicing. */
static Symbol drawn_path_contour(DefinitionState *s) {
  Operations o = operations(s);
  Symbol graph = require_finite_graph(s), path = require_drawn_vertex_path(s), darts = require_drawn_darts(s),
         edges = require_drawn_path_edges(s), valid = require_is_finite_map(s), at = require_graph_apply(s),
         orbit = require_finite_orbit(s), select = require_select(s), next = require_natural_successor(s);
  const DefinitionExpr *carrier = A(darts,V0,U(edges,R(Y))), *e = P0(B), *n = P0(P1(B)), *f = P1(P1(B)),
                       *map = PAIR(L(carrier),PAIR(e,PAIR(n,f))), *d = B;
  const DefinitionExpr *tail = P0(d), *head = P1(d), *ep = A(at,L(e),d), *fp = A(at,L(f),d);
  const DefinitionExpr *fiber = SELECT(L(L(carrier)),EQ(P0(B),L(tail)));
  const DefinitionExpr *rows = AI(IN(d,L(L(carrier))),AND(EQ(ep,PAIR(head,tail)),
      AND(EQ(P0(fp),head),EQ(A(orbit,PAIR(L(L(carrier)),L(n)),d),fiber))));
  const DefinitionExpr *w = L(P1(R(Y))), *endIndex = L(P0(R(Y)));
  const DefinitionExpr *u = A(at,L(w),B), *v = A(at,L(w),U(next,B)), *z = A(at,L(w),U(next,U(next,B)));
  const DefinitionExpr *steps = AI(IN(B,L(endIndex)),
      AND(EQ(A(at,L(f),PAIR(u,v)),PAIR(v,z)),EQ(A(at,L(f),PAIR(z,v)),PAIR(v,u))));
  const DefinitionExpr *first = A(at,w,ZERO), *second = A(at,w,U(next,ZERO)),
                       *penultimate = A(at,w,endIndex), *last = A(at,w,U(next,endIndex));
  const DefinitionExpr *seam = AND(EQ(A(at,f,PAIR(second,first)),PAIR(first,second)),
                                    EQ(A(at,f,PAIR(penultimate,last)),PAIR(last,penultimate)));
  const DefinitionExpr *oneFace = EQ(A(orbit,PAIR(L(carrier),f),PAIR(first,second)),L(carrier));
  return E(IMP(AND(U(graph,R(X)),A(path,R(X),R(Y))),
      EX(AND(U(valid,map),AND(rows,AND(steps,AND(seam,oneFace)))))));
}
JORDAN_LAW("drawn-path-contour",
           "Both orientations of a finite simple path form one face orbit with the exact two turning darts and all directed steps",
           drawn_path_contour);

static Symbol drawn_edge_trace_union(DefinitionState *s) {
  Operations o = operations(s);
  Symbol join = definition_symbol(s,"set.Iunion"), apply = require_graph_apply(s),
         image = require_curve_image(s);
  return E(A(join,R(Y),U(image,A(apply,L(V1),B))));
}
GET(require_drawn_edge_trace_union,"drawnEdgeTraceUnionC",2,drawn_edge_trace_union)

static Symbol drawn_dart_trace_union(DefinitionState *s) {
  Operations o = operations(s);
  Symbol join = definition_symbol(s,"set.Iunion"), apply = require_graph_apply(s),
         image = require_curve_image(s), upair = definition_symbol(s,"set.Upair");
  return E(A(join,R(Y),U(image,A(apply,L(V1),A(upair,P0(B),P1(B))))));
}
GET(require_drawn_dart_trace_union,"drawnDartTraceUnionC",2,drawn_dart_trace_union)

static Symbol drawn_dart_trace_union_law(DefinitionState *s) {
  Operations o = operations(s);
  Symbol trace = require_drawn_dart_trace_union(s), join = definition_symbol(s,"set.Union2");
  const DefinitionExpr *a = P0(R(Y)), *b = P1(R(Y));
  return E(EQ(A(trace,R(X),A(join,a,b)),A(join,A(trace,R(X),a),A(trace,R(X),b))));
}
JORDAN_LAW("drawn-dart-trace-union",
           "The trace of a union of dart sets is the union of their traces in the original drawing",
           drawn_dart_trace_union_law);

/* X=(embedding,path), Y=the ordered dart word. */
static Symbol drawn_path_dart_word_trace(DefinitionState *s) {
  Operations o = operations(s);
  Symbol list = require_to_list(s), length = require_list_length(s), image = require_function_image(s),
         at = require_graph_apply(s), successor = require_successor(s), next = require_natural_successor(s),
         trace = require_drawn_dart_trace_union(s), pathTrace = require_drawn_path_trace(s);
  const DefinitionExpr *graph = U(list,R(Y)), *indices = U(successor,P0(V1)), *seq = L(P1(V1));
  const DefinitionExpr *rows = AI(IN(B,L(indices)),
      EQ(PAIR(A(at,seq,B),A(at,seq,U(next,B))),A(at,L(graph),B)));
  const DefinitionExpr *given = AND(EQ(indices,U(length,R(Y))),rows);
  return E(IMP(given,EQ(A(trace,V0,U(image,graph)),A(pathTrace,V0,V1))));
}
JORDAN_LAW("drawn-path-dart-word-trace",
           "The ordered path and its word of original darts have exactly the same drawing trace",
           drawn_path_dart_word_trace);

/* X=(graph,path), Y=embedding. Both oriented blocks carry the same trace. */
static Symbol drawn_path_direction_supports(DefinitionState *s) {
  Operations o = operations(s);
  Symbol path = require_drawn_vertex_path(s), darts = require_drawn_darts(s), edges = require_drawn_path_edges(s),
         at = require_graph_apply(s), successor = require_successor(s), next = require_natural_successor(s),
         image = definition_symbol(s,"set.Image"), join = definition_symbol(s,"set.Union2"),
         disjoint = definition_symbol(s,"set.Disjoint"), trace = require_drawn_dart_trace_union(s),
         pathTrace = require_drawn_path_trace(s);
  const DefinitionExpr *g = V0, *p = V1, *w = L(P1(p)), *d = U(successor,P0(p)),
                       *v = A(at,w,B), *u = A(at,w,U(next,B)),
                       *forward = A(image,d,PAIR(v,u)), *backward = A(image,d,PAIR(u,v)),
                       *carrier = A(darts,P0(g),U(edges,p)), *original = A(pathTrace,R(Y),p);
  const DefinitionExpr *blocks = AND(EQ(A(join,forward,backward),carrier),A(disjoint,forward,backward));
  const DefinitionExpr *traces = AND(EQ(A(trace,R(Y),forward),original),EQ(A(trace,R(Y),backward),original));
  return E(IMP(A(path,g,p),AND(blocks,traces)));
}
JORDAN_LAW("drawn-path-direction-supports",
           "The forward and backward path darts partition the canonical carrier and have the same original trace",
           drawn_path_direction_supports);

/* X=(graph,path), Y=(ambient dart carrier,(old F,cut F)). The two
 * path turns are exchanged in the ambient permutation. */
static Symbol drawn_path_direction_orbits(DefinitionState *s) {
  Operations o = operations(s);
  Symbol graphPath = require_drawn_vertex_path(s), darts = require_drawn_darts(s), edges = require_drawn_path_edges(s),
         at = require_graph_apply(s), successor = require_successor(s), next = require_natural_successor(s),
         image = definition_symbol(s,"set.Image"), valid = require_permutation_on(s), finite = require_finite(s),
         orbit = require_finite_orbit(s), swap = require_permutation_successor_swap(s);
  const DefinitionExpr *graph = V0, *path = V1, *w = P1(path), *n = P0(path),
                       *d = P0(R(Y)), *p = P0(P1(R(Y))), *q = P1(P1(R(Y)));
  const DefinitionExpr *first = A(at,w,ZERO), *second = A(at,w,U(next,ZERO)),
                       *penultimate = A(at,w,n), *last = A(at,w,U(next,n));
  const DefinitionExpr *alpha = PAIR(second,first), *beta = PAIR(penultimate,last);
  const DefinitionExpr *u = A(at,L(w),B), *v = A(at,L(w),U(next,B)), *z = A(at,L(w),U(next,U(next,B)));
  const DefinitionExpr *steps = AI(IN(B,L(n)),
      AND(EQ(A(at,L(p),PAIR(u,v)),PAIR(v,z)),EQ(A(at,L(p),PAIR(z,v)),PAIR(v,u))));
  const DefinitionExpr *turns = AND(EQ(A(at,p,alpha),PAIR(first,second)),EQ(A(at,p,beta),PAIR(last,penultimate)));
  const DefinitionExpr *pathDarts = A(darts,P0(graph),U(edges,path));
  const DefinitionExpr *start = EQ(A(orbit,PAIR(d,p),alpha),pathDarts);
  const DefinitionExpr *typed = AND(U(finite,d),AND(A(valid,d,p),A(valid,d,q)));
  const DefinitionExpr *given = AND(A(graphPath,graph,path),AND(typed,
      AND(A(swap,PAIR(d,PAIR(p,q)),PAIR(alpha,beta)),AND(start,AND(steps,turns)))));
  const DefinitionExpr *forward = A(image,U(successor,n),PAIR(u,v)), *backward = A(image,U(successor,n),PAIR(v,u));
  return E(IMP(given,AND(EQ(A(orbit,PAIR(d,q),beta),forward),EQ(A(orbit,PAIR(d,q),alpha),backward))));
}
JORDAN_LAW("drawn-path-direction-orbits",
           "Exchanging the two endpoint turns splits the path contour into the exact forward and backward dart orbits",
           drawn_path_direction_orbits);

/* X=(embedding,retained edges), Y=path. No path validity is needed for
 * this equality of two ways of indexing the same edge traces. */
static Symbol drawn_ear_trace_extension(DefinitionState *s) {
  Operations o = operations(s);
  Symbol edgeTrace = require_drawn_edge_trace_union(s), pathEdges = require_drawn_path_edges(s),
         pathTrace = require_drawn_path_trace(s), join = definition_symbol(s,"set.Union2");
  return E(EQ(A(edgeTrace,V0,A(join,V1,U(pathEdges,R(Y)))),
              A(join,A(edgeTrace,V0,V1),A(pathTrace,V0,R(Y)))));
}
JORDAN_LAW("drawn-ear-trace-extension",
           "Retaining the ear edges adds exactly the original ear trace to the drawing trace",
           drawn_ear_trace_extension);

static Symbol drawn_face_walk_state(DefinitionState *s) {
  Operations o = operations(s);
  Symbol valid = require_is_finite_map(s), darts = require_drawn_darts(s),
         orbit = require_finite_orbit(s), orbits = require_orbit_family(s), apply = require_graph_apply(s),
         dom = require_function_domain(s), injective = require_injective_function(s), select = require_select(s),
         trace = require_drawn_edge_trace_union(s), faceTrace = require_drawn_dart_trace_union(s),
         comp = require_plane_complement(s), component = require_path_component(s),
         closed = require_simple_closed_curve(s), image = require_curve_image(s), closure = require_plane_closure(s),
         join = definition_symbol(s,"set.Union2");
  const DefinitionExpr *graph = P0(V0), *drawing = P1(V0), *kept = V1,
                       *map = P0(R(Y)), *regions = P1(R(Y)), *d = P0(map),
                       *e = P0(P1(map)), *n = P0(P1(P1(map))), *f = P1(P1(P1(map))),
                       *faces = A(orbits,d,f), *outside = U(comp,A(trace,drawing,kept));
  const DefinitionExpr *nodeFiber = SELECT(L(d),EQ(P0(B),P0(L(B))));
  const DefinitionExpr *maps = AI(IN(B,L(d)),
      AND(EQ(A(apply,L(e),B),PAIR(P1(B),P0(B))),
          AND(EQ(P0(A(apply,L(f),B)),P1(B)),EQ(A(orbit,L(PAIR(d,n)),B),nodeFiber))));
  const DefinitionExpr *face = A(orbit,L(PAIR(d,f)),P0(B));
  const DefinitionExpr *a = P0(B), *b = P1(B);
  const DefinitionExpr *simpleTails = AI(AND(IN(a,L(d)),IN(b,face)),
                                             IMP(EQ(P0(a),P0(b)),EQ(a,b)));
  /* At depth one B is a face orbit, and region is its labelled open set. */
  const DefinitionExpr *region = A(apply,L(regions),B), *boundary = A(faceTrace,L(drawing),B);
  const DefinitionExpr *rooted = AI(IN(B,L(region)),
      AND(IN(B,L(L(outside))),EQ(A(component,B,L(L(outside))),L(region))));
  const DefinitionExpr *curve = EX(AND(U(closed,B),EQ(U(image,B),L(boundary))));
  const DefinitionExpr *geometry = AI(IN(B,L(faces)), AND(NOT(EQ(region,ZERO)),
      AND(rooted, AND(EQ(U(closure,region),A(join,region,boundary)),curve))));
  const DefinitionExpr *covers = AI(IN(B,L(outside)),
      EA(IN(B,L(L(faces))),IN(L(B),A(apply,L(L(regions)),B))));
  const DefinitionExpr *labels = AND(U(injective,regions),AND(EQ(U(dom,regions),faces),
                                                    AND(geometry,covers)));
  return E(AND(SUBSET(kept,P1(graph)),AND(U(valid,map),AND(EQ(d,A(darts,P0(graph),kept)),
                                                     AND(maps,AND(simpleTails,labels))))));
}
GET(require_drawn_face_walk_state,"drawnFaceWalkStateC",2,drawn_face_walk_state)

/* X=(drawing data,state), Y=(oriented face orbit,vertex). */
static Symbol drawn_face_vertex_corner(DefinitionState *s) {
  Operations o = operations(s);
  Symbol embedding = require_plane_graph_embedding(s), state = require_drawn_face_walk_state(s),
         orbits = require_orbit_family(s), trace = require_drawn_dart_trace_union(s), at = require_graph_apply(s);
  const DefinitionExpr *graph = P0(P0(V0)), *drawing = P1(P0(V0)), *map = P0(V1),
                       *face = P0(R(Y)), *atom = P1(R(Y)), *pos = A(at,P0(drawing),atom),
                       *family = A(orbits,P0(map),P1(P1(P1(map))));
  const DefinitionExpr *given = AND(A(embedding,graph,drawing),AND(A(state,V0,V1),
      AND(IN(face,family),AND(IN(atom,P0(graph)),IN(pos,A(trace,drawing,face))))));
  return E(IMP(given,EA(IN(B,L(face)),EQ(P1(B),L(atom)))));
}
JORDAN_LAW("drawn-face-vertex-corner",
           "An original vertex on an oriented face boundary has an incoming dart in that face orbit",
           drawn_face_vertex_corner);

/* X=(old drawing data,old state), Y=(chosen face,(arrival at a,arrival at b)). */
static Symbol drawn_face_ordered_cut_pieces(DefinitionState *s) {
  Operations o = operations(s);
  Symbol embedding = require_plane_graph_embedding(s), state = require_drawn_face_walk_state(s),
         orbits = require_orbit_family(s), orbit = require_finite_orbit(s), perm = require_permutation_on(s),
         swap = require_permutation_successor_swap(s), trace = require_drawn_dart_trace_union(s),
         decomp = require_arc_decomposition(s), image = require_curve_image(s), at = require_graph_apply(s),
         disjoint = definition_symbol(s,"set.Disjoint"), join = definition_symbol(s,"set.Union2");
  const DefinitionExpr *graph = P0(P0(V0)), *drawing = P1(P0(V0)), *map = P0(V1), *d = P0(map),
                       *f = P1(P1(P1(map))), *family = A(orbits,d,f), *face = P0(R(Y)),
                       *a = P0(P1(R(Y))), *b = P1(P1(R(Y)));
  const DefinitionExpr *corners = AND(IN(a,face),AND(IN(b,face),NOT(EQ(a,b))));
  const DefinitionExpr *given = AND(A(embedding,graph,drawing),AND(A(state,V0,V1),AND(IN(face,family),corners)));
  const DefinitionExpr *q = P0(B), *arcs = P1(B), *A0 = P0(arcs), *A1 = P1(arcs),
                       *s0 = A(orbit,PAIR(L(d),q),L(b)), *s1 = A(orbit,PAIR(L(d),q),L(a));
  const DefinitionExpr *contacts = AND(A(disjoint,s0,s1),EQ(A(join,s0,s1),L(face)));
  const DefinitionExpr *pc = A(at,L(P0(drawing)),L(P1(a))), *qc = A(at,L(P0(drawing)),L(P1(b)));
  const DefinitionExpr *firstEnds = AND(EQ(A(at,A0,ZERO),pc),EQ(A(at,A0,ONE),qc));
  const DefinitionExpr *secondEnds = AND(EQ(A(at,A1,ZERO),qc),EQ(A(at,A1,ONE),pc));
  const DefinitionExpr *pieces = AND(AND(EQ(U(image,A0),A(trace,L(drawing),s0)),
                                      AND(firstEnds,AI(IN(B,L(s0)),NOT(EQ(P0(B),L(L(P1(b)))))))),
                                    AND(EQ(U(image,A1),A(trace,L(drawing),s1)),
                                      AND(secondEnds,AI(IN(B,L(s1)),NOT(EQ(P0(B),L(L(P1(a)))))))));
  const DefinitionExpr *switched = A(swap,PAIR(L(d),PAIR(L(f),q)),L(PAIR(a,b)));
  return E(IMP(given,EX(AND(A(perm,L(d),q),AND(switched,AND(contacts,
      AND(A(decomp,L(A(trace,drawing,face)),arcs),pieces)))))));
}
JORDAN_LAW("drawn-face-ordered-cut-pieces",
           "Cutting an oriented face at two arrivals realizes its exact directed orbit pieces as boundary arcs in the original drawing",
           drawn_face_ordered_cut_pieces);

/* X=(old data,old state), Y=(ear,(face,((arrival a,arrival b),old cut F))). */
static Symbol drawn_ear_splice(DefinitionState *s, bool incidence) {
  Operations o = operations(s);
  Symbol graphFinite = require_finite_graph(s), embedding = require_plane_graph_embedding(s),
         state = require_drawn_face_walk_state(s), ear = require_drawn_ear(s), edges = require_drawn_path_edges(s),
         darts = require_drawn_darts(s), orbit = require_finite_orbit(s), orbits = require_orbit_family(s),
         swap = require_permutation_successor_swap(s), perm = require_permutation_on(s), valid = require_is_finite_map(s),
         at = require_graph_apply(s), successor = require_successor(s), next = require_natural_successor(s),
         select = require_select(s), count = require_nat_cardinality(s),
         join = definition_symbol(s,"set.Union2"), image = definition_symbol(s,"set.Image");
  const DefinitionExpr *data = V0, *stored = V1, *graph = P0(P0(data)), *draw = P1(P0(data)), *kept = P1(data),
                       *map = P0(stored), *d = P0(map), *e = P0(P1(map)), *n = P0(P1(P1(map))), *f = P1(P1(P1(map)));
  const DefinitionExpr *path = P0(R(Y)), *face = P0(P1(R(Y))), *payload = P1(P1(R(Y))), *oldCut = P1(payload),
                       *a = P0(P0(payload)), *b = P1(P0(payload)), *w = P1(path), *last = P0(path);
  const DefinitionExpr *entrances = AND(IN(a,face),AND(IN(b,face),AND(NOT(EQ(a,b)),
      AND(EQ(P1(a),A(at,w,ZERO)),EQ(P1(b),A(at,w,U(next,last)))))));
  const DefinitionExpr *pattern = AND(IN(face,A(orbits,d,f)),AND(entrances,
      AND(A(perm,d,oldCut),A(swap,PAIR(d,PAIR(f,oldCut)),PAIR(a,b)))));
  const DefinitionExpr *given = AND(U(graphFinite,graph),AND(A(embedding,graph,draw),
      AND(A(state,data,stored),AND(A(ear,PAIR(graph,kept),path),pattern))));
  const DefinitionExpr *newMap = P0(B), *records = P1(B), *earMap = P0(records), *mid = P1(records),
                       *joint = P0(newMap), *newE = P0(P1(newMap)), *newN = P0(P1(P1(newMap))), *newF = P1(P1(P1(newMap)));
  const DefinitionExpr *de = P0(earMap), *ee = P0(P1(earMap)), *ne = P0(P1(P1(earMap))), *fe = P1(P1(P1(earMap))),
                       *midN = P0(mid), *midF = P1(mid), *beforeF = A(join,L(f),fe), *beforeN = A(join,L(n),ne);
  const DefinitionExpr *forward0 = PAIR(A(at,w,ZERO),A(at,w,U(next,ZERO))),
                       *end0 = PAIR(P1(forward0),P0(forward0)),
                       *end1 = PAIR(A(at,w,last),A(at,w,U(next,last)));
  const DefinitionExpr *firstSwitch = A(swap,PAIR(joint,PAIR(beforeN,midN)),
      PAIR(A(at,beforeF,L(a)),A(at,beforeF,L(end0))));
  const DefinitionExpr *secondSwitch = A(swap,PAIR(joint,PAIR(midN,newN)),
      PAIR(A(at,midF,L(b)),A(at,midF,L(end1))));
  const DefinitionExpr *arrows = AND(A(swap,PAIR(joint,PAIR(beforeF,midF)),L(PAIR(a,end0))),
                                    A(swap,PAIR(joint,PAIR(midF,newF)),L(PAIR(b,end1))));
  const DefinitionExpr *midMap = PAIR(joint,PAIR(newE,PAIR(midN,midF)));
  const DefinitionExpr *typed = AND(U(valid,newMap),AND(U(valid,midMap),AND(U(valid,earMap),
      AND(EQ(de,L(A(darts,P0(graph),U(edges,path)))),AND(EQ(joint,A(join,L(d),de)),
          AND(EQ(joint,L(A(darts,P0(graph),A(join,kept,U(edges,path))))),EQ(newE,A(join,L(e),ee))))))));
  const DefinitionExpr *outgoing = SELECT(L(de),EQ(P0(B),P0(L(B))));
  const DefinitionExpr *earRows = AI(IN(B,L(de)),AND(EQ(A(at,L(ee),B),PAIR(P1(B),P0(B))),
      AND(EQ(P0(A(at,L(fe),B)),P1(B)),EQ(A(orbit,L(PAIR(de,ne)),B),outgoing))));
  const DefinitionExpr *base = PAIR(d,oldCut), *aPiece = A(orbit,base,b), *bPiece = A(orbit,base,a);
  const DefinitionExpr *u = A(at,L(w),B), *v = A(at,L(w),U(next,B)), *ix = U(successor,last);
  const DefinitionExpr *newA = A(join,L(aPiece),L(A(image,ix,PAIR(v,u)))),
                       *newB = A(join,L(bPiece),L(A(image,ix,PAIR(u,v)))), *after = PAIR(joint,newF);
  const DefinitionExpr *faceCount = EQ(U(count,A(orbits,joint,newF)),U(count,A(orbits,joint,beforeF)));
  const DefinitionExpr *faceShapes = AND(EQ(A(orbit,after,L(b)),newA),AND(EQ(A(orbit,after,L(a)),newB),faceCount));
  const DefinitionExpr *other = AI(IN(B,L(L(d))),IMP(NOT(IN(B,L(L(face)))),
      EQ(A(orbit,L(after),B),A(orbit,L(L(PAIR(d,f))),B))));
  const DefinitionExpr *out = AND(typed,AND(earRows,AND(arrows,AND(AND(firstSwitch,secondSwitch),AND(faceShapes,other)))));
  if (!incidence)
    return E(IMP(given,EX(out)));
  const DefinitionExpr *fiber = SELECT(L(joint),EQ(P0(B),P0(L(B))));
  const DefinitionExpr *rows = AI(IN(B,L(joint)),AND(EQ(A(at,L(newE),B),PAIR(P1(B),P0(B))),
      AND(EQ(P0(A(at,L(newF),B)),P1(B)),EQ(A(orbit,L(PAIR(joint,newN)),B),fiber))));
  const DefinitionExpr *increased = EQ(U(count,A(orbits,joint,newF)),L(U(successor,U(count,A(orbits,d,f)))));
  return E(IMP(given,EX(AND(out,AND(rows,increased)))));
}
static Symbol drawn_ear_spliced_orbits(DefinitionState *s) { return drawn_ear_splice(s,false); }
JORDAN_LAW("drawn-ear-spliced-orbits",
           "The actual two corner exchanges yield the two exact oriented ear faces and preserve all other old face orbits",
           drawn_ear_spliced_orbits);
static Symbol drawn_ear_spliced_map(DefinitionState *s) { return drawn_ear_splice(s,true); }
JORDAN_LAW("drawn-ear-spliced-map",
           "The two corner exchanges preserve directed incidence and full node fibers, and add exactly one face",
           drawn_ear_spliced_map);

/* Witness (selected face,((arrivals,old cut F),(child regions,(P,(A,B))))).
 * A and B are realized by the finite cut walks of the old oriented face. */
static Symbol drawn_ear_face_labels(DefinitionState *s) {
  Operations o = operations(s);
  Symbol graphFinite = require_finite_graph(s), embedding = require_plane_graph_embedding(s), state = require_drawn_face_walk_state(s),
         ear = require_drawn_ear(s), edges = require_drawn_path_edges(s), pathTrace = require_drawn_path_trace(s),
         drawnTrace = require_drawn_edge_trace_union(s), faceTrace = require_drawn_dart_trace_union(s),
         at = require_graph_apply(s), successor = require_successor(s), next = require_natural_successor(s),
         orbits = require_orbit_family(s), orbit = require_finite_orbit(s), select = require_select(s),
         perm = require_permutation_on(s), swap = require_permutation_successor_swap(s),
         comp = require_plane_complement(s), component = require_path_component(s), closure = require_plane_closure(s),
         arc = require_plane_arc(s), decomp = require_arc_decomposition(s), image = require_curve_image(s),
         reverse = require_reversed_curve(s), concat = require_concat_curve(s), closed = require_simple_closed_curve(s),
         two = require_two_plane_components(s), join = definition_symbol(s,"set.Union2"), disjoint = definition_symbol(s,"set.Disjoint"),
         upair = definition_symbol(s,"set.Upair"), range = definition_symbol(s,"set.Image");
  const DefinitionExpr *data = V0, *stored = V1, *g = P0(P0(data)), *emb = P1(P0(data)), *kept = P1(data),
                       *map = P0(stored), *d = P0(map), *f = P1(P1(P1(map))), *labels = P1(stored),
                       *path = R(Y), *n = P0(path), *seq = P1(path), *a = A(at,seq,ZERO), *b = A(at,seq,U(next,n));
  const DefinitionExpr *given = AND(U(graphFinite,g),AND(A(embedding,g,emb),AND(A(state,data,stored),A(ear,PAIR(g,kept),path))));
  const DefinitionExpr *ordinary = U(comp,A(drawnTrace,emb,kept)), *trace = A(pathTrace,emb,path),
                       *newOutside = U(comp,A(drawnTrace,emb,A(join,kept,U(edges,path))));
  const DefinitionExpr *dev = A(upair,A(at,P0(emb),a),A(at,P0(emb),b));
  const DefinitionExpr *oldFace = P0(B), *records = P1(B), *cornersAndCut = P0(records), *new = P1(records),
                       *corners = P0(cornersAndCut), *aCut = P0(corners), *bCut = P1(corners), *q = P1(cornersAndCut),
                       *children = P0(new), *curves = P1(new), *P = P0(curves), *AB = P1(curves), *A0 = P0(AB), *A1 = P1(AB);
  const DefinitionExpr *side = A(at,L(labels),oldFace), *openEar = SELECT(L(trace),NOT(IN(B,L(L(dev)))));
  const DefinitionExpr *chosen = AND(IN(oldFace,L(A(orbits,d,f))),SUBSET(openEar,side));
  const DefinitionExpr *arrivals = AND(IN(aCut,oldFace),AND(IN(bCut,oldFace),AND(NOT(EQ(aCut,bCut)),
      AND(EQ(P1(aCut),L(a)),EQ(P1(bCut),L(b))))));
  const DefinitionExpr *cut = AND(A(perm,L(d),q),A(swap,PAIR(L(d),PAIR(L(f),q)),PAIR(aCut,bCut)));
  const DefinitionExpr *CA = A(orbit,PAIR(L(d),q),bCut), *CB = A(orbit,PAIR(L(d),q),aCut);
  const DefinitionExpr *parts = AND(A(disjoint,CA,CB),AND(EQ(A(join,CA,CB),oldFace),
      AND(AI(IN(B,L(CA)),NOT(EQ(P0(B),L(L(b))))),AI(IN(B,L(CB)),NOT(EQ(P0(B),L(L(a))))))));
  const DefinitionExpr *same = AND(U(arc,P),AND(EQ(U(image,P),L(trace)),AND(A(decomp,A(faceTrace,L(emb),oldFace),AB),
      AND(EQ(U(image,A0),A(faceTrace,L(emb),CA)),EQ(U(image,A1),A(faceTrace,L(emb),CB))))));
  const DefinitionExpr *pieces = A(two,SELECT(side,NOT(IN(B,L(L(trace))))),children);
  const DefinitionExpr *x = A(at,L(seq),B), *y = A(at,L(seq),U(next,B)), *ix = U(successor,n),
                       *forward = A(range,ix,PAIR(x,y)), *backward = A(range,ix,PAIR(y,x));
  const DefinitionExpr *faceA = A(join,CA,L(backward)), *faceB = A(join,CB,L(forward)),
                       *pathA = A(concat,A0,U(reverse,P)), *pathB = A(concat,A1,P), *u = P0(children), *v = P1(children);
#define NEW_GEO(R,F,C) AND(EQ(U(closure,R),A(join,R,A(faceTrace,L(emb),F))), \
  AND(AI(IN(B,L(R)),AND(IN(B,L(L(newOutside))),EQ(A(component,B,L(L(newOutside))),L(R)))), \
      AND(U(closed,C),EQ(U(image,C),A(faceTrace,L(emb),F)))))
  const DefinitionExpr *geometry = AND(NEW_GEO(u,faceA,pathA),NEW_GEO(v,faceB,pathB));
#undef NEW_GEO
  const DefinitionExpr *untouched = AI(AND(IN(B,L(L(ordinary))),NOT(IN(B,L(side)))),
      EQ(A(component,B,L(L(newOutside))),A(component,B,L(L(ordinary)))));
  return E(IMP(given,EX(AND(chosen,AND(arrivals,AND(cut,AND(parts,AND(same,AND(pieces,AND(geometry,untouched))))))))));
}
JORDAN_LAW("drawn-ear-face-labels",
           "The realized cut pieces and the original ear label both crossed dart supports by their actual complementary regions",
           drawn_ear_face_labels);

/* X=(graph,(carrier,successor)), Y=(first,(last,word)). */
static Symbol drawn_dart_word_path(DefinitionState *s) {
  Operations o = operations(s);
  Symbol graphPath = require_drawn_vertex_path(s), orbitPath = require_finite_orbit_path(s),
         toList = require_to_list(s), len = require_list_length(s), image = require_function_image(s),
         darts = require_drawn_darts(s), at = require_graph_apply(s), successor = require_successor(s),
         next = require_natural_successor(s);
  const DefinitionExpr *g = V0, *q = P1(V1), *x = P0(R(Y)), *y = P0(P1(R(Y))), *word = P1(P1(R(Y))),
                       *wordGraph = U(toList,word), *length = U(len,word), *range = U(image,wordGraph);
  const DefinitionExpr *original = SUBSET(range,A(darts,P0(g),P1(g)));
  const DefinitionExpr *a = P0(B), *b = P1(B);
  const DefinitionExpr *distinct = AI(AND(IN(a,L(range)),IN(b,L(range))),IMP(EQ(P0(a),P0(b)),EQ(a,b)));
  const DefinitionExpr *heads = AI(IN(B,L(range)),
      AND(NOT(EQ(P0(B),L(P1(y)))),IMP(NOT(EQ(B,L(y))),EQ(P0(A(at,L(q),B)),P1(B)))));
  const DefinitionExpr *given = AND(A(orbitPath,V1,R(Y)),AND(original,AND(distinct,heads)));
  const DefinitionExpr *path = B, *n = P0(path), *seq = L(P1(path));
  const DefinitionExpr *rows = AI(IN(B,L(U(successor,n))),
      EQ(PAIR(A(at,seq,B),A(at,seq,U(next,B))),A(at,L(L(wordGraph)),B)));
  const DefinitionExpr *ends = AND(EQ(A(at,P1(path),ZERO),L(P0(x))),EQ(A(at,P1(path),U(next,n)),L(P1(y))));
  return E(IMP(given,EX(AND(A(graphPath,L(g),path),AND(EQ(U(successor,n),L(length)),AND(ends,rows))))));
}
JORDAN_LAW("drawn-dart-word-path",
           "An ordered dart piece with distinct vertices and matched incidences gives exactly a simple vertex path on those darts",
           drawn_dart_word_path);

static Symbol drawn_ear(DefinitionState *s) {
  Operations o = operations(s);
  Symbol path = require_drawn_vertex_path(s), edgeSet = require_drawn_path_edges(s),
         next = require_natural_successor(s), apply = require_graph_apply(s),
         bigunion = definition_symbol(s,"set.Bigunion"), disjoint = definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *last = U(next,P0(R(Y))), *vertices = P1(R(Y)),
                       *oldVertices = U(bigunion,V1), *added = U(edgeSet,R(Y)),
                       *a = A(apply,vertices,ZERO), *b = A(apply,vertices,last);
  const DefinitionExpr *interiorNew = AI(AND(IN(B,L(last)),NOT(EQ(B,ZERO))),
      NOT(IN(A(apply,L(vertices),B),L(oldVertices))));
  return E(AND(A(path,V0,R(Y)),AND(A(disjoint,V1,added),
      AND(AND(IN(a,oldVertices),IN(b,oldVertices)),interiorNew))));
}
GET(require_drawn_ear,"drawnEar",2,drawn_ear)

/* X=(graph,retained edges), Y=ear path. */
static Symbol drawn_ear_size_increments(DefinitionState *s) {
  Operations o = operations(s);
  Symbol graph = require_finite_graph(s), ear = require_drawn_ear(s), pathEdges = require_drawn_path_edges(s),
         count = require_nat_cardinality(s), plus = require_integer_nat_add(s), next = require_natural_successor(s),
         join = definition_symbol(s,"set.Union2"), bigunion = definition_symbol(s,"set.Bigunion");
  const DefinitionExpr *kept = V1, *path = R(Y), *n = P0(path), *after = A(join,kept,U(pathEdges,path));
  const DefinitionExpr *given = AND(U(graph,V0),AND(SUBSET(kept,P1(V0)),A(ear,R(X),path)));
  const DefinitionExpr *vertices = EQ(U(count,U(bigunion,after)),A(plus,U(count,U(bigunion,kept)),n));
  const DefinitionExpr *edges = EQ(U(count,after),A(plus,U(count,kept),U(next,n)));
  return E(IMP(given,AND(vertices,edges)));
}
JORDAN_LAW("drawn-ear-size-increments",
           "An ear with one more edge than its last edge index adds exactly that many edges and one fewer active vertices",
           drawn_ear_size_increments);

/* Find the old oriented face from the open ear and recover the data needed
 * to cut that actual component of the old drawing. */
static Symbol drawn_ear_selected_face(DefinitionState *s) {
  Operations o = operations(s);
  Symbol finite = require_finite_graph(s), embedding = require_plane_graph_embedding(s),
         state = require_drawn_face_walk_state(s), ear = require_drawn_ear(s),
         trace = require_drawn_edge_trace_union(s), faceTrace = require_drawn_dart_trace_union(s),
         pathTrace = require_drawn_path_trace(s), apply = require_graph_apply(s),
         next = require_natural_successor(s), arc = require_plane_arc(s), image = require_curve_image(s),
         closed = require_plane_closed(s), simple = require_simple_closed_curve(s),
         orbits = require_orbit_family(s), closure = require_plane_closure(s),
         comp = require_plane_complement(s), component = require_path_component(s),
         select = require_select(s), join = definition_symbol(s,"set.Union2"),
         upair = definition_symbol(s,"set.Upair");
  const DefinitionExpr *fixed = P0(V0), *graph = P0(fixed), *drawing = P1(fixed), *kept = P1(V0),
                       *stored = V1, *map = P0(stored), *labels = P1(stored),
                       *oldFaces = A(orbits,P0(map),P1(P1(P1(map)))),
                       *oldTrace = A(trace,drawing,kept), *outside = U(comp,oldTrace),
                       *vertices = P1(R(Y)), *last = U(next,P0(R(Y))),
                       *a = A(apply,P0(drawing),A(apply,vertices,ZERO)),
                       *b = A(apply,P0(drawing),A(apply,vertices,last));
  const DefinitionExpr *given = AND(U(finite,graph),AND(A(embedding,graph,drawing),
      AND(A(state,V0,stored),A(ear,PAIR(graph,kept),R(Y)))));
  /* The selected witness is (oldFace,(point,(boundary,earArc))). */
  const DefinitionExpr *face = P0(B), *p = P0(P1(B)), *f = P0(P1(P1(B))), *e = P1(P1(P1(B))),
                       *region = A(apply,L(labels),face), *boundary = U(image,f),
                       *ends = A(upair,A(apply,e,ZERO),A(apply,e,ONE)),
                       *openEar = SELECT(U(image,e),NOT(IN(B,L(ends))));
  const DefinitionExpr *found = AND(IN(face,L(oldFaces)),AND(IN(p,region),
      AND(IN(p,L(outside)),EQ(A(component,p,L(outside)),region))));
  const DefinitionExpr *curve = AND(U(simple,f),AND(EQ(boundary,A(faceTrace,L(drawing),face)),
      AND(SUBSET(boundary,L(oldTrace)),EQ(U(closure,region),A(join,region,boundary)))));
  const DefinitionExpr *cross = AND(U(arc,e),AND(EQ(U(image,e),L(A(pathTrace,drawing,R(Y)))),
      AND(AND(EQ(A(apply,e,ZERO),L(a)),EQ(A(apply,e,ONE),L(b))),
          AND(AND(IN(L(a),boundary),IN(L(b),boundary)),SUBSET(openEar,region)))));
  return E(IMP(given,AND(U(closed,oldTrace),EX(AND(found,AND(curve,cross))))));
}
JORDAN_LAW("drawn-ear-selected-face",
           "The open ear determines its old oriented face and supplies the Jordan crosscut data",
           drawn_ear_selected_face);

/* Exact region replacement, using the trace operation of the enlarged
 * original drawing. Witness is (oldFace,((A,B),(R_A,R_B))). */
static Symbol drawn_ear_cut_regions(DefinitionState *s) {
  Operations o = operations(s);
  Symbol finite = require_finite_graph(s), embedding = require_plane_graph_embedding(s),
         state = require_drawn_face_walk_state(s), ear = require_drawn_ear(s),
         trace = require_drawn_edge_trace_union(s), faceTrace = require_drawn_dart_trace_union(s),
         pathTrace = require_drawn_path_trace(s), pathEdges = require_drawn_path_edges(s),
         apply = require_graph_apply(s), next = require_natural_successor(s),
         orbits = require_orbit_family(s), closure = require_plane_closure(s),
         comp = require_plane_complement(s), component = require_path_component(s),
         select = require_select(s), join = definition_symbol(s,"set.Union2"),
         upair = definition_symbol(s,"set.Upair"), decomp = require_arc_decomposition(s),
         image = require_curve_image(s), two = require_two_plane_components(s);
  const DefinitionExpr *fixed = P0(V0), *graph = P0(fixed), *drawing = P1(fixed), *kept = P1(V0),
                       *stored = V1, *map = P0(stored), *labels = P1(stored),
                       *faces = A(orbits,P0(map),P1(P1(P1(map)))),
                       *cut = A(pathTrace,drawing,R(Y)),
                       *outside = U(comp,A(trace,drawing,kept)),
                       *after = U(comp,A(trace,drawing,A(join,kept,U(pathEdges,R(Y))))),
                       *vertices = P1(R(Y)), *last = U(next,P0(R(Y))),
                       *a = A(apply,P0(drawing),A(apply,vertices,ZERO)),
                       *b = A(apply,P0(drawing),A(apply,vertices,last)),
                       *ends = A(upair,a,b), *interior = SELECT(cut,NOT(IN(B,L(ends))));
  const DefinitionExpr *given = AND(U(finite,graph),AND(A(embedding,graph,drawing),
      AND(A(state,V0,stored),A(ear,PAIR(graph,kept),R(Y)))));
  const DefinitionExpr *face = P0(B), *ab = P0(P1(B)), *children = P1(P1(B)),
                       *u = P0(children), *v = P1(children), *w = A(apply,L(labels),face),
                       *remaining = SELECT(w,NOT(IN(B,L(L(cut))))),
                       *oldTrace = A(faceTrace,L(drawing),face);
  const DefinitionExpr *selected = AND(IN(face,L(faces)),SUBSET(L(interior),w));
  const DefinitionExpr *cutEnds = AND(EQ(A(apply,P0(ab),ZERO),L(a)),EQ(A(apply,P0(ab),ONE),L(b)));
  const DefinitionExpr *boundaries =
      AND(EQ(U(closure,u),A(join,u,A(join,U(image,P0(ab)),L(cut)))),
          EQ(U(closure,v),A(join,v,A(join,U(image,P1(ab)),L(cut)))));
  const DefinitionExpr *rooted = AND(
      AI(IN(B,L(u)),EQ(A(component,B,L(L(after))),L(u))),
      AI(IN(B,L(v)),EQ(A(component,B,L(L(after))),L(v))));
  const DefinitionExpr *preserved = AI(AND(IN(B,L(L(outside))),NOT(IN(B,L(w)))),
      EQ(A(component,B,L(L(after))),A(component,B,L(L(outside)))));
  return E(IMP(given,EX(AND(selected,AND(A(decomp,oldTrace,ab),AND(cutEnds,
      AND(A(two,remaining,children),AND(boundaries,AND(rooted,preserved)))))))));
}
JORDAN_LAW("drawn-ear-cut-regions",
           "The ear cuts the selected oriented face into two actual components of the enlarged drawing",
           drawn_ear_cut_regions);

/* Y=(last edge index, vertex sequence). The active old vertices are the
 * union of the retained edges. This includes the single-edge ear n=0. */
static Symbol drawn_ear_insertion(DefinitionState *s) {
  Operations o = operations(s);
  Symbol embedding = require_plane_graph_embedding(s), finite = require_finite_graph(s),
         state = require_drawn_face_walk_state(s), ear = require_drawn_ear(s),
         edgeSet = require_drawn_path_edges(s), pathTrace = require_drawn_path_trace(s),
         apply = require_graph_apply(s), successor = require_successor(s), next = require_natural_successor(s),
         select = require_select(s), join = definition_symbol(s,"set.Union2"), size = require_nat_cardinality(s),
         bigunion = definition_symbol(s,"set.Bigunion"), disjoint = definition_symbol(s,"set.Disjoint"),
         image = definition_symbol(s,"set.Image"), orbits = require_orbit_family(s),
         upair = definition_symbol(s,"set.Upair"), add = require_integer_nat_add(s);
  const DefinitionExpr *fixed = P0(V0), *graph = P0(fixed), *drawing = P1(fixed), *kept = P1(V0),
                       *oldState = V1, *map = P0(oldState), *labels = P1(oldState),
                       *oldFaces = A(orbits,P0(map),P1(P1(P1(map)))),
                       *n = P0(R(Y)), *vertices = P1(R(Y)), *last = U(next,n),
                       *a = A(apply,vertices,ZERO), *b = A(apply,vertices,last),
                       *oldVertices = U(bigunion,kept), *added = U(edgeSet,R(Y)),
                       *keptNext = A(join,kept,added);
  const DefinitionExpr *earData = A(ear,PAIR(graph,kept),R(Y));
  const DefinitionExpr *input = AND(U(finite,graph),AND(A(embedding,graph,drawing),
      AND(A(state,V0,oldState),earData)));

  /* Witness is (newState,(oldFace,(forwardOldPiece,backwardOldPiece))). */
  const DefinitionExpr *result = P0(B), *newMap = P0(result), *newLabels = P1(result),
                       *oldFace = P0(P1(B)), *pieces = P1(P1(B)), *ab = P0(pieces), *ba = P1(pieces),
                       *newFaces = A(orbits,P0(newMap),P1(P1(P1(newMap))));
  const DefinitionExpr *dart1 = A(apply,L(vertices),B), *dart2 = A(apply,L(vertices),U(next,B));
  const DefinitionExpr *forward = A(image,U(successor,n),PAIR(dart1,dart2)),
                       *backward = A(image,U(successor,n),PAIR(dart2,dart1));
  const DefinitionExpr *twoNew = AND(IN(A(join,ab,L(backward)),newFaces),IN(A(join,ba,L(forward)),newFaces));
  const DefinitionExpr *oldParts = AND(A(disjoint,ab,ba),EQ(A(join,ab,ba),oldFace));
  const DefinitionExpr *oldRegion = A(apply,L(labels),oldFace),
                       *earTrace = A(pathTrace,drawing,R(Y)),
                       *ends = A(upair,A(apply,P0(drawing),a),A(apply,P0(drawing),b));
  const DefinitionExpr *openEar = SELECT(L(earTrace),NOT(IN(B,L(L(ends)))));
  const DefinitionExpr *selected = AND(IN(oldFace,L(oldFaces)),SUBSET(openEar,oldRegion));
  const DefinitionExpr *unchanged = AI(AND(IN(B,L(L(oldFaces))),NOT(EQ(B,L(oldFace)))),
      AND(IN(B,L(newFaces)),EQ(A(apply,L(newLabels),B),A(apply,L(L(labels)),B))));
  const DefinitionExpr *counts = AND(EQ(U(size,L(U(bigunion,keptNext))),L(A(add,U(size,oldVertices),n))),
      AND(EQ(U(size,L(keptNext)),L(A(add,U(size,kept),last))),
          EQ(U(size,newFaces),L(U(successor,U(size,oldFaces))))));
  const DefinitionExpr *reusable = A(state,L(PAIR(fixed,keptNext)),result);
  return E(IMP(input,EX(AND(reusable,AND(selected,AND(oldParts,
                                   AND(twoNew,AND(unchanged,counts))))))));
}
JORDAN_LAW("drawn-ear-insertion",
           "Inserting a finite simple ear in the original drawing splits its selected oriented face and preserves the face-walk invariant",
           drawn_ear_insertion);
