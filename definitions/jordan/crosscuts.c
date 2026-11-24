#include "internal.h"
#include "edge-sets.h"

/* An actual path, not a membership predicate, supplies the joining witness. */
static Symbol path_endpoints_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),joined=require_path_joined(s),apply=require_graph_apply(s);
  return E(IMP(R(path),A(joined,PAIR(A(apply,R(X),ZERO),A(apply,R(X),ONE)),R(Y))));
}
static Symbol path_avoids_obstacle(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),plane=require_complex_set(s),image=require_curve_image(s),comp=require_plane_complement(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(AND(A(path,R(Y),R(plane)),A(disjoint,U(image,R(Y)),R(X))),A(path,R(Y),U(comp,R(X)))));
}
static Symbol path_separator_crossing(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),plane=require_complex_set(s),image=require_curve_image(s),comp=require_plane_complement(s),joined=require_path_joined(s),apply=require_graph_apply(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *ends=PAIR(A(apply,R(Y),ZERO),A(apply,R(Y),ONE));
  return E(IMP(AND(A(path,R(Y),R(plane)),NOT(A(joined,ends,U(comp,R(X))))),NOT(A(disjoint,U(image,R(Y)),R(X)))));
}
/* X=(A,B), Y=path. Once A union B separates its endpoints, avoiding A forces
 * intersection with B. This is the final topological step of a crosscut proof. */
static Symbol path_union_separator_crossing(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),plane=require_complex_set(s),image=require_curve_image(s),comp=require_plane_complement(s),joined=require_path_joined(s),apply=require_graph_apply(s),disjoint=definition_symbol(s,"set.Disjoint"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *im=U(image,R(Y)),*ends=PAIR(A(apply,R(Y),ZERO),A(apply,R(Y),ONE));
  return E(IMP(AND(A(path,R(Y),R(plane)),AND(NOT(A(joined,ends,U(comp,A(join,V0,V1)))),A(disjoint,im,V0))),NOT(A(disjoint,im,V1))));
}
JORDAN_LAW("path-endpoints-joined","A path joins its own endpoints in its ambient set",path_endpoints_joined);
JORDAN_LAW("path-avoids-obstacle","A plane path disjoint from an obstacle is a path in its complement",path_avoids_obstacle);
JORDAN_LAW("path-separator-crossing","A plane path between endpoints separated by an obstacle meets the obstacle",path_separator_crossing);
JORDAN_LAW("path-union-separator-crossing","A path crossing a union separator while avoiding its first part meets its second part",path_union_separator_crossing);

#include "crosscuts.h"
#include "edge-sets.h"
static Symbol walk_interior(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),trace=require_walk_trace(s),start=require_walk_start(s),end=require_walk_end(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *ends=A(upair,U(start,R(X)),U(end,R(X)));
  return E(SELECT(U(trace,R(X)),NOT(IN(B,L(ends)))));
}
GET(require_walk_interior,"walkInteriorC",1,walk_interior)
static Symbol grid_crosscut(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),start=require_walk_start(s),end=require_walk_end(s),trace=require_walk_trace(s),polygonTrace=require_polygon_trace(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *w=P0(R(Y)),*grid=P1(R(Y)),*a=U(start,R(X)),*b=U(end,R(X));
  const DefinitionExpr *onGrid=A(edges,R(X),A(edge,B,L(grid)));
  const DefinitionExpr *meet=EQ(A(inter,U(trace,R(X)),U(polygonTrace,w)),A(upair,a,b));
  return E(AND(U(simple,R(X)),AND(onGrid,AND(NOT(EQ(a,b)),meet))));
}
GET(require_grid_crosscut,"gridCrosscutC",2,grid_crosscut)

/* X=polygon w, Y=(grid,(((a,b),(c,d)),(P,Q))). The four indices are strictly
 * ordered in the stored cyclic listing. P joins a,c; Q joins b,d. The side
 * condition refers only to the ORIGINAL polygon, never to a desired separator.
 * Endpoint equalities and strict index comparisons are encoded, not inferred by C. */
static Symbol polygon_crossing_obstruction(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),cut=require_grid_crosscut(s),interior=require_walk_interior(s),trace=require_walk_trace(s),polygonTrace=require_polygon_trace(s),component=require_path_component(s),complement=require_plane_complement(s),apply=require_graph_apply(s),succ=require_successor(s),start=require_walk_start(s),end=require_walk_end(s),join=definition_symbol(s,"set.Union2"),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *grid=P0(R(Y)),*data=P1(R(Y)),*indices=P0(data),*paths=P1(data),*p=P0(paths),*q=P1(paths);
  const DefinitionExpr *a=P0(P0(indices)),*b=P1(P0(indices)),*c=P0(P1(indices)),*d=P1(P1(indices)),*graph=R(X);
  const DefinitionExpr *order=AND(IN(a,b),AND(IN(b,c),AND(IN(c,d),IN(d,U(succ,WC(R(X)))))));
  const DefinitionExpr *endP=AND(EQ(U(start,p),A(apply,graph,a)),EQ(U(end,p),A(apply,graph,c)));
  const DefinitionExpr *endQ=AND(EQ(U(start,q),A(apply,graph,b)),EQ(U(end,q),A(apply,graph,d)));
  const DefinitionExpr *cuts=AND(A(cut,p,PAIR(R(X),grid)),A(cut,q,PAIR(R(X),grid)));
  const DefinitionExpr *outside=U(complement,U(polygonTrace,R(X))),*interiors=A(join,U(interior,p),U(interior,q));
  const DefinitionExpr *sameSide=EA(IN(B,L(outside)),SUBSET(L(interiors),A(component,B,L(outside))));
  const DefinitionExpr *given=AND(A(polygon,R(X),grid),AND(order,AND(cuts,AND(AND(endP,endQ),sameSide))));
  return E(IMP(given,NOT(A(disjoint,U(trace,p),U(trace,q)))));
}
JORDAN_LAW("polygon-crossing-obstruction","Proper grid crosscuts joining alternating polygon vertices on the same side must intersect",polygon_crossing_obstruction);

static Symbol grid_crosscut_arc(DefinitionState *s) {
  Operations o=operations(s);Symbol cut=require_grid_crosscut(s),arc=require_walk_arc(s);
  return E(IMP(R(cut),EX(A(arc,B,L(R(X))))));
}
static Symbol grid_crosscut_interior_disjoint(DefinitionState *s) {
  Operations o=operations(s);Symbol cut=require_grid_crosscut(s),interior=require_walk_interior(s),trace=require_polygon_trace(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(R(cut),A(disjoint,U(interior,R(X)),U(trace,P0(R(Y))))));
}
JORDAN_LAW("grid-crosscut-arc","A proper grid crosscut has a continuous injective parametrization with the same endpoints and trace",grid_crosscut_arc);
JORDAN_LAW("grid-crosscut-interior-disjoint","Removing both endpoints from a proper grid crosscut removes every intersection with its polygon",grid_crosscut_interior_disjoint);
/* X=w, Y=(G,((a,(b,c)),P)). The middle index proves the boundary arc
 * contains at least two edges. The witness is the final index of the explicit
 * sliced concatenation, preserving all subsequent value/edge correspondences. */
static Symbol polygon_crosscut_auxiliary_statement(DefinitionState *s,bool contained) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),cut=require_grid_crosscut(s),succ=require_successor(s),sub=require_integer_sub(s),slice=require_slice_walk(s),reverse=require_reverse_walk(s),concat=require_concat_walk(s),start=require_walk_start(s),end=require_walk_end(s),apply=require_graph_apply(s),nat=require_natural(s),trace=require_walk_trace(s),boundary=require_polygon_trace(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *grid=P0(R(Y)),*data=P1(R(Y)),*indices=P0(data),*p=P1(data),*a=P0(indices),*b=P0(P1(indices)),*c=P1(P1(indices));
  const DefinitionExpr *arc=A(slice,R(X),PAIR(a,A(sub,c,a))),*cycle=A(concat,arc,U(reverse,p));
  const DefinitionExpr *order=AND(IN(a,b),AND(IN(b,c),IN(c,U(succ,WC(R(X))))));
  const DefinitionExpr *ends=AND(EQ(U(start,p),A(apply,R(X),a)),EQ(U(end,p),A(apply,R(X),c)));
  const DefinitionExpr *given=AND(A(polygon,R(X),grid),AND(order,AND(A(cut,p,PAIR(R(X),grid)),ends)));
  const DefinitionExpr *j=A(slice,L(cycle),PAIR(ZERO,B)),*unionTrace=A(join,U(trace,arc),U(trace,p));
  const DefinitionExpr *result=EQ(U(boundary,j),L(unionTrace));
  if(contained) {
    Symbol pe=require_polygon_edge_set(s),we=require_walk_edge_set(s);
    return E(IMP(given,EX(AND(U(nat,B),AND(A(polygon,j,L(grid)),AND(result,SUBSET(U(pe,j),A(join,U(pe,L(R(X))),U(we,L(p))))))))));
  }
  return E(IMP(given,EX(AND(U(nat,B),AND(A(polygon,j,L(grid)),result)))));
}
static Symbol polygon_crosscut_auxiliary(DefinitionState *s){return polygon_crosscut_auxiliary_statement(s,false);}
static Symbol polygon_crosscut_auxiliary_contained(DefinitionState *s){return polygon_crosscut_auxiliary_statement(s,true);}
JORDAN_LAW("polygon-crosscut-auxiliary","A proper polygon crosscut and its boundary subarc form an explicit simple grid polygon with exactly their union trace",polygon_crosscut_auxiliary);
JORDAN_LAW("polygon-crosscut-auxiliary-contained","The constructed auxiliary polygon retains its trace equation and has no new elementary edges",polygon_crosscut_auxiliary_contained);

/* Keep the ordered input needed for selecting the boundary subarc, but return
 * a geometric edge family and a traversal witness. Later geometric arguments
 * do not need the length or concatenation formula of that traversal. */
static Symbol polygon_crosscut_edge_separator(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),cut=require_grid_crosscut(s),succ=require_successor(s),sub=require_integer_sub(s),slice=require_slice_walk(s),start=require_walk_start(s),end=require_walk_end(s),apply=require_graph_apply(s),trace=require_walk_trace(s),edges=require_polygon_edge_set(s),finite=require_finite(s),big=definition_symbol(s,"set.Bigunion"),join=definition_symbol(s,"set.Union2"),two=require_two_plane_components(s),comp=require_plane_complement(s);
  const DefinitionExpr *grid=P0(R(Y)),*data=P1(R(Y)),*indices=P0(data),*p=P1(data),*a=P0(indices),*b=P0(P1(indices)),*c=P1(P1(indices));
  const DefinitionExpr *arc=A(slice,R(X),PAIR(a,A(sub,c,a))),*unionTrace=A(join,U(trace,arc),U(trace,p));
  const DefinitionExpr *order=AND(IN(a,b),AND(IN(b,c),IN(c,U(succ,WC(R(X))))));
  const DefinitionExpr *ends=AND(EQ(U(start,p),A(apply,R(X),a)),EQ(U(end,p),A(apply,R(X),c)));
  const DefinitionExpr *given=AND(A(polygon,R(X),grid),AND(order,AND(A(cut,p,PAIR(R(X),grid)),ends)));
  /* A single witness (E,w) keeps same-kind quantifiers paired. */
  const DefinitionExpr *e=P0(B),*w=P1(B),*outside=U(comp,U(big,L(e)));
  const DefinitionExpr *traversal=AND(A(polygon,w,L(grid)),EQ(e,U(edges,w)));
  const DefinitionExpr *geometry=AND(U(finite,e),AND(EQ(U(big,e),L(unionTrace)),EX(A(two,outside,B))));
  return E(IMP(given,EX(AND(traversal,geometry))));
}
JORDAN_LAW("polygon-crosscut-edge-separator","The auxiliary separator is a finite geometric edge family with a grid traversal, exact support and two complementary components",polygon_crosscut_edge_separator);

static Symbol arc_interior_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),connected=require_plane_connected(s),image=require_curve_image(s),apply=require_graph_apply(s),upair=definition_symbol(s,"set.Upair"),select=require_select(s);
  const DefinitionExpr *ends=A(upair,A(apply,R(X),ZERO),A(apply,R(X),ONE));
  return E(IMP(U(arc,R(X)),U(connected,SELECT(U(image,R(X)),NOT(IN(B,L(ends)))))));
}
JORDAN_LAW("arc-interior-connected","An injective continuous arc stays connected after deleting both endpoints",arc_interior_connected);

static Symbol arc_interior_closure(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),image=require_curve_image(s),apply=require_graph_apply(s),upair=definition_symbol(s,"set.Upair"),select=require_select(s),closure=require_plane_closure(s);
  const DefinitionExpr *ends=A(upair,A(apply,R(X),ZERO),A(apply,R(X),ONE));
  return E(IMP(U(arc,R(X)),SUBSET(U(image,R(X)),U(closure,SELECT(U(image,R(X)),NOT(IN(B,L(ends))))))));
}
JORDAN_LAW("arc-interior-closure","The endpoint-deleted trace of an injective continuous arc is dense in its whole trace",arc_interior_closure);
static Symbol walk_arc_interior_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_walk_arc(s),connected=require_plane_connected(s),interior=require_walk_interior(s);
  return E(IMP(R(arc),U(connected,U(interior,R(Y)))));
}
static Symbol walk_arc_interior_closure(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_walk_arc(s),trace=require_walk_trace(s),interior=require_walk_interior(s),closure=require_plane_closure(s);
  return E(IMP(R(arc),SUBSET(U(trace,R(Y)),U(closure,U(interior,R(Y))))));
}
static Symbol grid_crosscut_interior_closure(DefinitionState *s) {
  Operations o=operations(s);Symbol cut=require_grid_crosscut(s),trace=require_walk_trace(s),interior=require_walk_interior(s),closure=require_plane_closure(s);
  return E(IMP(R(cut),SUBSET(U(trace,R(X)),U(closure,U(interior,R(X))))));
}
JORDAN_LAW("walk-arc-interior-closure","An arc parametrization puts the whole walk trace in the closure of its open trace",walk_arc_interior_closure);
JORDAN_LAW("grid-crosscut-interior-closure","A proper grid crosscut and both its attachments lie in the closure of its interior",grid_crosscut_interior_closure);
/* X=P, Y=((w,G),(U,(z,a))). The attachment a may be an endpoint;
 * only the open trace, not the whole crosscut, must avoid the obstacle. */
static Symbol grid_crosscut_attachment_component(DefinitionState *s) {
  Operations o=operations(s);Symbol cut=require_grid_crosscut(s),open=require_plane_open(s),interior=require_walk_interior(s),trace=require_walk_trace(s),component=require_path_component(s);
  const DefinitionExpr *data=P1(R(Y)),*u=P0(data),*z=P0(P1(data)),*a=P1(P1(data)),*inside=U(interior,R(X));
  const DefinitionExpr *given=AND(A(cut,R(X),P0(R(Y))),AND(U(open,u),AND(SUBSET(inside,u),AND(IN(z,inside),AND(IN(a,U(trace,R(X))),IN(a,u))))));
  return E(IMP(given,IN(a,A(component,z,u))));
}
JORDAN_LAW("grid-crosscut-attachment-component","An attachment in an open ambient set lies in the component containing the crosscut interior",grid_crosscut_attachment_component);
static Symbol grid_crosscut_interior_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol cut=require_grid_crosscut(s),connected=require_plane_connected(s),interior=require_walk_interior(s);
  return E(IMP(R(cut),U(connected,U(interior,R(X)))));
}
JORDAN_LAW("walk-arc-interior-connected","An arc parametrization connects the endpoint-deleted walk trace",walk_arc_interior_connected);
JORDAN_LAW("grid-crosscut-interior-connected","The open trace of a proper grid crosscut is connected",grid_crosscut_interior_connected);

static Symbol arc_interior_nonempty(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_plane_arc(s),image=require_curve_image(s),apply=require_graph_apply(s),upair=definition_symbol(s,"set.Upair"),select=require_select(s);
  const DefinitionExpr *ends=A(upair,A(apply,R(X),ZERO),A(apply,R(X),ONE));
  return E(IMP(U(arc,R(X)),NOT(EQ(SELECT(U(image,R(X)),NOT(IN(B,L(ends)))),ZERO))));
}
static Symbol walk_arc_interior_equality(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_walk_arc(s),image=require_curve_image(s),apply=require_graph_apply(s),upair=definition_symbol(s,"set.Upair"),select=require_select(s),interior=require_walk_interior(s);
  const DefinitionExpr *ends=A(upair,A(apply,R(X),ZERO),A(apply,R(X),ONE));
  return E(IMP(R(arc),EQ(SELECT(U(image,R(X)),NOT(IN(B,L(ends)))),U(interior,R(Y)))));
}
static Symbol grid_crosscut_interior_nonempty(DefinitionState *s) {
  Operations o=operations(s);Symbol cut=require_grid_crosscut(s),interior=require_walk_interior(s);
  return E(IMP(R(cut),NOT(EQ(U(interior,R(X)),ZERO))));
}
static Symbol grid_crosscut_side(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),cut=require_grid_crosscut(s),interior=require_walk_interior(s),boundary=require_polygon_trace(s),comp=require_plane_complement(s),component=require_path_component(s);
  const DefinitionExpr *outside=U(comp,U(boundary,P0(R(Y)))),*inside=U(interior,R(X));
  return E(IMP(AND(R(cut),A(polygon,P0(R(Y)),P1(R(Y)))),EA(IN(B,L(outside)),SUBSET(L(inside),A(component,B,L(outside))))));
}
JORDAN_LAW("arc-interior-nonempty","The image of the parameter midpoint is an interior point of an injective arc",arc_interior_nonempty);
JORDAN_LAW("walk-arc-interior-equality","An exact endpoint and trace parametrization preserves the endpoint-deleted trace",walk_arc_interior_equality);
JORDAN_LAW("grid-crosscut-interior-nonempty","Every proper grid crosscut has an interior point",grid_crosscut_interior_nonempty);
JORDAN_LAW("grid-crosscut-side","The entire open trace of a proper polygon crosscut belongs to one original complementary component",grid_crosscut_side);

/* Connected-set form avoids constructing a new parametrization of a trimmed
 * crosscut. The ambient complement is open, as it is for a grid polygon. */
static Symbol connected_union_separator_crossing(DefinitionState *s) {
  Operations o=operations(s);Symbol connected=require_plane_connected(s),open=require_plane_open(s),comp=require_plane_complement(s),joined=require_path_joined(s),disjoint=definition_symbol(s,"set.Disjoint"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *set=P0(R(Y)),*points=P1(R(Y)),*outside=U(comp,A(join,V0,V1));
  const DefinitionExpr *given=AND(U(open,outside),AND(U(connected,set),AND(AND(IN(P0(points),set),IN(P1(points),set)),AND(NOT(A(joined,points,outside)),A(disjoint,set,V0)))));
  return E(IMP(given,NOT(A(disjoint,set,V1))));
}
JORDAN_LAW("connected-union-separator-crossing","A connected set joining separated points while avoiding one half of an open-complement separator meets the other half",connected_union_separator_crossing);

/* X is the crosscut; Y=((polygon,grid),(chosen-side point,opposite point)).
 * The opposite original component avoids the ENTIRE cut, including its two
 * attachments, and hence stays outside the union of boundary and cut. */
static Symbol grid_crosscut_opposite_component(DefinitionState *s) {
  Operations o=operations(s);Symbol cut=require_grid_crosscut(s),interior=require_walk_interior(s),trace=require_walk_trace(s),boundary=require_polygon_trace(s),comp=require_plane_complement(s),component=require_path_component(s),joined=require_path_joined(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *data=P0(R(Y)),*points=P1(R(Y)),*wall=U(boundary,P0(data)),*outside=U(comp,wall);
  const DefinitionExpr *given=AND(A(cut,R(X),data),AND(SUBSET(U(interior,R(X)),A(component,P0(points),outside)),NOT(A(joined,points,outside))));
  return E(IMP(given,SUBSET(A(component,P1(points),outside),U(comp,A(join,wall,U(trace,R(X)))))));
}
JORDAN_LAW("grid-crosscut-opposite-component","The opposite original component avoids both the polygon boundary and the entire crosscut",grid_crosscut_opposite_component);

/* X=P, Y=((w,G),v): away from the attachments a proper crosscut
 * contributes no edges at an original polygon-boundary vertex. */
static Symbol grid_crosscut_boundary_star(DefinitionState *s) {
  Operations o=operations(s);Symbol cut=require_grid_crosscut(s),trace=require_polygon_trace(s),start=require_walk_start(s),end=require_walk_end(s),star=require_edge_star(s),edges=require_walk_edge_set(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *data=P0(R(Y)),*v=P1(R(Y)),*ends=A(upair,U(start,R(X)),U(end,R(X)));
  return E(IMP(AND(A(cut,R(X),data),AND(IN(v,U(trace,P0(data))),NOT(IN(v,ends)))),EQ(A(star,U(edges,R(X)),v),ZERO)));
}
JORDAN_LAW("grid-crosscut-boundary-star","A proper crosscut has no incident edge at other polygon-boundary points",grid_crosscut_boundary_star);

/* X=(w,J), Y=(G,(P,v)). An edge-set interface for the eventual
 * auxiliary polygon: extra crosscut edges cannot alter an internal star. */
static Symbol polygon_crosscut_star_transfer(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),cut=require_grid_crosscut(s),trace=require_polygon_trace(s),vertex=require_grid_vertex(s),start=require_walk_start(s),end=require_walk_end(s),star=require_edge_star(s),walkEdges=require_walk_edge_set(s),polyEdges=require_polygon_edge_set(s),upair=definition_symbol(s,"set.Upair"),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *w=V0,*j=V1,*grid=P0(R(Y)),*p=P0(P1(R(Y))),*v=P1(P1(R(Y))),*ew=U(polyEdges,w),*ej=U(polyEdges,j),*ep=U(walkEdges,p);
  const DefinitionExpr *away=NOT(IN(v,A(upair,U(start,p),U(end,p))));
  const DefinitionExpr *given=AND(AND(A(polygon,w,grid),A(polygon,j,grid)),AND(A(cut,p,PAIR(w,grid)),AND(SUBSET(ej,A(join,ew,ep)),AND(A(vertex,v,grid),AND(IN(v,U(trace,w)),AND(IN(v,U(trace,j)),away))))));
  return E(IMP(given,EQ(A(star,ej,v),A(star,ew,v))));
}
JORDAN_LAW("polygon-crosscut-star-transfer","An auxiliary polygon has the original polygon's star away from the crosscut attachments",polygon_crosscut_star_transfer);

static Symbol polygon_crosscut_edge_containment(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),cut=require_grid_crosscut(s),trace=require_polygon_trace(s),walk=require_walk_trace(s),polyEdges=require_polygon_edge_set(s),walkEdges=require_walk_edge_set(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *w=V0,*j=V1,*grid=P0(R(Y)),*p=P1(R(Y));
  const DefinitionExpr *given=AND(AND(A(polygon,w,grid),A(polygon,j,grid)),AND(A(cut,p,PAIR(w,grid)),SUBSET(U(trace,j),A(join,U(trace,w),U(walk,p)))));
  return E(IMP(given,SUBSET(U(polyEdges,j),A(join,U(polyEdges,w),U(walkEdges,p)))));
}
JORDAN_LAW("polygon-crosscut-edge-containment","Containment of an auxiliary polygon trace in the boundary and crosscut gives containment of its elementary edges",polygon_crosscut_edge_containment);
