#include "internal.h"

static Symbol connected_empty(DefinitionState *s) {
  Symbol connected=require_plane_connected(s);return E(U(connected,R(definition_symbol(s,"bool.False"))));
}
static Symbol connected_singleton(DefinitionState *s) {
  Symbol connected=require_plane_connected(s),to=require_to_cpx(s);
  Symbol singleton=definition_symbol(s,"set.Singleton");return E(U(connected,U(singleton,U(to,R(X)))));
}
static Symbol connected_union(DefinitionState *s) {
  Operations o=operations(s);Symbol connected=require_plane_connected(s),inter=require_intersection(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(AND(U(connected,R(X)),U(connected,R(Y))),NOT(EQ(A(inter,R(X),R(Y)),ZERO))),U(connected,A(join,R(X),R(Y)))));
}
static Symbol interval_connected(DefinitionState *s) {
  Symbol interval=require_real_interval(s),connected=require_plane_connected(s);
  return E(U(connected,A(interval,R(X),R(Y))));
}
static Symbol bounded_empty(DefinitionState *s) {
  Operations o=operations(s);Symbol bounded=require_plane_bounded(s);return E(U(bounded,ZERO));
}
static Symbol bounded_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol bounded=require_plane_bounded(s);
  return E(IMP(AND(U(bounded,R(X)),SUBSET(R(Y),R(X))),U(bounded,R(Y))));
}
static Symbol bounded_union(DefinitionState *s) {
  Operations o=operations(s);Symbol bounded=require_plane_bounded(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(AND(U(bounded,R(X)),U(bounded,R(Y))),U(bounded,A(join,R(X),R(Y)))));
}
static Symbol bounded_ball(DefinitionState *s) {
  Symbol bounded=require_plane_bounded(s),ball=require_plane_ball(s);return E(U(bounded,A(ball,R(X),R(Y))));
}
static Symbol bounded_finite_union(DefinitionState *s) {
  Operations o=operations(s);Symbol bounded=require_plane_bounded(s),finite=require_finite(s),big=definition_symbol(s,"set.Bigunion");
  return E(IMP(AND(U(finite,R(X)),AI(IN(B,L(R(X))),U(bounded,B))),U(bounded,U(big,R(X)))));
}
static Symbol compact_bounded(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),bounded=require_plane_bounded(s);
  return E(IMP(U(compact,R(X)),U(bounded,R(X))));
}
static Symbol connected_by_subsets(DefinitionState *s) {
  Operations o=operations(s);Symbol connected=require_plane_connected(s),c=require_complex_set(s);
  const DefinitionExpr *pair_members=AND(IN(P0(B),L(R(X))),IN(P1(B),L(R(X))));
  const DefinitionExpr *witness=EA(U(connected,B),AND(SUBSET(B,L(L(R(X)))),AND(IN(P0(L(B)),B),IN(P1(L(B)),B))));
  return E(IMP(AND(SUBSET(R(X),R(c)),AI(pair_members,witness)),U(connected,R(X))));
}
static Symbol real_axis_connected(DefinitionState *s) {
  Symbol connected=require_plane_connected(s),reals=require_real_set(s);
  return E(U(connected,R(reals)));
}
static Symbol continuous_image_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol continuous=require_real_complex_continuous(s),connected=require_plane_connected(s),image=require_curve_image_on(s),reals=require_real_set(s);
  return E(IMP(AND(U(continuous,R(X)),AND(SUBSET(R(Y),R(reals)),U(connected,R(Y)))),U(connected,A(image,R(X),R(Y)))));
}
static Symbol plane_connected(DefinitionState *s) {
  Symbol c=require_complex_set(s),connected=require_plane_connected(s);
  return E(U(connected,R(c)));
}
static Symbol path_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s);
  return E(IMP(AND(A(path,R(X),P0(R(Y))),SUBSET(P0(R(Y)),P1(R(Y)))),A(path,R(X),P1(R(Y)))));
}
static Symbol path_reversed(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),reverse=require_reversed_curve(s);
  return E(IMP(A(path,R(X),R(Y)),A(path,U(reverse,R(X)),R(Y))));
}
static Symbol path_concat(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),concat=require_concat_curve(s),apply=require_graph_apply(s);
  return E(IMP(AND(AND(A(path,V0,R(Y)),A(path,V1,R(Y))),EQ(A(apply,V0,ONE),A(apply,V1,ZERO))),A(path,A(concat,V0,V1),R(Y))));
}
static Symbol path_image_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),image=require_curve_image(s),connected=require_plane_connected(s);
  return E(IMP(A(path,R(X),R(Y)),U(connected,U(image,R(X)))));
}
static Symbol path_joined_symmetric(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_path_joined(s);
  return E(IMP(A(joined,R(X),R(Y)),A(joined,PAIR(V1,V0),R(Y))));
}
static Symbol path_joined_transitive(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_path_joined(s);
  const DefinitionExpr *a=P0(V0),*b=P1(V0),*c=V1;
  return E(IMP(AND(A(joined,PAIR(a,b),R(Y)),A(joined,PAIR(b,c),R(Y))),A(joined,PAIR(a,c),R(Y))));
}
static Symbol path_constant(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),curve=require_constant_curve(s),complexes=require_complex_set(s);
  return E(IMP(AND(IN(R(X),R(complexes)),IN(R(X),R(Y))),A(path,U(curve,R(X)),R(Y))));
}
static Symbol path_joined_reflexive(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_path_joined(s),complexes=require_complex_set(s);
  return E(IMP(AND(IN(R(X),R(complexes)),IN(R(X),R(Y))),A(joined,PAIR(R(X),R(X)),R(Y))));
}
static Symbol path_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),apply=require_graph_apply(s);
  return E(IMP(A(path,R(X),R(Y)),AND(IN(A(apply,R(X),ZERO),R(Y)),IN(A(apply,R(X),ONE),R(Y)))));
}
static Symbol path_joined_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_path_joined(s);
  return E(IMP(A(joined,R(X),R(Y)),AND(IN(V0,R(Y)),IN(V1,R(Y)))));
}
static Symbol path_joined_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_path_joined(s);
  return E(IMP(AND(A(joined,R(X),P0(R(Y))),SUBSET(P0(R(Y)),P1(R(Y)))),A(joined,R(X),P1(R(Y)))));
}
static Symbol path_component_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s);
  return E(SUBSET(A(component,R(X),R(Y)),R(Y)));
}
static Symbol path_component_self(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s),complexes=require_complex_set(s);
  return E(IMP(AND(IN(R(X),R(complexes)),IN(R(X),R(Y))),IN(R(X),A(component,R(X),R(Y)))));
}
static Symbol path_component_equal(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s),joined=require_path_joined(s);
  return E(IMP(A(joined,R(X),R(Y)),EQ(A(component,V0,R(Y)),A(component,V1,R(Y)))));
}
static Symbol halfplane_path_joined(DefinitionState *s,unsigned direction) {
  Operations o=operations(s);Symbol halfplane=direction==0?require_right_halfplane(s):direction==1?require_left_halfplane(s):direction==2?require_upper_halfplane(s):require_lower_halfplane(s),joined=require_path_joined(s);
  const DefinitionExpr *set=U(halfplane,R(Y));
  return E(IMP(AND(IN(V0,set),IN(V1,set)),A(joined,R(X),set)));
}
static Symbol right_halfplane_path_joined(DefinitionState *s){return halfplane_path_joined(s,0);}
static Symbol left_halfplane_path_joined(DefinitionState *s){return halfplane_path_joined(s,1);}
static Symbol upper_halfplane_path_joined(DefinitionState *s){return halfplane_path_joined(s,2);}
static Symbol lower_halfplane_path_joined(DefinitionState *s){return halfplane_path_joined(s,3);}
static Symbol halfplane_path_connected(DefinitionState *s,unsigned direction) {
  Symbol halfplane=direction==0?require_right_halfplane(s):direction==1?require_left_halfplane(s):direction==2?require_upper_halfplane(s):require_lower_halfplane(s),pc=require_path_connected(s);
  return E(U(pc,U(halfplane,R(X))));
}
static Symbol right_halfplane_path_connected(DefinitionState *s){return halfplane_path_connected(s,0);}
static Symbol left_halfplane_path_connected(DefinitionState *s){return halfplane_path_connected(s,1);}
static Symbol upper_halfplane_path_connected(DefinitionState *s){return halfplane_path_connected(s,2);}
static Symbol lower_halfplane_path_connected(DefinitionState *s){return halfplane_path_connected(s,3);}
static Symbol bounded_nested_squares(DefinitionState *s) {
  Operations o=operations(s);Symbol bounded=require_plane_bounded(s),real=require_real(s),lt=require_real_less(s),neg=require_real_neg(s),closed=require_closed_rectangle(s),open=require_open_rectangle(s);
  const DefinitionExpr *r=P0(B),*outer=P1(B),*a=PAIR(U(neg,r),r),*b=PAIR(U(neg,outer),outer);
  const DefinitionExpr *radii=AND(AND(U(real,r),A(lt,ZERO,r)),AND(U(real,outer),A(lt,ZERO,outer)));
  const DefinitionExpr *inside=A(closed,a,a),*outside=A(open,b,b);
  return E(IMP(U(bounded,R(X)),EX(AND(radii,AND(SUBSET(L(R(X)),inside),SUBSET(inside,outside))))));
}
static Symbol unique_unbounded_component_body(DefinitionState *s,const DefinitionExpr *set) {
  Operations o=operations(s);Symbol comp=require_plane_complement(s),component=require_path_component(s),bounded=require_plane_bounded(s);
  const DefinitionExpr *outside=U(comp,set),*chosen=A(component,B,L(outside)),*other=A(component,B,L(L(outside)));
  return E(EX(AND(IN(B,L(outside)),AND(NOT(U(bounded,chosen)),AI(NOT(U(bounded,other)),EQ(L(chosen),other))))));
}
static Symbol bounded_unbounded_component(DefinitionState *s) {
  Operations o=operations(s);Symbol bounded=require_plane_bounded(s),open=require_plane_open(s),comp=require_plane_complement(s);
  Symbol conclusion=unique_unbounded_component_body(s,R(X));
  return E(IMP(AND(U(open,U(comp,R(X))),U(bounded,R(X))),R(conclusion)));
}
static Symbol compact_unbounded_component(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s);
  Symbol conclusion=unique_unbounded_component_body(s,R(X));
  return E(IMP(U(compact,R(X)),R(conclusion)));
}
static Symbol grid_polygon_unbounded_component(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),trace=require_polygon_trace(s);
  Symbol conclusion=unique_unbounded_component_body(s,U(trace,R(X)));
  return E(IMP(A(polygon,R(X),R(Y)),R(conclusion)));
}
static Symbol plane_complement_antitone(DefinitionState *s) {
  Operations o=operations(s);Symbol comp=require_plane_complement(s);
  return E(IMP(SUBSET(R(X),R(Y)),SUBSET(U(comp,R(Y)),U(comp,R(X)))));
}
static Symbol finite_cell_component_chain(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),next=require_natural_successor(s),apply=require_graph_apply(s),adjacent=require_grid_cell_adjacent(s),point=require_grid_cell_point(s),component=require_path_component(s),comp=require_plane_complement(s),trace=require_polygon_trace(s);
  const DefinitionExpr *n=V0,*f=V1,*a=A(apply,L(f),B),*b=A(apply,L(f),U(next,B));
  const DefinitionExpr *steps=AI(IN(B,L(n)),A(adjacent,PAIR(a,b),L(R(Y)))),*outside=U(comp,U(trace,P1(R(Y))));
  return E(IMP(AND(U(nat,n),steps),EQ(A(component,U(point,A(apply,f,ZERO)),outside),A(component,U(point,A(apply,f,n)),outside))));
}
static Symbol path_component_members_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s),joined=require_path_joined(s);
  const DefinitionExpr *c=A(component,P0(R(Y)),P1(R(Y)));
  return E(IMP(AND(IN(V0,c),IN(V1,c)),A(joined,R(X),P1(R(Y)))));
}
static Symbol path_component_common_point(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s);
  const DefinitionExpr *a=A(component,V0,P0(R(Y))),*b=A(component,V1,P0(R(Y))),*p=P1(R(Y));
  return E(IMP(AND(IN(p,a),IN(p,b)),EQ(a,b)));
}
static Symbol path_component_common_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s);
  const DefinitionExpr *a=A(component,V0,P0(R(Y))),*b=A(component,V1,P0(R(Y))),*c=P1(R(Y));
  return E(IMP(AND(NOT(EQ(c,ZERO)),AND(SUBSET(c,a),SUBSET(c,b))),EQ(a,b)));
}
static Symbol path_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_connected(s),connected=require_plane_connected(s);
  return E(IMP(U(path,R(X)),U(connected,R(X))));
}
static Symbol path_prefix(DefinitionState *s) {
  Operations o=operations(s);Symbol prefix=require_prefix_curve(s),path=require_path_in(s),unit=require_real_unit_interval(s);
  return E(IMP(AND(A(path,V0,R(Y)),IN(V1,R(unit))),A(path,A(prefix,V0,V1),R(Y))));
}
static Symbol path_image_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),image=require_curve_image(s),joined=require_path_joined(s),apply=require_graph_apply(s);
  return E(IMP(AND(A(path,V0,R(Y)),IN(V1,U(image,V0))),A(joined,PAIR(A(apply,V0,ZERO),V1),R(Y))));
}
static Symbol path_image_component(DefinitionState *s) {
  Operations o=operations(s);Symbol path=require_path_in(s),image=require_curve_image(s),component=require_path_component(s),apply=require_graph_apply(s);
  return E(IMP(A(path,R(X),R(Y)),SUBSET(U(image,R(X)),A(component,A(apply,R(X),ZERO),R(Y)))));
}
static Symbol path_component_path_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s),connected=require_path_connected(s),complexes=require_complex_set(s);
  return E(IMP(SUBSET(R(Y),R(complexes)),U(connected,A(component,R(X),R(Y)))));
}
static Symbol path_component_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s),connected=require_plane_connected(s),complexes=require_complex_set(s);
  return E(IMP(SUBSET(R(Y),R(complexes)),U(connected,A(component,R(X),R(Y)))));
}
static Symbol ball_path_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),joined=require_path_joined(s);
  const DefinitionExpr *set=A(ball,P0(R(Y)),P1(R(Y)));
  return E(IMP(AND(IN(R(o.p0),set),IN(R(o.p1),set)),A(joined,R(X),set)));
}
static Symbol ball_path_connected(DefinitionState *s) {
  Symbol ball=require_plane_ball(s),connected=require_path_connected(s);
  return E(U(connected,A(ball,R(X),R(Y))));
}
static Symbol ball_connected(DefinitionState *s) {
  Symbol ball=require_plane_ball(s),connected=require_plane_connected(s);
  return E(U(connected,A(ball,R(X),R(Y))));
}
static Symbol path_component_open(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),component=require_path_component(s);
  return E(IMP(U(open,R(Y)),U(open,A(component,R(X),R(Y)))));
}
static Symbol path_component_outside(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s),select=require_select(s);
  const DefinitionExpr *first=A(component,R(o.p0),R(Y)),*second=A(component,R(o.p1),R(Y));
  return E(IMP(NOT(IN(R(o.p1),first)),SUBSET(second,SELECT(R(Y),NOT(IN(B,L(first)))))));
}
static Symbol path_component_complement_open(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s),select=require_select(s),open=require_plane_open(s);
  return E(IMP(U(open,R(Y)),U(open,SELECT(R(Y),NOT(IN(B,L(A(component,R(X),R(Y)))))))));
}
static Symbol connected_subset_component(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s),open=require_plane_open(s),connected=require_plane_connected(s);
  const DefinitionExpr *p=R(o.p0),*set=R(o.p1);
  return E(IMP(AND(U(open,R(Y)),AND(U(connected,set),AND(SUBSET(set,R(Y)),IN(p,set)))),SUBSET(set,A(component,p,R(Y)))));
}
static Symbol open_connected_path_connected(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),connected=require_plane_connected(s),path=require_path_connected(s);
  return E(IMP(AND(U(open,R(X)),U(connected,R(X))),U(path,R(X))));
}
static Symbol path_component_disjoint(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_path_joined(s),component=require_path_component(s),disjoint=definition_symbol(s,"set.Disjoint");
  return E(IMP(NOT(A(joined,R(X),R(Y))),A(disjoint,A(component,R(o.p0),R(Y)),A(component,R(o.p1),R(Y)))));
}
/* Different path components of an open plane set are nonempty connected
   open subsets. These statements do not assert that two components cover it. */
static Symbol open_separated_components_rule(DefinitionState *s,bool disconnected) {
  Operations o=operations(s);Symbol open=require_plane_open(s),connected=require_plane_connected(s),joined=require_path_joined(s),component=require_path_component(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *p=P0(R(Y)),*q=P1(R(Y)),*a=A(component,p,R(X)),*b=A(component,q,R(X));
  const DefinitionExpr *g=AND(U(open,R(X)),AND(AND(IN(p,R(X)),IN(q,R(X))),NOT(A(joined,PAIR(p,q),R(X)))));
  if(disconnected)return E(IMP(g,NOT(U(connected,R(X)))));
  return E(IMP(g,AND(AND(U(open,a),U(open,b)),AND(AND(U(connected,a),U(connected,b)),AND(AND(NOT(EQ(a,ZERO)),NOT(EQ(b,ZERO))),AND(A(disjoint,a,b),NOT(EQ(a,b))))))));
}
static Symbol open_separated_components(DefinitionState *s){return open_separated_components_rule(s,false);}
static Symbol open_separated_disconnected(DefinitionState *s){return open_separated_components_rule(s,true);}
static Symbol two_path_components_challenge(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),paths=require_two_path_components(s),two=require_two_plane_components(s),component=require_path_component(s);
  const DefinitionExpr *pieces=PAIR(A(component,P0(R(Y)),R(X)),A(component,P1(R(Y)),R(X)));
  return E(IMP(AND(U(open,R(X)),A(paths,R(X),R(Y))),A(two,R(X),pieces)));
}
static Symbol jordan_from_path_components(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_simple_closed_curve(s),image=require_curve_image(s),complement=require_plane_complement(s),paths=require_two_path_components(s),two=require_two_plane_components(s);
  const DefinitionExpr *set=U(complement,U(image,L(R(X))));
  return E(IMP(AND(U(simple,R(X)),EX(A(paths,set,B))),EX(A(two,set,B))));
}
static Symbol path_connected_subset_component(DefinitionState *s) {
  Operations o=operations(s);Symbol pc=require_path_connected(s),component=require_path_component(s);
  const DefinitionExpr *p=R(o.p0),*a=R(o.p1);
  return E(IMP(AND(U(pc,a),AND(SUBSET(a,R(Y)),IN(p,a))),SUBSET(a,A(component,p,R(Y)))));
}
static Symbol closure_component(DefinitionState *s) {
  Operations o=operations(s);Symbol closure=require_plane_closure(s),pc=require_path_connected(s),open=require_plane_open(s),component=require_path_component(s);
  const DefinitionExpr *p=R(o.p0),*a=R(o.p1);
  return E(IMP(AND(U(open,R(Y)),AND(U(pc,a),AND(SUBSET(a,R(Y)),AND(IN(p,R(Y)),IN(p,U(closure,a)))))),SUBSET(a,A(component,p,R(Y)))));
}
static Symbol connected_closure_component(DefinitionState *s) {
  Operations o=operations(s);Symbol closure=require_plane_closure(s),connected=require_plane_connected(s),open=require_plane_open(s),component=require_path_component(s);
  const DefinitionExpr *p=V0,*a=V1;
  return E(IMP(AND(U(open,R(Y)),AND(U(connected,a),AND(SUBSET(a,R(Y)),AND(IN(p,R(Y)),IN(p,U(closure,a)))))),SUBSET(a,A(component,p,R(Y)))));
}
JORDAN_LAW("connected-closure-component","A closure point in an open ambient set lies on the same component side as a connected subset",connected_closure_component);
static Symbol open_connected_arc_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_arc_joined(s),open=require_plane_open(s),connected=require_plane_connected(s);
  return E(IMP(AND(AND(U(open,R(Y)),AND(U(connected,R(Y)),AND(IN(V0,R(Y)),IN(V1,R(Y))))),NOT(EQ(V0,V1))),A(arc,R(X),R(Y))));
}
static Symbol open_path_joined_arc(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_arc_joined(s),open=require_plane_open(s),path=require_path_joined(s);
  return E(IMP(AND(AND(U(open,R(Y)),A(path,R(X),R(Y))),NOT(EQ(V0,V1))),A(arc,R(X),R(Y))));
}

/* Named statements in the public catalogue. */
JORDAN_LAW("connected-empty","The empty set is connected",connected_empty);
JORDAN_LAW("connected-singleton","A singleton complex set is connected",connected_singleton);
JORDAN_LAW("connected-union","Connected sets with nonempty intersection have connected union",connected_union);
JORDAN_LAW("interval-connected","Closed real intervals are connected",interval_connected);
JORDAN_LAW("bounded-empty","The empty plane subset is bounded",bounded_empty);
JORDAN_LAW("bounded-subset","Subsets of bounded sets are bounded",bounded_subset);
JORDAN_LAW("bounded-union","A binary union of bounded sets is bounded",bounded_union);
JORDAN_LAW("bounded-ball","Every metric ball is bounded",bounded_ball);
JORDAN_LAW("bounded-finite-union","A finite union of bounded sets is bounded",bounded_finite_union);
JORDAN_LAW("compact-bounded","Compact plane subsets are bounded",compact_bounded);
JORDAN_LAW("connected-by-subsets","A set is connected if every pair lies in a connected subset",connected_by_subsets);
JORDAN_LAW("real-axis-connected","The set of real numbers is connected in the plane",real_axis_connected);
JORDAN_LAW("continuous-image-connected","Continuous curves preserve connectedness of real subsets",continuous_image_connected);
JORDAN_LAW("plane-connected","The complex plane is connected",plane_connected);
JORDAN_LAW("path-subset","Paths remain paths in larger sets",path_subset);
JORDAN_LAW("path-reversed","Reversing a path preserves its containing set",path_reversed);
JORDAN_LAW("path-concat","Concatenating matching paths preserves their containing set",path_concat);
JORDAN_LAW("path-image-connected","The image of a path is connected",path_image_connected);
JORDAN_LAW("path-joined-symmetric","Joining points by a path is symmetric",path_joined_symmetric);
JORDAN_LAW("path-joined-transitive","Joining points by a path is transitive",path_joined_transitive);
JORDAN_LAW("path-constant","A constant curve at a point in a set is a path in that set",path_constant);
JORDAN_LAW("path-joined-reflexive","Every complex point in a set is joined to itself by a path",path_joined_reflexive);
JORDAN_LAW("path-endpoints","Path endpoints belong to the containing set",path_endpoints);
JORDAN_LAW("path-joined-endpoints","Points joined by a path belong to the containing set",path_joined_endpoints);
JORDAN_LAW("path-joined-subset","Path joining persists in larger sets",path_joined_subset);
JORDAN_LAW("path-component-subset","A path component is contained in its ambient set",path_component_subset);
JORDAN_LAW("path-component-self","A complex point in a set belongs to its path component",path_component_self);
JORDAN_LAW("path-component-equal","Points joined by a path have equal path components",path_component_equal);
JORDAN_LAW("path-component-members-joined","Two members of one path component are path joined",path_component_members_joined);
JORDAN_LAW("finite-cell-component-chain","A finite geometric cell adjacency chain has equal endpoint components",finite_cell_component_chain);
JORDAN_LAW("right-halfplane-path-joined","Points in an open coordinate half-plane are path joined",right_halfplane_path_joined);
JORDAN_LAW("left-halfplane-path-joined","Points in an open coordinate half-plane are path joined",left_halfplane_path_joined);
JORDAN_LAW("upper-halfplane-path-joined","Points in an open coordinate half-plane are path joined",upper_halfplane_path_joined);
JORDAN_LAW("lower-halfplane-path-joined","Points in an open coordinate half-plane are path joined",lower_halfplane_path_joined);
JORDAN_LAW("right-halfplane-path-connected","An open coordinate half-plane is path connected",right_halfplane_path_connected);
JORDAN_LAW("left-halfplane-path-connected","An open coordinate half-plane is path connected",left_halfplane_path_connected);
JORDAN_LAW("upper-halfplane-path-connected","An open coordinate half-plane is path connected",upper_halfplane_path_connected);
JORDAN_LAW("lower-halfplane-path-connected","An open coordinate half-plane is path connected",lower_halfplane_path_connected);
JORDAN_LAW("plane-complement-antitone","Plane complementation reverses inclusion",plane_complement_antitone);
JORDAN_LAW("bounded-nested-squares","A bounded plane set has a closed-square enclosure strictly inside a larger square",bounded_nested_squares);
JORDAN_LAW("bounded-unbounded-component","An open complement of a bounded set has exactly one unbounded path component",bounded_unbounded_component);
JORDAN_LAW("compact-unbounded-component","The complement of a compact plane set has exactly one unbounded path component",compact_unbounded_component);
JORDAN_LAW("grid-polygon-unbounded-component","The complement of a grid polygon trace has exactly one unbounded path component",grid_polygon_unbounded_component);
JORDAN_LAW("open-separated-components","Unjoined points of an open plane set have distinct nonempty connected open components",open_separated_components);
JORDAN_LAW("open-separated-disconnected","An open plane set with unjoined points is disconnected",open_separated_disconnected);
JORDAN_LAW("path-component-common-point","Path components containing a common point are equal",path_component_common_point);
JORDAN_LAW("path-component-common-subset","Path components containing the same nonempty subset are equal",path_component_common_subset);
JORDAN_LAW("path-connected","Path connected plane subsets are connected",path_connected);
JORDAN_LAW("path-prefix","Prefixes of paths stay in their containing set",path_prefix);
JORDAN_LAW("path-image-joined","Each point on a path is joined to its start within the containing set",path_image_joined);
JORDAN_LAW("path-image-component","A path lies inside the component of its start",path_image_component);
JORDAN_LAW("path-component-path-connected","Path components of plane subsets are path connected",path_component_path_connected);
JORDAN_LAW("path-component-connected","Path components of plane subsets are connected",path_component_connected);
JORDAN_LAW("path-component-open","Path components of open plane sets are open",path_component_open);
JORDAN_LAW("path-component-outside","path component outside",path_component_outside);
JORDAN_LAW("path-component-complement-open","path component complement open",path_component_complement_open);
JORDAN_LAW("connected-subset-component","connected subset component",connected_subset_component);
JORDAN_LAW("open-connected-path-connected","open connected path connected",open_connected_path_connected);
JORDAN_LAW("path-component-disjoint","path component disjoint",path_component_disjoint);
JORDAN_LAW("two-path-components","two path components",two_path_components_challenge);
JORDAN_LAW("jordan-from-path-components","jordan from path components",jordan_from_path_components);
JORDAN_LAW("path-connected-subset-component","A path connected subset lies in the ambient path component of any of its points",path_connected_subset_component);
JORDAN_LAW("closure-component","A closure point in an open ambient set joins a path connected subset",closure_component);
JORDAN_LAW("open-connected-arc-joined","Distinct points in an open connected plane set admit an arc",open_connected_arc_joined);
JORDAN_LAW("open-path-joined-arc","Paths between distinct points in open plane sets can be replaced by arcs",open_path_joined_arc);
JORDAN_LAW("ball-path-joined","ball path joined",ball_path_joined);
JORDAN_LAW("ball-path-connected","ball path connected",ball_path_connected);
JORDAN_LAW("ball-connected","ball connected",ball_connected);

/* X=ambient set, Y=(U,V). U and V may coincide or be empty. */
static Symbol component_pair_upper_bound(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_path_component(s),plane=require_complex_set(s),bound=require_at_most_two_path_components(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *cover=AI(IN(B,L(R(X))),IN(A(component,B,L(R(X))),L(A(upair,P0(R(Y)),P1(R(Y))))));
  return E(IMP(AND(SUBSET(R(X),R(plane)),cover),U(bound,R(X))));
}
JORDAN_LAW("component-pair-upper-bound","If every component of a plane set belongs to one unordered pair, there are at most two path components",component_pair_upper_bound);

/* X=(open region,closed bounded enclosure); Y=(obstacle,point).
 * The obstacle contains the enclosure's boundary. It may contain more. */
static Symbol bounded_region_barrier(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),closed=require_plane_closed(s),bounded=require_plane_bounded(s),comp=require_plane_complement(s),component=require_path_component(s),select=require_select(s);
  const DefinitionExpr *inside=V0,*enclosure=V1,*obstacle=P0(R(Y)),*point=P1(R(Y)),*outside=U(comp,obstacle);
  const DefinitionExpr *given=AND(U(open,inside),AND(U(closed,enclosure),AND(U(bounded,enclosure),AND(SUBSET(inside,enclosure),AND(SUBSET(A(select,enclosure,NOT(IN(B,L(inside)))),obstacle),IN(point,enclosure))))));
  return E(IMP(given,NOT(AND(IN(point,outside),NOT(U(bounded,A(component,point,outside)))))));
}
JORDAN_LAW("bounded-region-barrier","An obstacle containing the boundary of a bounded open region excludes its enclosure from the unbounded exterior",bounded_region_barrier);
static Symbol exterior_antitone(DefinitionState *s) {
  Operations o=operations(s);Symbol comp=require_plane_complement(s),bounded=require_plane_bounded(s),component=require_path_component(s);
  const DefinitionExpr *small=U(comp,V0),*large=U(comp,V1),*p=R(Y);
  return E(IMP(SUBSET(V0,V1),IMP(AND(IN(p,large),NOT(U(bounded,A(component,p,large)))),AND(IN(p,small),NOT(U(bounded,A(component,p,small)))))));
}
JORDAN_LAW("exterior-antitone","Adding obstacles can only shrink the unbounded exterior",exterior_antitone);
