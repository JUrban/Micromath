#include "internal.h"
#include "edge-sets.h"

static Symbol simple_walk_closing_distinct(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),apply=require_graph_apply(s),next=require_natural_successor(s);
  const DefinitionExpr *n=WC(R(X)),*f=R(X),*i=R(Y),*a=A(apply,f,i),*b=A(apply,f,U(next,i)),*end=A(apply,f,n),*start=A(apply,f,ZERO);
  return E(IMP(AND(U(simple,R(X)),AND(IN(ONE,n),IN(i,n))),AND(NOT(AND(EQ(a,end),EQ(b,start))),NOT(AND(EQ(a,start),EQ(b,end))))));
}
static Symbol simple_walk_no_reverse_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),apply=require_graph_apply(s),next=require_natural_successor(s);
  const DefinitionExpr *i=P0(R(Y)),*j=P1(R(Y)),*n=WC(R(X)),*f=R(X);
  const DefinitionExpr *reversed=AND(EQ(A(apply,f,i),A(apply,f,U(next,j))),EQ(A(apply,f,U(next,i)),A(apply,f,j)));
  return E(IMP(AND(U(simple,R(X)),AND(IN(i,n),IN(j,n))),NOT(reversed)));
}
static Symbol coordinate_walk_crossing(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_coordinate_walk(s),start=require_walk_start(s),end=require_walk_end(s),le=require_real_le(s),lt=require_real_less(s),next=require_next_coordinate(s);
  const DefinitionExpr *w=R(o.p0),*set=R(o.p1);
  return E(IMP(AND(A(walk,w,set),AND(A(le,U(start,w),R(Y)),A(lt,R(Y),U(end,w)))),EA(A(next,B,L(set)),AND(A(le,P0(B),L(R(Y))),A(lt,L(R(Y)),P1(B))))));
}
static Symbol reverse_walk_in(DefinitionState *s) {
  Operations o=operations(s);Symbol inside=require_walk_in(s),reverse=require_reverse_walk(s);
  return E(IMP(A(inside,R(X),R(Y)),A(inside,U(reverse,R(X)),R(Y))));
}
static Symbol reverse_walk_reflected_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),reverse=require_reverse_walk(s),apply=require_graph_apply(s),next=require_natural_successor(s),sub=require_integer_sub(s);
  const DefinitionExpr *j=A(sub,WC(R(X)),U(next,R(Y))),*f=U(reverse,R(X));
  return E(IMP(AND(U(nat,WC(R(X))),IN(R(Y),WC(R(X)))),AND(EQ(A(apply,f,j),A(apply,R(X),U(next,R(Y)))),EQ(A(apply,f,U(next,j)),A(apply,R(X),R(Y))))));
}
static Symbol reverse_walk_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),reverse=require_reverse_walk(s),trace=require_walk_trace(s);
  return E(IMP(U(valid,R(X)),EQ(U(trace,U(reverse,R(X))),U(trace,R(X)))));
}
static Symbol reverse_walk_trace_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),reverse=require_reverse_walk(s),trace=require_walk_trace(s);
  return E(IMP(U(valid,R(X)),SUBSET(U(trace,U(reverse,R(X))),U(trace,R(X)))));
}
static Symbol walk_end_in_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),end=require_walk_end(s),trace=require_walk_trace(s);
  return E(IMP(U(valid,R(X)),IN(U(end,R(X)),U(trace,R(X)))));
}
static Symbol walk_edge_in_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_walk_trace(s),edge=require_axis_trace(s),apply=require_graph_apply(s),next=require_natural_successor(s),to=require_to_nat(s);
  return E(IMP(IN(R(Y),U(to,WC(R(X)))),SUBSET(A(edge,A(apply,R(X),R(Y)),A(apply,R(X),U(next,R(Y)))),U(trace,R(X)))));
}
static Symbol zero_walk_valid(DefinitionState *s) {
  Symbol walk=require_zero_walk(s),valid=require_rectilinear_walk(s);
  return E(U(valid,U(walk,R(X))));
}
static Symbol zero_walk_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_zero_walk(s),trace=require_walk_trace(s),to=require_to_cpx(s),single=definition_symbol(s,"set.Singleton");
  return E(EQ(U(trace,U(walk,R(X))),U(single,U(to,R(X)))));
}
static Symbol zero_walk_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_zero_walk(s),start=require_walk_start(s),end=require_walk_end(s),to=require_to_cpx(s);
  return E(AND(EQ(U(start,U(walk,R(X))),U(to,R(X))),EQ(U(end,U(walk,R(X))),U(to,R(X)))));
}
static Symbol walk_start_in_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol start=require_walk_start(s),trace=require_walk_trace(s);
  return E(IN(U(start,R(X)),U(trace,R(X))));
}
static Symbol walk_in_start(DefinitionState *s) {
  Operations o=operations(s);Symbol inside=require_walk_in(s),start=require_walk_start(s);
  return E(IMP(A(inside,R(X),R(Y)),IN(U(start,R(X)),R(Y))));
}
static Symbol rectilinear_joined_reflexive(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_rectilinear_joined(s),to=require_to_cpx(s);
  return E(IMP(IN(U(to,R(X)),R(Y)),A(joined,PAIR(U(to,R(X)),U(to,R(X))),R(Y))));
}

static Symbol edge_walk_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_edge_walk(s),start=require_walk_start(s),end=require_walk_end(s),to=require_to_cpx(s);const DefinitionExpr *w=A(walk,R(X),R(Y));
  return E(AND(EQ(U(start,w),U(to,R(X))),EQ(U(end,w),U(to,R(Y)))));
}
static Symbol edge_walk_length(DefinitionState *s) {
  Operations o=operations(s);Symbol edge=require_edge_walk(s);
  return E(EQ(WC(A(edge,R(X),R(Y))),ONE));
}
JORDAN_LAW("edge-walk-length","A two-vertex walk has one edge, regardless of its endpoint values",edge_walk_length);
static Symbol edge_walk_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_edge_walk(s),valid=require_rectilinear_walk(s),aligned=require_axis_aligned(s);
  return E(IMP(A(aligned,R(X),R(Y)),U(valid,A(walk,R(X),R(Y)))));
}

static Symbol edge_walk_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_edge_walk(s),trace=require_walk_trace(s),axis=require_axis_trace(s),aligned=require_axis_aligned(s);
  return E(IMP(A(aligned,R(X),R(Y)),EQ(U(trace,A(walk,R(X),R(Y))),A(axis,R(X),R(Y)))));
}
static Symbol rectilinear_joined_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol aligned=require_axis_aligned(s),axis=require_axis_trace(s),joined=require_rectilinear_joined(s),to=require_to_cpx(s);
  return E(IMP(A(aligned,R(X),R(Y)),A(joined,PAIR(U(to,R(X)),U(to,R(Y))),A(axis,R(X),R(Y)))));
}

static Symbol walk_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol inside=require_walk_in(s);
  return E(IMP(AND(A(inside,R(X),P0(R(Y))),SUBSET(P0(R(Y)),P1(R(Y)))),A(inside,R(X),P1(R(Y)))));
}
static Symbol rectilinear_joined_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_rectilinear_joined(s);
  return E(IMP(AND(A(joined,R(X),P0(R(Y))),SUBSET(P0(R(Y)),P1(R(Y)))),A(joined,R(X),P1(R(Y)))));
}

static Symbol append_walk_function(DefinitionState *s) {
  Operations o=operations(s);Symbol append=require_append_walk(s),valid=require_rectilinear_walk(s),function=require_function(s);
  return E(IMP(U(valid,R(X)),U(function,(A(append,R(X),R(Y))))));
}
static Symbol append_walk_end(DefinitionState *s) {
  Operations o=operations(s);Symbol append=require_append_walk(s),valid=require_rectilinear_walk(s),end=require_walk_end(s),to=require_to_cpx(s);
  return E(IMP(U(valid,R(X)),EQ(U(end,A(append,R(X),R(Y))),U(to,R(Y)))));
}
static Symbol append_walk_old_value(DefinitionState *s) {
  Operations o=operations(s);Symbol append=require_append_walk(s),valid=require_rectilinear_walk(s),apply=require_graph_apply(s),next=require_natural_successor(s);
  const DefinitionExpr *index=P1(R(Y)),*graph=(R(X)),*out=(A(append,R(X),P0(R(Y))));
  return E(IMP(AND(U(valid,R(X)),IN(index,U(next,WC(R(X))))),EQ(A(apply,out,index),A(apply,graph,index))));
}

static Symbol append_walk_domain(DefinitionState *s) {
  Operations o=operations(s);Symbol append=require_append_walk(s),valid=require_rectilinear_walk(s),domain=require_function_domain(s),next=require_natural_successor(s);const DefinitionExpr *w=A(append,R(X),R(Y));
  return E(IMP(U(valid,R(X)),EQ(U(domain,(w)),U(next,WC(w)))));
}
static Symbol append_walk_range(DefinitionState *s) {
  Operations o=operations(s);Symbol append=require_append_walk(s),valid=require_rectilinear_walk(s),range=require_function_image(s),complexes=require_complex_set(s);
  return E(IMP(U(valid,R(X)),SUBSET(U(range,(A(append,R(X),R(Y)))),R(complexes))));
}
static Symbol append_walk_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol append=require_append_walk(s),valid=require_rectilinear_walk(s),end=require_walk_end(s),aligned=require_axis_aligned(s);
  return E(IMP(AND(U(valid,R(X)),A(aligned,U(end,R(X)),R(Y))),U(valid,A(append,R(X),R(Y)))));
}

static Symbol append_walk_start(DefinitionState *s) {
  Operations o=operations(s);Symbol append=require_append_walk(s),valid=require_rectilinear_walk(s),start=require_walk_start(s);
  return E(IMP(U(valid,R(X)),EQ(U(start,A(append,R(X),R(Y))),U(start,R(X)))));
}
static Symbol append_walk_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol append=require_append_walk(s),valid=require_rectilinear_walk(s),trace=require_walk_trace(s),end=require_walk_end(s),axis=require_axis_trace(s),to=require_to_cpx(s),join=definition_symbol(s,"set.Union2");
  return E(IMP(U(valid,R(X)),EQ(U(trace,A(append,R(X),R(Y))),A(join,U(trace,R(X)),A(axis,U(end,R(X)),U(to,R(Y)))))));
}

static Symbol append_walk_in(DefinitionState *s) {
  Operations o=operations(s);Symbol append=require_append_walk(s),inside=require_walk_in(s),aligned=require_axis_aligned(s),end=require_walk_end(s),axis=require_axis_trace(s),to=require_to_cpx(s);
  const DefinitionExpr *point=P0(R(Y)),*ambient=P1(R(Y)),*last=U(end,R(X));
  return E(IMP(AND(A(inside,R(X),ambient),AND(A(aligned,last,point),SUBSET(A(axis,last,U(to,point)),ambient))),A(inside,A(append,R(X),point),ambient)));
}

static Symbol rectilinear_joined_append(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_rectilinear_joined(s),aligned=require_axis_aligned(s),axis=require_axis_trace(s),to=require_to_cpx(s);
  const DefinitionExpr *point=P0(R(Y)),*ambient=P1(R(Y)),*last=P1(R(X));
  return E(IMP(AND(A(joined,R(X),ambient),AND(A(aligned,last,point),SUBSET(A(axis,last,U(to,point)),ambient))),A(joined,PAIR(P0(R(X)),U(to,point)),ambient)));
}

static Symbol ball_rectilinear_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),joined=require_rectilinear_joined(s);
  const DefinitionExpr *ambient=A(ball,P0(R(Y)),P1(R(Y)));
  return E(IMP(AND(IN(R(o.p0),ambient),IN(R(o.p1),ambient)),A(joined,R(X),ambient)));
}

static Symbol ball_rectilinear_extension(DefinitionState *s) {
  Operations o=operations(s);Symbol ball=require_plane_ball(s),joined=require_rectilinear_joined(s);
  const DefinitionExpr *ends=P0(R(X)),*a=P0(ends),*p=P1(ends),*q=P1(R(X)),*ambient=P1(R(Y)),*local=A(ball,P0(P0(R(Y))),P1(P0(R(Y))));
  return E(IMP(AND(A(joined,ends,ambient),AND(IN(p,local),AND(IN(q,local),SUBSET(local,ambient)))),A(joined,PAIR(a,q),ambient)));
}

static Symbol rectilinear_component_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_rectilinear_component(s);
  return E(SUBSET(A(component,R(X),R(Y)),R(Y)));
}
static Symbol rectilinear_component_self(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_rectilinear_component(s),complexes=require_complex_set(s);
  return E(IMP(AND(IN(R(X),R(complexes)),IN(R(X),R(Y))),IN(R(X),A(component,R(X),R(Y)))));
}
static Symbol rectilinear_component_open(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_rectilinear_component(s),open=require_plane_open(s);
  return E(IMP(U(open,R(Y)),U(open,A(component,R(X),R(Y)))));
}
static Symbol rectilinear_component_complement_open(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_rectilinear_component(s),open=require_plane_open(s),select=require_select(s);
  return E(IMP(U(open,R(Y)),U(open,SELECT(R(Y),NOT(IN(B,L(A(component,R(X),R(Y)))))))));
}

static Symbol connected_subset_rectilinear_component(DefinitionState *s) {
  Operations o=operations(s);Symbol component=require_rectilinear_component(s),open=require_plane_open(s),connected=require_plane_connected(s);
  const DefinitionExpr *p=R(o.p0),*set=R(o.p1);
  return E(IMP(AND(U(open,R(Y)),AND(U(connected,set),AND(SUBSET(set,R(Y)),IN(p,set)))),SUBSET(set,A(component,p,R(Y)))));
}
static Symbol open_connected_rectilinear_joined(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_rectilinear_joined(s),open=require_plane_open(s),connected=require_plane_connected(s);
  return E(IMP(AND(U(open,R(Y)),AND(U(connected,R(Y)),AND(IN(R(o.p0),R(Y)),IN(R(o.p1),R(Y))))),A(joined,R(X),R(Y))));
}

static Symbol open_path_joined_rectilinear(DefinitionState *s) {
  Operations o=operations(s);Symbol open=require_plane_open(s),path=require_path_joined(s),walk=require_rectilinear_joined(s);
  return E(IMP(AND(U(open,R(Y)),A(path,R(X),R(Y))),A(walk,R(X),R(Y))));
}

static Symbol coordinate_walk_spans(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_coordinate_walk(s),apply=require_graph_apply(s),succ=require_successor(s),interval=require_real_interval(s),start=require_walk_start(s),end=require_walk_end(s);
  const DefinitionExpr *w=R(o.p0),*set=R(o.p1),*i=P0(R(Y)),*j=P1(R(Y)),*domain=U(succ,WC(w));
  return E(IMP(AND(A(walk,w,set),AND(IN(i,domain),IN(j,domain))),SUBSET(A(interval,A(apply,(w),i),A(apply,(w),j)),A(interval,U(start,w),U(end,w)))));
}
static Symbol map_walk_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_map_walk(s),nat=require_natural(s),start=require_walk_start(s),end=require_walk_end(s),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *w=A(map,R(X),R(Y));
  return E(IMP(U(nat,WC(R(X))),AND(EQ(U(start,w),A(let,U(start,R(X)),R(Y))),EQ(U(end,w),A(let,U(end,R(X)),R(Y))))));
}
static Symbol map_walk_range(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_map_walk(s),next=require_natural_successor(s),apply=require_graph_apply(s),image=require_function_image(s),keep=require_ctx_keep(s);
  Symbol let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *w=R(o.p0),*body=R(o.p1),*rebase=A(comp,body,U(keep,R(tail)));
  const DefinitionExpr *typed=AI(IN(B,L(U(next,WC(w)))),IN(A(let,A(apply,L((w)),B),rebase),L(R(Y))));
  return E(IMP(typed,SUBSET(U(image,(A(map,w,body))),R(Y))));
}
static Symbol map_walk_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_map_walk(s),next=require_natural_successor(s),apply=require_graph_apply(s),keep=require_ctx_keep(s),nat=require_natural(s),complexes=require_complex_set(s),edges=require_walk_edges(s),aligned=require_axis_aligned(s),valid=require_rectilinear_walk(s);
  Symbol let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *rebase=A(comp,R(Y),U(keep,R(tail)));
  const DefinitionExpr *typed=AI(IN(B,L(U(next,WC(R(X))))),IN(A(let,A(apply,L(R(X)),B),rebase),L(R(complexes))));
  const DefinitionExpr *edge=A(aligned,A(let,P0(B),rebase),A(let,P1(B),rebase));
  return E(IMP(AND(U(nat,WC(R(X))),AND(typed,A(edges,R(X),edge))),U(valid,A(map,R(X),R(Y)))));
}
static Symbol coordinate_embedding_valid(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol op=vertical?require_vertical_walk(s):require_horizontal_walk(s),nat=require_natural(s),valid=require_rectilinear_walk(s);
  return E(IMP(U(nat,WC(R(X))),U(valid,R(op))));
}
static Symbol horizontal_walk_valid(DefinitionState *s){return coordinate_embedding_valid(s,false);}
static Symbol vertical_walk_valid(DefinitionState *s){return coordinate_embedding_valid(s,true);}
static Symbol map_walk_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_map_walk(s),nat=require_natural(s),edges=require_walk_edges(s),keep=require_ctx_keep(s);
  Symbol let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *w=R(o.p0),*body=R(o.p1),*shift=U(keep,R(tail)),*p=A(comp,body,shift),*q=A(comp,R(Y),shift);
  const DefinitionExpr *predicate=A(let,PAIR(A(let,P0(B),p),A(let,P1(B),p)),q);
  return E(IMP(AND(U(nat,WC(w)),A(edges,w,predicate)),A(edges,A(map,w,body),R(Y))));
}
static Symbol coordinate_grid_walk_edges(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol embedding=vertical?require_vertical_walk(s):require_horizontal_walk(s),walk=require_coordinate_walk(s),real=require_real(s),edges=require_walk_edges(s),edge=require_grid_edge(s);
  const DefinitionExpr *w=R(o.p0),*varying=R(o.p1),*fixed=P0(R(Y)),*stationary=P1(R(Y)),*grid=PAIR(vertical?stationary:varying,vertical?varying:stationary);
  return E(IMP(AND(A(walk,w,varying),AND(U(real,fixed),IN(fixed,stationary))),A(edges,A(embedding,w,fixed),A(edge,B,L(grid)))));
}
static Symbol horizontal_grid_walk_edges(DefinitionState *s){return coordinate_grid_walk_edges(s,false);}
static Symbol vertical_grid_walk_edges(DefinitionState *s){return coordinate_grid_walk_edges(s,true);}
static Symbol walk_trace_containment(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),start=require_walk_start(s),trace=require_walk_trace(s),edges=require_walk_edges(s),axis=require_axis_trace(s);
  const DefinitionExpr *each=A(edges,R(X),SUBSET(A(axis,P0(B),P1(B)),L(R(Y))));
  return E(IMP(AND(U(nat,WC(R(X))),AND(IN(U(start,R(X)),R(Y)),each)),SUBSET(U(trace,R(X)),R(Y))));
}
static Symbol coordinate_embedding_endpoints(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol op=vertical?require_vertical_walk(s):require_horizontal_walk(s),nat=require_natural(s),start=require_walk_start(s),end=require_walk_end(s),pair=require_complex_pair(s);
  const DefinitionExpr *a=U(start,R(X)),*b=U(end,R(X)),*first=A(pair,vertical?R(Y):a,vertical?a:R(Y)),*last=A(pair,vertical?R(Y):b,vertical?b:R(Y));
  return E(IMP(U(nat,WC(R(X))),AND(EQ(U(start,R(op)),first),EQ(U(end,R(op)),last))));
}
static Symbol horizontal_walk_endpoints(DefinitionState *s){return coordinate_embedding_endpoints(s,false);}
static Symbol vertical_walk_endpoints(DefinitionState *s){return coordinate_embedding_endpoints(s,true);}
static Symbol coordinate_embedding_containment(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol embedding=vertical?require_vertical_walk(s):require_horizontal_walk(s),segment=vertical?require_vertical_segment(s):require_horizontal_segment(s),cw=require_coordinate_walk(s),real=require_real(s),start=require_walk_start(s),end=require_walk_end(s),image=require_curve_image(s),trace=require_walk_trace(s);
  const DefinitionExpr *w=R(o.p0),*set=R(o.p1),*coarse=PAIR(U(start,w),U(end,w));
  return E(IMP(AND(A(cw,w,set),U(real,R(Y))),SUBSET(U(trace,A(embedding,w,R(Y))),U(image,A(segment,coarse,R(Y))))));
}
static Symbol horizontal_coordinate_walk_containment(DefinitionState *s){return coordinate_embedding_containment(s,false);}
static Symbol vertical_coordinate_walk_containment(DefinitionState *s){return coordinate_embedding_containment(s,true);}
/* X=(a,b), Y=(S,(c,T)): refine an ordered coordinate segment. */
/* Refine every edge of a valid walk into a prescribed finite coordinate grid. */
static Symbol walk_family_vertices_finite(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),finite=require_finite(s),vertices=require_walk_family_vertices(s);
  return E(IMP(AND(U(finite,R(X)),AI(IN(B,L(R(X))),U(valid,B))),U(finite,U(vertices,R(X)))));
}
static Symbol walk_family_vertices_member(DefinitionState *s) {
  Operations o=operations(s);Symbol range=require_function_image(s),vertices=require_walk_family_vertices(s);
  return E(IMP(IN(R(Y),R(X)),SUBSET(U(range,R(Y)),U(vertices,R(X)))));
}
static Symbol walk_vertices_finite(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),finite=require_finite(s),range=require_function_image(s);
  return E(IMP(U(valid,R(X)),U(finite,U(range,R(X)))));
}
static Symbol walk_coordinate_grid(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),finite=require_finite(s),range=require_function_image(s),grid=require_coordinate_grid(s),vertex=require_grid_vertex(s),apply=require_graph_apply(s),next=require_natural_successor(s),reals=require_real_set(s);
  const DefinitionExpr *g=U(grid,U(range,R(X))),*vertices=AI(IN(B,L(U(next,WC(R(X))))),A(vertex,A(apply,L(R(X)),B),L(g)));
  return E(IMP(U(valid,R(X)),AND(AND(U(finite,P0(g)),U(finite,P1(g))),AND(AND(SUBSET(P0(g),R(reals)),SUBSET(P1(g),R(reals))),vertices))));
}
static Symbol grid_walk_vertices(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),next=require_natural_successor(s),edges=require_walk_edges(s),edge=require_grid_edge(s),vertex=require_grid_vertex(s),end=require_walk_end(s),apply=require_graph_apply(s);
  const DefinitionExpr *premise=AND(U(nat,WC(R(X))),AND(A(edges,R(X),A(edge,B,L(R(Y)))),A(vertex,U(end,R(X)),R(Y))));
  return E(IMP(premise,AI(IN(B,L(U(next,WC(R(X))))),A(vertex,A(apply,L(R(X)),B),L(R(Y))))));
}
static Symbol reverse_grid_walk_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),edge=require_grid_edge(s),edges=require_walk_edges(s),reverse=require_reverse_walk(s);
  const DefinitionExpr *predicate=A(edge,B,L(R(Y)));
  return E(IMP(AND(U(nat,WC(R(X))),A(edges,R(X),predicate)),A(edges,U(reverse,R(X)),predicate)));
}
static Symbol reverse_walk_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol reverse=require_reverse_walk(s),nat=require_natural(s),edges=require_walk_edges(s),keep=require_ctx_keep(s);
  Symbol let=definition_symbol(s,"context.Let"),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *predicate=A(let,PAIR(P1(B),P0(B)),A(comp,R(Y),U(keep,R(tail))));
  return E(IMP(AND(U(nat,WC(R(X))),A(edges,R(X),predicate)),A(edges,U(reverse,R(X)),R(Y))));
}
static Symbol reverse_walk_range(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),apply=require_graph_apply(s),reverse=require_reverse_walk(s),range=require_function_image(s);
  const DefinitionExpr *all=AI(IN(B,L(U(succ,WC(R(X))))),IN(A(apply,L(R(X)),B),L(R(Y))));
  return E(IMP(AND(U(nat,WC(R(X))),all),SUBSET(U(range,(U(reverse,R(X)))),R(Y))));
}
static Symbol reverse_walk_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),reverse=require_reverse_walk(s);
  return E(IMP(U(valid,R(X)),U(valid,U(reverse,R(X)))));
}
static Symbol concat_walk_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),edges=require_walk_edges(s),concat=require_concat_walk(s),end=require_walk_end(s),start=require_walk_start(s);
  return E(IMP(AND(AND(U(nat,WC(V0)),U(nat,WC(V1))),AND(EQ(U(end,V0),U(start,V1)),AND(A(edges,V0,R(Y)),A(edges,V1,R(Y))))),A(edges,A(concat,V0,V1),R(Y))));
}
static Symbol concat_walk_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),concat=require_concat_walk(s),end=require_walk_end(s),start=require_walk_start(s);
  return E(IMP(AND(AND(U(valid,R(X)),U(valid,R(Y))),EQ(U(end,R(X)),U(start,R(Y)))),U(valid,A(concat,R(X),R(Y)))));
}
static Symbol walk_contained_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),trace=require_walk_trace(s),edges=require_walk_edges(s),axis=require_axis_trace(s);
  const DefinitionExpr *predicate=SUBSET(A(axis,P0(B),P1(B)),L(R(Y)));
  return E(IMP(AND(U(nat,WC(R(X))),SUBSET(U(trace,R(X)),R(Y))),A(edges,R(X),predicate)));
}
static Symbol concat_walk_in(DefinitionState *s) {
  Operations o=operations(s);Symbol inside=require_walk_in(s),concat=require_concat_walk(s),end=require_walk_end(s),start=require_walk_start(s);
  return E(IMP(AND(AND(A(inside,V0,R(Y)),A(inside,V1,R(Y))),EQ(U(end,V0),U(start,V1))),A(inside,A(concat,V0,V1),R(Y))));
}
static Symbol concat_walk_trace_parts(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),concat=require_concat_walk(s),end=require_walk_end(s),start=require_walk_start(s),trace=require_walk_trace(s);
  const DefinitionExpr *joined=U(trace,A(concat,R(X),R(Y)));
  return E(IMP(AND(AND(U(valid,R(X)),U(valid,R(Y))),EQ(U(end,R(X)),U(start,R(Y)))),AND(SUBSET(U(trace,R(X)),joined),SUBSET(U(trace,R(Y)),joined))));
}
static Symbol concat_walk_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),concat=require_concat_walk(s),end=require_walk_end(s),start=require_walk_start(s),trace=require_walk_trace(s),u=definition_symbol(s,"set.Union2");
  return E(IMP(AND(AND(U(valid,R(X)),U(valid,R(Y))),EQ(U(end,R(X)),U(start,R(Y)))),EQ(U(trace,A(concat,R(X),R(Y))),A(u,U(trace,R(X)),U(trace,R(Y))))));
}
static Symbol slice_walk_graph(DefinitionState *s) {
  Operations o=operations(s);Symbol slice=require_slice_walk(s),to=require_to_nat(s),next=require_natural_successor(s),function=require_function(s),domain=require_function_domain(s);
  const DefinitionExpr *w=A(slice,R(X),R(Y)),*count=U(to,P1(R(Y)));
  return E(AND(EQ(WC(w),count),AND(U(function,(w)),EQ(U(domain,(w)),U(next,count)))));
}
static Symbol slice_walk_length_natural(DefinitionState *s) {
  Symbol slice=require_slice_walk(s),nat=require_natural(s);
  return E(U(nat,WC(A(slice,R(X),R(Y)))));
}
static Symbol slice_walk_value(DefinitionState *s) {
  Operations o=operations(s);Symbol slice=require_slice_walk(s),to=require_to_nat(s),next=require_natural_successor(s),apply=require_graph_apply(s),add=require_integer_add(s);
  const DefinitionExpr *w=V0,*bounds=V1,*a=U(to,P0(bounds)),*m=U(to,P1(bounds));
  return E(IMP(IN(R(Y),U(next,m)),EQ(A(apply,(A(slice,w,bounds)),R(Y)),A(apply,(w),A(add,a,R(Y))))));
}
static Symbol slice_walk_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol slice=require_slice_walk(s),to=require_to_nat(s),nat=require_natural(s),succ=require_successor(s),add=require_integer_add(s),edges=require_walk_edges(s);
  const DefinitionExpr *w=V0,*bounds=V1,*a=U(to,P0(bounds)),*m=U(to,P1(bounds));
  return E(IMP(AND(U(nat,WC(w)),AND(IN(A(add,a,m),U(succ,WC(w))),A(edges,w,R(Y)))),A(edges,A(slice,w,bounds),R(Y))));
}
static Symbol slice_walk_range(DefinitionState *s) {
  Operations o=operations(s);Symbol slice=require_slice_walk(s),to=require_to_nat(s),succ=require_successor(s),add=require_integer_add(s),valid=require_rectilinear_walk(s),range=require_function_image(s);
  const DefinitionExpr *a=U(to,P0(R(Y))),*m=U(to,P1(R(Y))),*w=A(slice,R(X),R(Y));
  return E(IMP(AND(U(valid,R(X)),IN(A(add,a,m),U(succ,WC(R(X))))),SUBSET(U(range,(w)),U(range,(R(X))))));
}
static Symbol slice_walk_valid(DefinitionState *s) {
  Operations o=operations(s);Symbol slice=require_slice_walk(s),to=require_to_nat(s),succ=require_successor(s),add=require_integer_add(s),valid=require_rectilinear_walk(s);
  const DefinitionExpr *a=U(to,P0(R(Y))),*m=U(to,P1(R(Y)));
  return E(IMP(AND(U(valid,R(X)),IN(A(add,a,m),U(succ,WC(R(X))))),U(valid,A(slice,R(X),R(Y)))));
}
static Symbol walk_vertex_in_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),succ=require_successor(s),apply=require_graph_apply(s),trace=require_walk_trace(s);
  return E(IMP(AND(U(valid,R(X)),IN(R(Y),U(succ,WC(R(X))))),IN(A(apply,(R(X)),R(Y)),U(trace,R(X)))));
}
static Symbol slice_walk_trace_subset(DefinitionState *s) {
  Operations o=operations(s);Symbol slice=require_slice_walk(s),to=require_to_nat(s),succ=require_successor(s),add=require_integer_add(s),valid=require_rectilinear_walk(s),trace=require_walk_trace(s);
  const DefinitionExpr *a=U(to,P0(R(Y))),*m=U(to,P1(R(Y)));
  return E(IMP(AND(U(valid,R(X)),IN(A(add,a,m),U(succ,WC(R(X))))),SUBSET(U(trace,A(slice,R(X),R(Y))),U(trace,R(X)))));
}
static Symbol slice_walk_in(DefinitionState *s) {
  Operations o=operations(s);Symbol slice=require_slice_walk(s),to=require_to_nat(s),succ=require_successor(s),add=require_integer_add(s),inside=require_walk_in(s);
  const DefinitionExpr *w=V0,*bounds=V1,*a=U(to,P0(bounds)),*m=U(to,P1(bounds));
  return E(IMP(AND(A(inside,w,R(Y)),IN(A(add,a,m),U(succ,WC(w)))),A(inside,A(slice,w,bounds),R(Y))));
}
static Symbol erase_walk_loop(DefinitionState *s) {
  Operations o=operations(s);Symbol erase=require_erase_walk_loop(s),valid=require_rectilinear_walk(s),succ=require_successor(s),apply=require_graph_apply(s),inside=require_walk_in(s),trace=require_walk_trace(s),start=require_walk_start(s),end=require_walk_end(s);
  const DefinitionExpr *i=P0(R(Y)),*j=P1(R(Y)),*n=WC(R(X)),*w=A(erase,R(X),R(Y));
  const DefinitionExpr *premise=AND(U(valid,R(X)),AND(IN(j,U(succ,n)),AND(IN(i,j),EQ(A(apply,(R(X)),i),A(apply,(R(X)),j)))));
  return E(IMP(premise,AND(A(inside,w,U(trace,R(X))),AND(EQ(U(start,w),U(start,R(X))),AND(EQ(U(end,w),U(end,R(X))),IN(WC(w),n))))));
}
static Symbol erase_walk_loop_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol erase=require_erase_walk_loop(s),nat=require_natural(s),succ=require_successor(s),apply=require_graph_apply(s),edges=require_walk_edges(s);
  const DefinitionExpr *w=V0,*bounds=V1,*i=P0(bounds),*j=P1(bounds),*n=WC(w);
  const DefinitionExpr *premise=AND(U(nat,n),AND(IN(j,U(succ,n)),AND(IN(i,j),AND(EQ(A(apply,(w),i),A(apply,(w),j)),A(edges,w,R(Y))))));
  return E(IMP(premise,A(edges,A(erase,w,bounds),R(Y))));
}
static Symbol walk_simple_reduction(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),simple=require_vertex_simple_walk(s),inside=require_walk_in(s),trace=require_walk_trace(s),start=require_walk_start(s),end=require_walk_end(s),edges=require_walk_edges(s),keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *predicate=A(comp,R(Y),U(keep,R(tail)));
  const DefinitionExpr *ends=AND(EQ(U(start,B),L(U(start,R(X)))),EQ(U(end,B),L(U(end,R(X)))));
  return E(IMP(AND(U(valid,R(X)),A(edges,R(X),R(Y))),EA(A(inside,B,L(U(trace,R(X)))),AND(ends,AND(A(edges,B,predicate),U(simple,B))))));
}
static Symbol vertex_simple_injective(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),succ=require_successor(s),apply=require_graph_apply(s);
  const DefinitionExpr *i=P0(R(Y)),*j=P1(R(Y)),*domain=U(succ,WC(R(X)));
  return E(IMP(AND(U(simple,R(X)),AND(IN(i,domain),IN(j,domain))),IMP(EQ(A(apply,(R(X)),i),A(apply,(R(X)),j)),EQ(i,j))));
}
static Symbol simple_grid_disjoint_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),trace=require_axis_trace(s),apply=require_graph_apply(s),next=require_natural_successor(s),upair=definition_symbol(s,"set.Upair"),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *w=V0,*grid=V1,*i=P0(R(Y)),*j=P1(R(Y)),*ni=U(next,i),*nj=U(next,j),*graph=(w),*n=WC(w);
  const DefinitionExpr *first=A(trace,A(apply,graph,i),A(apply,graph,ni)),*second=A(trace,A(apply,graph,j),A(apply,graph,nj));
  const DefinitionExpr *premise=AND(U(simple,w),AND(A(edges,w,A(edge,B,L(grid))),AND(AND(IN(i,n),IN(j,n)),A(disjoint,A(upair,i,ni),A(upair,j,nj)))));
  return E(IMP(premise,A(disjoint,first,second)));
}
static Symbol grid_walk_trace_lines(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),vertex=require_grid_vertex(s),lines=require_grid_lines(s),start=require_walk_start(s),edges=require_walk_edges(s),edge=require_grid_edge(s),trace=require_walk_trace(s);
  const DefinitionExpr *premise=AND(U(nat,WC(R(X))),AND(A(vertex,R(start),R(Y)),A(edges,R(X),A(edge,B,L(R(Y))))));
  return E(IMP(premise,SUBSET(R(trace),U(lines,R(Y)))));
}
static Symbol simple_grid_closing_intersection(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),apply=require_graph_apply(s),walkTrace=require_walk_trace(s),start=require_walk_start(s),trace=require_axis_trace(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *n=WC(R(X)),*f=R(X),*r=A(apply,f,n),*t=R(start);
  const DefinitionExpr *premise=AND(U(simple,R(X)),AND(A(edges,R(X),A(edge,B,L(R(Y)))),AND(A(edge,PAIR(r,t),R(Y)),IN(ONE,n))));
  return E(IMP(premise,SUBSET(A(inter,U(walkTrace,R(X)),A(trace,r,t)),A(upair,r,t))));
}
static Symbol simple_grid_closing_edge_intersection(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),apply=require_graph_apply(s),next=require_natural_successor(s),trace=require_axis_trace(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *w=V0,*grid=V1,*n=WC(w),*f=(w),*p=A(apply,f,R(Y)),*q=A(apply,f,U(next,R(Y))),*r=A(apply,f,n),*t=A(apply,f,ZERO);
  const DefinitionExpr *premise=AND(U(simple,w),AND(A(edges,w,A(edge,B,L(grid))),AND(A(edge,PAIR(r,t),grid),AND(IN(ONE,n),IN(R(Y),n)))));
  return E(IMP(premise,SUBSET(A(inter,A(trace,p,q),A(trace,r,t)),A(upair,r,t))));
}
static Symbol simple_grid_earlier_edge(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),trace=require_axis_trace(s),apply=require_graph_apply(s),next=require_natural_successor(s),inter=require_intersection(s),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *w=V0,*grid=V1,*i=P0(R(Y)),*j=P1(R(Y)),*f=(w),*n=WC(w),*a=A(trace,A(apply,f,i),A(apply,f,U(next,i))),*b=A(trace,A(apply,f,j),A(apply,f,U(next,j)));
  return E(IMP(AND(U(simple,w),AND(A(edges,w,A(edge,B,L(grid))),AND(IN(i,j),IN(j,n)))),SUBSET(A(inter,a,b),U(single,A(apply,f,j)))));
}
static Symbol walk_arc_path(DefinitionState *s) {
  Operations o=operations(s);Symbol arc=require_walk_arc(s),inside=require_walk_in(s),path=require_path_in(s);
  return E(IMP(AND(A(arc,R(X),P0(R(Y))),A(inside,P0(R(Y)),P1(R(Y)))),A(path,R(X),P1(R(Y)))));
}
static Symbol walk_distinct_endpoints_nonzero(DefinitionState *s) {
  Operations o=operations(s);Symbol start=require_walk_start(s),end=require_walk_end(s);
  return E(IMP(NOT(EQ(U(start,R(X)),U(end,R(X)))),NOT(EQ(WC(R(X)),ZERO))));
}
static Symbol rectilinear_joined_arc(DefinitionState *s) {
  Operations o=operations(s);Symbol joined=require_rectilinear_joined(s),arc=require_arc_joined(s);
  return E(IMP(AND(A(joined,R(X),R(Y)),NOT(EQ(V0,V1))),A(arc,R(X),R(Y))));
}
static Symbol simple_grid_walk_arc(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),arc=require_walk_arc(s);
  return E(IMP(AND(U(simple,R(X)),AND(A(edges,R(X),A(edge,B,L(R(Y)))),NOT(EQ(WC(R(X)),ZERO)))),EX(A(arc,B,L(R(X))))));
}
static Symbol simple_grid_prefix_arc_step(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),axis=require_axis_curve(s),apply=require_graph_apply(s),next=require_natural_successor(s),concat=require_concat_curve(s),arc=require_walk_arc(s);
  const DefinitionExpr *w=V0,*grid=V1,*j=P0(R(Y)),*curve=P1(R(Y)),*f=(w),*nj=U(next,j),*last=A(axis,A(apply,f,j),A(apply,f,nj));
  return E(IMP(AND(U(simple,w),AND(A(edges,w,A(edge,B,L(grid))),AND(IN(j,WC(w)),A(arc,curve,WP(j,f))))),A(arc,A(concat,curve,last),WP(nj,f))));
}
static Symbol prefix_trace_zero(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_walk_trace(s),apply=require_graph_apply(s),single=definition_symbol(s,"set.Singleton");
  return E(EQ(U(trace,WP(ZERO,R(X))),U(single,A(apply,R(X),ZERO))));
}
static Symbol prefix_trace_successor(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_walk_trace(s),axis=require_axis_trace(s),apply=require_graph_apply(s),next=require_natural_successor(s),nat=require_natural(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *nx=U(next,R(X)),*edge=A(axis,A(apply,R(Y),R(X)),A(apply,R(Y),nx));
  return E(IMP(U(nat,R(X)),EQ(U(trace,WP(nx,R(Y))),A(join,U(trace,WP(R(X),R(Y))),edge))));
}
static Symbol simple_grid_prefix_intersection(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),trace=require_axis_trace(s),walkTrace=require_walk_trace(s),apply=require_graph_apply(s),next=require_natural_successor(s),inter=require_intersection(s),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *w=V0,*grid=V1,*j=R(Y),*f=(w),*prefix=U(walkTrace,WP(j,f)),*last=A(trace,A(apply,f,j),A(apply,f,U(next,j)));
  return E(IMP(AND(U(simple,w),AND(A(edges,w,A(edge,B,L(grid))),IN(j,WC(w)))),SUBSET(A(inter,prefix,last),U(single,A(apply,f,j)))));
}
static Symbol simple_grid_nonadjacent_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),trace=require_axis_trace(s),apply=require_graph_apply(s),next=require_natural_successor(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *w=V0,*grid=V1,*i=P0(R(Y)),*j=P1(R(Y)),*ni=U(next,i),*nj=U(next,j),*graph=(w),*n=WC(w);
  return E(IMP(AND(U(simple,w),AND(A(edges,w,A(edge,B,L(grid))),AND(AND(IN(i,n),IN(j,n)),IN(ni,j)))),A(disjoint,A(trace,A(apply,graph,i),A(apply,graph,ni)),A(trace,A(apply,graph,j),A(apply,graph,nj)))));
}
static Symbol simple_grid_adjacent_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),trace=require_axis_trace(s),apply=require_graph_apply(s),next=require_natural_successor(s),intersect=require_intersection(s),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *w=V0,*grid=V1,*i=R(Y),*j=U(next,i),*k=U(next,j),*graph=(w),*n=WC(w),*p=A(apply,graph,i),*q=A(apply,graph,j),*r=A(apply,graph,k);
  return E(IMP(AND(U(simple,w),AND(A(edges,w,A(edge,B,L(grid))),AND(IN(i,n),IN(j,n)))),EQ(A(intersect,A(trace,p,q),A(trace,q,r)),U(single,q))));
}
static Symbol walk_gap_indices(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),add=require_integer_add(s),sub=require_integer_sub(s);
  const DefinitionExpr *n=V0,*j=V1,*i=R(Y),*d=A(sub,n,j);
  return E(IMP(AND(U(nat,n),AND(IN(j,U(succ,n)),IN(i,j))),AND(U(nat,i),AND(U(nat,j),AND(U(nat,d),AND(IN(i,U(succ,n)),AND(EQ(A(add,j,d),n),IN(A(add,i,d),n))))))));
}
static Symbol slice_walk_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol slice=require_slice_walk(s),to=require_to_nat(s),start=require_walk_start(s),end=require_walk_end(s),apply=require_graph_apply(s),add=require_integer_add(s);
  const DefinitionExpr *w=A(slice,R(X),R(Y)),*a=U(to,P0(R(Y))),*m=U(to,P1(R(Y)));
  return E(AND(EQ(U(start,w),A(apply,(R(X)),a)),EQ(U(end,w),A(apply,(R(X)),A(add,a,m)))));
}
static Symbol concat_walk_range(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_walk(s),next=require_natural_successor(s),apply=require_graph_apply(s),range=require_function_image(s);
  const DefinitionExpr *first=AI(IN(B,L(U(next,WC(V0)))),IN(A(apply,L((V0)),B),L(R(Y))));
  const DefinitionExpr *second=AI(IN(B,L(U(next,WC(V1)))),IN(A(apply,L((V1)),B),L(R(Y))));
  return E(IMP(AND(first,second),SUBSET(U(range,(A(concat,V0,V1))),R(Y))));
}
static Symbol concat_walk_graph(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_walk(s),to=require_to_nat(s),add=require_integer_add(s),next=require_natural_successor(s),function=require_function(s),domain=require_function_domain(s);
  const DefinitionExpr *w=A(concat,R(X),R(Y)),*total=A(add,U(to,WC(R(X))),U(to,WC(R(Y))));
  return E(AND(EQ(WC(w),total),AND(U(function,(w)),EQ(U(domain,(w)),U(next,total)))));
}
static Symbol concat_walk_length_natural(DefinitionState *s) {
  Symbol concat=require_concat_walk(s),nat=require_natural(s);
  return E(U(nat,WC(A(concat,R(X),R(Y)))));
}
static Symbol concat_walk_left_value(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_walk(s),to=require_to_nat(s),apply=require_graph_apply(s);
  return E(IMP(IN(R(Y),U(to,WC(V0))),EQ(A(apply,(A(concat,V0,V1)),R(Y)),A(apply,(V0),R(Y)))));
}
static Symbol concat_walk_right_value(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_walk(s),to=require_to_nat(s),next=require_natural_successor(s),add=require_integer_add(s),apply=require_graph_apply(s);
  return E(IMP(IN(R(Y),U(next,WC(V1))),EQ(A(apply,(A(concat,V0,V1)),A(add,U(to,WC(V0)),R(Y))),A(apply,(V1),R(Y)))));
}
static Symbol concat_walk_prefix_value(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_walk(s),start=require_walk_start(s),end=require_walk_end(s),next=require_natural_successor(s),apply=require_graph_apply(s);
  return E(IMP(AND(EQ(U(end,V0),U(start,V1)),IN(R(Y),U(next,WC(V0)))),EQ(A(apply,(A(concat,V0,V1)),R(Y)),A(apply,(V0),R(Y)))));
}
static Symbol concat_walk_start(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_walk(s),start=require_walk_start(s),end=require_walk_end(s);
  return E(IMP(EQ(U(end,R(X)),U(start,R(Y))),EQ(U(start,A(concat,R(X),R(Y))),U(start,R(X)))));
}
static Symbol concat_walk_end(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_walk(s),end=require_walk_end(s);
  return E(EQ(U(end,A(concat,R(X),R(Y))),U(end,R(Y))));
}
static Symbol concat_walk_value(DefinitionState *s) {
  Operations o=operations(s);Symbol concat=require_concat_walk(s),to=require_to_nat(s),add=require_integer_add(s),next=require_natural_successor(s),apply=require_graph_apply(s),sub=require_integer_sub(s);
  const DefinitionExpr *left=V0,*right=V1,*n=U(to,WC(left)),*m=U(to,WC(right)),*w=A(concat,left,right);
  return E(IMP(IN(R(Y),U(next,A(add,n,m))),EQ(A(apply,(w),R(Y)),ITE(IN(R(Y),n),A(apply,(left),R(Y)),A(apply,(right),A(sub,R(Y),n))))));
}
static Symbol reverse_walk_graph(DefinitionState *s) {
  Operations o=operations(s);Symbol reverse=require_reverse_walk(s),next=require_natural_successor(s),function=require_function(s),domain=require_function_domain(s);
  const DefinitionExpr *w=U(reverse,R(X));
  return E(AND(EQ(WC(w),WC(R(X))),AND(U(function,(w)),EQ(U(domain,(w)),U(next,WC(R(X)))))));
}
static Symbol reverse_walk_value(DefinitionState *s) {
  Operations o=operations(s);Symbol reverse=require_reverse_walk(s),next=require_natural_successor(s),apply=require_graph_apply(s),sub=require_integer_sub(s);
  return E(IMP(IN(R(Y),U(next,WC(R(X)))),EQ(A(apply,(U(reverse,R(X))),R(Y)),A(apply,R(X),A(sub,WC(R(X)),R(Y))))));
}
static Symbol reverse_walk_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol reverse=require_reverse_walk(s),natural=require_natural(s),start=require_walk_start(s),end=require_walk_end(s);
  const DefinitionExpr *w=U(reverse,R(X));
  return E(IMP(U(natural,WC(R(X))),AND(EQ(U(start,w),U(end,R(X))),EQ(U(end,w),U(start,R(X))))));
}
static Symbol map_walk_graph(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_map_walk(s),next=require_natural_successor(s),function=require_function(s),domain=require_function_domain(s);
  const DefinitionExpr *w=A(map,R(X),R(Y)),*f=(w);
  return E(AND(EQ(WC(w),WC(R(X))),AND(U(function,f),EQ(U(domain,f),U(next,WC(R(X)))))));
}
static Symbol map_walk_value(DefinitionState *s) {
  Operations o=operations(s);Symbol map=require_map_walk(s),next=require_natural_successor(s),apply=require_graph_apply(s),let=definition_symbol(s,"context.Let");
  const DefinitionExpr *w=R(o.p0),*body=R(o.p1),*mapped=A(map,w,body);
  return E(IMP(IN(R(Y),U(next,WC(w))),EQ(A(apply,(mapped),R(Y)),A(let,A(apply,(w),R(Y)),body))));
}
static Symbol coordinate_walk_range_bounds(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_coordinate_walk(s),image=require_function_image(s),interval=require_real_interval(s),start=require_walk_start(s),end=require_walk_end(s);
  return E(IMP(R(walk),SUBSET(U(image,R(X)),A(interval,U(start,R(X)),U(end,R(X))))));
}
static Symbol walk_vertex_range(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_rectilinear_walk(s),apply=require_graph_apply(s),succ=require_successor(s),image=require_function_image(s);
  return E(IMP(AND(U(walk,R(X)),IN(R(Y),U(succ,WC(R(X))))),IN(A(apply,R(X),R(Y)),U(image,R(X)))));
}
static Symbol coordinate_walk_vertex_bounds(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_coordinate_walk(s),apply=require_graph_apply(s),succ=require_successor(s),interval=require_real_interval(s),start=require_walk_start(s),end=require_walk_end(s);
  const DefinitionExpr *w=R(o.p0),*set=R(o.p1);
  return E(IMP(AND(A(walk,w,set),IN(R(Y),U(succ,WC(w)))),IN(A(apply,(w),R(Y)),A(interval,U(start,w),U(end,w)))));
}
static Symbol coordinate_walk_step(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_coordinate_walk(s),apply=require_graph_apply(s),next=require_natural_successor(s),lt=require_real_less(s);
  const DefinitionExpr *w=R(o.p0),*set=R(o.p1),*f=(w);
  return E(IMP(AND(A(walk,w,set),IN(R(Y),WC(w))),A(lt,A(apply,f,R(Y)),A(apply,f,U(next,R(Y))))));
}
static Symbol coordinate_walk_monotone(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_coordinate_walk(s),apply=require_graph_apply(s),succ=require_successor(s),le=require_real_le(s);
  const DefinitionExpr *w=R(o.p0),*set=R(o.p1),*i=P0(R(Y)),*j=P1(R(Y)),*f=(w);
  return E(IMP(AND(A(walk,w,set),AND(IN(j,U(succ,WC(w))),IN(i,U(succ,j)))),A(le,A(apply,f,i),A(apply,f,j))));
}
static Symbol finite_coordinate_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),walk=require_coordinate_walk(s),start=require_walk_start(s),end=require_walk_end(s),le=require_real_le(s),reals=require_real_set(s);
  const DefinitionExpr *a=R(o.p0),*b=R(o.p1);
  return E(IMP(AND(U(finite,R(Y)),AND(SUBSET(R(Y),R(reals)),AND(AND(IN(a,R(Y)),IN(b,R(Y))),A(le,a,b)))),EA(A(walk,B,L(R(Y))),AND(EQ(U(start,B),L(a)),EQ(U(end,B),L(b))))));
}
static Symbol complete_coordinate_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),walk=require_coordinate_walk(s),start=require_walk_start(s),end=require_walk_end(s),le=require_real_le(s);
  const DefinitionExpr *set=P0(R(Y)),*target=P1(R(Y));
  return E(IMP(AND(U(finite,set),AND(A(walk,R(X),set),AND(IN(target,set),A(le,U(end,R(X)),target)))),EA(A(walk,B,L(set)),AND(EQ(U(start,B),L(U(start,R(X)))),EQ(U(end,B),L(target))))));
}
static Symbol advance_coordinate_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol advance=require_advance_coordinate_walk(s),walk=require_coordinate_walk(s),start=require_walk_start(s),end=require_walk_end(s),upper=require_upper_coordinates(s),next=require_next_coordinate(s),finite=require_finite(s),card=require_cardinality(s),nat=require_natural(s),succ=require_successor(s);
  const DefinitionExpr *w=A(advance,R(X),R(Y)),*a=U(end,R(X)),*b=U(end,w),*old=U(card,A(upper,a,R(Y))),*count=U(card,A(upper,b,R(Y)));
  return E(IMP(AND(U(finite,R(Y)),AND(A(walk,R(X),R(Y)),NOT(EQ(A(upper,a,R(Y)),ZERO)))),AND(A(walk,w,R(Y)),AND(EQ(U(start,w),U(start,R(X))),AND(A(next,PAIR(a,b),R(Y)),AND(U(nat,count),EQ(old,U(succ,count))))))));
}
static Symbol walk_endpoints_range(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_rectilinear_walk(s),start=require_walk_start(s),end=require_walk_end(s),image=require_function_image(s);
  const DefinitionExpr *range=U(image,R(X));
  return E(IMP(U(walk,R(X)),AND(IN(U(start,R(X)),range),IN(U(end,R(X)),range))));
}
static Symbol coordinate_walk_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_coordinate_walk(s),start=require_walk_start(s),end=require_walk_end(s);
  return E(IMP(R(walk),AND(IN(U(start,R(X)),R(Y)),IN(U(end,R(X)),R(Y)))));
}
static Symbol zero_coordinate_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_coordinate_walk(s),zero=require_zero_walk(s),reals=require_real_set(s);
  return E(IMP(AND(IN(R(X),R(Y)),SUBSET(R(Y),R(reals))),A(walk,U(zero,R(X)),R(Y))));
}
static Symbol append_coordinate_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol walk=require_coordinate_walk(s),append=require_append_walk(s),end=require_walk_end(s),next=require_next_coordinate(s);
  return E(IMP(AND(A(walk,R(o.p0),R(Y)),A(next,PAIR(U(end,R(o.p0)),R(o.p1)),R(Y))),A(walk,A(append,R(o.p0),R(o.p1)),R(Y))));
}
static Symbol zero_walk_edges(DefinitionState *s) {
  Symbol edges=require_walk_edges(s),zero=require_zero_walk(s);
  return E(A(edges,U(zero,R(X)),R(Y)));
}
static Symbol append_walk_edges(DefinitionState *s) {
  Operations o=operations(s);Symbol edges=require_walk_edges(s),append=require_append_walk(s),walk=require_rectilinear_walk(s),end=require_walk_end(s),to=require_to_cpx(s);
  Symbol let=definition_symbol(s,"context.Let"),round=definition_symbol(s,"ite.RoundBool");
  const DefinitionExpr *w=R(o.p0),*v=R(o.p1),*last=PAIR(U(end,w),U(to,v));
  return E(IMP(AND(U(walk,w),AND(A(edges,w,R(Y)),U(round,A(let,last,R(Y))))),A(edges,A(append,w,v),R(Y))));
}

/* Named statements in the public catalogue. */
JORDAN_LAW("coordinate-walk-crossing","A coordinate walk straddling a threshold has a consecutive interval containing it",coordinate_walk_crossing);
JORDAN_LAW("simple-walk-closing-distinct","Ordinary edges cannot duplicate or reverse a nontrivial closing edge",simple_walk_closing_distinct);
JORDAN_LAW("simple-walk-no-reverse-edges","Ordinary edges of a vertex-simple walk cannot reverse each other",simple_walk_no_reverse_edges);
JORDAN_LAW("reverse-walk-in","Reversing a walk preserves containment in its ambient set",reverse_walk_in);
JORDAN_LAW("reverse-walk-reflected-edge","Reflected indices recover the reversed endpoints of an edge",reverse_walk_reflected_edge);
JORDAN_LAW("reverse-walk-trace","Walk reversal preserves the whole trace",reverse_walk_trace);
JORDAN_LAW("reverse-walk-trace-subset","Reversing a valid walk adds no trace points",reverse_walk_trace_subset);
JORDAN_LAW("walk-end-in-trace","A valid finite walk contains its final vertex",walk_end_in_trace);
JORDAN_LAW("walk-edge-in-trace","Each indexed edge trace lies in the whole walk trace",walk_edge_in_trace);
JORDAN_LAW("zero-walk-endpoints","zero walk endpoints",zero_walk_endpoints);
JORDAN_LAW("walk-start-in-trace","walk start in trace",walk_start_in_trace);
JORDAN_LAW("walk-in-start","walk in start",walk_in_start);
JORDAN_LAW("rectilinear-joined-reflexive","rectilinear joined reflexive",rectilinear_joined_reflexive);
JORDAN_LAW("walk-subset","Walk containment in a larger set",walk_subset);
JORDAN_LAW("rectilinear-joined-subset","Rectilinear joining persists in a larger set",rectilinear_joined_subset);
JORDAN_LAW("walk-family-vertices-finite","A finite family of valid walks has finitely many vertices",walk_family_vertices_finite);
JORDAN_LAW("walk-family-vertices-member","Each member walk contributes its vertex image to the family union",walk_family_vertices_member);
JORDAN_LAW("walk-vertices-finite","A valid finite walk has a finite vertex image",walk_vertices_finite);
JORDAN_LAW("walk-coordinate-grid","The vertex image supplies a finite real grid for a valid walk",walk_coordinate_grid);
JORDAN_LAW("grid-walk-vertices","Natural-length grid walks with a final grid vertex have all vertices on the grid",grid_walk_vertices);
JORDAN_LAW("reverse-grid-walk-edges","Reversal preserves grid-edge predicates",reverse_grid_walk_edges);
JORDAN_LAW("coordinate-walk-spans","Intervals between walk vertices stay between its endpoints",coordinate_walk_spans);
JORDAN_LAW("map-walk-endpoints","Mapping a walk applies the binder to both endpoints",map_walk_endpoints);
JORDAN_LAW("map-walk-range","Pointwise typing bounds the image of a mapped walk",map_walk_range);
JORDAN_LAW("map-walk-valid","Complex-valued vertex maps preserving alignment produce rectilinear walks",map_walk_valid);
JORDAN_LAW("horizontal-walk-valid","Embedding any natural-length vertex graph horizontally gives a rectilinear walk",horizontal_walk_valid);
JORDAN_LAW("vertical-walk-valid","Embedding any natural-length vertex graph vertically gives a rectilinear walk",vertical_walk_valid);
JORDAN_LAW("map-walk-edges","Mapping vertices transports arbitrary predicates on consecutive endpoint pairs",map_walk_edges);
JORDAN_LAW("horizontal-grid-walk-edges","Horizontal coordinate walks follow grid edges",horizontal_grid_walk_edges);
JORDAN_LAW("vertical-grid-walk-edges","Vertical coordinate walks follow grid edges",vertical_grid_walk_edges);
JORDAN_LAW("walk-trace-containment","Start membership and containment of every edge trace imply whole-walk containment",walk_trace_containment);
JORDAN_LAW("horizontal-walk-endpoints","Endpoints of a horizontal vertex embedding",horizontal_walk_endpoints);
JORDAN_LAW("vertical-walk-endpoints","Endpoints of a vertical vertex embedding",vertical_walk_endpoints);
JORDAN_LAW("horizontal-coordinate-walk-containment","A horizontal coordinate-walk embedding stays inside its coarse segment",horizontal_coordinate_walk_containment);
JORDAN_LAW("vertical-coordinate-walk-containment","A vertical coordinate-walk embedding stays inside its coarse segment",vertical_coordinate_walk_containment);
JORDAN_LAW("reverse-walk-edges","Reversal transports arbitrary edge predicates with their endpoints swapped",reverse_walk_edges);
JORDAN_LAW("reverse-walk-range","Reversed vertex values stay in any set containing the old indexed values",reverse_walk_range);
JORDAN_LAW("reverse-walk-valid","Reversal preserves finite rectilinear walk validity",reverse_walk_valid);
JORDAN_LAW("concat-walk-edges","Concatenation preserves an arbitrary edge predicate at a matching join",concat_walk_edges);
JORDAN_LAW("concat-walk-valid","Concatenation of valid walks at matching endpoints is valid",concat_walk_valid);
JORDAN_LAW("walk-contained-edges","Trace containment gives containment of every edge",walk_contained_edges);
JORDAN_LAW("concat-walk-in","Concatenation at matching endpoints stays in the common ambient set",concat_walk_in);
JORDAN_LAW("concat-walk-trace-parts","Both source traces lie in the concatenated trace",concat_walk_trace_parts);
JORDAN_LAW("concat-walk-trace","Concatenation trace is the union of the source traces",concat_walk_trace);
JORDAN_LAW("slice-walk-graph","A slice has its prescribed vertex graph and domain",slice_walk_graph);
JORDAN_LAW("slice-walk-length-natural","Slice lengths are natural",slice_walk_length_natural);
JORDAN_LAW("slice-walk-value","Slice evaluation shifts its index by the offset",slice_walk_value);
JORDAN_LAW("slice-walk-edges","An in-bounds slice preserves every edge predicate",slice_walk_edges);
JORDAN_LAW("slice-walk-range","Vertices of an in-bounds slice belong to the original vertex range",slice_walk_range);
JORDAN_LAW("slice-walk-valid","An in-bounds slice of a valid walk is valid",slice_walk_valid);
JORDAN_LAW("walk-vertex-in-trace","Every vertex of a valid walk belongs to its trace",walk_vertex_in_trace);
JORDAN_LAW("slice-walk-trace-subset","An in-bounds slice stays in the original trace",slice_walk_trace_subset);
JORDAN_LAW("slice-walk-in","An in-bounds slice stays in the original ambient set",slice_walk_in);
JORDAN_LAW("erase-walk-loop","Delete a repeated-vertex interval while preserving endpoints and trace containment",erase_walk_loop);
JORDAN_LAW("erase-walk-loop-edges","Deleting a repeated-vertex interval preserves every edge predicate",erase_walk_loop_edges);
JORDAN_LAW("walk-simple-reduction","Every finite walk has a vertex-simple reduction preserving edge predicates",walk_simple_reduction);
JORDAN_LAW("vertex-simple-injective","Equal vertex values of a simple walk have equal indices",vertex_simple_injective);
JORDAN_LAW("simple-grid-disjoint-edges","Edges with disjoint endpoint indices in a simple grid walk do not intersect",simple_grid_disjoint_edges);
JORDAN_LAW("simple-grid-closing-edge-intersection","An edge of a nontrivial simple grid walk meets its closing edge only at closing endpoints",simple_grid_closing_edge_intersection);
JORDAN_LAW("simple-grid-closing-intersection","A nontrivial simple grid walk meets its closing edge only at its endpoints",simple_grid_closing_intersection);
JORDAN_LAW("grid-walk-trace-lines","Natural-length walks starting on the grid and using grid edges stay on grid lines",grid_walk_trace_lines);
JORDAN_LAW("walk-arc-path","An exact walk arc stays in every set containing the walk",walk_arc_path);
JORDAN_LAW("walk-distinct-endpoints-nonzero","A walk with distinct endpoints cannot have zero length",walk_distinct_endpoints_nonzero);
JORDAN_LAW("rectilinear-joined-arc","Distinct points joined rectilinearly in a set are joined by an arc there",rectilinear_joined_arc);
JORDAN_LAW("simple-grid-walk-arc","Every nontrivial simple grid walk has an arc with its exact endpoints and trace",simple_grid_walk_arc);
JORDAN_LAW("simple-grid-prefix-arc-step","Extend an exact prefix arc by the next edge of a simple grid walk",simple_grid_prefix_arc_step);
JORDAN_LAW("prefix-trace-zero","The zero-edge prefix is its initial singleton",prefix_trace_zero);
JORDAN_LAW("prefix-trace-successor","A successor prefix adds exactly its final edge trace",prefix_trace_successor);
JORDAN_LAW("simple-grid-prefix-intersection","A simple grid prefix meets its next edge only at the joining vertex",simple_grid_prefix_intersection);
JORDAN_LAW("simple-grid-earlier-edge","An earlier edge meets a later edge only at the later start",simple_grid_earlier_edge);
JORDAN_LAW("simple-grid-nonadjacent-edges","Ordered nonadjacent edges of a simple grid walk have disjoint traces",simple_grid_nonadjacent_edges);
JORDAN_LAW("simple-grid-adjacent-edges","Consecutive edges of a simple grid walk intersect exactly at their common vertex",simple_grid_adjacent_edges);
JORDAN_LAW("walk-gap-indices","Deleting a nonempty index interval strictly shortens the length",walk_gap_indices);
JORDAN_LAW("slice-walk-endpoints","Slice endpoints evaluate the original graph at the interval ends",slice_walk_endpoints);
JORDAN_LAW("concat-walk-range","Concatenation preserves a carrier for all vertex values",concat_walk_range);
JORDAN_LAW("concat-walk-graph","Concatenation length and vertex graph domain",concat_walk_graph);
JORDAN_LAW("concat-walk-length-natural","Concatenation has a natural edge count",concat_walk_length_natural);
JORDAN_LAW("concat-walk-left-value","Prefix vertex evaluation before the join",concat_walk_left_value);
JORDAN_LAW("concat-walk-right-value","Translated suffix vertex evaluation including the join",concat_walk_right_value);
JORDAN_LAW("concat-walk-prefix-value","Matching walks agree with the whole first prefix",concat_walk_prefix_value);
JORDAN_LAW("concat-walk-start","Matching endpoints preserve the first walk start",concat_walk_start);
JORDAN_LAW("concat-walk-end","Concatenation preserves the second walk's endpoint",concat_walk_end);
JORDAN_LAW("concat-walk-value","Evaluation of the concatenated vertex graph",concat_walk_value);
JORDAN_LAW("reverse-walk-graph","Reversing vertex indices preserves length and builds a function on the same index set",reverse_walk_graph);
JORDAN_LAW("reverse-walk-value","Evaluate a reversed walk at the reflected index",reverse_walk_value);
JORDAN_LAW("reverse-walk-endpoints","Reversing a naturally indexed walk exchanges its endpoints",reverse_walk_endpoints);
JORDAN_LAW("map-walk-graph","Mapping walk vertices preserves length and builds a function on the same index set",map_walk_graph);
JORDAN_LAW("map-walk-value","Evaluating a mapped walk applies its binder to the old vertex value",map_walk_value);
JORDAN_LAW("coordinate-walk-range-bounds","The entire vertex image lies between the coordinate-walk endpoints",coordinate_walk_range_bounds);
JORDAN_LAW("walk-vertex-range","Every valid vertex index evaluates into the vertex image",walk_vertex_range);
JORDAN_LAW("coordinate-walk-vertex-bounds","Every coordinate-walk vertex lies between its endpoints",coordinate_walk_vertex_bounds);
JORDAN_LAW("coordinate-walk-step","Every consecutive coordinate-walk step is strictly increasing",coordinate_walk_step);
JORDAN_LAW("coordinate-walk-monotone","Coordinate-walk values respect the order of their vertex indices",coordinate_walk_monotone);
JORDAN_LAW("finite-coordinate-walk","Ordered members of a finite real set admit a consecutive-coordinate walk",finite_coordinate_walk);
JORDAN_LAW("complete-coordinate-walk","Complete a partial coordinate walk to any larger member of its finite coordinate set",complete_coordinate_walk);
JORDAN_LAW("advance-coordinate-walk","Advancing a finite coordinate walk preserves its start and decreases its remaining tail",advance_coordinate_walk);
JORDAN_LAW("walk-endpoints-range","Both endpoints of a finite walk lie in its vertex image",walk_endpoints_range);
JORDAN_LAW("coordinate-walk-endpoints","Coordinate-walk endpoints belong to the coordinate set",coordinate_walk_endpoints);
JORDAN_LAW("zero-coordinate-walk","A real-set member starts a zero-edge coordinate walk",zero_coordinate_walk);
JORDAN_LAW("append-coordinate-walk","Append the next coordinate to an increasing coordinate walk",append_coordinate_walk);
JORDAN_BINDER_LAW("zero-walk-edges","Any edge predicate holds on a zero-edge walk",2,2,zero_walk_edges);
JORDAN_BINDER_LAW("append-walk-edges","Appending one edge extends a universal edge predicate",2,2,append_walk_edges);
JORDAN_LAW("open-path-joined-rectilinear","Replace a path in an open set by a finite rectilinear walk",open_path_joined_rectilinear);
JORDAN_LAW("connected-subset-rectilinear-component","Connected subsets stay in a rectilinear reachability region",connected_subset_rectilinear_component);
JORDAN_LAW("open-connected-rectilinear-joined","Open connected plane sets admit finite rectilinear joining",open_connected_rectilinear_joined);
JORDAN_LAW("rectilinear-component-subset","Rectilinear reachability stays in its ambient set",rectilinear_component_subset);
JORDAN_LAW("rectilinear-component-self","A point belongs to its rectilinear reachability region",rectilinear_component_self);
JORDAN_LAW("rectilinear-component-open","Rectilinear reachability regions in open sets are open",rectilinear_component_open);
JORDAN_LAW("rectilinear-component-complement-open","The relative complement of a rectilinear region is open",rectilinear_component_complement_open);
JORDAN_LAW("ball-rectilinear-extension","Extend a rectilinear route through an ambient ball",ball_rectilinear_extension);
JORDAN_LAW("ball-rectilinear-joined","Two ball points admit a finite rectilinear walk",ball_rectilinear_joined);
JORDAN_LAW("rectilinear-joined-append","Extend a rectilinear joining witness by an aligned segment",rectilinear_joined_append);
JORDAN_LAW("append-walk-in","Append an aligned segment within an ambient set",append_walk_in);
JORDAN_LAW("append-walk-start","Append preserves the starting vertex",append_walk_start);
JORDAN_LAW("append-walk-trace","Append trace is the old trace union the last segment",append_walk_trace);
JORDAN_LAW("append-walk-domain","Vertex append domain",append_walk_domain);
JORDAN_LAW("append-walk-range","Vertex append range consists of complexes",append_walk_range);
JORDAN_LAW("append-walk-valid","Appending an aligned edge preserves walk validity",append_walk_valid);
JORDAN_LAW("append-walk-function","Appending a vertex preserves functionality",append_walk_function);
JORDAN_LAW("append-walk-end","Appended vertex is the new walk end",append_walk_end);
JORDAN_LAW("append-walk-old-value","Appending preserves existing vertex values",append_walk_old_value);
JORDAN_LAW("edge-walk-trace","Single-edge walk trace",edge_walk_trace);
JORDAN_LAW("rectilinear-joined-edge","Axis-aligned points are joined by a finite walk",rectilinear_joined_edge);
JORDAN_LAW("edge-walk-endpoints","Single-edge walk endpoints",edge_walk_endpoints);
JORDAN_LAW("edge-walk-valid","Aligned endpoints give a rectilinear walk",edge_walk_valid);
JORDAN_LAW("zero-walk-valid","zero walk valid",zero_walk_valid);
JORDAN_LAW("zero-walk-trace","zero walk trace",zero_walk_trace);

/* Subarcs and reversal retain simplicity, independently of the chosen grid. */
static Symbol slice_walk_simple(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),slice=require_slice_walk(s),to=require_to_nat(s),add=require_integer_add(s),succ=require_successor(s);
  const DefinitionExpr *a=U(to,P0(R(Y))),*m=U(to,P1(R(Y)));
  return E(IMP(AND(U(simple,R(X)),IN(A(add,a,m),U(succ,WC(R(X))))),U(simple,A(slice,R(X),R(Y)))));
}
static Symbol reverse_walk_simple(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),reverse=require_reverse_walk(s);
  return E(IMP(U(simple,R(X)),U(simple,U(reverse,R(X)))));
}
JORDAN_LAW("slice-walk-simple","An in-bounds slice of a vertex-simple walk is vertex-simple",slice_walk_simple);
JORDAN_LAW("reverse-walk-simple","Reversal preserves vertex simplicity",reverse_walk_simple);
static Symbol append_walk_simple(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),append=require_append_walk(s),aligned=require_axis_aligned(s),end=require_walk_end(s),to=require_to_cpx(s),range=require_function_image(s);
  return E(IMP(AND(U(simple,R(X)),AND(A(aligned,U(end,R(X)),R(Y)),NOT(IN(U(to,R(Y)),U(range,R(X)))))),U(simple,A(append,R(X),R(Y)))));
}
JORDAN_LAW("append-walk-simple","Appending a fresh normalized vertex preserves simplicity",append_walk_simple);
static Symbol concat_walk_simple(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),concat=require_concat_walk(s),trace=require_walk_trace(s),end=require_walk_end(s),start=require_walk_start(s),inter=require_intersection(s),single=definition_symbol(s,"set.Singleton");
  const DefinitionExpr *join=U(end,R(X)),*only=SUBSET(A(inter,U(trace,R(X)),U(trace,R(Y))),U(single,join));
  return E(IMP(AND(AND(U(simple,R(X)),U(simple,R(Y))),AND(EQ(join,U(start,R(Y))),only)),U(simple,A(concat,R(X),R(Y)))));
}
JORDAN_LAW("concat-walk-simple","Simple walks meeting only at their matching join concatenate simply",concat_walk_simple);
/* Strict prefixes of two arcs forming a cycle have no repeated vertices. */
static Symbol concat_cycle_prefix_simple(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),concat=require_concat_walk(s),slice=require_slice_walk(s),trace=require_walk_trace(s),end=require_walk_end(s),start=require_walk_start(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair"),add=require_integer_add(s);
  const DefinitionExpr *a=V0,*b=V1,*n=WC(a),*m=WC(b),*ends=A(upair,U(start,a),U(end,a));
  const DefinitionExpr *only=SUBSET(A(inter,U(trace,a),U(trace,b)),ends);
  const DefinitionExpr *joins=AND(EQ(U(end,a),U(start,b)),EQ(U(end,b),U(start,a)));
  const DefinitionExpr *given=AND(AND(U(simple,a),U(simple,b)),AND(joins,AND(only,IN(R(Y),A(add,n,m)))));
  return E(IMP(given,U(simple,A(slice,A(concat,a,b),PAIR(ZERO,R(Y))))));
}
JORDAN_LAW("concat-cycle-prefix-simple","Every strict prefix of a two-arc cycle has distinct vertices",concat_cycle_prefix_simple);
static Symbol walk_trace_congruence(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),succ=require_successor(s),apply=require_graph_apply(s),trace=require_walk_trace(s);
  const DefinitionExpr *f=P0(R(Y)),*g=P1(R(Y));
  const DefinitionExpr *same=AI(IN(B,L(U(succ,R(X)))),EQ(A(apply,L(f),B),A(apply,L(g),B)));
  return E(IMP(AND(U(nat,R(X)),same),EQ(U(trace,WP(R(X),f)),U(trace,WP(R(X),g)))));
}
JORDAN_LAW("walk-trace-congruence","Equal finite vertex lists give equal traces without graph-domain equality",walk_trace_congruence);
/* Reindexing at zero does not alter the finite geometric trace. The source
 * graph need not have precisely the restricted domain. */
static Symbol slice_zero_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),slice=require_slice_walk(s),trace=require_walk_trace(s);
  return E(IMP(U(nat,R(Y)),EQ(U(trace,A(slice,R(X),PAIR(ZERO,R(Y)))),U(trace,WP(R(Y),R(X))))));
}
JORDAN_LAW("slice-zero-trace","A zero-origin slice has the exact trace of the original finite vertex prefix",slice_zero_trace);
/* X is a closed walk, Y=(grid,k). Remove its repeated last vertex; the final
 * ordinary edge becomes the polygon's closing edge, preserving the trace. */
static Symbol grid_cycle_cut(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),slice=require_slice_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),nat=require_natural(s),next=require_natural_successor(s),start=require_walk_start(s),end=require_walk_end(s),polygon=require_grid_polygon(s),trace=require_walk_trace(s),boundary=require_polygon_trace(s);
  const DefinitionExpr *grid=P0(R(Y)),*k=P1(R(Y)),*prefix=A(slice,R(X),PAIR(ZERO,k));
  const DefinitionExpr *count=AND(U(nat,k),AND(IN(ONE,k),EQ(WC(R(X)),U(next,k))));
  const DefinitionExpr *given=AND(count,AND(A(edges,R(X),A(edge,B,L(grid))),AND(EQ(U(end,R(X)),U(start,R(X))),U(simple,prefix))));
  return E(IMP(given,AND(A(polygon,prefix,grid),EQ(U(boundary,prefix),U(trace,R(X))))));
}
JORDAN_LAW("grid-cycle-cut","Deleting the final duplicate of a simple grid cycle produces a grid polygon with exactly the same trace",grid_cycle_cut);
static Symbol two_arcs_grid_polygon_build(DefinitionState *s,bool exactEdges) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),start=require_walk_start(s),end=require_walk_end(s),trace=require_walk_trace(s),inter=require_intersection(s),upair=definition_symbol(s,"set.Upair"),join=definition_symbol(s,"set.Union2"),nat=require_natural(s),next=require_natural_successor(s),add=require_integer_add(s),concat=require_concat_walk(s),slice=require_slice_walk(s),polygon=require_grid_polygon(s),boundary=require_polygon_trace(s);
  const DefinitionExpr *a=V0,*b=V1,*n=WC(a),*m=WC(b),*count=A(add,n,m);
  const DefinitionExpr *both=AND(U(simple,a),U(simple,b)),*edgeBody=A(edge,B,L(R(Y))),*onGrid=AND(A(edges,a,edgeBody),A(edges,b,edgeBody));
  const DefinitionExpr *joins=AND(EQ(U(end,a),U(start,b)),EQ(U(end,b),U(start,a)));
  const DefinitionExpr *only=SUBSET(A(inter,U(trace,a),U(trace,b)),A(upair,U(start,a),U(end,a)));
  const DefinitionExpr *given=AND(both,AND(onGrid,AND(joins,AND(only,AND(IN(ONE,n),NOT(EQ(m,ZERO)))))));
  const DefinitionExpr *p=A(slice,L(A(concat,a,b)),PAIR(ZERO,B)),*unionTrace=A(join,U(trace,a),U(trace,b));
  const DefinitionExpr *traceEq=EQ(U(boundary,p),L(unionTrace));
  if(exactEdges) {
    Symbol pe=require_polygon_edge_set(s),we=require_walk_edge_set(s);
    return E(IMP(given,EX(AND(U(nat,B),AND(EQ(L(count),U(next,B)),AND(A(polygon,p,L(R(Y))),AND(traceEq,EQ(U(pe,p),L(A(join,U(we,a),U(we,b)))))))))));
  }
  return E(IMP(given,EX(AND(U(nat,B),AND(EQ(L(count),U(next,B)),AND(A(polygon,p,L(R(Y))),traceEq))))));
}
static Symbol two_arcs_grid_polygon(DefinitionState *s) {return two_arcs_grid_polygon_build(s,false);}
static Symbol two_arcs_grid_polygon_edges(DefinitionState *s) {return two_arcs_grid_polygon_build(s,true);}
JORDAN_LAW("two-arcs-grid-polygon-edges","Two simple grid arcs form a polygon with exactly their union of geometric edges",two_arcs_grid_polygon_edges);
JORDAN_LAW("two-arcs-grid-polygon","Two simple grid arcs meeting only at their common endpoints form an explicit polygon with their union trace",two_arcs_grid_polygon);

static Symbol reverse_walk_edge_set(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),we=require_walk_edge_set(s),reverse=require_reverse_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s);
  const DefinitionExpr *given=AND(U(valid,R(X)),AND(NOT(EQ(WC(R(X)),ZERO)),A(edges,R(X),A(edge,B,L(R(Y))))));
  return E(IMP(given,EQ(U(we,U(reverse,R(X))),U(we,R(X)))));
}
JORDAN_LAW("reverse-walk-edge-set","Reversal preserves the geometric edge family of a nonzero grid walk",reverse_walk_edge_set);
static Symbol nontrivial_grid_walk_endpoints(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),vertex=require_grid_vertex(s),start=require_walk_start(s),end=require_walk_end(s);
  return E(IMP(AND(U(valid,R(X)),AND(NOT(EQ(WC(R(X)),ZERO)),A(edges,R(X),A(edge,B,L(R(Y)))))),AND(A(vertex,U(start,R(X)),R(Y)),A(vertex,U(end,R(X)),R(Y)))));
}
static Symbol simple_walk_endpoints_distinct(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),start=require_walk_start(s),end=require_walk_end(s);
  return E(IMP(AND(U(simple,R(X)),NOT(EQ(WC(R(X)),ZERO))),NOT(EQ(U(start,R(X)),U(end,R(X))))));
}
JORDAN_LAW("nontrivial-grid-walk-endpoints","Both endpoints of a nonzero grid walk are grid vertices",nontrivial_grid_walk_endpoints);
JORDAN_LAW("simple-walk-endpoints-distinct","A nonzero vertex-simple walk has distinct endpoints",simple_walk_endpoints_distinct);
static Symbol append_walk_vertex_image(DefinitionState *s) {
  Operations o=operations(s);Symbol append=require_append_walk(s),range=require_function_image(s),to=require_to_cpx(s),un=definition_symbol(s,"set.Union2"),single=definition_symbol(s,"set.Singleton");
  return E(IMP(U(require_rectilinear_walk(s),R(X)),EQ(U(range,(R(append))),A(un,U(range,R(X)),U(single,U(to,R(Y)))))));
}
static Symbol zero_walk_simple(DefinitionState *s) {
  return E(U(require_vertex_simple_walk(s),U(require_zero_walk(s),R(X))));
}
static Symbol zero_walk_vertex_image(DefinitionState *s) {
  Operations o=operations(s);Symbol zero=require_zero_walk(s),range=require_function_image(s),to=require_to_cpx(s),single=definition_symbol(s,"set.Singleton");
  return E(EQ(U(range,(U(zero,R(X)))),U(single,U(to,R(X)))));
}
JORDAN_LAW("append-walk-vertex-image","Append adds exactly the normalized new vertex to the vertex image",append_walk_vertex_image);
JORDAN_LAW("zero-walk-simple","A zero-edge walk is vertex-simple",zero_walk_simple);
JORDAN_LAW("zero-walk-vertex-image","The zero-edge walk vertex image is its singleton start",zero_walk_vertex_image);

/* The geometric trace of a simple grid prefix cannot contain a later vertex.
 * X=(w,G), Y=(prefix length,vertex index). */
static Symbol simple_grid_prefix_vertex(DefinitionState *s) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),vertex=require_grid_vertex(s),apply=require_graph_apply(s),trace=require_walk_trace(s),succ=require_successor(s);
  const DefinitionExpr *w=V0,*grid=V1,*j=P0(R(Y)),*k=P1(R(Y)),*n=WC(w),*f=(w),*p=A(apply,f,k),*domain=U(succ,n);
  const DefinitionExpr *given=AND(U(simple,w),AND(A(edges,w,A(edge,B,L(grid))),AND(AND(IN(j,domain),IN(k,domain)),A(vertex,p,grid))));
  return E(IMP(given,IMP(IN(p,U(trace,WP(j,f))),IN(k,U(succ,j)))));
}
JORDAN_LAW("simple-grid-prefix-vertex","A simple grid prefix contains none of the later vertices of its source walk",simple_grid_prefix_vertex);

/* Trace interfaces do not require the graph to have an exact finite domain. */
static Symbol prefix_trace_monotone(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),trace=require_walk_trace(s);
  const DefinitionExpr *a=P0(R(Y)),*b=P1(R(Y));
  return E(IMP(AND(AND(U(nat,a),U(nat,b)),SUBSET(a,b)),SUBSET(U(trace,WP(a,R(X))),U(trace,WP(b,R(X))))));
}
JORDAN_LAW("prefix-trace-monotone","Increasing a natural prefix length only enlarges its trace",prefix_trace_monotone);

static Symbol slice_walk_trace_formula(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),slice=require_slice_walk(s),trace=require_walk_trace(s),apply=require_graph_apply(s),add=require_integer_add(s),next=require_natural_successor(s),axis=require_axis_trace(s),single=definition_symbol(s,"set.Singleton"),join=definition_symbol(s,"set.Union2"),iu=definition_symbol(s,"set.Iunion");
  const DefinitionExpr *a=P0(R(Y)),*m=P1(R(Y)),*f=R(X),*i=A(add,L(a),B),*edge=A(axis,A(apply,L(f),i),A(apply,L(f),U(next,i)));
  return E(IMP(AND(U(nat,a),U(nat,m)),EQ(U(trace,A(slice,R(X),R(Y))),A(join,U(single,A(apply,f,a)),A(iu,m,edge)))));
}
JORDAN_LAW("slice-walk-trace-formula","A natural slice consists of its first vertex and the translated original edge interval",slice_walk_trace_formula);

static Symbol simple_grid_prefix_slice_intersection(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),vertex=require_grid_vertex(s),end=require_walk_end(s),slice=require_slice_walk(s),trace=require_walk_trace(s),apply=require_graph_apply(s),add=require_integer_add(s),succ=require_successor(s),single=definition_symbol(s,"set.Singleton"),inter=require_intersection(s);
  const DefinitionExpr *w=V0,*grid=V1,*j=P0(R(Y)),*am=P1(R(Y)),*a=P0(am),*m=P1(am),*f=(w);
  const DefinitionExpr *shape=AND(U(simple,w),AND(A(edges,w,A(edge,B,L(grid))),A(vertex,U(end,w),grid)));
  const DefinitionExpr *bounds=AND(AND(U(nat,a),U(nat,m)),AND(IN(j,U(succ,a)),IN(A(add,a,m),U(succ,WC(w)))));
  return E(IMP(AND(shape,bounds),SUBSET(A(inter,U(trace,WP(j,f)),U(trace,A(slice,w,am))),A(inter,U(single,A(apply,f,j)),U(single,A(apply,f,a))))));
}
JORDAN_LAW("simple-grid-prefix-slice-intersection","An ordered prefix and slice can meet only at their common indexed endpoint",simple_grid_prefix_slice_intersection);

static Symbol walk_prefix_vertex(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),trace=require_walk_trace(s),succ=require_successor(s),apply=require_graph_apply(s);
  const DefinitionExpr *j=P0(R(Y)),*k=P1(R(Y));
  return E(IMP(AND(U(valid,R(X)),AND(IN(j,U(succ,WC(R(X)))),IN(k,U(succ,j)))),IN(A(apply,R(X),k),U(trace,WP(j,R(X))))));
}
JORDAN_LAW("walk-prefix-vertex","Every indexed vertex of an in-bounds prefix belongs to its trace",walk_prefix_vertex);
static Symbol slice_walk_prefix_containment(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),nat=require_natural(s),trace=require_walk_trace(s),slice=require_slice_walk(s),add=require_integer_add(s),succ=require_successor(s);
  const DefinitionExpr *a=P0(R(Y)),*m=P1(R(Y)),*total=A(add,a,m);
  return E(IMP(AND(U(valid,R(X)),AND(AND(U(nat,a),U(nat,m)),IN(total,U(succ,WC(R(X)))))),SUBSET(U(trace,A(slice,R(X),R(Y))),U(trace,WP(total,R(X))))));
}
JORDAN_LAW("slice-walk-prefix-containment","A natural slice is contained in the prefix ending at its upper index",slice_walk_prefix_containment);

static Symbol simple_grid_slice_vertex(DefinitionState *s) {
  Operations o=operations(s);Symbol nat=require_natural(s),simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),vertex=require_grid_vertex(s),end=require_walk_end(s),slice=require_slice_walk(s),trace=require_walk_trace(s),apply=require_graph_apply(s),add=require_integer_add(s),succ=require_successor(s);
  const DefinitionExpr *w=V0,*grid=V1,*am=P0(R(Y)),*k=P1(R(Y)),*a=P0(am),*m=P1(am),*total=A(add,a,m),*domain=U(succ,WC(w));
  const DefinitionExpr *shape=AND(U(simple,w),AND(A(edges,w,A(edge,B,L(grid))),A(vertex,U(end,w),grid)));
  const DefinitionExpr *bounds=AND(AND(U(nat,a),U(nat,m)),AND(IN(total,domain),IN(k,domain)));
  return E(IMP(AND(shape,bounds),IMP(IN(A(apply,(w),k),U(trace,A(slice,w,am))),AND(SUBSET(a,k),IN(k,U(succ,total))))));
}
JORDAN_LAW("simple-grid-slice-vertex","A source grid vertex on a simple slice has its index in the closed slice interval",simple_grid_slice_vertex);

static Symbol one_edge_grid_walk(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_rectilinear_walk(s),simple=require_vertex_simple_walk(s),edges=require_walk_edges(s),edge=require_grid_edge(s),start=require_walk_start(s),end=require_walk_end(s);
  const DefinitionExpr *given=AND(U(valid,R(X)),AND(EQ(WC(R(X)),ONE),A(edge,PAIR(U(start,R(X)),U(end,R(X))),R(Y))));
  return E(IMP(given,AND(U(simple,R(X)),A(edges,R(X),A(edge,B,L(R(Y)))))));
}
JORDAN_LAW("one-edge-grid-walk","A valid one-edge walk with grid endpoints is simple and preserves its grid edge",one_edge_grid_walk);

/* The finite segment splicing interface used by two-vertex connectivity.
 * The input walks may overlap arbitrarily. Loop erasure retains their common
 * edge predicate, so grid membership and avoidance need not be re-proved. */
static Symbol walk_simple_splice(DefinitionState *s) {
  Operations o=operations(s);
  Symbol valid=require_rectilinear_walk(s),simple=require_vertex_simple_walk(s),inside=require_walk_in(s),trace=require_walk_trace(s),start=require_walk_start(s),end=require_walk_end(s),edges=require_walk_edges(s),join=definition_symbol(s,"set.Union2"),keep=require_ctx_keep(s),comp=definition_symbol(s,"context.Comp"),tail=definition_symbol(s,"context.Tail");
  const DefinitionExpr *given=AND(AND(U(valid,V0),U(valid,V1)),AND(EQ(U(end,V0),U(start,V1)),AND(A(edges,V0,R(Y)),A(edges,V1,R(Y)))));
  const DefinitionExpr *ambient=A(join,U(trace,V0),U(trace,V1));
  const DefinitionExpr *ends=AND(EQ(U(start,B),L(U(start,V0))),EQ(U(end,B),L(U(end,V1))));
  const DefinitionExpr *predicate=A(comp,R(Y),U(keep,R(tail)));
  return E(IMP(given,EA(A(inside,B,L(ambient)),AND(ends,AND(A(edges,B,predicate),U(simple,B))))));
}
JORDAN_BINDER_LAW("walk-simple-splice","Splice two walks and remove loops while retaining endpoints, trace containment and edge predicates",2,2,walk_simple_splice);
