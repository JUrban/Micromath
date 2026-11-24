#include "internal.h"
#include "crosscuts.h"
#include "edge-sets.h"

/* Core theta comparison. X=(C0,(C1,C2));
 * Y=(G,((P,z),((A,(B,C)),(i,j)))). The three cycles have edge families
 * A+B, A+C, B+C. P is a crosscut of C0 on z's side; C1,C2 lie in C0+P.
 * Two edge midpoints of C0 on z's sides of C1,C2 force a contradiction.
 * All containments and side facts are explicit hypotheses to be discharged
 * by the three-path/K3,3 adapter, never inferred from the drawing. */
static Symbol three_cycle_crosscut_obstruction(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),edges=require_polygon_edge_set(s),trace=require_polygon_trace(s),walk=require_walk_trace(s),interior=require_walk_interior(s),cut=require_grid_crosscut(s),comp=require_plane_complement(s),component=require_path_component(s),edge=require_polygon_edge(s),mid=require_edge_midpoint(s),succ=require_successor(s),finite=require_finite(s),join=definition_symbol(s,"set.Union2"),apart=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *w[]={V0,P0(V1),P1(V1)},*grid=P0(R(Y)),*data=P1(R(Y)),*p=P0(P0(data)),*z=P1(P0(data)),*rest=P1(data),*families=P0(rest),*ids=P1(rest),*a[]={P0(families),P0(P1(families)),P1(P1(families))};
  const DefinitionExpr *polys=AND(A(polygon,w[0],grid),AND(A(polygon,w[1],grid),A(polygon,w[2],grid)));
  const DefinitionExpr *fin=AND(U(finite,a[0]),AND(U(finite,a[1]),U(finite,a[2]))),*disjoint=AND(A(apart,a[0],a[1]),AND(A(apart,a[0],a[2]),A(apart,a[1],a[2])));
  const DefinitionExpr *equal=AND(EQ(U(edges,w[0]),A(join,a[0],a[1])),AND(EQ(U(edges,w[1]),A(join,a[0],a[2])),EQ(U(edges,w[2]),A(join,a[1],a[2]))));
  const DefinitionExpr *outside[]={U(comp,U(trace,w[0])),U(comp,U(trace,w[1])),U(comp,U(trace,w[2]))},*wall=A(join,U(trace,w[0]),U(walk,p));
  const DefinitionExpr *covers=AND(SUBSET(U(trace,w[1]),wall),SUBSET(U(trace,w[2]),wall));
  const DefinitionExpr *domain=U(succ,WC(w[0])),*indices=AND(IN(P0(ids),domain),IN(P1(ids),domain));
  const DefinitionExpr *hits=AND(IN(U(mid,A(edge,w[0],P0(ids))),A(component,z,outside[1])),IN(U(mid,A(edge,w[0],P1(ids))),A(component,z,outside[2])));
  const DefinitionExpr *given=AND(polys,AND(AND(fin,disjoint),AND(equal,AND(A(cut,p,PAIR(w[0],grid)),AND(SUBSET(U(interior,p),A(component,z,outside[0])),AND(covers,AND(IN(z,outside[0]),AND(indices,hits))))))));
  return E(IMP(given,ZERO));
}
JORDAN_LAW("three-cycle-crosscut-obstruction","Three pairwise-union cycles cannot satisfy the theta side assignments of an additional disjoint connection",three_cycle_crosscut_obstruction);

/* X=(A,(B,C)). A runs from u to v; B and C run from v to u.
 * The three arcs meet only at u,v. The original mode requires at least two
 * edges per arm; nonempty mode permits single-edge arms. This is the
 * path-level input, not an assumption that the desired cycles already exist. */
static Symbol three_arcs_grid_polygons_build(DefinitionState *s,unsigned mode,bool nonempty) {
  Operations o=operations(s);Symbol simple=require_vertex_simple_walk(s),we=require_walk_edge_set(s),pe=require_polygon_edge_set(s),edges=require_walk_edges(s),edge=require_grid_edge(s),trace=require_walk_trace(s),start=require_walk_start(s),end=require_walk_end(s),polygon=require_grid_polygon(s),boundary=require_polygon_trace(s),meet=require_intersection(s),join=definition_symbol(s,"set.Union2"),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *grid=mode>=2?P0(R(Y)):R(Y),*w[]={V0,P0(V1),P1(V1)},*ends=A(upair,U(start,w[0]),U(end,w[0]));
  Symbol shapes[3],joins[2],only[3],payload[3];unsigned l[]={0,0,1},r[]={1,2,2};
  for(unsigned i=0;i<3;++i)shapes[i]=E(AND(U(simple,w[i]),AND(A(edges,w[i],A(edge,B,L(grid))),(nonempty?NOT(EQ(WC(w[i]),ZERO)):IN(ONE,WC(w[i]))))));
  for(unsigned i=0;i<2;++i)joins[i]=E(AND(EQ(U(end,w[0]),U(start,w[i+1])),EQ(U(end,w[i+1]),U(start,w[0]))));
  for(unsigned i=0;i<3;++i)only[i]=E(SUBSET(A(meet,U(trace,w[l[i]]),U(trace,w[r[i]])),ends));
  const DefinitionExpr *cycles[]={P0(B),P0(P1(B)),P1(P1(B))};
  for(unsigned i=0;mode<3 && i<3;++i)payload[i]=E(AND(A(polygon,cycles[i],L(grid)),AND(EQ(U(boundary,cycles[i]),L(A(join,U(trace,w[l[i]]),U(trace,w[r[i]])))),EQ(U(pe,cycles[i]),L(A(join,U(we,w[l[i]]),U(we,w[r[i]])))))));
  const DefinitionExpr *given=AND(AND(R(shapes[0]),AND(R(shapes[1]),R(shapes[2]))),AND(AND(R(joins[0]),R(joins[1])),AND(R(only[0]),AND(R(only[1]),R(only[2])))));
  if(mode) {
    Symbol finite=require_finite(s),apart=definition_symbol(s,"set.Disjoint"),cut=require_grid_crosscut(s);
    const DefinitionExpr *es[]={U(we,L(w[0])),U(we,L(w[1])),U(we,L(w[2]))};
    const DefinitionExpr *fin=AND(U(finite,es[0]),AND(U(finite,es[1]),U(finite,es[2])));
    const DefinitionExpr *disjoint=AND(A(apart,es[0],es[1]),AND(A(apart,es[0],es[2]),A(apart,es[1],es[2])));
    const DefinitionExpr *wall=A(join,U(boundary,cycles[0]),U(trace,L(w[2])));
    const DefinitionExpr *covers=AND(SUBSET(U(boundary,cycles[1]),wall),SUBSET(U(boundary,cycles[2]),wall));
    const DefinitionExpr *geometry=AND(AND(fin,disjoint),AND(A(cut,L(w[2]),PAIR(cycles[0],L(grid))),covers));
    if(mode>=2) {
      Symbol interior=require_walk_interior(s),component=require_path_component(s),comp=require_plane_complement(s);
      const DefinitionExpr *data=P1(R(Y)),*z=P0(data),*marks=mode>=3?P0(P1(data)):P1(data),*m[]={P0(marks),P0(P1(marks)),P1(P1(marks))};
      const DefinitionExpr *marked=AND(IN(m[0],U(interior,w[0])),AND(IN(m[1],U(interior,w[1])),IN(m[2],U(interior,w[2]))));
      const DefinitionExpr *outside=U(comp,A(join,U(trace,w[0]),A(join,U(trace,w[1]),U(trace,w[2]))));
      if(mode>=3) {
        Symbol connected=require_plane_connected(s),apart=definition_symbol(s,"set.Disjoint");
        const DefinitionExpr *sets=P1(P1(data)),*set[]={P0(sets),P0(P1(sets)),P1(P1(sets))};
        Symbol connections[3];
        for(unsigned i=0;i<3;++i) {
          unsigned u=i==0?1:0,v=i==2?1:2;
          connections[i]=E(AND(U(connected,set[i]),AND(AND(IN(z,set[i]),IN(m[i],set[i])),A(apart,set[i],A(join,U(trace,w[u]),U(trace,w[v]))))));
        }
        const DefinitionExpr *links=AND(R(connections[0]),AND(R(connections[1]),R(connections[2])));
        if(mode==4)return E(AND(AND(given,AND(marked,IN(z,outside))),links));
        return E(IMP(AND(AND(given,AND(marked,IN(z,outside))),links),ZERO));
      }
      Symbol side[3];for(unsigned i=0;i<3;++i)side[i]=E(IN(L(m[i]),A(component,L(z),U(comp,U(boundary,cycles[2-i])))));
      return E(IMP(AND(given,AND(marked,IN(z,outside))),EX(AND(AND(R(payload[0]),AND(R(payload[1]),R(payload[2]))),NOT(AND(R(side[0]),AND(R(side[1]),R(side[2]))))))));
    }
    return E(IMP(given,EX(AND(AND(R(payload[0]),AND(R(payload[1]),R(payload[2]))),geometry))));
  }
  return E(IMP(given,EX(AND(R(payload[0]),AND(R(payload[1]),R(payload[2]))))));
}
static Symbol three_arcs_grid_connected_obstruction(DefinitionState *s) {return three_arcs_grid_polygons_build(s,3,false);}
JORDAN_LAW("three-arcs-grid-connected-obstruction","Three disjoint connections from an external point to the three arms contradict grid theta separation",three_arcs_grid_connected_obstruction);
static Symbol three_arcs_grid_separation(DefinitionState *s) {return three_arcs_grid_polygons_build(s,2,false);}
JORDAN_LAW("three-arcs-grid-separation","One of three pairwise cycles separates an external point from the interior marked point of the remaining arc",three_arcs_grid_separation);
static Symbol three_arcs_grid_polygons(DefinitionState *s) {return three_arcs_grid_polygons_build(s,false,false);}
static Symbol three_arcs_grid_separators(DefinitionState *s) {return three_arcs_grid_polygons_build(s,true,false);}
JORDAN_LAW("three-arcs-grid-separators","Three simple endpoint-disjoint grid arcs supply the cycle, edge-family and crosscut hypotheses for theta separation",three_arcs_grid_separators);
JORDAN_LAW("three-arcs-grid-polygons","Three endpoint-disjoint simple grid arcs construct all three pairwise cycles with exact traces and edge families",three_arcs_grid_polygons);

static Symbol nonempty_three_arcs_grid_polygons(DefinitionState *s){return three_arcs_grid_polygons_build(s,0,true);}
static Symbol nonempty_three_arcs_grid_separators(DefinitionState *s){return three_arcs_grid_polygons_build(s,1,true);}
static Symbol nonempty_three_arcs_grid_separation(DefinitionState *s){return three_arcs_grid_polygons_build(s,2,true);}
static Symbol nonempty_three_arcs_grid_connected_obstruction(DefinitionState *s){return three_arcs_grid_polygons_build(s,3,true);}
JORDAN_LAW("nonempty-three-arcs-grid-connected-obstruction","Nonempty grid arms exclude three disjoint connected attachments",nonempty_three_arcs_grid_connected_obstruction);
JORDAN_LAW("nonempty-three-arcs-grid-polygons","Nonempty endpoint-disjoint grid arms construct all three pairwise cycles",nonempty_three_arcs_grid_polygons);
JORDAN_LAW("nonempty-three-arcs-grid-separators","Nonempty grid arms supply exact cycle, edge-family and crosscut data",nonempty_three_arcs_grid_separators);
JORDAN_LAW("nonempty-three-arcs-grid-separation","Theta separation for nonempty grid arms, including a single-edge arm",nonempty_three_arcs_grid_separation);

static Symbol same_polygon_side(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_polygon_trace(s),outside=require_plane_complement(s),interior=require_walk_interior(s),component=require_path_component(s),join=definition_symbol(s,"set.Union2");
  const DefinitionExpr *ambient=U(outside,U(trace,R(X))),*both=A(join,U(interior,P0(R(Y))),U(interior,P1(R(Y))));
  return E(EA(IN(B,L(ambient)),SUBSET(L(both),A(component,B,L(ambient)))));
}
GET(require_same_polygon_side,"samePolygonSideC",2,same_polygon_side)

/* Three crosscuts, with no assumption on their relative positions or traces.
 * X=w; Y=(G,(P,(Q,R))). The component bound is the pigeonhole principle. */
static Symbol three_crosscuts_share_side(DefinitionState *s) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),cut=require_grid_crosscut(s),side=require_same_polygon_side(s);
  const DefinitionExpr *grid=P0(R(Y)),*paths=P1(R(Y)),*p=P0(paths),*q=P0(P1(paths)),*r=P1(P1(paths)),*data=PAIR(R(X),grid);
  const DefinitionExpr *cuts=AND(A(cut,p,data),AND(A(cut,q,data),A(cut,r,data)));
  return E(IMP(AND(A(polygon,R(X),grid),cuts),OR(A(side,R(X),PAIR(p,q)),OR(A(side,R(X),PAIR(p,r)),A(side,R(X),PAIR(q,r))))));
}
JORDAN_LAW("three-crosscuts-share-side","Two of three proper polygon crosscuts lie in the same original complementary component",three_crosscuts_share_side);

/* A subdivision of K3,3 in cycle-and-chords form. The cycle visits six distinct
 * attachments a<b<c<d<e<f. Its opposite crosscuts join a-d, b-e, c-f.
 * X=w, Y=(G,(((a,b),((c,d),(e,f))),(P,(Q,R)))).
 * The reduction has the THREE CROSSING IMPLICATIONS as explicit hypotheses;
 * it remains an alternative conditional reduction. The final theorem instead
 * uses the explicit three-arm construction below. */
static Symbol k33_statement(DefinitionState *s,unsigned mode) {
  Operations o=operations(s);Symbol polygon=require_grid_polygon(s),cut=require_grid_crosscut(s),succ=require_successor(s),apply=require_graph_apply(s),start=require_walk_start(s),end=require_walk_end(s),trace=require_walk_trace(s),disjoint=definition_symbol(s,"set.Disjoint");
  const DefinitionExpr *grid=P0(R(Y)),*data=P1(R(Y)),*ids=P0(data),*paths=P1(data),*p[]={P0(paths),P0(P1(paths)),P1(P1(paths))};
  const DefinitionExpr *i[]={P0(P0(ids)),P1(P0(ids)),P0(P0(P1(ids))),P1(P0(P1(ids))),P0(P1(P1(ids))),P1(P1(P1(ids)))};
  const DefinitionExpr *order=AND(IN(i[0],i[1]),AND(IN(i[1],i[2]),AND(IN(i[2],i[3]),AND(IN(i[3],i[4]),AND(IN(i[4],i[5]),IN(i[5],U(succ,WC(R(X)))))))));
  Symbol cuts[3],ends[3];
  for(unsigned j=0;j<3;++j){cuts[j]=E(A(cut,p[j],PAIR(R(X),grid)));ends[j]=E(AND(EQ(U(start,p[j]),A(apply,R(X),i[j])),EQ(U(end,p[j]),A(apply,R(X),i[j+3]))));}
  const DefinitionExpr *apart=AND(A(disjoint,U(trace,p[0]),U(trace,p[1])),AND(A(disjoint,U(trace,p[0]),U(trace,p[2])),A(disjoint,U(trace,p[1]),U(trace,p[2]))));
  Symbol given=E(AND(A(polygon,R(X),grid),AND(order,AND(AND(R(cuts[0]),AND(R(cuts[1]),R(cuts[2]))),AND(AND(R(ends[0]),AND(R(ends[1]),R(ends[2]))),apart)))));
  if(mode==2) {
    Symbol slice=require_slice_walk(s),concat=require_concat_walk(s),reverse=require_reverse_walk(s),edgeWalk=require_edge_walk(s),sub=require_integer_sub(s);
    Symbol predicate=three_arcs_grid_polygons_build(s,4,false);
    const DefinitionExpr *a=A(slice,R(X),PAIR(i[0],A(sub,i[2],i[0])));
    const DefinitionExpr *b=A(concat,A(slice,R(X),PAIR(i[2],A(sub,i[3],i[2]))),U(reverse,p[0]));
    const DefinitionExpr *closing=A(edgeWalk,U(end,R(X)),U(start,R(X)));
    const DefinitionExpr *wrap=A(concat,A(slice,R(X),PAIR(i[5],A(sub,WC(R(X)),i[5]))),A(concat,closing,A(slice,R(X),PAIR(ZERO,i[0]))));
    const DefinitionExpr *c=A(concat,p[2],wrap),*arms=PAIR(a,PAIR(b,c));
    const DefinitionExpr *marks=PAIR(A(apply,R(X),i[1]),PAIR(A(apply,R(X),i[3]),A(apply,R(X),i[5])));
    const DefinitionExpr *connections=PAIR(U(trace,p[1]),PAIR(U(trace,A(slice,R(X),PAIR(i[3],A(sub,i[4],i[3])))),U(trace,A(slice,R(X),PAIR(i[4],A(sub,i[5],i[4]))))));
    const DefinitionExpr *target=PAIR(grid,PAIR(A(apply,R(X),i[4]),PAIR(marks,connections)));
    return E(IMP(R(given),A(predicate,arms,target)));
  }
  if(mode==1){
    Symbol crossing=definition_require(s,&jordan_challenge("polygon-crossing-obstruction")->recipe),rules[3];unsigned u[]={0,0,1},v[]={1,2,2};
    for(unsigned j=0;j<3;++j){unsigned a=u[j],b=v[j];rules[j]=E(A(crossing,R(X),PAIR(grid,PAIR(PAIR(PAIR(i[a],i[b]),PAIR(i[a+3],i[b+3])),PAIR(p[a],p[b])))));}
    given=E(AND(R(given),AND(R(rules[0]),AND(R(rules[1]),R(rules[2])))));
  }
  return E(IMP(R(given),ZERO));
}
static Symbol grid_k33_crossing_reduction(DefinitionState *s){return k33_statement(s,true);}
static Symbol grid_k33_obstruction(DefinitionState *s){return k33_statement(s,false);}
JORDAN_LAW("grid-k33-crossing-reduction","Explicit conditional assembly of the grid K3,3 contradiction from its three pairwise crossing implications",grid_k33_crossing_reduction);
JORDAN_LAW("grid-k33-obstruction","No grid polygon admits three pairwise disjoint proper crosscuts joining six opposite cyclic attachments",grid_k33_obstruction);

static Symbol grid_k33_three_arcs(DefinitionState *s){return k33_statement(s,2);}
JORDAN_LAW("grid-k33-three-arcs","The six-cycle and opposite chords supply the explicit three arms and three connected attachments of the theta obstruction",grid_k33_three_arcs);
