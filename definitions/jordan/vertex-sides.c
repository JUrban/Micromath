#include "internal.h"

/* Cells are ordered SW, SE, NE, NW. Radial sides are S, E, N, W.
 * X packs the two consecutive-coordinate triples; Y packs (grid, polygon).
 * Omission of the other two sides identifies the component pair beside the
 * selected sides. Neither selected side is assumed to be present. */
static Symbol grid_vertex_sides(DefinitionState *s,unsigned first,unsigned second) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),polygon=require_grid_polygon(s),omit=require_polygon_omits_edge(s),pair=require_complex_pair(s),point=require_grid_cell_point(s),component=require_path_component(s),comp=require_plane_complement(s),trace=require_polygon_trace(s),upair=definition_symbol(s,"set.Upair");
  const DefinitionExpr *a=P0(V0),*b=P0(P1(V0)),*c=P1(P1(V0)),*d=P0(V1),*e=P0(P1(V1)),*f=P1(P1(V1));
  const DefinitionExpr *h[]={PAIR(a,b),PAIR(b,c)},*v[]={PAIR(d,e),PAIR(e,f)},*grid=P0(R(Y)),*w=P1(R(Y)),*center=A(pair,b,e);
  const DefinitionExpr *radial[]={PAIR(A(pair,b,d),center),PAIR(center,A(pair,c,e)),PAIR(center,A(pair,b,f)),PAIR(A(pair,a,e),center)};
  const DefinitionExpr *cells[]={PAIR(h[0],v[0]),PAIR(h[1],v[0]),PAIR(h[1],v[1]),PAIR(h[0],v[1])},*outside=U(comp,U(trace,w));
  const DefinitionExpr *labels[]={A(component,U(point,cells[0]),outside),A(component,U(point,cells[1]),outside),A(component,U(point,cells[2]),outside),A(component,U(point,cells[3]),outside)};
  unsigned omitted[2],count=0;for(unsigned i=0;i<4;++i)if(i!=first && i!=second)omitted[count++]=i;
  const DefinitionExpr *coordinates=AND(AND(A(next,h[0],P0(grid)),A(next,h[1],P0(grid))),AND(A(next,v[0],P1(grid)),A(next,v[1],P1(grid))));
  const DefinitionExpr *missing=AND(A(omit,w,radial[omitted[0]]),A(omit,w,radial[omitted[1]]));
  return E(IMP(AND(coordinates,AND(A(polygon,w,grid),missing)),EQ(A(upair,labels[first],labels[(first+1)%4]),A(upair,labels[second],labels[(second+1)%4]))));
}
static Symbol grid_vertex_south_north_components(DefinitionState *s){return grid_vertex_sides(s,0,2);}
static Symbol grid_vertex_east_west_components(DefinitionState *s){return grid_vertex_sides(s,1,3);}
static Symbol grid_vertex_south_east_components(DefinitionState *s){return grid_vertex_sides(s,0,1);}
static Symbol grid_vertex_east_north_components(DefinitionState *s){return grid_vertex_sides(s,1,2);}
static Symbol grid_vertex_north_west_components(DefinitionState *s){return grid_vertex_sides(s,2,3);}
static Symbol grid_vertex_west_south_components(DefinitionState *s){return grid_vertex_sides(s,3,0);}
JORDAN_LAW("grid-vertex-south-north-components","Straight vertical boundary transport preserves its neighboring component pair",grid_vertex_south_north_components);
JORDAN_LAW("grid-vertex-east-west-components","Straight horizontal boundary transport preserves its neighboring component pair",grid_vertex_east_west_components);
JORDAN_LAW("grid-vertex-south-east-components","A south-east boundary turn preserves its neighboring component pair",grid_vertex_south_east_components);
JORDAN_LAW("grid-vertex-east-north-components","An east-north boundary turn preserves its neighboring component pair",grid_vertex_east_north_components);
JORDAN_LAW("grid-vertex-north-west-components","A north-west boundary turn preserves its neighboring component pair",grid_vertex_north_west_components);
JORDAN_LAW("grid-vertex-west-south-components","A west-south boundary turn preserves its neighboring component pair",grid_vertex_west_south_components);

/* Two polygons with the same two occupied radial sides induce the same
 * partition of the four open sectors. Separation is explicit here; the
 * framed boundary-components theorem supplies it in the crossing consumer.
 * X is the coordinate star, Y=(grid,(first polygon,second polygon)). */
static Symbol grid_vertex_sector_transfer(DefinitionState *s,unsigned first,unsigned second) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),polygon=require_grid_polygon(s),omit=require_polygon_omits_edge(s),pair=require_complex_pair(s),point=require_grid_cell_point(s),component=require_path_component(s),comp=require_plane_complement(s),trace=require_polygon_trace(s);
  const DefinitionExpr *a=P0(V0),*b=P0(P1(V0)),*c=P1(P1(V0)),*d=P0(V1),*e=P0(P1(V1)),*f=P1(P1(V1)),*grid=P0(R(Y)),*walks[]={P0(P1(R(Y))),P1(P1(R(Y)))},*center=A(pair,b,e);
  const DefinitionExpr *h[]={PAIR(a,b),PAIR(b,c)},*v[]={PAIR(d,e),PAIR(e,f)},*cells[]={PAIR(h[0],v[0]),PAIR(h[1],v[0]),PAIR(h[1],v[1]),PAIR(h[0],v[1])};
  const DefinitionExpr *radial[]={PAIR(A(pair,b,d),center),PAIR(center,A(pair,c,e)),PAIR(center,A(pair,b,f)),PAIR(A(pair,a,e),center)};
  Symbol labels[2][4],conditions[2];unsigned missing[2],count=0;
  for(unsigned i=0;i<4;++i)if(i!=first && i!=second)missing[count++]=i;
  for(unsigned p=0;p<2;++p){
    for(unsigned i=0;i<4;++i)labels[p][i]=E(A(component,U(point,cells[i]),U(comp,U(trace,walks[p]))));
    conditions[p]=E(AND(A(polygon,walks[p],grid),AND(AND(A(omit,walks[p],radial[missing[0]]),A(omit,walks[p],radial[missing[1]])),NOT(EQ(R(labels[p][first]),R(labels[p][(first+1)%4]))))));
  }
  Symbol result=0;
  for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j){
    Symbol equal=E(EQ(EQ(R(labels[0][i]),R(labels[0][j])),EQ(R(labels[1][i]),R(labels[1][j]))));
    result=result?E(AND(R(result),R(equal))):equal;
  }
  const DefinitionExpr *coords=AND(AND(A(next,h[0],P0(grid)),A(next,h[1],P0(grid))),AND(A(next,v[0],P1(grid)),A(next,v[1],P1(grid))));
  return E(IMP(AND(coords,AND(R(conditions[0]),R(conditions[1]))),R(result)));
}
static Symbol grid_vertex_south_north_transfer(DefinitionState *s){return grid_vertex_sector_transfer(s,0,2);}
static Symbol grid_vertex_east_west_transfer(DefinitionState *s){return grid_vertex_sector_transfer(s,1,3);}
static Symbol grid_vertex_south_east_transfer(DefinitionState *s){return grid_vertex_sector_transfer(s,0,1);}
static Symbol grid_vertex_east_north_transfer(DefinitionState *s){return grid_vertex_sector_transfer(s,1,2);}
static Symbol grid_vertex_north_west_transfer(DefinitionState *s){return grid_vertex_sector_transfer(s,2,3);}
static Symbol grid_vertex_west_south_transfer(DefinitionState *s){return grid_vertex_sector_transfer(s,3,0);}
JORDAN_LAW("grid-vertex-south-north-transfer","Two locally coincident separating polygon boundaries induce the same partition of the four sectors",grid_vertex_south_north_transfer);
JORDAN_LAW("grid-vertex-east-west-transfer","Two locally coincident separating polygon boundaries induce the same partition of the four sectors",grid_vertex_east_west_transfer);
JORDAN_LAW("grid-vertex-south-east-transfer","Two locally coincident separating polygon boundaries induce the same partition of the four sectors",grid_vertex_south_east_transfer);
JORDAN_LAW("grid-vertex-east-north-transfer","Two locally coincident separating polygon boundaries induce the same partition of the four sectors",grid_vertex_east_north_transfer);
JORDAN_LAW("grid-vertex-north-west-transfer","Two locally coincident separating polygon boundaries induce the same partition of the four sectors",grid_vertex_north_west_transfer);
JORDAN_LAW("grid-vertex-west-south-transfer","Two locally coincident separating polygon boundaries induce the same partition of the four sectors",grid_vertex_west_south_transfer);

static Symbol next_coordinate_lower_bound(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),lt=require_real_less(s),le=require_real_le(s);
  const DefinitionExpr *set=P0(R(Y)),*x=P1(R(Y));
  return E(IMP(AND(A(next,R(X),set),AND(IN(x,set),A(lt,x,V1))),A(le,x,V0)));
}
static Symbol previous_coordinate_unique(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s);
  const DefinitionExpr *b=V0,*a=P0(V1),*c=P1(V1);
  return E(IMP(AND(A(next,PAIR(a,b),R(Y)),A(next,PAIR(c,b),R(Y))),EQ(a,c)));
}
static Symbol grid_neighbor_two_sided(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),neighbor=require_grid_neighbor(s);
  const DefinitionExpr *a=V0,*b=P0(V1),*c=P1(V1),*set=P0(R(Y)),*d=P1(R(Y));
  return E(IMP(AND(AND(A(next,PAIR(a,b),set),A(next,PAIR(b,c),set)),A(neighbor,PAIR(b,d),set)),OR(EQ(d,a),EQ(d,c))));
}
JORDAN_LAW("next-coordinate-lower-bound","A grid coordinate below the upper endpoint is at most its predecessor",next_coordinate_lower_bound);
JORDAN_LAW("previous-coordinate-unique","The previous coordinate at a fixed upper endpoint is unique",previous_coordinate_unique);
JORDAN_LAW("grid-neighbor-two-sided","A coordinate with two consecutive neighbors has no other grid neighbors",grid_neighbor_two_sided);

/* Under a full local coordinate star, these are all possible adjacent points.
 * Group vertical and horizontal alternatives to match the grid-edge interface. */
static Symbol grid_vertex_neighbors(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),edge=require_grid_edge(s),pair=require_complex_pair(s);
  const DefinitionExpr *a=P0(V0),*b=P0(P1(V0)),*c=P1(P1(V0)),*d=P0(V1),*e=P0(P1(V1)),*f=P1(P1(V1)),*grid=P0(R(Y)),*p=P1(R(Y));
  const DefinitionExpr *coordinates=AND(AND(A(next,PAIR(a,b),P0(grid)),A(next,PAIR(b,c),P0(grid))),AND(A(next,PAIR(d,e),P1(grid)),A(next,PAIR(e,f),P1(grid))));
  return E(IMP(AND(coordinates,A(edge,PAIR(A(pair,b,e),p),grid)),OR(OR(EQ(p,A(pair,b,d)),EQ(p,A(pair,b,f))),OR(EQ(p,A(pair,a,e)),EQ(p,A(pair,c,e))))));
}
JORDAN_LAW("grid-vertex-neighbors","Every grid edge from a vertex follows one of its four radial sides",grid_vertex_neighbors);

static Symbol next_coordinate_interior_overlap(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),interval=require_real_interval(s),lt=require_real_less(s);
  const DefinitionExpr *a=P0(V0),*b=P1(V0),*c=P0(V1),*d=P1(V1),*set=P0(R(Y)),*t=P1(R(Y));
  const DefinitionExpr *given=AND(AND(A(next,V0,set),A(next,V1,set)),AND(AND(A(lt,a,t),A(lt,t,b)),IN(t,A(interval,c,d))));
  return E(IMP(given,EQ(PAIR(a,b),PAIR(c,d))));
}
static Symbol next_coordinate_at_grid_point(DefinitionState *s) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),interval=require_real_interval(s);
  const DefinitionExpr *a=V0,*b=P0(V1),*c=P1(V1),*set=P0(R(Y)),*other=P1(R(Y)),*u=P0(other),*v=P1(other),*left=PAIR(a,b),*right=PAIR(b,c);
  const DefinitionExpr *given=AND(AND(A(next,left,set),A(next,right,set)),AND(A(next,other,set),IN(b,A(interval,u,v))));
  return E(IMP(given,OR(EQ(PAIR(u,v),left),EQ(PAIR(u,v),right))));
}
JORDAN_LAW("next-coordinate-interior-overlap","Consecutive spans sharing an interior point have the same endpoints",next_coordinate_interior_overlap);
JORDAN_LAW("next-coordinate-at-grid-point","A consecutive span through a grid coordinate is one of its two adjacent spans",next_coordinate_at_grid_point);

/* X=(normal triple,(tangent span,interior coordinate)), Y=(grid,cell).
 * Classify the canonical cell record, without assuming arbitrary pair eta. */
static Symbol edge_cell_classification(DefinitionState *s,bool vertical) {
  Operations o=operations(s);Symbol next=require_next_coordinate(s),cell=require_grid_cell(s),closed=require_closed_rectangle(s),pair=require_complex_pair(s),record=require_grid_cell_record(s),real=require_real(s),lt=require_real_less(s);
  const DefinitionExpr *triple=V0,*span=P0(V1),*t=P1(V1),*a=P0(triple),*b=P0(P1(triple)),*c=P1(P1(triple)),*d=P0(span),*e=P1(span),*grid=P0(R(Y)),*other=P1(R(Y));
  const DefinitionExpr *normal=vertical?P0(grid):P1(grid),*tangent=vertical?P1(grid):P0(grid),*left=PAIR(a,b),*right=PAIR(b,c),*spanPair=PAIR(d,e);
  const DefinitionExpr *coords=AND(AND(A(next,left,normal),A(next,right,normal)),A(next,span,tangent));
  const DefinitionExpr *given=AND(coords,AND(AND(U(real,t),AND(A(lt,d,t),A(lt,t,e))),A(cell,other,grid)));
  const DefinitionExpr *point=A(pair,vertical?b:t,vertical?t:b),*first=PAIR(vertical?left:spanPair,vertical?spanPair:left),*second=PAIR(vertical?right:spanPair,vertical?spanPair:right);
  return E(IMP(given,EQ(IN(point,A(closed,P0(other),P1(other))),OR(EQ(U(record,other),first),EQ(U(record,other),second)))));
}
static Symbol vertical_edge_cell_classification(DefinitionState *s){return edge_cell_classification(s,true);}
static Symbol horizontal_edge_cell_classification(DefinitionState *s){return edge_cell_classification(s,false);}
JORDAN_LAW("vertical-edge-cell-classification","Exactly the two flanking cell records contain an interior point of a vertical grid edge",vertical_edge_cell_classification);
JORDAN_LAW("horizontal-edge-cell-classification","Exactly the two flanking cell records contain an interior point of a horizontal grid edge",horizontal_edge_cell_classification);
