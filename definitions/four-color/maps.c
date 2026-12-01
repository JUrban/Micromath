#include "internal.h"
#include "assembly.h"

static Symbol permutation(DefinitionState *s) {
  Operations o=operations(s);Symbol inj=require_injective_function(s),
    dom=require_function_domain(s),im=require_function_image(s);
  return E(AND(U(inj,R(Y)),AND(EQ(U(dom,R(Y)),R(X)),EQ(U(im,R(Y)),R(X)))));
}
GET(require_permutation_on,"permutationOn",2,permutation)
static Symbol closed(DefinitionState *s) {
  Operations o=operations(s);Symbol at=require_graph_apply(s);
  return E(AI(IN(B,L(R(X))),IN(A(at,L(R(Y)),B),L(R(X)))));
}
GET(require_closed_under,"closedUnder",2,closed)
static Symbol orbit(DefinitionState *s) {
  Operations o=operations(s);Symbol select=require_select(s),cl=require_closed_under(s);
  /* Outer binder is the candidate point; inner binder is a closed subset. */
  return E(A(select,V0,AND(IN(L(R(Y)),L(V0)),
    AI(AND(SUBSET(B,L(L(V0))),AND(IN(L(L(R(Y))),B),A(cl,B,L(L(V1))))),
       IN(L(B),B)))));
}
GET(require_finite_orbit,"finiteOrbit",2,orbit)
static Symbol orbit_path(DefinitionState *s){
  Operations o=operations(s);Symbol normal=require_to_list(s),len=require_list_length(s),at=require_graph_apply(s),
    list=require_is_list(s),inj=require_injective_function(s),range=require_function_image(s),
    last=require_list_last_or(s),path=require_list_path(s);
  const DefinitionExpr *start=P0(R(Y)),*end=P0(P1(R(Y))),*w=P1(P1(R(Y))),*norm=U(normal,w);
  const DefinitionExpr *step=EQ(A(at,L(V1),P0(B)),P1(B));
  return E(AND(U(list,w),AND(IN(ZERO,U(len,w)),AND(U(inj,norm),AND(SUBSET(U(range,norm),V0),
    AND(EQ(A(at,norm,ZERO),start),AND(EQ(A(last,w,ZERO),end),A(path,w,step))))))));
}
GET(require_finite_orbit_path,"finiteOrbitPath",2,orbit_path)
static Symbol orbit_return_segment(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),orbit=require_finite_orbit(s),
    path=require_finite_orbit_path(s),image=require_function_image(s),normal=require_to_list(s);
  const DefinitionExpr *f=V1,*spec=P0(R(Y)),*c=P0(spec),*g=P1(spec);
  const DefinitionExpr *x=P0(P1(R(Y))),*w=P1(P1(R(Y))),*start=A(at,f,x),*end=A(at,g,x);
  const DefinitionExpr *space=PAIR(A(orbit,R(X),x),f),*range=U(image,U(normal,w));
  const DefinitionExpr *touch=AI(AND(IN(B,L(range)),IN(B,L(c))),EQ(B,L(end)));
  return E(AND(A(path,space,PAIR(start,PAIR(end,w))),touch));
}
GET(require_finite_orbit_return_segment,"finiteOrbitReturnSegment",2,orbit_return_segment)
static Symbol orbit_first_returns(DefinitionState *s){
  Operations o=operations(s);Symbol at=require_graph_apply(s),segment=require_finite_orbit_return_segment(s);
  const DefinitionExpr *c=P0(R(Y)),*g=P1(R(Y)),*f=V1;
  const DefinitionExpr *direct=EQ(A(at,L(g),B),A(at,L(f),B));
  const DefinitionExpr *path=A(segment,L(L(R(X))),PAIR(L(L(R(Y))),PAIR(L(B),B)));
  return E(AI(IN(B,L(c)),OR(direct,EA(path,ONE))));
}
GET(require_finite_orbit_first_returns,"finiteOrbitFirstReturns",2,orbit_first_returns)
static Symbol orbit_return_saturation(DefinitionState *s){
  Operations o=operations(s);Symbol select=require_select(s),segment=require_finite_orbit_return_segment(s),
    image=require_function_image(s),normal=require_to_list(s);
  const DefinitionExpr *base=P1(R(Y)),*args=P0(R(Y)),*x=P0(B),*w=P1(B);
  const DefinitionExpr *path=A(segment,L(L(R(X))),PAIR(L(L(args)),PAIR(x,w)));
  const DefinitionExpr *on=IN(L(B),U(image,U(normal,w)));
  return E(A(select,V0,OR(IN(B,L(base)),EA(IN(x,L(L(base))),AND(path,on)))));
}
GET(require_finite_orbit_return_saturation,"finiteOrbitReturnSaturation",2,orbit_return_saturation)
static Symbol orbit_family(DefinitionState*s){Operations o=operations(s);Symbol image=definition_symbol(s,"set.Image"),orb=require_finite_orbit(s);return E(A(image,R(X),A(orb,PAIR(L(R(X)),L(R(Y))),B)));}
GET(require_orbit_family,"orbitFamily",2,orbit_family)
static Symbol empty_map(DefinitionState *s) {
  Operations o=operations(s);return E(PAIR(ZERO,PAIR(ZERO,PAIR(ZERO,ZERO))));
}
GET(require_empty_finite_map,"emptyFiniteMap",0,empty_map)
static Symbol is_map(DefinitionState *s) {
  Operations o=operations(s);Symbol finite=require_finite(s),perm=require_permutation_on(s),at=require_graph_apply(s);
  const DefinitionExpr *d=V0,*e=P0(V1),*n=P0(P1(V1)),*f=P1(P1(V1));
  return E(AND(U(finite,d),AND(A(perm,d,e),AND(A(perm,d,n),AND(A(perm,d,f),
    AI(IN(B,L(d)),EQ(A(at,L(n),A(at,L(f),A(at,L(e),B))),B)))))));
}
GET(require_is_finite_map,"isFiniteMap",1,is_map)
static Symbol from_edge_node(DefinitionState *s){
  Operations o=operations(s);Symbol graph=require_function_graph(s),inv=require_inverse(s),at=require_graph_apply(s);
  const DefinitionExpr *d=V0,*e=P0(V1),*n=P1(V1);
  const DefinitionExpr *f=A(graph,d,A(at,L(U(inv,n)),A(at,L(U(inv,e)),B)));
  return E(PAIR(d,PAIR(e,PAIR(n,f))));
}
GET(require_map_from_edge_node,"mapFromEdgeNode",1,from_edge_node)
static Symbol to_map(DefinitionState *s) {
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),empty=require_empty_finite_map(s);
  return E(ITE(U(valid,R(X)),R(X),R(empty)));
}
GET(require_to_finite_map,"toFiniteMap",1,to_map)
static Symbol darts(DefinitionState *s){Operations o=operations(s);Symbol m=require_to_finite_map(s);return E(P0(U(m,R(X))));}
GET(require_map_darts,"mapDarts",1,darts)
static Symbol edge(DefinitionState *s){Operations o=operations(s);Symbol m=require_to_finite_map(s);return E(P0(P1(U(m,R(X)))));}
GET(require_map_edge,"mapEdge",1,edge)
static Symbol node(DefinitionState *s){Operations o=operations(s);Symbol m=require_to_finite_map(s);return E(P0(P1(P1(U(m,R(X))))));}
GET(require_map_node,"mapNode",1,node)
static Symbol face(DefinitionState *s){Operations o=operations(s);Symbol m=require_to_finite_map(s);return E(P1(P1(P1(U(m,R(X))))));}
GET(require_map_face,"mapFace",1,face)
static Symbol relabel(DefinitionState *s) {
  Operations o=operations(s);Symbol conjugate=require_graph_conjugate(s),image=require_function_image(s);
  return E(PAIR(U(image,R(Y)),PAIR(A(conjugate,R(Y),P0(V1)),
    PAIR(A(conjugate,R(Y),P0(P1(V1))),A(conjugate,R(Y),P1(P1(V1)))))));
}
GET(require_map_relabel,"mapRelabel",2,relabel)
static Symbol mirror(DefinitionState *s){
  Operations o=operations(s);
  Symbol inverse=require_inverse(s),conjugate=require_graph_conjugate(s);
  const DefinitionExpr *e=P0(V1),*n=P0(P1(V1)),*f=P1(P1(V1));
  return E(PAIR(V0,PAIR(e,PAIR(A(conjugate,e,U(inverse,n)),U(inverse,f)))));
}
GET(require_map_mirror,"mapMirror",1,mirror)
static Symbol map_closed(DefinitionState *s) {
  Operations o=operations(s);Symbol e=require_map_edge(s),n=require_map_node(s),f=require_map_face(s),cl=require_closed_under(s);
  return E(AND(A(cl,R(Y),U(e,R(X))),AND(A(cl,R(Y),U(n,R(X))),A(cl,R(Y),U(f,R(X))))));
}
GET(require_map_closed,"mapClosed",2,map_closed)
static Symbol map_restriction_on(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),darts=require_map_darts(s),closed=require_map_closed(s);
  return E(AND(U(valid,R(X)),AND(SUBSET(R(Y),U(darts,R(X))),A(closed,R(X),R(Y)))));
}
GET(require_map_restriction_on,"mapRestrictionOn",2,map_restriction_on)
static Symbol map_restriction(DefinitionState *s){
  Operations o=operations(s);Symbol edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),
    restrictGraph=require_graph_restrict(s);
  const DefinitionExpr *m=R(X),*a=R(Y),*e=A(restrictGraph,U(edge,m),a),
    *n=A(restrictGraph,U(node,m),a),*f=A(restrictGraph,U(face,m),a);
  return E(PAIR(a,PAIR(e,PAIR(n,f))));
}
GET(require_map_restriction,"mapRestriction",2,map_restriction)
static Symbol component(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),cl=require_map_closed(s),select=require_select(s);
  const DefinitionExpr *carrier=U(d,R(X));
  return E(A(select,carrier,AND(IN(L(R(Y)),L(carrier)),
    AI(AND(SUBSET(B,L(L(carrier))),AND(IN(L(L(R(Y))),B),A(cl,L(L(R(X))),B))),IN(L(B),B)))));
}
GET(require_map_component,"mapComponent",2,component)
static Symbol components(DefinitionState *s) {
  Operations o=operations(s);Symbol image=definition_symbol(s,"set.Image"),d=require_map_darts(s),c=require_map_component(s);
  return E(A(image,U(d,R(X)),A(c,L(R(X)),B)));
}
GET(require_map_components,"mapComponents",1,components)
static Symbol orbit_count(DefinitionState *s) {
  Operations o=operations(s);Symbol image=definition_symbol(s,"set.Image"),orbit=require_finite_orbit(s),card=require_nat_cardinality(s);
  return E(U(card,A(image,R(X),A(orbit,PAIR(L(R(X)),L(R(Y))),B))));
}
static GET(require_orbit_count_private,"orbitCount",2,orbit_count)
static Symbol planar(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),e=require_map_edge(s),n=require_map_node(s),f=require_map_face(s),
    c=require_map_components(s),count=require_orbit_count_private(s),card=require_nat_cardinality(s),add=require_integer_add(s);
  const DefinitionExpr *ds=U(d,R(X)),*cs=U(card,U(c,R(X)));
  return E(EQ(A(add,A(add,A(count,ds,U(e,R(X))),A(count,ds,U(n,R(X)))),A(count,ds,U(f,R(X)))),
              A(add,U(card,ds),A(add,cs,cs))));
}
GET(require_map_planar,"mapPlanar",1,planar)
static Symbol plain(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),e=require_map_edge(s),at=require_graph_apply(s);
  const DefinitionExpr *ex=A(at,L(U(e,R(X))),B);
  return E(AI(IN(B,L(U(d,R(X)))),AND(EQ(A(at,L(U(e,R(X))),ex),B),NOT(EQ(ex,B)))));
}
GET(require_map_plain,"mapPlain",1,plain)
static Symbol precubic(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),n=require_map_node(s),count=require_nat_cardinality(s),orbit=require_finite_orbit(s),four=require_four_colors(s);
  return E(AI(IN(B,L(U(d,R(X)))),IN(U(count,A(orbit,PAIR(L(U(d,R(X))),L(U(n,R(X)))),B)),R(four))));
}
GET(require_map_precubic,"mapPrecubic",1,precubic)
static Symbol bridgeless(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),e=require_map_edge(s),f=require_map_face(s),at=require_graph_apply(s),orbit=require_finite_orbit(s);
  return E(AI(IN(B,L(U(d,R(X)))),NOT(IN(A(at,L(U(e,R(X))),B),A(orbit,PAIR(L(U(d,R(X))),L(U(f,R(X)))),B)))));
}
GET(require_map_bridgeless,"mapBridgeless",1,bridgeless)
static Symbol eligible(DefinitionState *s) {
  Operations o=operations(s);Symbol p=require_map_planar(s),b=require_map_bridgeless(s),e=require_map_plain(s),c=require_map_precubic(s);
  return E(AND(U(p,R(X)),AND(U(b,R(X)),AND(U(e,R(X)),U(c,R(X))))));
}
GET(require_map_eligible,"mapEligible",1,eligible)
static Symbol coloring(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),e=require_map_edge(s),f=require_map_face(s),at=require_graph_apply(s),color=require_to_four_color(s);
  const DefinitionExpr *value=U(color,A(at,L(R(Y)),B));
  return E(AI(IN(B,L(U(d,R(X)))),AND(
    EQ(U(color,A(at,L(R(Y)),A(at,L(U(f,R(X))),B))),value),
    NOT(EQ(U(color,A(at,L(R(Y)),A(at,L(U(e,R(X))),B))),value)))));
}
GET(require_map_coloring,"mapColoring",2,coloring)
static Symbol xor_coloring(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),at=require_graph_apply(s),
    color=require_to_four_color(s),xor=require_four_color_xor(s),graph=require_function_graph(s);
  const DefinitionExpr *value=U(color,A(at,L(P1(R(Y))),B));
  return E(A(graph,U(d,R(X)),A(xor,L(P0(R(Y))),value)));
}
GET(require_map_xor_coloring,"mapXorColoring",2,xor_coloring)
static Symbol palette_coloring(DefinitionState *s){
  Operations o=operations(s);Symbol darts=require_map_darts(s),at=require_graph_apply(s);
  Symbol clamp=require_to_four_color(s),graph=require_function_graph(s);
  const DefinitionExpr *p=P0(R(Y)),*k=P1(R(Y)),*value=U(clamp,A(at,L(k),B));
  return E(A(graph,U(darts,R(X)),A(at,L(p),value)));
}
GET(require_map_palette_coloring,"mapPaletteColoring",2,palette_coloring)
static Symbol colorable(DefinitionState *s) {
  Operations o=operations(s);Symbol color=require_map_coloring(s);
  return E(EX(A(color,L(R(X)),B)));
}
GET(require_map_colorable,"mapColorable",1,colorable)
static Symbol component_color_choice(DefinitionState *s){
  Operations o=operations(s);Symbol color=require_map_coloring(s),restrictMap=require_map_restriction(s);
  return E(CHOOSE(A(color,L(A(restrictMap,R(X),R(Y))),B)));
}
GET(require_map_component_color_choice,"mapComponentColorChoice",2,component_color_choice)
static Symbol bad_at_size(DefinitionState *s){
  Operations o=operations(s);Symbol valid=require_is_finite_map(s),eligible=require_map_eligible(s),
    colorable=require_map_colorable(s),darts=require_map_darts(s),card=require_nat_cardinality(s);
  const DefinitionExpr *size=U(card,U(darts,B));
  return E(EA(U(valid,B),AND(U(eligible,B),AND(NOT(U(colorable,B)),EQ(size,L(R(X)))))));
}
GET(require_map_bad_at_size,"mapBadAtSize",1,bad_at_size)
static Symbol bad_sizes(DefinitionState *s){
  Operations o=operations(s);Symbol select=require_select(s),succ=require_successor(s),bad=require_map_bad_at_size(s);
  return E(A(select,U(succ,R(X)),U(bad,B)));
}
GET(require_map_bad_sizes,"mapBadSizes",1,bad_sizes)
static Symbol minimal(DefinitionState *s) {
  Operations o=operations(s);Symbol eligible=require_map_eligible(s),color=require_map_colorable(s),d=require_map_darts(s),card=require_nat_cardinality(s);
  return E(AND(U(eligible,R(X)),AND(NOT(U(color,R(X))),
    AI(AND(U(eligible,B),IN(U(card,U(d,B)),L(U(card,U(d,R(X)))))),U(color,B)))));
}
GET(require_map_minimal_counterexample,"minimalMapCounterexample",1,minimal)
static Symbol no_minimal(DefinitionState*s){
  Operations o=operations(s);Symbol minimal=require_map_minimal_counterexample(s);
  return E(AI(ONE,NOT(U(minimal,B))));
}
GET(require_no_minimal_map,"noMinimalMapCounterexample",0,no_minimal)
static Symbol color(DefinitionState*s){
  Operations o=operations(s);Symbol eligible=require_map_eligible(s),colorable=require_map_colorable(s);
  return E(AI(U(eligible,B),U(colorable,B)));
}
GET(require_combinatorial_four_color,"combinatorialFourColor",0,color)
