#include "internal.h"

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
static Symbol map_closed(DefinitionState *s) {
  Operations o=operations(s);Symbol e=require_map_edge(s),n=require_map_node(s),f=require_map_face(s),cl=require_closed_under(s);
  return E(AND(A(cl,R(Y),U(e,R(X))),AND(A(cl,R(Y),U(n,R(X))),A(cl,R(Y),U(f,R(X))))));
}
static GET(require_map_closed_private,"mapClosed",2,map_closed)
static Symbol component(DefinitionState *s) {
  Operations o=operations(s);Symbol d=require_map_darts(s),cl=require_map_closed_private(s),select=require_select(s);
  const DefinitionExpr *carrier=U(d,R(X));
  return E(A(select,carrier,AND(IN(L(R(Y)),L(carrier)),
    AI(AND(SUBSET(B,L(L(carrier))),AND(IN(L(L(R(Y))),B),A(cl,L(L(R(X))),B))),IN(L(B),B)))));
}
static GET(require_map_component_private,"mapComponent",2,component)
static Symbol components(DefinitionState *s) {
  Operations o=operations(s);Symbol image=definition_symbol(s,"set.Image"),d=require_map_darts(s),c=require_map_component_private(s);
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
static Symbol colorable(DefinitionState *s) {
  Operations o=operations(s);Symbol color=require_map_coloring(s);
  return E(EX(A(color,L(R(X)),B)));
}
GET(require_map_colorable,"mapColorable",1,colorable)
static Symbol minimal(DefinitionState *s) {
  Operations o=operations(s);Symbol eligible=require_map_eligible(s),color=require_map_colorable(s),d=require_map_darts(s),card=require_nat_cardinality(s);
  return E(AND(U(eligible,R(X)),AND(NOT(U(color,R(X))),
    AI(AND(U(eligible,B),IN(U(card,U(d,B)),L(U(card,U(d,R(X)))))),U(color,B)))));
}
GET(require_map_minimal_counterexample,"minimalMapCounterexample",1,minimal)
