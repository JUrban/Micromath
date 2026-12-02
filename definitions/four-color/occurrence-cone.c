#include "internal.h"
#include "occurrence-cone.h"
#include "replacements.h"

static Symbol cone_dual(DefinitionState *s) {
  Operations o=operations(s);
  Symbol darts=require_map_darts(s), edge=require_map_edge(s), face=require_map_face(s),
    apply=require_graph_apply(s), inv=require_inverse(s), graph=require_function_graph(s),
    product=definition_symbol(s,"set.CartProd"), three=four_color_replacement_ordinal(s,3);
  const DefinitionExpr *two=R(four_color_replacement_ordinal(s,2));
  const DefinitionExpr *carrier=A(product,U(darts,R(X)),R(three)), *d=P0(B), *tag=P1(B);
  const DefinitionExpr *e=A(apply,L(U(edge,R(X))),d), *f=A(apply,L(U(face,R(X))),d),
    *back=A(apply,L(U(inv,U(face,R(X)))),d);
  const DefinitionExpr *zero=EQ(tag,ZERO), *one=EQ(tag,ONE);
  const DefinitionExpr *edgeValue=ITE(zero,PAIR(e,ZERO),ITE(one,PAIR(f,two),PAIR(back,ONE))),
    *nodeValue=PAIR(d,ITE(zero,two,ITE(one,ZERO,ONE))),
    *faceValue=ITE(zero,PAIR(e,ONE),ITE(one,PAIR(f,ZERO),PAIR(back,two)));
  return E(PAIR(carrier,PAIR(A(graph,carrier,edgeValue),PAIR(A(graph,carrier,nodeValue),A(graph,carrier,faceValue)))));
}
GET(require_occurrence_cone_dual,"occurrenceConeDual",1,cone_dual)

static Symbol cone_dual_fields(DefinitionState *s) {
  Operations o=operations(s);
  Symbol darts=require_map_darts(s), edge=require_map_edge(s), node=require_map_node(s), face=require_map_face(s),
    apply=require_graph_apply(s), inverse=require_inverse(s), valid=require_is_finite_map(s),
    product=definition_symbol(s,"set.CartProd"), three=four_color_replacement_ordinal(s,3);
  const DefinitionExpr *old=U(darts,R(X)), *two=R(four_color_replacement_ordinal(s,2));
  const DefinitionExpr *x0=PAIR(B,ZERO), *x1=PAIR(B,ONE), *x2=PAIR(B,two),
    *e=A(apply,L(U(edge,R(X))),B), *f=A(apply,L(U(face,R(X))),B),
    *back=A(apply,L(U(inverse,U(face,R(X)))),B);
  const DefinitionExpr *E=L(U(edge,R(Y))), *N=L(U(node,R(Y))), *F=L(U(face,R(Y)));
  const DefinitionExpr *edgeRows=AND(EQ(A(apply,E,x0),PAIR(e,ZERO)),
    AND(EQ(A(apply,E,x1),PAIR(f,two)),EQ(A(apply,E,x2),PAIR(back,ONE))));
  const DefinitionExpr *nodeRows=AND(EQ(A(apply,N,x0),x2),AND(EQ(A(apply,N,x1),x0),EQ(A(apply,N,x2),x1)));
  const DefinitionExpr *faceRows=AND(EQ(A(apply,F,x0),PAIR(e,ONE)),
    AND(EQ(A(apply,F,x1),PAIR(f,ZERO)),EQ(A(apply,F,x2),PAIR(back,two))));
  return E(AND(U(valid,R(Y)),AND(EQ(U(darts,R(Y)),A(product,old,R(three))),
    AI(IN(B,L(old)),AND(edgeRows,AND(nodeRows,faceRows))))));
}
GET(require_occurrence_cone_dual_fields,"occurrenceConeDualFields",2,cone_dual_fields)

Symbol four_color_occurrence_cone_fields_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s), plain=require_map_plain(s), make=require_occurrence_cone_dual(s),
    fields=require_occurrence_cone_dual_fields(s);
  return E(IMP(AND(U(valid,R(X)),U(plain,R(X))),A(fields,R(X),U(make,R(X)))));
}

Symbol four_color_occurrence_cone_node_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s), plain=require_map_plain(s), make=require_occurrence_cone_dual(s),
    darts=require_map_darts(s), node=require_map_node(s), orbit=require_finite_orbit(s),
    product=definition_symbol(s,"set.CartProd"), singleton=definition_symbol(s,"set.Singleton"),
    three=four_color_replacement_ordinal(s,3);
  const DefinitionExpr *dual=U(make,R(X)), *carrier=U(darts,dual),
    *root=PAIR(R(Y),ZERO), *triple=A(product,U(singleton,R(Y)),R(three));
  return E(IMP(AND(AND(U(valid,R(X)),U(plain,R(X))),IN(R(Y),U(darts,R(X)))),
    EQ(A(orbit,PAIR(carrier,U(node,dual)),root),triple)));
}

Symbol four_color_occurrence_cone_faces_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),make=require_occurrence_cone_dual(s),
    darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),face=require_map_face(s),
    orbit=require_finite_orbit(s),at=require_graph_apply(s),select=require_select(s);
  const DefinitionExpr *two=R(four_color_replacement_ordinal(s,2)), *dual=U(make,R(X)),
    *old=U(darts,R(X)), *carrier=U(darts,dual), *d=P0(B), *tag=P1(B);
  const DefinitionExpr *nodes=A(orbit,PAIR(old,U(node,R(X))),R(Y)),
    *faces=A(orbit,PAIR(old,U(face,R(X))),R(Y)), *space=PAIR(carrier,U(face,dual));
  const DefinitionExpr *vertexSides=OR(AND(EQ(tag,ZERO),IN(d,L(nodes))),
    AND(EQ(tag,ONE),IN(A(at,L(U(edge,R(X))),d),L(nodes))));
  const DefinitionExpr *faceSides=AND(EQ(tag,two),IN(d,L(faces)));
  return E(IMP(AND(AND(U(valid,R(X)),U(plain,R(X))),IN(R(Y),old)),
    AND(EQ(A(orbit,space,PAIR(R(Y),ZERO)),A(select,carrier,vertexSides)),
        EQ(A(orbit,space,PAIR(R(Y),two)),A(select,carrier,faceSides)))));
}

Symbol four_color_occurrence_cone_geometry_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),make=require_occurrence_cone_dual(s),
    darts=require_map_darts(s),edge=require_map_edge(s),node=require_map_node(s),orbit=require_finite_orbit(s),
    at=require_graph_apply(s),bridge=require_map_bridgeless(s),precubic=require_map_precubic(s);
  const DefinitionExpr *old=U(darts,R(X)),*dual=U(make,R(X)),*space=L(PAIR(old,U(node,R(X))));
  const DefinitionExpr *ends=AI(IN(B,L(old)),NOT(EQ(A(orbit,space,B),
    A(orbit,space,A(at,L(U(edge,R(X))),B)))));
  return E(IMP(AND(U(valid,R(X)),AND(U(plain,R(X)),ends)),
    AND(U(plain,dual),AND(U(bridge,dual),U(precubic,dual)))));
}

Symbol four_color_occurrence_cone_component_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),make=require_occurrence_cone_dual(s),
    darts=require_map_darts(s),component=require_map_component(s),product=definition_symbol(s,"set.CartProd"),
    three=four_color_replacement_ordinal(s,3);
  const DefinitionExpr *old=R(X),*dual=U(make,old),*root=PAIR(R(Y),ZERO);
  return E(IMP(AND(AND(U(valid,old),U(plain,old)),IN(R(Y),U(darts,old))),
    EQ(A(component,dual,root),A(product,A(component,old,R(Y)),R(three)))));
}

Symbol four_color_occurrence_cone_counts_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),make=require_occurrence_cone_dual(s),
    carrier=require_map_darts(s),node=require_map_node(s),face=require_map_face(s),family=require_orbit_family(s),
    components=require_map_components(s),card=require_nat_cardinality(s),mul=require_integer_mul(s),
    add=require_integer_add(s),three=four_color_replacement_ordinal(s,3);
  const DefinitionExpr *old=R(X),*dual=U(make,old),*D=U(carrier,old),*d=U(carrier,dual);
  const DefinitionExpr *oldN=U(card,A(family,D,U(node,old))),*oldF=U(card,A(family,D,U(face,old)));
  const DefinitionExpr *newN=U(card,A(family,d,U(node,dual))),*newF=U(card,A(family,d,U(face,dual)));
  return E(IMP(AND(U(valid,old),U(plain,old)),AND(EQ(U(card,d),A(mul,U(card,D),R(three))),
    AND(EQ(newN,U(card,D)),AND(EQ(newF,A(add,oldN,oldF)),EQ(U(card,U(components,dual)),U(card,U(components,old))))))));
}

Symbol four_color_occurrence_cone_eligible_body(DefinitionState *s) {
  Operations o=operations(s);
  Symbol valid=require_is_finite_map(s),plain=require_map_plain(s),planar=require_map_planar(s),
    make=require_occurrence_cone_dual(s),eligible=require_map_eligible(s),darts=require_map_darts(s),
    edge=require_map_edge(s),node=require_map_node(s),orbit=require_finite_orbit(s),at=require_graph_apply(s);
  const DefinitionExpr *old=R(X),*dual=U(make,old),*D=U(darts,old),*space=L(PAIR(D,U(node,old)));
  const DefinitionExpr *ends=AI(IN(B,L(D)),NOT(EQ(A(orbit,space,B),A(orbit,space,A(at,L(U(edge,old)),B)))));
  return E(IMP(AND(U(valid,old),AND(U(plain,old),AND(U(planar,old),ends))),AND(U(valid,dual),U(eligible,dual))));
}
