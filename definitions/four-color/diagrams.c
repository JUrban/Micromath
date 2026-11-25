#include "internal.h"
static Symbol diagram_trace(DefinitionState *s) {
  Operations o=operations(s);Symbol to=require_to_list(s),len=require_list_length(s),graph=require_function_graph(s),at=require_graph_apply(s),color=require_to_four_color(s),trace=require_color_trace(s);
  const DefinitionExpr *ring=U(to,V1);
  return E(U(trace,A(graph,U(len,ring),U(color,A(at,L(R(Y)),A(at,L(ring),B))))));
}
GET(require_diagram_trace,"diagramTrace",2,diagram_trace)
static Symbol extends_at(DefinitionState *s) {
  Operations o=operations(s);Symbol trace=require_diagram_trace(s),space=require_trace_space(s),len=require_list_length(s),color=require_four_coloring(s);
  /* Validity at this ring length is part of extension. No well-shaped diagram
   * is silently assumed by the predicate or by the seed-implies-good lemma. */
  return E(AND(IN(R(Y),U(space,U(len,V1))),
    EA(A(color,L(V0),B),EQ(A(trace,L(R(X)),B),L(R(Y))))));
}
GET(require_diagram_extension_at_trace,"diagramExtensionAtTrace",2,extends_at)
static Symbol extends(DefinitionState *s) {
  Symbol ext=require_diagram_extension_at_trace(s),normalize=require_to_trace(s);
  return E(A(ext,R(X),U(normalize,R(Y))));
}
GET(require_diagram_extends,"diagramExtends",2,extends)
static Symbol good_at(DefinitionState *s) {
  Operations o=operations(s);Symbol ext=require_diagram_extension_at_trace(s),space=require_trace_space(s),len=require_list_length(s),closed=require_kempe_closed(s);
  const DefinitionExpr *n=U(len,V1),*t=R(Y);
  return E(AND(IN(t,U(space,n)),
    AI(AND(A(closed,L(n),B),IN(L(t),B)),EA(IN(B,L(B)),A(ext,L(L(R(X))),B)))));
}
GET(require_diagram_good_at_trace,"diagramGoodAtTrace",2,good_at)
static Symbol good(DefinitionState *s) {
  Operations o=operations(s);Symbol ext=require_diagram_extension_at_trace(s),normalize=require_to_trace(s),space=require_trace_space(s),len=require_list_length(s),closed=require_kempe_closed(s);
  const DefinitionExpr *n=U(len,V1),*t=U(normalize,R(Y));
  return E(AND(IN(t,U(space,n)),
    AI(AND(A(closed,L(n),B),IN(L(t),B)),EA(IN(B,L(B)),A(ext,L(L(R(X))),B)))));
}
GET(require_diagram_good,"diagramGood",2,good)
