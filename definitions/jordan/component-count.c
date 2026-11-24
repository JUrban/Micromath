#include "internal.h"

static Symbol two_path_components_from_bounds(DefinitionState *s) {
  Operations o=operations(s);
  Symbol connected=require_plane_connected(s),upper=require_at_most_two_path_components(s),
         two=require_two_path_components(s),plane=require_complex_set(s);
  return E(IMP(AND(SUBSET(R(X),R(plane)),
                   AND(NOT(U(connected,R(X))),U(upper,R(X)))),
               EX(A(two,L(R(X)),B))));
}
JORDAN_LAW("two-path-components-from-bounds",
    "A disconnected plane subset with at most two path components has two unjoined representatives covering it",
    two_path_components_from_bounds);
static Symbol jordan_two_path_components(DefinitionState *s) {
  Operations o=operations(s);
  Symbol simple=require_simple_closed_curve(s),image=require_curve_image(s),
         complement=require_plane_complement(s),two=require_two_path_components(s);
  return E(IMP(U(simple,R(X)),EX(A(two,U(complement,U(image,L(R(X)))),B))));
}
JORDAN_LAW("jordan-two-path-components",
    "A simple closed curve has two unjoined complement points whose path components cover the complement",
    jordan_two_path_components);
