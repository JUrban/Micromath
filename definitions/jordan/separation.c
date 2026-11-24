#include "internal.h"

/* The upper bound is independent of the later nonseparation contradiction. */
static Symbol jordan_at_most_two_components(DefinitionState *s) {
  Operations o = operations(s);
  return E(
      IMP(U(require_simple_closed_curve(s), R(X)),
          U(require_at_most_two_path_components(s),
            U(require_plane_complement(s), U(require_curve_image(s), R(X))))));
}
JORDAN_LAW(
    "jordan-at-most-two-components",
    "The complement of a simple closed curve has at most two path components",
    jordan_at_most_two_components);
