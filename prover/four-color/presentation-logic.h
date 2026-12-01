#ifndef MICROMATH_FOUR_COLOR_PRESENTATION_PROOFS_H
#define MICROMATH_FOUR_COLOR_PRESENTATION_PROOFS_H
#include "definitions/definition.h"
/* Exact native conclusion = ite(root,True,conclusion), derived from the
 * ordinary finitary semantic-root theorem, with proved fold roundedness. */
Theorem four_color_presentation_root_law(DefinitionState *,Symbol lhs,Symbol rhs);
Theorem four_color_guarded_safe_meaning(DefinitionState *,Symbol matches);
#endif
