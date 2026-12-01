#ifndef MICROMATH_FOUR_COLOR_QUIZ_SUPPORT_PROOF_H
#define MICROMATH_FOUR_COLOR_QUIZ_SUPPORT_PROOF_H
#include "definitions/definition.h"
Theorem four_color_quiz_support(DefinitionState *,const char *,Symbol);
/* Compose checked reads under the same guard, aligning projection aliases. */
Theorem four_color_quiz_equality_transitive(Theorem first,Theorem second);
#endif
