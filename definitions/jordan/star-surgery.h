#ifndef MICROMATH_DEFINITIONS_STAR_SURGERY_H
#define MICROMATH_DEFINITIONS_STAR_SURGERY_H
#include "definitions/definition.h"
/* A triple is (H0,(H1,H2)); all arcs start together and avoid other leaves. */
Symbol require_three_arc_arms(DefinitionState *s);
Symbol require_three_arc_star(DefinitionState *s);
#endif
