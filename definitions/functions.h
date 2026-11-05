#ifndef FUNCTION_DEFINITIONS_H
#define FUNCTION_DEFINITIONS_H
#include "definition.h"
Symbol require_relation(DefinitionState *);
Symbol require_function(DefinitionState *);
Symbol require_inverse(DefinitionState *);
Symbol require_injective_function(DefinitionState *);
Symbol require_function_domain(DefinitionState *);
Symbol require_function_image(DefinitionState *);
#endif
