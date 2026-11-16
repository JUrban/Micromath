#ifndef AUXILIARY_DEFINITIONS_H
#define AUXILIARY_DEFINITIONS_H
#include "definition.h"
Symbol require_xor(DefinitionState *);
Symbol require_iff(DefinitionState *);
Symbol require_ctx_keep(DefinitionState *);
Symbol require_select(DefinitionState *);
Symbol require_intersection(DefinitionState *);
Symbol require_symmetric_difference(DefinitionState *);
#endif
