#ifndef MICROMATH_JORDAN_EMBEDDINGS_H
#define MICROMATH_JORDAN_EMBEDDINGS_H
#include "definitions/definition.h"
/* X=(A,B): two vertex lists of length three. */
Symbol require_k33_vertices(DefinitionState *);
/* X=(A,B), Y=F: nine continuous simple arcs, indexed by 3 x 3. */
Symbol require_k33_embedding(DefinitionState *);
/* X=(A,B), Y=W: nine rectilinear walks; individual loops are allowed. */
Symbol require_rectilinear_k33(DefinitionState *);
/* X=(A,B), Y=(G,W): simple walks in a common finite coordinate grid. */
Symbol require_grid_k33(DefinitionState *);
#endif
