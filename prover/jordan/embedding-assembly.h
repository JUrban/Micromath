#ifndef MICROMATH_JORDAN_EMBEDDING_ASSEMBLY_H
#define MICROMATH_JORDAN_EMBEDDING_ASSEMBLY_H
#include "prover/topology/internal.h"
/* Every fact has guard g. points[0..2] and points[3..5] are the two
 * bipartitions; curves[3*i+j] goes from points[i] to points[3+j].
 * apart[i][j] for i<j proves distinctness. contacts[e][d], e<d, bounds
 * the trace intersection by the intersection of the two endpoint pairs.
 * This is a checked finite-table assembler, not a new proof rule. */
typedef struct {
  Symbol g,points[6],curves[9];
  Theorem typed[6],apart[6][6],arc[9],start[9],end[9],contacts[9][9];
} K33Assembly;
Theorem topology_k33_assemble(const K33Assembly *,Symbol *vertices,Symbol *family);
#endif
