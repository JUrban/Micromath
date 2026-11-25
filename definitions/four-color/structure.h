#ifndef MICROMATH_FOUR_COLOR_STRUCTURE_H
#define MICROMATH_FOUR_COLOR_STRUCTURE_H
#include "definitions/definition.h"
/* Certificate data is a right-associated tuple with these fields. Tables are
 * lists indexed by natural numbers; orbit entries are nonempty cyclic lists.
 * Witnesses are checked, not taken as evidence by the exporter. */
enum { SC_EDGE,SC_NODE,SC_FACE,SC_RING,SC_CONTRACT,SC_ENDS,SC_NODE_ORBITS,
 SC_FACE_ORBITS,SC_PARENT,SC_RANK,SC_RADIUS,SC_CENTER,SC_TRIAD,SC_LABEL,
 SC_REPS,SC_NEIGHBORS,SC_RING_LABELS,SC_CONTRACT_LABELS,SC_FIELDS };
enum { SC_AT,SC_LT,SC_ADD,SC_COUNT_ROW,SC_COUNT,SC_INTER_ROW,SC_INTER,
 SC_CYCLE_ROW,SC_CYCLE_ALL,SC_CYCLE,SC_DART_ROW,SC_DART_ALL,
 SC_NODE_HEAD_ROW,SC_NODE_HEAD_COUNT,SC_FACE_HEAD_ROW,SC_FACE_HEAD_COUNT,
 SC_EDGE_HEAD_ROW,SC_EDGE_HEAD_COUNT,SC_RING_ROW,SC_RING_ALL,
 SC_CONTRACT_ROW,SC_CONTRACT_ALL,SC_END_ROW,SC_END_ALL,
 SC_INCIDENCE_ROW,SC_INCIDENCE_COUNT,SC_NONADJ_ROW,SC_NONADJ_ALL,
 SC_ADJ_ROW,SC_ADJ_COUNT,SC_PAIR_ROW,SC_PAIR_ALL,SC_VERTEX_ROW,SC_VERTEX_ALL,
 SC_BOUND_ROW,SC_BOUND_ALL,SC_SUB,SC_CHECK,SC_MAP,SC_GRAPH,SC_CONCLUSION,SC_LIST_COUNT,SC_OPS };
const char *four_color_structure_name(unsigned);
Symbol four_color_structure_require(DefinitionState *,unsigned);
/* Interpret a fixed balanced pair shape as a list. Leaves are arbitrary
 * objects; no assumption about the input being a pair is needed. */
Symbol four_color_table_view(DefinitionState *,unsigned length);
/* Factored radius expression; the prover must establish its equality with
 * the original dart-row fragment before using it. */
Symbol four_color_indexed_radius_application(DefinitionState *);
/* Separate cyclic position arithmetic from graph data, so the same finite
 * cycle-position facts can be reused for every orbit of that length. */
Symbol four_color_orbit_position_application(DefinitionState *);
/* A fold enumerates 0..toNat(X)-1, applying its row to (index,Y).
 * Sum folds count true rows; all folds conjoin them. */
bool four_color_structure_fold(unsigned op,unsigned *row,bool *count);
/* Sparse witness input W=(D,(neighborDarts,dartPositions)). NeighborDarts
 * parallels D.neighbors; dartPositions has one entry per dart. */
enum { SS_VERTEX_ROW,SS_VERTEX_ALL,SS_BASE,SS_NEIGHBOR_ROW,SS_NEIGHBOR_ALL,
 SS_SOURCE_ROW,SS_SOURCE_ALL,SS_DART_ROW,SS_DART_ALL,SS_CHECK,SS_OPS };
Symbol four_color_sparse_structure_require(DefinitionState *,unsigned);
bool four_color_sparse_structure_fold(unsigned,unsigned *row);
/* Indexed orbit input Q=(W,(nodePositions,facePositions)), with sparse W.
 * OC_TABLE_CHECK takes (permutation,(orbitTable,positions)). */
enum { OC_ROW,OC_ALL,OC_TABLE_CHECK,OC_DART_ROW,OC_DART_ALL,OC_BASE,
 OC_SPARSE_CHECK,OC_CHECK,OC_OPS };
Symbol four_color_orbit_structure_require(DefinitionState *,unsigned);
bool four_color_orbit_structure_fold(unsigned,unsigned *row);
/* Same finite checks as the indexed checker, but Euler is the cardinality
 * identity darts+2*ring+6=6*faces. Its implication to OC_CHECK requires a
 * mathematical theorem; this definition does not assert that implication. */
enum { CE_BASE,CE_SPARSE_CHECK,CE_CHECK,CE_OPS };
Symbol four_color_cardinality_structure_require(DefinitionState *,unsigned);
#endif
