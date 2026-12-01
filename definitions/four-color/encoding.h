#ifndef MICROMATH_FOUR_COLOR_ENCODING_H
#define MICROMATH_FOUR_COLOR_ENCODING_H
#include "definitions/definition.h"
/* Data=(structuralData,(names,(numberedLayout,(actualCode,encodedContracts)))).
 * Layout has exactly ExtensionCode's shape, but vertices are natural indices.
 * The checker relates each actual code entry to the corresponding name. */
enum { AD_LIST_EQ_ROW,AD_LIST_EQ_ALL,AD_GROUP_MEMBER_ROW,AD_GROUP_MEMBER_COUNT,
 AD_EDGE_MATCH_ROW,AD_EDGE_MATCH_COUNT,AD_NEIGHBOR_ROW,AD_NEIGHBOR_ALL,
 AD_VERTEX_ROW,AD_VERTEX_ALL,AD_INSIDE_ROW,AD_INSIDE_ALL,
 AD_INTERNAL_ROW,AD_INTERNAL_ALL,AD_CROSS_ROW,AD_CROSS_ALL,
 AD_GROUP_ROW,AD_GROUP_ALL,AD_DEGREE_ROW,AD_DEGREE_SUM,
 AD_CROSS_DEGREE_ROW,AD_CROSS_DEGREE_SUM,AD_CONTRACT_ROW,AD_CONTRACT_ALL,
 AD_CHECK,AD_CONTRACT_SET,AD_CONCLUSION,AD_OPS };
Symbol four_color_encoding_require(DefinitionState *,unsigned);
const char *four_color_encoding_name(unsigned);
/* mode: 0 conjunction, 1 count true rows, 2 sum natural rows. */
bool four_color_encoding_fold(unsigned,unsigned *row,unsigned *mode);
Symbol four_color_encoding_oriented_set(DefinitionState *);
Symbol four_color_encoding_neighbor_set(DefinitionState *);
Symbol four_color_encoding_neighbor_condition(DefinitionState *);
#endif
