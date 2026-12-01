#ifndef MICROMATH_FOUR_COLOR_REPLACEMENTS_H
#define MICROMATH_FOUR_COLOR_REPLACEMENTS_H

#include "definitions/definition.h"

typedef enum {
  REPLACEMENT_EDGE,
  REPLACEMENT_TRIANGLE,
  REPLACEMENT_FOUR,
  REPLACEMENT_FIVE,
  REPLACEMENT_WHEEL,
  REPLACEMENT_MAP_COUNT
} FourColorReplacementMap;

enum { REPLACEMENT_MAX_DARTS=20 };
enum { SHORT_TRACE_PORTS=5, SHORT_TRACE_PATTERNS=10 };

typedef struct {
  unsigned size;
  const unsigned char *node;
} FourColorReplacementData;

typedef struct {
  FourColorReplacementMap map;
  unsigned length;
  const unsigned char *word;
  unsigned start;
} FourColorReplacementRim;

/* Bases for lengths two through five, in the order used by Birkhoff. */
const FourColorReplacementData *four_color_replacement_data(FourColorReplacementMap);
const FourColorReplacementRim *four_color_replacement_rim(unsigned length,unsigned basis_index);
unsigned four_color_replacement_basis_count(unsigned length);

Symbol four_color_replacement_ordinal(DefinitionState *,unsigned);
Symbol four_color_replacement_fields(DefinitionState *,FourColorReplacementMap);
Symbol four_color_replacement_map(DefinitionState *,FourColorReplacementMap);
Symbol four_color_replacement_boundary(DefinitionState *,const FourColorReplacementRim *);
void four_color_replacement_face_values(FourColorReplacementMap,unsigned char values[REPLACEMENT_MAX_DARTS]);
Symbol four_color_replacement_face_table(DefinitionState *,FourColorReplacementMap);
unsigned four_color_short_trace_patterns(unsigned length,unsigned char patterns[SHORT_TRACE_PATTERNS][SHORT_TRACE_PORTS]);
Symbol four_color_replacement_trace_literal(DefinitionState *,const unsigned char *digits,unsigned length);
Symbol four_color_short_trace_pattern(DefinitionState *,Symbol trace,unsigned length,const unsigned char *pattern);
Symbol four_color_five_support_edge(DefinitionState *,Symbol family,unsigned a,unsigned b);
unsigned four_color_five_support_neighbor(unsigned fixed,unsigned moving,bool clockwise);

#endif
