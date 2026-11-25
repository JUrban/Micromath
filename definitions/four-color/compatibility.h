#ifndef MICROMATH_FOUR_COLOR_COMPATIBILITY_DEFINITIONS_H
#define MICROMATH_FOUR_COLOR_COMPATIBILITY_DEFINITIONS_H
#include "scans.h"
/* Compatibility with a sequence of allowed vertex-color masks. Input is a
 * partial list of edge differences, normalized by toList, not toTrace.
 * At each edge check the current vertex, then XOR with the edge difference.
 * At the empty suffix require color zero. The initial full-ring color is zero.
 * No graph identity occurs in a cache key. */
typedef struct FourColorCompatibilities FourColorCompatibilities;
typedef struct {
  unsigned suffix,color,next[4];
  Symbol symbol;
} FourColorCompatibility;
FourColorCompatibilities *four_color_compatibilities_begin(DefinitionState *,FourColorScans *);
unsigned four_color_compatibility(FourColorCompatibilities *,const unsigned *masks,size_t length,unsigned color);
FourColorCompatibility four_color_compatibility_view(const FourColorCompatibilities *,unsigned);
size_t four_color_compatibility_size(const FourColorCompatibilities *);
/* Copy a state's parameter suffix for inspection/tests; returns its length.
 * State zero is a distinguished rejecting sink, not a parameterized state. */
size_t four_color_compatibility_masks(const FourColorCompatibilities *,unsigned,unsigned *out,size_t capacity);
size_t four_color_compatibility_suffixes(const FourColorCompatibilities *);
void four_color_compatibilities_end(FourColorCompatibilities *);
#endif
