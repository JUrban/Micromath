#ifndef MICROMATH_FOUR_COLOR_BIT_TUPLE_H
#define MICROMATH_FOUR_COLOR_BIT_TUPLE_H
#include <vector>
extern "C" {
#include "definitions/definition.h"
}
namespace fourcolor {
// Lists of 0/1 selectors, in the same leaf order and balanced layout as pack.
std::vector<Symbol> bit_tuple_paths(DefinitionState*,size_t count);
// The input, interior and boundary encodings use the SAME balanced layout:
// the left child receives ceil(n/2) leaves. Empty tuples are false.
// Leaves are arbitrary objects, not necessarily constants or Booleans.
Symbol bit_tuple(DefinitionState*,const std::vector<Symbol>&);
std::vector<Symbol> bit_tuple_projections(DefinitionState*,Symbol root,
                                        size_t leaves,bool rounded);
}
#endif
