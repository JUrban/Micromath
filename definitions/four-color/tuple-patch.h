#ifndef MICROMATH_FOUR_COLOR_TUPLE_PATCH_H
#define MICROMATH_FOUR_COLOR_TUPLE_PATCH_H
#include <vector>
extern "C" {
#include "definitions/definition.h"
}
namespace fourcolor {
// A power-of-two pair tree, with leaves in increasing index order.
// replace(X,Y) replaces precisely the sorted, distinct positions. Y is a
// sparse pair tree with the same branching as the selected positions in X;
// a sole selected branch does not introduce a pair. Empty selection returns X.
// No typing, equality or injectivity of the leaf values is assumed.
Symbol tuple_patch(DefinitionState*,unsigned depth,const std::vector<unsigned>& positions);
Symbol tuple_patch_values(DefinitionState*,unsigned depth,const std::vector<unsigned>& positions,
                          const std::vector<Symbol>& values);
// List interpretation of the first length leaves of a capacity-2^depth tree.
// The interpretation stays folded while concrete table reads are transported.
Symbol tuple_table_view(DefinitionState*,unsigned depth,unsigned length);
}
#endif
