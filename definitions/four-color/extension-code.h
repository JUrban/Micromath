#ifndef MICROMATH_FOUR_COLOR_EXTENSION_CODE_H
#define MICROMATH_FOUR_COLOR_EXTENSION_CODE_H
#include <array>
#include <utility>
#include <vector>
extern "C" {
#include "definitions/definition.h"
}
namespace fourcolor {
// Finite labelled diagram, with the boundary cycle implicit in ring order.
// graph = (interiorEdges, (boundaryGroups, interiorVertices)). Endpoints are
// pairs of paths into the corresponding balanced Boolean-bit tuple. Groups
// contain every boundary vertex, including those with no interior neighbors.
// Construction only defines terms; it neither admits nor proves any fact.
struct ExtensionCode {
    DefinitionState* state;
    Symbol cons,concat,graph;
    std::vector<unsigned> inside;
    std::vector<std::array<Symbol,2>> interior_paths,boundary_paths;
    ExtensionCode(DefinitionState*,unsigned vertices,const std::vector<unsigned>& ring,
                  const std::vector<std::pair<unsigned,unsigned>>& edges);
    Symbol boundary_bits(const std::vector<std::array<Symbol,2>>&,const std::vector<unsigned>& ring);
private:
    Symbol term(Symbol,Symbol,Symbol);
    Symbol pair(Symbol,Symbol);
    Symbol list(const std::vector<Symbol>&);
    Symbol tree(const std::vector<Symbol>&,size_t,size_t);
};
}
#endif
