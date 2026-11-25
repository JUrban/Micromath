#ifndef MICROMATH_FOUR_COLOR_DIAGRAM_INPUT_H
#define MICROMATH_FOUR_COLOR_DIAGRAM_INPUT_H
#include "extension-code.h"
#include <cstdint>
namespace fourcolor {
// A compiled Boolean problem, quantified over ONE balanced tuple of bits.
// This is a definition, not an assertion that the clauses encode a graph.
// The structural/semantic compiler must establish that separate obligation.
struct DiagramInputBody {
    Symbol proper, bad;
    std::vector<std::array<Symbol,2>> bits;
    std::vector<std::array<Symbol,4>> atoms;
    std::vector<Symbol> clauses;
};
struct DiagramInput : DiagramInputBody {
    Symbol predicate, witness, excluded, graph_code;
    DiagramInput(ExtensionCode&,unsigned vertices,const std::vector<unsigned>& ring,
                 const std::vector<std::vector<int64_t>>& clauses);
    DiagramInputBody at(ExtensionCode&,Symbol root) const;
    // Uses the supplied raw bits, rounding each once. This is the semantic
    // compiler's target form after packing an arbitrary coloring's two bits.
    DiagramInputBody from_bits(ExtensionCode&,const std::vector<Symbol>&) const;
private:
    unsigned vertices;
    std::vector<unsigned> ring;
    std::vector<std::vector<int64_t>> input;
    DiagramInputBody build(ExtensionCode&,const std::vector<Symbol>& rounded,Symbol graph) const;
};
}
#endif
