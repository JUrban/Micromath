#ifndef MICROMATH_FOUR_COLOR_INPUT_COMPILER_H
#define MICROMATH_FOUR_COLOR_INPUT_COMPILER_H
#include "definitions/four-color/diagram-input.h"
namespace fourcolor {
struct InputCompilerCost {
    uint64_t context=0,body=0,readback=0,substitution=0;
    size_t applied_nodes=0;
};
// Proves the assignment-layout part of the semantic compiler:
// let(pack(bits),P) = the actual clauses/bad-boundary program on round(bits).
// This does NOT assert that those clauses express contracted coloring or lex
// order. That separate compiler obligation must precede graph exclusion.
// Context transport is prepared once for the whole program; each subsequent
// assignment uses only native kernel substitutions and shared tuple readback.
class DiagramInputCompiler {
    ExtensionCode& code;
    const DiagramInput& input;
    Theorem value_template=0;
public:
    InputCompilerCost cost;
    DiagramInputCompiler(ExtensionCode&,const DiagramInput&);
    ~DiagramInputCompiler();
    DiagramInputCompiler(const DiagramInputCompiler&)=delete;
    DiagramInputCompiler& operator=(const DiagramInputCompiler&)=delete;
    // Scratch result; supplied bit functions may depend on either X or Y.
    Theorem pack(const std::vector<Symbol>&);
};
}
#endif
