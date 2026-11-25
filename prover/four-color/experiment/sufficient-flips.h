#ifndef FOUR_COLOR_EXPERIMENT_SUFFICIENT_FLIPS_H
#define FOUR_COLOR_EXPERIMENT_SUFFICIENT_FLIPS_H
#include <array>
#include <map>
#include <vector>
#include "diagram-certificate.h"
#include "prover/four-color/covers.h"
extern "C" {
#include "prover/four-color/flips.h"
}
namespace fourcolor {
// Isolated prototype. Schemas are uniform in word/length/mask/move collection;
// no rule-, boundary-, or cover-specific fact is admitted here.
struct SufficientFlips {
    struct Impl;
    Impl* impl;
    SufficientFlips(DefinitionState*,FourColorScans*,FourColorFlips*,CoverDefinitions*,Symbol good,DiagramAdmission,ExtensionInterface* interfaces=nullptr);
    ~SufficientFlips();
    // Move collection is a balanced list-concatenation tree. All code is data.
    Symbol moves(const std::vector<std::array<unsigned,2>>& mask_palette);
    // Prepare shared interpreter vocabulary after the ordinary proof scopes.
    void begin(FourColorScanProofs*);
    // Returns P=And(good,P), P=count && balanced predecessor conjunction.
    Theorem prove(unsigned direction,unsigned length,unsigned pairs,Symbol moves,Symbol expected, CoverProofs&);
    uint64_t calls=0,repeat_calls=0;
    uint64_t polynomial_steps=0,cover_steps=0,coverage_steps=0,rule_steps=0;
    std::string report() const;
};
}
#endif
