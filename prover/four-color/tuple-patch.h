#ifndef MICROMATH_FOUR_COLOR_TUPLE_PATCH_PROOF_H
#define MICROMATH_FOUR_COLOR_TUPLE_PATCH_PROOF_H
#include <array>
#include <map>
extern "C" {
#include "prover/core/theory.h"
}
namespace fourcolor {
// Native projection/pair circuits only. Retains actual kernel application
// theorems; no Boolean, arithmetic or general definition search fallback.
class TuplePatchProof {
 std::map<std::array<Symbol,3>,Theorem> facts;
 Theorem save(Symbol,Symbol,Symbol,Theorem);
public:
 TuplePatchProof()=default;
 TuplePatchProof(const TuplePatchProof&)=delete;
 TuplePatchProof&operator=(const TuplePatchProof&)=delete;
 ~TuplePatchProof();
 Theorem apply(Symbol operation,Symbol source,Symbol replacements);
 void clear();
 size_t retained()const{return facts.size();}
};
}
#endif
