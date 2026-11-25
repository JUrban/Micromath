#ifndef MICROMATH_FOUR_COLOR_CUBE_FACTS_H
#define MICROMATH_FOUR_COLOR_CUBE_FACTS_H
#include <memory>
#include <vector>
extern "C" {
#include "prover/core/theory.h"
}
namespace fourcolor {
// Native Boolean facts. No rounding, arithmetic, or graph assumptions.
// Each cube is its actual balanced conjunction, not an encoded list to scan.
class CubeFacts {
 struct Impl;std::unique_ptr<Impl> p;
public:
 CubeFacts();~CubeFacts();
 Symbol cube(const std::vector<Symbol>&);
 Symbol either(Symbol,Symbol);
 // Prepare the fixed Boolean schemas inside proof recording, once per compiler.
 void prepare();
 // Import a proved conflict between arbitrary predicates (e.g. partFit).
 // The actual native theorem must be False = And(P,Q); no body expansion.
 void import_conflict(Theorem);
 // Borrowed until destruction. Result: False = And(left,right).
 // A common complementary leaf must be supplied; the paths are certified.
 Theorem disjoint(Symbol left,Symbol right,Symbol positive);
 // Combine previously certified conflicts through a disjunction tree. Fails
 // if a needed pair of cube leaves has no checked conflict certificate.
 Theorem separate(Symbol,Symbol);
 uint64_t preparation()const;
 size_t memberships()const;
 size_t conflicts()const;
};
}
#endif
