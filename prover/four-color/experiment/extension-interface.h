#ifndef MICROMATH_FOUR_COLOR_EXTENSION_INTERFACE_H
#define MICROMATH_FOUR_COLOR_EXTENSION_INTERFACE_H
#include "diagram-certificate.h"
#include "definitions/four-color/extension-code.h"
#include "../bit-path.h"
namespace fourcolor {
// Uniform experimental semantics. Per-graph evaluation and specialization are
// kernel proofs recorded after the challenge dump, never new admissions.
struct ExtensionInterface {
    struct Impl; Impl* impl;
    ExtensionInterface(ExtensionCode&,Symbol boundary_bits,DiagramAdmission);
    ~ExtensionInterface();
    Symbol occurrence() const;
    Symbol residual() const;
    void prepare_observations(FourColorScans*,Symbol seeds,Symbol goodness,Symbol proper);
    Theorem observation(unsigned palette,Symbol expected_filter);
    Symbol model() const;
    // Semantic codeGood(p0(model),p0(runtime)); the seed disjunction is only
    // its proved compiled representation, never a second semantic predicate.
    Symbol goodness_operation() const;
    BitPathLemmas path_lemmas() const; // already declared fixed prefix
    Theorem goodness(Symbol trace,Symbol second);
    // Check the semantic interior interpretation against the caller's exact
    // closed predicate, then return value = predicate(X,Y). Value may be false.
    // The same semantic application is reused by goodness compilation later.
    Theorem witness_check(Symbol coloring,Symbol predicate);
    std::string witness_report() const;
    uint64_t observation_calls=0,goodness_calls=0;
    // Subset of goodness_calls: compile graph/seed interpretation once at X,Y.
    uint64_t goodness_preparation_calls=0;
    // Declare only the fixed global interfaces, before recording.
    void prepare(Symbol check,Symbol collision,Symbol proper,Symbol bad);
    // Obtain true = check -> (bad -> collision); repeated lookup costs zero.
    Theorem prove();
    uint64_t calls=0;
    size_t cached_applications() const;
};
}
#endif
