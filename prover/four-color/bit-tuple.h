#ifndef MICROMATH_PROVER_FOUR_COLOR_BIT_TUPLE_H
#define MICROMATH_PROVER_FOUR_COLOR_BIT_TUPLE_H
#include "definitions/four-color/bit-tuple.h"
namespace fourcolor {
// Results live in the caller's scratch scope. Each is the exact kernel
// equation round(leaf[i]) = roundedProjection[i](X,Y), where projection is
// the one produced by the definitions-only constructor. Raw mode omits round.
// No claim of pair eta, distinct leaves, or Boolean-valued input is needed.
// The full result is the corresponding equation between the packed tuples.
struct BitTupleReadback {
    std::vector<Theorem> leaves;
    Theorem packed;
    size_t branches=0;
};
BitTupleReadback bit_tuple_readback(DefinitionState*,const std::vector<Symbol>&,
                                   bool rounded=true,bool application=false);
// application=true returns native facts value = selector(tuple,Y), with the
// selector built on X. These can seed a compiled-program substitution directly.
}
#endif
