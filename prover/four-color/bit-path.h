#ifndef MICROMATH_FOUR_COLOR_BIT_PATH_H
#define MICROMATH_FOUR_COLOR_BIT_PATH_H
#include "bit-tuple.h"
#include <memory>
#include <cstdint>
namespace fourcolor {
/* Native fixed equations, with A=diagramBitAt and cons=listCons:
 * X = A(false,X)
 * A(X,p0(Y)) = A(cons(false,X),Y)
 * A(X,p1(Y)) = A(cons(true,X),Y).
 * The compiler borrows these library laws: they must outlive it. It never
 * declares assumptions or transfers them to disposable theorem ownership.
 * An all-zero input requests the ordinary getters on construction. */
struct BitPathLemmas {Theorem empty,left,right;};
// Definitions only, safe before the challenge snapshot.
void prepare_bit_path_definitions(DefinitionState*);
// Shared ordinary proofs. Call after starting proof recording.
BitPathLemmas require_bit_path_laws(DefinitionState*);
struct BitPathCost {uint64_t preparation=0,readback=0,instances=0;size_t paths=0;};
class BitPathCompiler {
 struct Impl;std::unique_ptr<Impl> p;
public:
 BitPathCompiler(DefinitionState*,BitPathLemmas);
 ~BitPathCompiler();
 // Results are scratch native facts leaf[i] = diagramBitAt(paths[i],tuple).
 // The tuple packs the supplied leaves exactly (round before calling if needed).
 // Empty/uneven tuples, duplicate leaves and arbitrary function values work.
 std::vector<Theorem> read(const std::vector<Symbol>&paths,const std::vector<Symbol>&leaves);
 BitPathCost cost()const;
};
}
#endif
