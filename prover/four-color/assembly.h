#ifndef MICROMATH_FOUR_COLOR_PROOF_ASSEMBLY_H
#define MICROMATH_FOUR_COLOR_PROOF_ASSEMBLY_H
#include <array>
extern "C" {
#include "definitions/four-color/assembly.h"
#include "prover/core/theory.h"
}
namespace fourcolor {
/* Borrowed fixed mathematical theorems. The experimental provider lives
 * elsewhere; this module never admits facts. Positive-charge existence must
 * be supplied as evidence, just like the seven computational degree results. */
struct AssemblyLaws {Theorem empty,step,cover,eliminate,minimal,geometric;};
struct AssemblyInput {
 Symbol guard;
 Theorem outside,positive;
 std::array<Theorem,7> degrees;
};
struct AssemblyCost {uint64_t preparation=0,interval=0,cover=0,eliminate=0,minimal=0,geometric=0;};
Symbol assembly_number(DefinitionState*,unsigned);
/* Prove the four graph-independent finitary interfaces while recording. */
AssemblyLaws assembly_finitary_laws(DefinitionState*);
Theorem assembly_positive_charge(DefinitionState*);
/* Fetch the proved finitary minimality reduction while recording. */
Theorem assembly_minimality_reduction(DefinitionState*);
/* All input facts must be native True=Impl(guard,exact claim).
 * Output True=Impl(guard,original four-color challenge), or combinatorial
 * endpoint if geometric=false. Missing/mismatched facts fail. */
Theorem assemble_four_color(DefinitionState*,const AssemblyLaws&,const AssemblyInput&,
                           bool geometric,AssemblyCost* =nullptr);
}
#endif
