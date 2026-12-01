#ifndef MICROMATH_FOUR_COLOR_CHECKPOINT_H
#define MICROMATH_FOUR_COLOR_CHECKPOINT_H
#include "structure-proof.h"
#include "prover/four-color/exclusion-catalog.h"
#include <array>
#include <memory>
namespace fourcolor {
void install_crash_diagnostics();
struct CheckpointState {
 unsigned stage=0;
 uint64_t bytes=0,reflection_calls=0,uniform_calls=0,presentation_calls=0,preparation_calls=0;
 uint64_t startup_calls=0,assembly_preparation_calls=0;
 Theorem cap=0;
 std::array<Theorem,7> degrees{};
 std::vector<Theorem> facts;
};
/* Untrusted producer continuation. The Python driver commits it only after
 * saving all preceding proof bytes. Both checkers still replay from axioms. */
class BatchCheckpoint {
 struct Impl;std::unique_ptr<Impl> p;
public:
 BatchCheckpoint(const std::string& directory,FILE *destination);
 ~BatchCheckpoint();
 FILE *output()const;
 void save(CheckpointState&,StructureSourceStore&,ExclusionCatalog&);
 void load(const std::string& state,CheckpointState&,StructureSourceStore&,ExclusionCatalog&);
};
}
#endif
