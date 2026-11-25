#ifndef FOUR_COLOR_DIAGRAM_CERTIFICATE_H
#define FOUR_COLOR_DIAGRAM_CERTIFICATE_H
#include <string>
#include <vector>
extern "C" {
#include "prover/core/theory.h"
#include "prover/four-color/compatibility.h"
#include "prover/four-color/observations.h"
}
struct StructureProof;
namespace fourcolor {struct BoundaryLemmas;struct CandidateInputCost;}
struct DiagramContext;
DiagramContext* diagram_context_create();
void diagram_context_select(DiagramContext*);
void diagram_context_destroy(DiagramContext*);
// Isolated admitted-interface experiment. No ordinary axiom builder is used
// for these admissions. All admissions must precede proof recording.
using DiagramAdmission = Theorem (*)(Symbol,Symbol,Symbol,Symbol,const char*);
using DiagramUncons = Theorem (*)(Symbol,unsigned*,Symbol*);
namespace fourcolor {struct ExtensionInterface;}
fourcolor::ExtensionInterface* diagram_global_interfaces();
uint64_t diagram_global_fingerprint();
size_t diagram_audit_admissions(const std::vector<Theorem>&);
void diagram_extension_setup(DefinitionState*);
void diagram_setup(const std::string&,Symbol,const Symbol*,DiagramAdmission,DiagramUncons);
// Optional defined compatibility provider. Without it, retain the old
// experimental admissions for controlled comparison.
void diagram_native_setup(DefinitionState *,FourColorScans *);
void diagram_native_bind_proofs(FourColorScanProofs *);
uint64_t diagram_native_calls();
void diagram_native_end();
void diagram_compatibility_setup(DefinitionState *,FourColorScans *);
void diagram_compatibility_bind_proofs(FourColorScanProofs *);
uint64_t diagram_compatibility_calls();
void diagram_compatibility_end();
void diagram_seed_prepare(const std::string&);
// Defines goodness from the shared seed predicate and an opaque residual predicate.
Symbol diagram_prepare(Symbol* goodness);
// Actual coloring objects, for structural verification before proof recording.
Symbol diagram_encoding_code();
Symbol diagram_encoding_contracts();
// Optional semantic endpoint for the checked structure + coloring pipeline.
// No new assumptions here; laws are declared in the fixed experimental prefix.
Symbol diagram_candidate_challenge(StructureProof*);
Theorem diagram_candidate_compile(StructureProof*,fourcolor::BoundaryLemmas,
                                  fourcolor::CandidateInputCost*);
Theorem diagram_seed(const std::string&,Symbol,Theorem);
void diagram_target(const std::string&,Symbol,Theorem);
Theorem diagram_replay(const std::string&);
std::string diagram_report();
#endif
