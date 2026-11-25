#ifndef MICROMATH_FOUR_COLOR_SCALAR_BOUND_PROOF_H
#define MICROMATH_FOUR_COLOR_SCALAR_BOUND_PROOF_H
#include "structure-proof.h"
#include <functional>
#include "scalar-count.h"
std::vector<GroundEquation> scalar_bound_equations(DefinitionState*);
fourcolor::ScalarCountLaws scalar_count_load_laws(StructureProof*);
// Bounded host-only proposal. Every selected pair still needs a kernel proof.
std::vector<std::vector<unsigned>> scalar_count_partition(const std::vector<std::vector<int>>&,unsigned);
struct ScalarCountTableView {int node;Theorem equation;};
// Caller keeps count/fit/list constructors folded. Equation is native
// sum(node) = localPatternCount(table,observation), with scratch lifetime.
ScalarCountTableView scalar_count_table_view(StructureProof*,fourcolor::ScalarCounts&,Symbol,Symbol,bool missing=false);
// Prove upper(state,table,limit) directly. The callback proposes a separating
// coordinate; its range/disjointness is then proved by ground readback.
// Returns zero if the bounded grouping search finds no cover. No kernel work
// or admission substitutes for a missing cover.
Theorem scalar_bound_prove(StructureProof*,Symbol state,Symbol table,unsigned limit,
 const std::function<int(Symbol,Symbol)>&);
#endif
