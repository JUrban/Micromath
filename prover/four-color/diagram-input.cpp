#include "diagram-input.h"
extern "C" {
#include "prover/logic/fol.h"
#include "prover/core/record.h"
}
namespace fourcolor {
Theorem diagram_input_refute(DefinitionState* state,const DiagramInput& input,
                             Theorem refutation,DiagramSelectionCost* cost) {
    ThmBody h=*get_thm(refutation);
    theory_require(h.out==boolean.False&&h.f==input.bad&&h.x==X&&h.y==Y,
                   "selected diagram refutation must concern the actual chosen input");
    ScratchMark mark=theory_scratch_mark();
    DiagramSelectionCost measured;
    Theorem evaluated=diagram_input_evaluate(state,input,input.witness,input.bad,&measured);
    uint64_t begin=record_proof_input_steps();
    Theorem zero=proof_trans(evaluated,proof_symm(refutation));
    Theorem rounded=proof_congruence(conditional.RoundBool,zero,zero);
    rounded=proof_trans(rounded,proof_trans(ite_round_definition(boolean.False),
                                         ite_false(boolean.True,boolean.False)));
    Theorem empty=proof_trans(quant_exists_witness(input.predicate),
        proof_trans(proof_symm(ite_round_definition(ctx_let(input.witness,input.predicate))),rounded));
    Theorem not_empty=proof_congruence(boolean.Not,empty,empty);
    not_empty=proof_trans(not_empty,proof_symm(proof_equation(theory_node(boolean.True).definition)));
    Theorem answer=proof_symm(not_empty);
    h=*get_thm(answer);
    theory_require(h.out==boolean.True&&h.f==input.excluded&&h.x==X&&h.y==Y,
                   "selected diagram existential conclusion");
    measured.closure=record_proof_input_steps()-begin;
    if(cost)*cost=measured;
    return theory_scratch_return(mark,answer);
}
}
