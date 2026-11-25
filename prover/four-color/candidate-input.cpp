#include "candidate-input.h"
#include "input-compiler.h"
extern "C" {
#include "internal.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/boundary-input.h"
#include "definitions/four-color/decoded.h"
#include "definitions/set-theory.h"
#include "definitions/lists.h"
#include "prover/core/record.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/boolean-prover.h"
}
namespace fourcolor {
namespace {
struct Regroup {Symbol candidate,semantic,guard,target,atoms[4];};
Theorem regroup(void*data){
 auto&r=*static_cast<Regroup*>(data);Theorem a=opened(r.candidate,X,Y);
 Theorem b=proof_congruence(boolean.And,proof_refl(r.guard),opened(r.semantic,unary(boolean.P0,X),Y));
 Symbol regrouped=term(boolean.And,r.guard,term(boolean.And,r.atoms[0],r.atoms[3]));
 Theorem middle=boolean_equation(get_thm(a)->f,regrouped,4,r.atoms);
 // Align only the fixed definition's explicit projection applications.
 // This is once-only schema preparation, never a per-graph semantic unfold.
 Theorem alignment=fol_match(regrouped,get_thm(b)->f);
 theory_require(alignment,"candidate boundary regrouping projections");
 return proof_trans(proof_trans(proof_trans(a,middle),alignment),proof_symm(b));
}
Theorem candidate_equation(DefinitionState*s){
 Regroup r{};r.candidate=require_diagram_color_candidate(s);r.semantic=require_semantic_boundary_bad(s);
 ThmBody h=*get_thm(theory_node(r.candidate).definition);theory_require(h.f==boolean.And,"candidate conjunction definition");
 r.atoms[0]=h.x;h=view(h.y,boolean.And);r.atoms[1]=h.x;h=view(h.y,boolean.And);r.atoms[2]=h.x;r.atoms[3]=h.y;
 r.guard=term(boolean.And,r.atoms[1],r.atoms[2]);
 r.target=term(boolean.And,r.guard,term(r.semantic,unary(boolean.P0,X),Y));
 return lemma_require("lemma.fourcolor.semantic-candidate-input.v1",{r.candidate,r.target,X,Y},regroup,&r);
}
Theorem rounded_candidate(void*data){return logic_proposition(*static_cast<Symbol*>(data));}
}
Theorem candidate_rounding(Symbol candidate,Symbol args,Symbol colors){
 Theorem law=lemma_require("lemma.fourcolor.semantic-candidate-rounded.v1",
   {candidate,ite_round(candidate),X,Y},rounded_candidate,&candidate);
 return proof_template_instantiate(law,args,colors);
}
Theorem compile_candidate_input(DefinitionState*s,StructureProof*p,ExtensionCode&code,
 const DiagramInput&input,Symbol colors,BoundaryLemmas laws,CandidateInputCost*cost){
 ScratchMark scratch=theory_scratch_mark();ProofConstructorScope vocabulary;proof_constructors_begin(&vocabulary);
 CandidateInputCost used;auto data=structure_color_input(p);auto order=structure_palette_input(p);
 Symbol apply=require_graph_apply(s),low=require_color_low(s),high=require_color_high(s),candidate=require_diagram_color_candidate(s);
 std::vector<Symbol> bits;for(Symbol name:data.names){Symbol value=term(apply,colors,name);bits.push_back(unary(low,value));bits.push_back(unary(high,value));}
 auto body=input.from_bits(code,bits);
 Theorem clauses=compile_semantic_input(s,p,colors,body,&used.clauses);
 auto before=record_proof_input_steps();BoundaryInputCompiler boundary(s,laws);auto b=boundary.compile(code.graph,colors);
 used.boundary=record_proof_input_steps()-before;
 theory_require(b.bits==code.boundary_bits(body.bits,data.ring),"semantic boundary uses actual input bits");
 before=record_proof_input_steps();DiagramInputCompiler evaluator(code,input);used.context=record_proof_input_steps()-before;
 before=record_proof_input_steps();Theorem packed=evaluator.pack(bits);used.packing=record_proof_input_steps()-before;
 before=record_proof_input_steps();
 for(Symbol op:{candidate,require_semantic_boundary_bad(s),require_graph_contract_coloring(s),require_palette_normal(s),
                require_diagram_code_graph(s),require_diagram_code_bad(s),require_diagram_code_valid(s),require_diagram_trace(s),
                require_diagram_decode(s),require_diagram_code_ring(s),require_trace_space(s),require_diagram_code_good(s),
                require_list_length(s)})proof_recipes_add_constructor(op);
 Symbol args=term(boolean.Pair,code.graph,term(boolean.Pair,data.contract_set,order.order));
 Symbol condition=term(candidate,args,colors);
 Theorem grouping=proof_template_instantiate(candidate_equation(s),args,colors);
 Theorem assumptions=logic_rewrite(logic_assume(condition),grouping);
 Theorem cnf=bool_implication_transitive(logic_and_left(assumptions),clauses);
 Theorem bad=logic_rewrite_reverse(logic_and_right(assumptions),b.bad);
 Theorem program=bool_implications_conjoin(bad,cnf);
 theory_require(get_thm(program)->y==body.bad,"candidate actual Boolean program");
 // Round the established implication, not every clause of the large program.
 // Only the fixed candidate predicate needs a roundedness proof, prepared once.
 Theorem rounded_program=proof_trans(proof_symm(ite_true(boolean.True,boolean.False)),
   ite_rewrite(proof_equation(program),proof_refl(boolean.True),proof_refl(boolean.False)));
 rounded_program=proof_trans(rounded_program,ite_round_boolean(boolean.Impl,condition,body.bad));
 program=proof_as_application(rounded_program,boolean.Impl,ite_round(condition),ite_round(body.bad));
 program=logic_change_guard(program,proof_symm(candidate_rounding(candidate,args,colors)));
 Theorem proposition=proof_symm(ite_round_definition(body.bad));
 Theorem rounded=proof_congruence(conditional.RoundBool,packed,packed);
 Theorem conversion=proof_trans(proposition,proof_symm(rounded));
 Symbol witness=bit_tuple(s,bits);
 conversion=proof_trans(conversion,ite_round_definition(ctx_let(witness,input.predicate)));
 program=logic_rewrite(program,conversion);
 Theorem intro=quant_exists_intro(witness,input.predicate);
 Theorem result=bool_implication_transitive(program,intro);
 used.closure=record_proof_input_steps()-before;
 proof_constructors_end(&vocabulary);if(cost)*cost=used;return theory_scratch_return(scratch,result);
}
}
