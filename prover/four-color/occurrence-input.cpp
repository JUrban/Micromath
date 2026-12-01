#include "occurrence-input.h"
#include "candidate-input.h"
extern "C" {
#include "internal.h"
#include "definitions/four-color/occurrence-input.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/four-color/exclusion.h"
#include "definitions/four-color/encoding.h"
#include "definitions/four-color/structure.h"
#include "prover/core/lemma-store.h"
#include "prover/core/record.h"
}
namespace fourcolor {
namespace {
void constructors(DefinitionState*s,ProofConstructorScope*scope){
 proof_constructors_begin(scope);
 for(Symbol op:{require_encoding_occurrence_transport(s),require_encoding_occurrence_premises(s),
   require_encoding_color_candidates(s),require_configuration_excluded(s),require_diagram_color_candidate(s),
   four_color_structure_require(s,SC_CHECK),four_color_structure_require(s,SC_CONCLUSION),
   four_color_encoding_require(s,AD_CONCLUSION),four_color_encoding_require(s,AD_CONTRACT_SET)})
  proof_recipes_add_constructor(op);
}
}
Theorem require_occurrence_input_law(DefinitionState*s){
 Theorem proof=four_color_finitary_fact(s,"encoding-occurrence-transport",X,Y);
 return proof_as_application(proof,require_encoding_occurrence_transport(s),X,Y);
}
Theorem occurrence_candidate(DefinitionState*s,StructureProof*p,Theorem transport){
 ScratchMark mark=theory_scratch_mark();auto d=structure_occurrence_input(p);
 ProofConstructorScope scope;constructors(s,&scope);
 theory_require(d.checked&&d.structural&&d.encoded,"occurrence requires all checked structural facts");
 Symbol order=structure_palette_input(p).order;
 Theorem rule=proof_template_instantiate(transport,d.encoding,order);
 rule=proof_trans(rule,opened(require_encoding_occurrence_transport(s),d.encoding,order));
 ThmBody imp=view(get_thm(rule)->f,boolean.Impl);
 rule=proof_as_application(rule,boolean.Impl,imp.x,imp.y);
 Theorem inner=bool_implications_conjoin(logic_from_truth(boolean.True,d.structural),logic_from_truth(boolean.True,d.encoded));
 Theorem facts=bool_implications_conjoin(logic_from_truth(boolean.True,d.checked),inner);
 facts=logic_close(facts);
 Theorem named=opened(require_encoding_occurrence_premises(s),d.encoding,d.encoding);
 theory_require(get_thm(facts)->f==get_thm(named)->f,"exact checked occurrence premises");
 facts=proof_trans(facts,proof_symm(named));
 Theorem result=logic_close(logic_change_guard(rule,proof_symm(facts)));
 ThmBody target=view(imp.y,boolean.Impl);
 result=proof_as_application(result,boolean.Impl,target.x,target.y);
 proof_constructors_end(&scope);return theory_scratch_return(mark,result);
}
namespace {
struct Witness {Symbol candidates,candidate,body,target;};
Theorem witness_derive(void*data){
 auto&w=*static_cast<Witness*>(data);FolFold fold;fol_fold_begin(&fold,w.candidate);
 Theorem value=fol_value(quant_choice(w.body),w.body);
 Theorem round=ite_rewrite(value,proof_refl(boolean.True),proof_refl(boolean.False));
 Theorem result=proof_trans(proof_equation(theory_node(w.candidates).definition),quant_exists_witness(w.body));
 result=proof_trans(result,round);
 ThmBody call=view(get_thm(value)->f,w.candidate);
 result=proof_trans(result,proof_symm(candidate_rounding(w.candidate,call.x,call.y)));
 fol_fold_end(&fold);return result;
}
Theorem candidate_witness(DefinitionState*s,Symbol encoding,Symbol order,OccurrenceClosureCost&cost){
 uint64_t before=record_proof_input_steps();
 Witness w{};w.candidates=require_encoding_color_candidates(s);w.candidate=require_diagram_color_candidate(s);
 ThmBody d=*get_thm(theory_node(w.candidates).definition);
 theory_require(d.f==quantifiers.Exists,"candidate existential definition");w.body=d.x;
 // Derive context evaluation once, before instantiating with a large graph.
 ThmBody body=view(w.body,w.candidate),lift=view(body.x,context.Lift);
 w.target=term(w.candidate,lift.x,quant_choice(w.body));
 Theorem law=lemma_require("lemma.fourcolor.encoding-candidate-witness.v1",{w.candidates,w.target,X,Y},witness_derive,&w);
 cost.preparation=record_proof_input_steps()-before;before=record_proof_input_steps();
 Theorem result=proof_template_instantiate(law,encoding,order);
 cost.instantiation=record_proof_input_steps()-before;return result;
}
}
Theorem occurrence_exclude(DefinitionState*s,Theorem occurrence,Theorem no_candidate,OccurrenceClosureCost*cost){
 uint64_t before=record_proof_input_steps();OccurrenceClosureCost used;
 ScratchMark mark=theory_scratch_mark();ThmBody imp=*get_thm(occurrence);
 ProofConstructorScope scope;constructors(s,&scope);
 theory_require(imp.out==boolean.True&&imp.f==boolean.Impl,"occurrence implication");
 ThmBody set=view(imp.y,require_encoding_color_candidates(s));
 Theorem witness=candidate_witness(s,set.x,set.y,used);
 ThmBody call=view(get_thm(witness)->f,require_diagram_color_candidate(s));
 Theorem negative=proof_equation(proof_template_instantiate(no_candidate,X,call.y));
 Symbol neg=unary(boolean.Not,get_thm(witness)->f);
 negative=proof_trans(negative,fol_equal(get_thm(negative)->f,neg));
 theory_require(get_thm(negative)->out==boolean.True&&get_thm(negative)->f==neg,"actual candidate witness refuted");
 Theorem not_exists=proof_trans(negative,proof_symm(proof_congruence(boolean.Not,witness,witness)));
 Theorem result=logic_refute(occurrence,logic_from_truth(imp.x,not_exists));
 ThmBody not_excluded=view(imp.x,boolean.Not);
 result=proof_trans(proof_equation(result),proof_equation_symm(proof_instantiate(boolean.involution,not_excluded.x,Y)));
 proof_constructors_end(&scope);
 used.closure=record_proof_input_steps()-before-used.preparation-used.instantiation;
 if(cost)*cost=used;
 return theory_scratch_return(mark,result);
}
}
