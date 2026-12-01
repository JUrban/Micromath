#ifndef MICROMATH_FOUR_COLOR_EXPERIMENT_FINAL_ASSEMBLY_H
#define MICROMATH_FOUR_COLOR_EXPERIMENT_FINAL_ASSEMBLY_H
#include "assembly-laws.h"
extern "C" {
#include "definitions/four-color/uniform-bound.h"
#include "definitions/four-color/finitary.h"
#include "prover/core/record.h"
#include "prover/logic/guarded.h"
}
namespace fourcolor {
/* Final consumer of the outside bound and the seven degree exclusions.
 * The combinatorial path prepares its ordinary mathematics inside recording. */
struct FinalAssembly {
 DefinitionState*s;AssemblyLaws laws{};Theorem positive=0;
 bool geometric;
 Symbol target,outside;std::array<Symbol,7> degrees;
 AssemblyCost cost{};
 uint64_t minimality_preparation=0;
 FinalAssembly(DefinitionState*state,DiagramAdmission admit,bool drawing=true):s(state),geometric(drawing){
  if(geometric){
   laws=declare_assembly_laws(s,admit,true);
   positive=admit(boolean.True,require_minimal_positive_charge(s),X,Y,
                  "Euler positive charge under antisymmetric transfers (global)");
   target=definition_require(s,&four_color_challenge("four-color")->recipe);
  }else target=require_combinatorial_four_color(s);
  outside=four_color_uniform_bound_require(s,UB_RANGE);
  Symbol excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY);
  for(unsigned i=0;i<7;++i)degrees[i]=unary(excluded,assembly_number(s,5+i));
 }
 static void exact(Theorem fact,Symbol expected){
  theory_require(fact!=0,"missing final four-color component");ThmBody h=*get_thm(fact);
  theory_require(h.out==boolean.True&&h.f==expected&&h.x==X&&h.y==Y,
                 "final four-color component has wrong degree or retained hypotheses");
 }
 Symbol guard(unsigned count){
  theory_require(count>=1&&count<=7,"final degree prefix length");
  if(count==7)return boolean.True;
  Symbol result=degrees[6];for(unsigned i=6;i-->count;)result=term(boolean.And,degrees[i],result);
  return result;
 }
 Symbol challenge(unsigned count){return count==7?target:term(boolean.Impl,guard(count),target);}
 static void prepare_finitary(DefinitionState* s){
  ScratchMark mark=theory_scratch_mark();
  (void)assembly_positive_charge(s);
  (void)assembly_finitary_laws(s);
  (void)assembly_minimality_reduction(s);
  theory_scratch_reset(mark);
 }
 Theorem finish(const std::array<Theorem,7>&facts,Theorem cap,unsigned count=7){
  if(!geometric){
   laws=assembly_finitary_laws(s);
   positive=assembly_positive_charge(s);
  }
  exact(cap,outside);AssemblyInput input{};input.guard=guard(count);
  input.outside=logic_from_truth(input.guard,cap);
  input.positive=logic_from_truth(input.guard,positive);
  for(unsigned i=0;i<7;++i){
   if(i<count){exact(facts[i],degrees[i]);input.degrees[i]=logic_from_truth(input.guard,facts[i]);}
   else input.degrees[i]=logic_extract(input.guard,degrees[i]); // retained, never asserted
  }
  AssemblyLaws proved=laws;
  uint64_t before=record_proof_input_steps();
  proved.minimal=assembly_minimality_reduction(s);
  minimality_preparation=record_proof_input_steps()-before;
  Theorem result=assemble_four_color(s,proved,input,geometric,&cost);
  result=proof_equation(count==7?logic_close(result):result);
  exact(result,challenge(count));
  // A cached result need not be the recorder's last step.
  Theorem end=theory_scratch_reserve(4);
  theory_require(rule_proj1(X,Y,end)&&rule_proj2(X,Y,end+1)&&rule_refl(boolean.True,end+2)&&
      rule_substitute1(result,end,end+1,end+2,end+3),"final four-color theorem");
  return end+3;
 }
};
}
#endif
