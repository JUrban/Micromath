#include "assembly.h"
extern "C" {
#include "internal.h"
#include "definitions/four-color/four-color.h"
#include "definitions/four-color/presentation-root.h"
#include "definitions/arithmetic.h"
#include "prover/core/record.h"
}
namespace fourcolor {
Symbol assembly_number(DefinitionState*s,unsigned n){
 Symbol succ=require_natural_successor(s),v=boolean.False;
 while(n--)v=unary(succ,v);
 return v;
}
Theorem assembly_minimality_reduction(DefinitionState*s){
 Symbol none=require_no_minimal_map(s),color=require_combinatorial_four_color(s);
 Theorem law=four_color_finitary_fact(s,"minimal-counterexample-reduction",X,Y);
 return proof_as_application(proof_equation(law),boolean.Impl,none,color);
}
AssemblyLaws assembly_finitary_laws(DefinitionState*s){
 Symbol interval=require_excluded_degree_interval(s),outside=require_excluded_degree_outside(s);
 Symbol excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY),succ=require_natural_successor(s);
 Symbol all=require_all_degrees_excluded(s),positive=require_minimal_positive_charge(s);
 Symbol none=require_no_minimal_map(s);
 auto law=[&](const char* name,Symbol op,Symbol x,Symbol y){
  Theorem fact=four_color_finitary_fact(s,name,X,Y);
  return proof_as_application(proof_equation(fact),op,x,y);
 };
 AssemblyLaws laws{};
 laws.empty=law("excluded-degree-interval-empty",interval,X,X);
 Symbol inside=term(interval,X,Y);
 laws.step=law("excluded-degree-interval-step",boolean.Impl,both(inside,unary(excluded,Y)),
  term(interval,X,unary(succ,Y)));
 laws.cover=law("excluded-degree-cover",boolean.Impl,both(term(outside,X,Y),inside),all);
 laws.eliminate=law("excluded-degree-eliminate",boolean.Impl,both(positive,all),none);
 return laws;
}
Theorem assembly_positive_charge(DefinitionState*s){
 const DefinitionChallenge*c=four_color_finitary_challenge("minimal-positive-charge");
 theory_require(four_color_finitary_proof_available(c),"required proof provider: minimal-positive-charge");
 Theorem fact=proof_equation(require_four_color_finitary_theorem(s,c));
 theory_require(get_thm(fact)->f==require_minimal_positive_charge(s),"minimal positive-charge endpoint");
 return fact;
}
namespace {
void exact(Theorem t,Symbol guard,Symbol claim){
 theory_require(t!=0,"missing four-color assembly fact");ThmBody h=*get_thm(t);
 theory_require(h.out==boolean.True&&h.f==boolean.Impl&&h.x==guard&&h.y==claim,
                "four-color assembly fact has wrong guard/degree/statement");
}
Theorem apply(Theorem schema,Theorem fact,Symbol premise,Symbol conclusion){
 ThmBody h=*get_thm(fact);exact(fact,h.x,premise);
 exact(schema,premise,conclusion);
 return bool_implication_transitive(fact,schema);
}
}
Theorem assemble_four_color(DefinitionState*s,const AssemblyLaws&laws,const AssemblyInput&in,
                           bool geometric,AssemblyCost*cost){
 ScratchMark mark=theory_scratch_mark();AssemblyCost used;
 Symbol interval=require_excluded_degree_interval(s),outside=require_excluded_degree_outside(s),
 excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY),succ=require_natural_successor(s),
 all=require_all_degrees_excluded(s),positive=require_minimal_positive_charge(s),
 none=require_no_minimal_map(s),color=require_combinatorial_four_color(s);
 Symbol lo=assembly_number(s,5),hi=assembly_number(s,12),at=lo;
 exact(in.outside,in.guard,term(outside,lo,hi));exact(in.positive,in.guard,positive);
 for(unsigned i=0;i<7;++i){exact(in.degrees[i],in.guard,unary(excluded,at));at=unary(succ,at);}
 theory_require(at==hi,"degree interval endpoint");
 uint64_t start=record_proof_input_steps();
 fol_prove_unary(excluded);fol_prove_constant(all);
 ProofConstructorScope scope;proof_constructors_begin(&scope);
 for(Symbol op:{interval,outside,excluded,succ})proof_recipes_add_constructor(op);
 used.preparation=record_proof_input_steps()-start;start=record_proof_input_steps();
 Theorem fact=proof_application_instantiate_facts(laws.empty,lo,Y,0,nullptr);
 ThmBody empty=*get_thm(fact);
 theory_require(empty.out==boolean.True&&empty.f==interval&&empty.x==lo&&empty.y==lo,"empty degree interval instance");
 fact=logic_from_truth(in.guard,proof_equation(fact));at=lo;
 for(unsigned i=0;i<7;++i){
  Symbol before=term(interval,lo,at),atom=unary(excluded,at),next=unary(succ,at),after=term(interval,lo,next);
  Theorem rule=proof_application_instantiate_facts(laws.step,lo,at,0,nullptr);
  fact=apply(rule,bool_implications_conjoin(fact,in.degrees[i]),both(before,atom),after);at=next;
 }
 used.interval=record_proof_input_steps()-start;start=record_proof_input_steps();
 Theorem rule=proof_application_instantiate_facts(laws.cover,lo,hi,0,nullptr);
 fact=apply(rule,bool_implications_conjoin(in.outside,fact),both(term(outside,lo,hi),term(interval,lo,hi)),all);
 used.cover=record_proof_input_steps()-start;start=record_proof_input_steps();
 fact=apply(laws.eliminate,bool_implications_conjoin(in.positive,fact),both(positive,all),none);
 used.eliminate=record_proof_input_steps()-start;start=record_proof_input_steps();
 fact=apply(laws.minimal,fact,none,color);
 used.minimal=record_proof_input_steps()-start;start=record_proof_input_steps();
 if(geometric){
  Symbol challenge=definition_require(s,&four_color_challenge("four-color")->recipe);
  fact=apply(laws.geometric,fact,color,challenge);
 }
 used.geometric=record_proof_input_steps()-start;
 proof_constructors_end(&scope);
 if(cost)*cost=used;
 return theory_scratch_return(mark,fact);
}
}
