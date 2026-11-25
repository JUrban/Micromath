#ifndef MICROMATH_FOUR_COLOR_EXPERIMENT_ASSEMBLY_LAWS_H
#define MICROMATH_FOUR_COLOR_EXPERIMENT_ASSEMBLY_LAWS_H
#include "../assembly.h"
#include "diagram-certificate.h"
extern "C" {
#include "prover/logic/bool.h"
#include "definitions/four-color/four-color.h"
#include "definitions/four-color/presentation-root.h"
#include "definitions/arithmetic.h"
}
namespace fourcolor {
/* Fixed graph-independent mathematical interfaces, declared BEFORE any
 * degree witnesses are read. No concrete degree exclusion, positive-charge
 * theorem or final four-color theorem is asserted here. */
inline AssemblyLaws declare_assembly_laws(DefinitionState*s,DiagramAdmission admit,bool geometric){
 Symbol interval=require_excluded_degree_interval(s),outside=require_excluded_degree_outside(s),
 excluded=four_color_presentation_root_require(s,PR_EXCLUDED_ARITY),succ=require_natural_successor(s),
 all=require_all_degrees_excluded(s),positive=require_minimal_positive_charge(s),
 none=require_no_minimal_map(s),color=require_combinatorial_four_color(s);
 AssemblyLaws laws{};
 laws.empty=admit(boolean.True,interval,X,X,"empty degree interval (global)");
 Symbol current=term(interval,X,Y),atom=unary(excluded,Y),next=unary(succ,Y),after=term(interval,X,next);
 Symbol premise=term(boolean.And,current,atom);
 laws.step=admit(boolean.True,boolean.Impl,premise,after,"extend excluded degree interval (global)");
 premise=term(boolean.And,term(outside,X,Y),current);
 laws.cover=admit(boolean.True,boolean.Impl,premise,all,"inside/outside degree cover (global)");
 premise=term(boolean.And,positive,all);
 laws.eliminate=admit(boolean.True,boolean.Impl,premise,none,"positive-hub elimination (global, existence retained)");
 laws.minimal=admit(boolean.True,boolean.Impl,none,color,"finite minimal-counterexample reduction (global)");
 if(geometric){
  Symbol target=definition_require(s,&four_color_challenge("four-color")->recipe);
  laws.geometric=admit(boolean.True,boolean.Impl,color,target,"drawing to eligible map and color transport (global)");
 }
 return laws;
}
}
#endif
