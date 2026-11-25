#ifndef MICROMATH_FOUR_COLOR_GUARDED_SCALAR_H
#define MICROMATH_FOUR_COLOR_GUARDED_SCALAR_H
#include "structure-proof.h"
#include "predicate-guards.h"
#include <functional>
#include <memory>
using PatternRanges=std::function<std::vector<std::pair<unsigned,unsigned>>(Symbol)>;
std::vector<GroundEquation> guarded_scalar_equations(DefinitionState*);
std::vector<Symbol> guarded_scalar_ground_roots(DefinitionState*);
class GuardedScalar {
 struct Impl;std::unique_ptr<Impl> p;
public:
 // With sources!=0 keep target indicators plus complemented source
 // indicators in one fixed sum. source_fits proposes positive witnesses;
 // PredicateGuards proves each selected containment before using its bit.
 GuardedScalar(StructureProof*,Symbol table,Symbol root,unsigned limit,
               const std::function<int(Symbol,Symbol)>& separating,
               const PredicateSupport& support,const PatternRanges& ranges,
               Symbol sources=0,const std::function<bool(Symbol,Symbol)>& source_fits={});
 ~GuardedScalar();
 // Native guarded zero COUNT: G = G && upper(indicator(target),0).
 // 0 separating coordinate, 1 listed exclusion, 2 intersection in exclusion.
 Theorem zero(Symbol state,Symbol target,unsigned kind,unsigned index);
 void impossible(Symbol state,bool excluded,unsigned index);
 void target_split(Symbol state,Symbol target,Symbol yes,Symbol no);
 void coordinate_split(Symbol state,Symbol yes,Symbol no,Theorem box_cover);
 // Reuse parent subtree bounds where the number of possible indicators did
 // not decrease. Every reuse consumes an actual guard-refinement theorem.
 // zero_weight ranks proof witnesses only; it cannot establish an equality.
 bool tally(Symbol state,const std::function<bool(Symbol,Symbol)>& impossible,
            const std::function<Theorem(Symbol,Symbol)>& zero,
            const std::function<unsigned(Symbol,Symbol)>& zero_weight);
 void merge(Symbol state,Symbol yes,Symbol no);
 // Native localCountUpper(root,(table,n)), or localMixedCountUpper with
 // (table,sources). Only here is the free observation replaced by a witness.
 Theorem finish();
};
#endif
