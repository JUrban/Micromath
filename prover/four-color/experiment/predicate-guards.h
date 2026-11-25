#ifndef MICROMATH_PREDICATE_GUARDS_H
#define MICROMATH_PREDICATE_GUARDS_H
#include "structure-proof.h"
#include <functional>
#include <memory>
std::vector<GroundEquation> predicate_guard_equations(DefinitionState*);
// Host witness selection only; every selected implication is kernel-checked.
using PredicateSupport = std::function<std::vector<Symbol>(std::vector<Symbol>,Symbol,Symbol)>;
class PredicateGuards {
 struct Impl;std::unique_ptr<Impl> p;
public:
 PredicateGuards(StructureProof*,Symbol root,Symbol observation,
                 const std::function<int(Symbol,Symbol)>& separating,
                 const PredicateSupport& support);
 ~PredicateGuards();
 Symbol guard(Symbol state)const;
 Theorem split(Symbol state,Symbol target,Symbol yes,Symbol no);
 Theorem coordinate(Symbol state,Symbol yes,Symbol no,Theorem cover);
 Theorem refinement(Symbol state,Symbol ancestor);
 Theorem zero(Symbol state,Symbol target,unsigned kind,unsigned index);
 // A checked positive subset zeroes the COMPLEMENT of a source indicator.
 Theorem source_zero(Symbol state,Symbol source);
 Theorem impossible(Symbol state,bool excluded,unsigned index); // False = guard(state)
};
#endif
