#ifndef MICROMATH_LIST_THEOREMS_H
#define MICROMATH_LIST_THEOREMS_H
#include "definitions/lists.h"
bool list_proof_available(const DefinitionChallenge *);
Theorem require_list_theorem(DefinitionState *, const DefinitionChallenge *);
/* Specialize a named law at X=a,Y=b. truth returns True=its formula;
 * equation eliminates eq for an unconditional equality law. */
Theorem list_truth(DefinitionState *, const char *, Symbol, Symbol);
Theorem list_equation(DefinitionState *, const char *, Symbol, Symbol);
/* Checked unpacking/packing of isList, using the ordinary function predicate.
 * Both input facts to list_from_function must have the same explicit guard. */
Theorem list_function(DefinitionState *,Symbol,Theorem is_list);
Theorem list_from_function(DefinitionState *,Symbol,Theorem function,Theorem natural_domain);
/* Extensionality for valid lists, with one shared guard on the three facts.
 * values(index, guard, data) must prove equality of graphApply(a,index) and
 * graphApply(b,index); its guard includes membership in listLength(a).
 * No facts are asserted by the callback: its returned theorem is checked. */
Theorem list_extensionality(DefinitionState *,Symbol a,Symbol b,Theorem valid_a,
    Theorem valid_b,Theorem equal_lengths,
    Theorem (*values)(Symbol,Symbol,void *),void *data);
/* length(x)=0 implies toList(x)=0, under the supplied guard. */
Theorem list_empty_from_length(DefinitionState *,Symbol x,Theorem zero_length);
#endif
