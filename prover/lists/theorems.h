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
/* image(cons(head,tail)) = singleton(head) union image(toList(tail)). */
Theorem list_cons_image(DefinitionState *,Symbol head,Symbol tail);
/* natural(n) -> graph(succ(n),body) = snoc(graph(n,body),let(n,body)). */
Theorem list_graph_snoc(DefinitionState *,Symbol n,Symbol body);
/* From value in image(toList(word)), obtain an index in length(word) and
 * value=graphApply(toList(word),index), under the same guard. */
Theorem list_range_witness(DefinitionState *,Symbol word,Symbol value,
                          Theorem member,Symbol *index);
/* isList(word) and index in length(word), under one guard, give
 * graphApply(word,index) in funImage(word). */
Theorem list_index_range(DefinitionState *,Symbol word,Symbol index,
                         Theorem valid,Theorem bound);
/* Embed an index into a concatenation. member proves index in length(a)
 * (right=false), or index in length(b) (right=true). The returned bound is
 * for index, respectively length(a)+index, in length(concat(a,b)). Both
 * generic laws are cached and keep the caller's guard. */
Theorem list_concat_index(DefinitionState *,Symbol a,Symbol b,Symbol index,
                          Theorem member,bool right);
#endif
