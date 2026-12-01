#ifndef MICROMATH_FOUR_COLOR_RING_NORMALIZATION_PROOF_H
#define MICROMATH_FOUR_COLOR_RING_NORMALIZATION_PROOF_H

#include "internal.h"

/* Substitute through the definition with already proved application facts
 * for the occurrences that normalize the ring. */
static inline Theorem four_color_normalized_ring_argument(Symbol op,Symbol normalized,size_t count,const Theorem *facts){
  Theorem original=opened(op,X,Y);
  Theorem selected=proof_application_instantiate_facts(theory_node(op).definition,X,normalized,count,facts);
  Theorem equation=proof_equation(selected);
  Theorem start=fol_equal(term(op,X,normalized),get_thm(equation)->out);
  equation=proof_trans(start,equation);
  Theorem finish=fol_equal(get_thm(equation)->f,get_thm(original)->f);
  equation=proof_trans(proof_trans(equation,finish),proof_symm(original));
  return proof_as_application(proof_symm(equation),op,X,normalized);
}
#endif
