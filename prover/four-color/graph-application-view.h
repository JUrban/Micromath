#ifndef MICROMATH_FOUR_COLOR_GRAPH_APPLICATION_VIEW_H
#define MICROMATH_FOUR_COLOR_GRAPH_APPLICATION_VIEW_H

#include "internal.h"

/* The context evaluator can retain a choice applied to a paired environment
 * while a pointwise theorem uses graphApply. The conversion is exact. */
static inline Theorem four_color_named_graph_read(Symbol at,Symbol graph,Symbol i,Symbol actual){
  Symbol named=term(at,graph,i);
  if(actual==named)return proof_refl(named);
  Theorem definition=opened(at,graph,i);
  Theorem body=theory_node(actual).definition;
  Theorem target=proof_refl(actual);
  if(body&&get_thm(body)->f==context.Comp){
    ThmBody applied=*get_thm(body);
    target=proof_symm(fol_compose(applied.x,applied.y));
  }
  Symbol a=get_thm(definition)->f,b=get_thm(target)->out;
  if(a!=b)definition=proof_trans(definition,fol_equal(a,b));
  return proof_trans(definition,target);
}

#endif
