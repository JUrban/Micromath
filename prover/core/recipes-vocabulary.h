#ifndef MICROMATH_PROVER_CORE_RECIPES_VOCABULARY_H
#define MICROMATH_PROVER_CORE_RECIPES_VOCABULARY_H

/* Keep the standard scope and the implicit foundation vocabulary in sync.
 * Anonymous subterms of these operators still unfold during substitution. */
#define BOOLEAN_RECIPE_CONSTRUCTORS(OP) \
  OP(boolean.Not) OP(boolean.And) OP(boolean.Or) OP(boolean.Impl) \
  OP(boolean.Pair) OP(boolean.P0) OP(boolean.P1)

#define FINITARY_RECIPE_CONSTRUCTORS(OP) \
  OP(conditional.Ite) OP(conditional.RoundBool) OP(equality_axioms.Eq) \
  OP(context.Comp) OP(context.Let) OP(context.Lift) \
  OP(quantifiers.Exists) OP(quantifiers.Choice) OP(quantifiers.All) \
  OP(quantifiers.ExistsAnd) OP(quantifiers.AllImpl) \
  OP(sets.In) OP(sets.Upair) OP(sets.Iunion) OP(sets.Powerset) \
  OP(sets.Subset) OP(sets.Disjoint) OP(sets.Singleton) OP(sets.Bigunion) \
  OP(sets.Image) OP(sets.Union2) OP(sets.IsTransitiveSet)

#endif
