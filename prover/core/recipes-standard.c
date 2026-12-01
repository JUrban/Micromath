#include "prover/core/recipes.h"
#include "prover/core/recipes-vocabulary.h"
#include "axioms.h"

void proof_recipes_begin_standard(size_t size, bool enabled) {
#define CONSTRUCTOR(symbol) symbol,
  Symbol constructors[]={BOOLEAN_RECIPE_CONSTRUCTORS(CONSTRUCTOR)
                         FINITARY_RECIPE_CONSTRUCTORS(CONSTRUCTOR)};
#undef CONSTRUCTOR
  proof_recipes_begin(size,constructors,sizeof(constructors)/sizeof(*constructors));
  proof_recipes_enable_mathematical(enabled);
}
