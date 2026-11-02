#include "proof-recipes.h"
#include "axioms.h"

void proof_recipes_begin_standard(size_t size, bool enabled) {
  Symbol constructors[]={boolean.Not,boolean.And,boolean.Or,boolean.Impl,boolean.Iff,
    boolean.Xor,boolean.Pair,boolean.P0,boolean.P1,conditional.Ite,conditional.RoundBool,
    equality_axioms.Eq,context.Comp,context.Let,context.Lift,context.Keep,
    quantifiers.Exists,quantifiers.Choice,quantifiers.All,quantifiers.ExistsAnd,quantifiers.AllImpl,
    sets.In,sets.Upair,sets.Iunion,sets.Powerset,sets.Subset,sets.Disjoint,sets.Singleton,
    sets.Select,sets.Bigunion,sets.Image,sets.Union2,sets.Intersect2,sets.IsTransitiveSet};
  proof_recipes_begin(size,constructors,sizeof(constructors)/sizeof(*constructors));
  proof_recipes_enable_mathematical(enabled);
}
