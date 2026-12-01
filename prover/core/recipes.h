#ifndef MICROMATH_PROVER_CORE_RECIPES_H
#define MICROMATH_PROVER_CORE_RECIPES_H
#include "prover/core/theory.h"

/* A shared recipe proves a universally quantified lemma once, then applies
 * that theorem instead of repeating its derivation. Three parameters are
 * encoded by p0(X),p1(X),Y and instantiated with pair(a,b),c. More parameters
 * use balanced nested pairs with projections derived from X and Y. No hypotheses
 * or fresh axioms are admitted. Descriptors are copied; callbacks and names
 * must remain valid throughout the scope. */
typedef struct {
  const char *name; /* Stable persistent identifier; change when the schema changes. */
  unsigned arity;
  bool equation; /* canonical lhs=rhs(X,Y), rather than lhs=f(x,y) */
  /* A named mathematical lemma: retain through lemma_require, independently
   * of the bounded temporary recipe cache; include it in saved theory state.
   * Without a lemma store, use the ordinary bounded-cache behavior. */
  bool library;
  Theorem (*derive)(Symbol,Symbol,Symbol);
  /* Optional fixed operator: derive_for(parameter,a,b,c). Each operator
   * gets its own shared theorem and is kept as a constructor on instantiation. */
  Theorem (*derive_for)(Symbol,Symbol,Symbol,Symbol);
  Symbol parameter;
  /* Arbitrary arity, packed as balanced pair trees over the two kernel
   * arguments. Supply exactly one of derive, derive_for, derive_many. */
  Theorem (*derive_many)(const Symbol *arguments);
} ProofRecipe;
typedef struct { uint64_t applications, builds; } ProofRecipeStats;

/* Constructors are the operators of the recipe's term vocabulary. They are
 * applied, not unfolded, even if they themselves have definitions. Other
 * template expressions are unfolded, including preexisting axiom subterms.
 * Registered constants stop substitution regardless of their symbol ID.
 * Each instance shares recursive applications and substitutions in indexed
 * tables, borrowing their proofs only until that instance ends. These tables
 * grow with the distinct work; they add no theorem copies or reservations.
 * The scope allocates a slot only when a shared lemma is built. End invalidates all
 * its scratch results. When disabled or full, reuse a saved template if
 * available, otherwise use the original derivation. */
/* With an attached lemma store, a missing in-memory entry first resolves its
 * persistent formal-template key. Imported facts are borrowed, never released
 * as cache slots. With no recipe scope, the standard constructors and
 * syntax-registered foundation operators form the implicit vocabulary.
 * Only explicitly marked library
 * recipes are retained in the lemma store and published in saved states.
 * Ordinary recipes occupy bounded temporary slots released at scope end;
 * proof export retains their derivation only when the final proof uses it. */
void proof_recipes_begin(size_t capacity, const Symbol *constructors, size_t constructor_count);
/* Complete vocabulary for Boolean, context, quantifier and set schemas.
 * mathematical=false disables derive_many callbacks, retaining small recipes. */
void proof_recipes_begin_standard(size_t capacity, bool mathematical);
void proof_recipes_begin_boolean(size_t capacity);
void proof_recipes_enable_mathematical(bool enabled);
/* Keep a newly defined operator folded in subsequent template instances.
 * This changes substitution strategy only; every instance uses kernel rules. */
bool proof_recipes_active(void);
/* Register in the active recipe or explicit constructor scope. Without either
 * scope this is a no-op. Constructor scopes also work with sharing disabled. */
void proof_recipes_add_constructor(Symbol symbol);
/* Temporary vocabulary additions, independent of theorem scratch lifetimes.
 * Pop in LIFO order. Existing registrations survive; newly added operators
 * are removed. Useful for compilers whose anonymous subterms must not shadow
 * another recipe's formal tuple selectors after compilation finishes. */
typedef struct ProofConstructorScope { size_t first; struct ProofConstructorScope *previous; } ProofConstructorScope;
void proof_constructors_begin(ProofConstructorScope *);
void proof_constructors_end(ProofConstructorScope *);
void proof_recipes_end(void);
/* Discard CC/context/set templates, retaining existing Boolean templates so
 * a following SAT phase does not rebuild them. No kernel calls. */
void proof_recipes_retain_boolean(void);
ProofRecipeStats proof_recipes_stats(void);
/* Read an existing formal template without building it. The returned handle
 * has the same lifetime as recipe applications. */
Theorem proof_recipe_find(const ProofRecipe *);
/* Retain a library template in the named lemma store, independently of the
 * bounded recipe cache. Falls back to the ordinary template without a store. */
Theorem proof_recipe_library_template(const ProofRecipe *);
/* Whether this scope can retain/reuse a recipe. Allows a short direct proof
 * when sharing is disabled or the bounded table is full. No proof is built. */
bool proof_recipe_shared(const ProofRecipe *recipe);
/* Optional instrumentation around generic template derivation and storage,
 * including nested builds. Called with entering=true/false in balanced pairs.
 * Concrete instantiations are outside this scope. Install/clear only when no
 * recipe call is active; the observer must not perform proof operations. */
typedef void (*ProofRecipeBuildObserver)(const ProofRecipe *,bool entering);
void proof_recipes_observe_builds(ProofRecipeBuildObserver observer);
Theorem proof_recipe_apply(const ProofRecipe *recipe, Symbol a, Symbol b, Symbol c);
/* Return the proved formal template itself (packed projections of X/Y).
 * Specialized instantiators can consume it without a redundant identity
 * instantiation. The handle has the same lifetime as other recipe results. */
Theorem proof_recipe_template(const ProofRecipe *recipe);
/* Specialize a proved lhs=rhs(X,Y) directly, sharing substitutions between
 * both sides and preserving the current recipe constructor vocabulary. */
Theorem proof_template_instantiate(Theorem lemma,Symbol x,Symbol y);
/* The same checked specialization with exact application facts, independent
 * of the bounded recipe cache. The caller owns the saved template handle. */
Theorem proof_template_instantiate_facts(Theorem lemma,Symbol x,Symbol y,
                                       size_t fact_count,const Theorem *facts);
/* out=s(x,y), with the same folded constructor vocabulary as templates. */
/* Specialize a raw out=f(u,v) template, keeping its operator f fixed and
 * consuming existing application certificates for substituted subterms. */
Theorem proof_application_instantiate_facts(Theorem lemma,Symbol x,Symbol y,
                                           size_t fact_count,const Theorem *facts);
/* Repeated instantiation with the model argument Y fixed. Prepare invariance
 * lemmas for subterms independent of X, rather than substituting their full
 * definitions on every call, and reuse tuple projection certificates within
 * this scope. Regions depending on only one half of X get a checked
 * factorization lemma and instances indexed by that half; changes to the
 * other half do not repeat their derivation. Also reuse the checked transport
 * of an invariant or half-instance to each full tuple. Tables live only as
 * long as the caller's scope and grow with the distinct instances used.
 * Supplied facts remain authoritative: any invariant or factored region
 * exposing one of their operators uses ordinary substitution. The caller owns
 * this scope for a family of related templates (such as successive prefix
 * specializations). Changing the template preserves subexpression plans;
 * constructor or metadata changes invalidate them. End the scope when its
 * family is no longer needed. No general proof cache is involved. */
typedef struct ProofFixedY ProofFixedY;
Theorem proof_application_fixed_y(ProofFixedY **scope,Theorem lemma,Symbol x,
                                 size_t fact_count,const Theorem *facts);
void proof_fixed_y_end(ProofFixedY *scope);
/* Instantiate related raw templates with ONE shared parameter substitution.
 * Common subterms, supplied facts and projections are evaluated only once.
 * Later templates also consume earlier results as exact application facts. */
void proof_applications_instantiate_facts(size_t count,const Theorem *lemmas,Symbol x,Symbol y,
                                         size_t fact_count,const Theorem *facts,Theorem *results);
Theorem proof_template_substitute(Symbol symbol,Symbol x,Symbol y);
/* Current template vocabulary. Registered constructors stay folded. */
bool proof_template_constructor(Symbol symbol);
Theorem proof_recipe_apply_many(const ProofRecipe *recipe, const Symbol *arguments);
/* Normalize application subterms using already proved out=f(x,y) facts.
 * The facts are consumed by ordinary kernel substitutions. They must remain
 * live during the call; no equations are asserted or inferred from names.
 * Matching is exact on (f,x,y), using the first matching fact, bottom-up
 * through the template; it is not a general rewrite or congruence-closure pass.
 * This contract also applies with recipe sharing disabled or exhausted. */
Theorem proof_recipe_apply_facts(const ProofRecipe *recipe,const Symbol *arguments,
                                size_t fact_count,const Theorem *facts);

/* Public, fixed-schema library theorems. Parameterized or proof-local recipes
 * use explicit descriptors and opt into retention individually. */
#define RECIPE1(name) \
  static Theorem name##_derive(Symbol a); \
  static Theorem name##_recipe(Symbol a, Symbol b, Symbol c) { \
    (void)b; (void)c; return name##_derive(a); \
  } \
  Theorem name(Symbol a) { \
    static const ProofRecipe r={#name,.library=true,.arity=1,.equation=true,.derive=name##_recipe}; \
    return proof_recipe_apply(&r,a,Y,Y); \
  } \
  static Theorem name##_derive(Symbol a)
#define RECIPE2_AS(name, is_equation) \
  static Theorem name##_derive(Symbol a, Symbol b); \
  static Theorem name##_recipe(Symbol a, Symbol b, Symbol c) { \
    (void)c; return name##_derive(a,b); \
  } \
  Theorem name(Symbol a, Symbol b) { \
    static const ProofRecipe r={#name,.library=true,.arity=2,.equation=is_equation,.derive=name##_recipe}; \
    return proof_recipe_apply(&r,a,b,Y); \
  } \
  static Theorem name##_derive(Symbol a, Symbol b)
#define RECIPE2(name) RECIPE2_AS(name, true)
#define RECIPE3_AS(name, is_equation) \
  static Theorem name##_derive(Symbol a, Symbol b, Symbol c); \
  Theorem name(Symbol a, Symbol b, Symbol c) { \
    static const ProofRecipe r={#name,.library=true,.arity=3,.equation=is_equation,.derive=name##_derive}; \
    return proof_recipe_apply(&r,a,b,c); \
  } \
  static Theorem name##_derive(Symbol a, Symbol b, Symbol c)
#define RECIPE3(name) RECIPE3_AS(name, true)
#endif
