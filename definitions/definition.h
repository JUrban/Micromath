#ifndef DEFINITION_LIBRARY_H
#define DEFINITION_LIBRARY_H
#include "theorem-dump.h"

typedef struct DefinitionState DefinitionState;
typedef struct DefinitionRecipe DefinitionRecipe;
struct DefinitionRecipe {
  const char *key, *name;
  unsigned arity, bind_mask;
  Symbol (*build)(DefinitionState *);
  const char *infix; /* Optional presentation metadata. */
};
typedef struct {
  const char *name, *description;
  DefinitionRecipe recipe;
} DefinitionChallenge;

/* Optional prover adapter. The standalone implementation only calls
 * new_node_def. No opaque symbols, admissions, or proof rules are used.
 * definition returns UINT64_MAX if absent (slot zero is valid). */
typedef struct {
  Symbol (*term)(void *, Symbol, Symbol, Symbol, bool fresh);
  Theorem (*definition)(void *, Symbol);
  void (*hold)(void *, Symbol);
  void (*drop)(void *, Symbol);
  void *data;
} DefinitionBackend;

/* One state per active kernel construction. Metadata and recipe descriptors outlive the state.
 * Standalone construction appends theorem slots; use the backend when proof
 * operations and their allocator are interleaved with definition requests. */
DefinitionState *definitions_begin(TheoremMetadata *, const DefinitionBackend *);
void definitions_end(DefinitionState *);
void definitions_require(bool, const char *message);
/* Foundation lookup only: a missing primitive never creates an assumption. */
Symbol definition_symbol(DefinitionState *, const char *key);
/* Reuse from this state or metadata; otherwise run build, which can request
 * other definitions. Cycles are rejected. Stable keys are library contracts
 * in the trusted dump; a loaded result must have a kernel definition. */
Symbol definition_require(DefinitionState *, const DefinitionRecipe *);
Symbol definition_term(DefinitionState *, Symbol f, Symbol x, Symbol y);
/* For a unary f, f(X) reuses f; other arguments use f(x,x).
 * Use definition_term for binary diagonal applications, even at X. */
Symbol definition_unary(DefinitionState *, Symbol f, Symbol x);
Symbol definition_fresh(DefinitionState *, Symbol f, Symbol x, Symbol y);
/* Read an existing definition without constructing or expanding any terms. */
bool definition_body(DefinitionState *, Symbol, ThmBody *);
/* Small declarative expression trees for larger library definitions. A leaf
 * has x=NULL; an application with y=NULL is unary. Compilation visits the
 * first argument before the second, so C argument evaluation order cannot
 * affect symbol/theorem numbering. Only definition_term is used. */
typedef struct DefinitionExpr DefinitionExpr;
struct DefinitionExpr { Symbol symbol; const DefinitionExpr *x, *y; };
Symbol definition_expression(DefinitionState *, const DefinitionExpr *);
/* Presentation only: preserve an existing name, otherwise add a collision-safe
 * copy of the hint. Does not create a node or a library identifier. */
void definition_display_name(DefinitionState *, Symbol, const char *hint);
void definition_challenge(DefinitionState *, Symbol);
#endif
