#ifndef MICROMATH_PROVER_LOGIC_FOL_H
#define MICROMATH_PROVER_LOGIC_FOL_H

#include "prover/logic/guarded.h"
#include "prover/core/recipes.h"

/* Scoped preservation of a defined operator. Its context law is proved on
 * first use by exact matching and binder extensionality, never assumed from
 * registration. Named library dependencies get their own proved transport
 * laws recursively. These laws are retained in the lemma store independently
 * of the bounded recipe cache and remain usable after the scope ends.
 * The scope and operator must outlive evaluations within it. */
typedef struct FolFold {
  Symbol operation; Theorem definition;
  struct FolFold *previous, *previous_operation;
  unsigned binders;
  bool function_data;
  bool unfold;
  /* An operator group preserves syntax even when recipe sharing is disabled. */
  bool owns_constructors;
  ProofConstructorScope constructors;
} FolFold;
/* Prove and remember f(X,Y)=f(X,X), using its definition. */
Theorem fol_prove_unary(Symbol operation);
/* Prove both substitution-independence laws and retain consecutive slots.
 * This does not assert context independence; that still needs a context law. */
Theorem fol_prove_constant(Symbol operation);
void fol_fold_begin(FolFold *, Symbol operation);
/* Temporarily expand this one definition, restoring any enclosing fold on
 * fol_fold_end. For deriving a raw representation lemma beneath a named
 * interface; all conversions still require ordinary kernel equations. */
void fol_unfold_begin(FolFold *, Symbol operation);
/* Bits 1/2 mark arguments binding one context item. Transport rebases these
 * bodies instead of composing them directly with the environment. An
 * incorrect mask fails to prove the required law; it grants no assumption. */
void fol_fold_binder_begin(FolFold *, Symbol operation, unsigned binders);
/* An interpretation bundle (ordinary data, one-argument function bodies)
 * rebases its two projections separately. This is prover-side syntax only:
 * the corresponding transport equation is still derived from the definition. */
void fol_fold_model_begin(FolFold *, Symbol operation, bool second);
/* The second argument holds function bodies, used only under an actual
 * argument binder. In addition to binder transport, derive a cancellation
 * law for weakening that data then supplying a witness. This stronger law
 * is checked from the definition; it is not valid for arbitrary binders. */
void fol_fold_function_data_begin(FolFold *, Symbol operation);
void fol_fold_end(FolFold *);
/* A proof-side expression interface, not trusted metadata. arity=-1 leaves
 * substitution laws alone; 0/1 proves constant/unary laws from the definition.
 * All requested laws are prepared before ANY fold in the group is installed.
 * Load mathematical prerequisites before beginning the group. */
typedef struct {
  Symbol operation;
  unsigned binders;
  int arity;
} FolOperator;
void fol_operators_begin(FolFold *storage, size_t count, const FolOperator *);
void fol_operators_end(FolFold *storage, size_t count);
/* Prove the registered transport shape, including at the identity environment. */
Theorem fol_fold_context(Symbol operation,Symbol first,Symbol second,Symbol environment);

/* Binder-aware proof steps. Quantified subexpressions retain an explicit
 * rebased body until the next witness is supplied. This does not assume
 * pair is onto, or unrestricted context propagation for quantifiers. */
Theorem fol_evaluate(Symbol witness, Symbol body);
/* round(let(witness,body)) = evaluated proposition */
/* Evaluate using caller-supplied, already proved object conversions
 * (formula ** environment) = value. They are exact kernel equations, not
 * assumptions, and remain owned by the caller. Only this evaluation uses
 * them; nested transport-lemma derivations get their own evaluation scope. */
Theorem fol_evaluate_using(Symbol witness,Symbol body,size_t count,const Theorem *values);
Theorem fol_value(Symbol witness, Symbol body);
/* let(witness,body) = evaluated object, without Boolean rounding. */
Theorem fol_compose(Symbol formula, Symbol environment);
/* formula ** environment = evaluated value, with the same folding scopes. */
/* Selection through a defined pointwise operation whose context law may
 * itself use quantifiers/choice. That law is derived and cached normally. */
Theorem fol_ite_argument(Symbol operation,Symbol condition,Symbol yes,Symbol no,Symbol fixed,bool second);
/* Evaluation carries rounding through Boolean connectives using derived
 * context laws. Object operands of membership/equality stay unrounded. */
/* Equality/membership operands may contain set images (including graph
 * domains and ranges). Their binder substitution uses proved set-context
 * laws, rather than assuming pointwise propagation for set constructors. */
Symbol fol_body(Symbol quantified, bool existential);
Symbol fol_witness(Symbol quantified, bool existential);
Theorem fol_all_eliminate(Theorem guarded, Symbol witness);
Theorem fol_all_intro(Symbol quantified, Theorem at_counterexample);
Theorem fol_exists_eliminate(Theorem guarded);
Theorem fol_exists_intro(Symbol quantified, Symbol witness, Theorem at_witness);
/* Intro rules check a guarded proof at the actual witness. If its expression
 * differs from the evaluated body, they derive equality with fol_equal first.
 * Elimination preserves the guard; existence uses the actual choice. */
/* guard -> (all(P) && all(Q)) becomes guard -> (P(value) && Q(value)),
 * with the same rounding/evaluation conventions as fol_all_eliminate.
 * Both bodies are evaluated together, sharing their bound environment. */
Theorem fol_all_eliminate_both(Theorem conjunction, Symbol value);
Theorem fol_all_conjunction(Symbol first, Symbol second);
/* guard -> eq(a,b) gives guard -> eq(eval(a,P),eval(b,P)). P may be
 * arbitrary; evaluation retains rounding when its truth value is unknown.
 * Uses substitution in let, without a congruence axiom for P. */
Theorem fol_predicate_congruence(Theorem guarded_equality, Symbol predicate);
Theorem fol_object_congruence(Theorem guarded_equality, Symbol body);
/* As above, but preserves object values without rounding. */
/* Bounded lazy exact comparison; zero means no match was established.
 * Same-headed applications compare only their differing arguments. Context
 * substitution and definition unfolding expose heads on demand. No logical
 * implication search is performed, and failed attempts release scratch. */
Theorem fol_match(Symbol first, Symbol second);
/* Query the active folding scope, without deriving a context theorem.
 * Mask bits 1/2 bind one context argument; 4/8 carry packed model data. */
bool fol_fold_signature(Symbol operation, unsigned *mask);
typedef struct {
  unsigned work_limit; /* Matching/reduction visits, not kernel steps. */
  const Symbol *boundaries; /* Do not unfold these operators. */
  size_t boundary_count;
  bool binders; /* Also try checked binder extensionality; failure still returns zero. */
} FolMatchOptions;
Theorem fol_match_with(Symbol first, Symbol second, const FolMatchOptions *);
/* Default: 2048 visits, standard primitive boundaries. Additional boundaries
 * still allow congruence between applications; names are never inspected.
 * A failed attempt may emit valid unused proof steps, but no assumptions.
 * A successful result is the exact kernel equality first = second(X,Y). */
Theorem fol_equal(Symbol first, Symbol second);
/* Explicit checked alignment of a guarded proof. Identical nodes return the
 * input unchanged; otherwise use fol_equal with the current fold scopes and
 * budgets. No weakening, Boolean equivalence search, or guard removal occurs.
 * Nonconvertible expressions fail with the normal comparison diagnostics. */
Theorem fol_align_conclusion(Theorem guarded, Symbol conclusion);
Theorem fol_align_guard(Theorem guarded, Symbol guard);
/* Opt-in application boundary: only fol_match_with, never the broader
 * fol_equal fallback. NULL options selects 256 matching visits with binders.
 * Active folds and explicit boundaries are respected. Failure diagnoses the
 * endpoints and stops; guards must already agree (no implicit weakening).
 * Matching visits are not a hard limit on generated kernel calls.
 * Identical conclusions return the input theorem without scratch work. */
Theorem fol_align_conclusion_bounded(Theorem, Symbol, const FolMatchOptions *);
/* Convert a closed kernel equation to an application theorem after bounded
 * definitional endpoint matching. No change of the left endpoint, guard, or
 * logical content. This is the named/expanded boundary for old library laws. */
Theorem fol_as_application_bounded(Theorem, Symbol f, Symbol x, Symbol y,
                                   const FolMatchOptions *);
Theorem fol_apply_bounded(Theorem guarded_implication, Theorem premise,
                          const FolMatchOptions *);
Theorem fol_eq_rewrite_bounded(Theorem premise, Theorem guarded_equality,
                               const FolMatchOptions *);
/* Align the conclusion to the selected endpoint, then consume an ordinary
 * kernel equation {left,right,X,Y}. These are not object-eq rewrites. */
Theorem fol_rewrite(Theorem guarded, Theorem equation);
Theorem fol_rewrite_reverse(Theorem guarded, Theorem equation);
/* First try a planned exact equality of the bodies and lift by congruence.
 * Otherwise compare at ONE common counterexample to pointwise equality of
 * their rounded bodies, then lift with a shared lemma.
 * The callback compares the two evaluated bodies and must prove exact
 * equality or return zero. It may implement
 * a bounded search or additional Boolean reasoning; data is passed through.
 * Returns zero on callback failure, releasing scratch. No pair eta is assumed. */
typedef Theorem (*FolCompare)(Symbol first,Symbol second,void *data);
Theorem fol_equal_quantified(Symbol first,Symbol second,FolCompare compare,void *data);
/* Set the fallback search budget used for expected equalities. */
void fol_equal_set_budget(unsigned visits);
/* Plan a bounded congruence/context alignment before deriving its equations.
 * Plan nodes and checked results share a per-attempt relation DAG; failed
 * branches create syntax definitions but no speculative equality derivation.
 * The planner's recursion guard only declines this shortcut. The extended
 * binder-aware fallback remains available for other comparisons.
 * Unlike fol_match, incompatible expressions are fatal errors. */

#endif
