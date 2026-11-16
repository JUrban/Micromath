#ifndef MICROMATH_PROVER_CORE_PROFILE_H
#define MICROMATH_PROVER_CORE_PROFILE_H
#include <stdio.h>
#include <stdint.h>

/* Counts successful recorded kernel calls. Inclusive totals include nested
 * lemmas; exclusive totals partition the work. The conditional-equality
 * summary counts the union of guarded equality scopes (no double counting).
 * Disabled unless requested. */
void proof_profile_begin(void);
/* Optional one-based executed instruction to inspect. Call after begin.
 * Reports complete costs of its enclosing invocations and their children. */
void proof_profile_sample(uint64_t step);
/* Named getter accounting, separate from ordinary nested profile scopes.
 * Keys are copied; borrowed request strings need not outlive the call.
 * Built inclusive costs overlap; own costs exclude nested named builds.
 * A hit is a successful getter/find, not an inventory of the input dump. */
void proof_profile_target(uint64_t symbol);
void proof_profile_lemma_hit(const char *key, int from_dump);
void proof_profile_lemma_begin(const char *key, uint64_t symbol);
void proof_profile_lemma_end(void);
/* Named recipe templates must be derived before their exact statement is
 * available to lemma_require. Attribute that work to the same key; the getter
 * still records the single build event. Balance with lemma_end. */
void proof_profile_lemma_prepare(const char *key);
void proof_profile_enter(const char *name);
void proof_profile_leave(void);
void proof_profile_step(unsigned operation);
void proof_profile_report(FILE *out);
/* Read-only, bounded active scopes for failure diagnostics; silent if disabled. */
void proof_profile_diagnose(FILE *out);

#define PROFILE_FUNCTION(storage, name, args, call) \
  static Theorem name##_body args; \
  storage Theorem name args { \
    proof_profile_enter(#name); \
    Theorem result=name##_body call; \
    proof_profile_leave(); \
    return result; \
  } \
  static Theorem name##_body args
#define PROFILE_PROOF(name, args, call) PROFILE_FUNCTION(, name, args, call)
#define PROFILE_STATIC_PROOF(name, args, call) PROFILE_FUNCTION(static, name, args, call)
#endif
