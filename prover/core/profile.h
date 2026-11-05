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
void proof_profile_enter(const char *name);
void proof_profile_leave(void);
void proof_profile_step(unsigned operation);
void proof_profile_report(FILE *out);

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
