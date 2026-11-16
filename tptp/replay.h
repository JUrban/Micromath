#ifndef MICROMATH_TPTP_REPLAY_H
#define MICROMATH_TPTP_REPLAY_H
#include <stdbool.h>
#include <stddef.h>

typedef enum {
  TPTP_AVATAR_AUTO,
  TPTP_AVATAR_CLAUSE,
  TPTP_AVATAR_GUARD,
  TPTP_AVATAR_BASELINE,
  TPTP_AVATAR_PASSIVE
} TptpAvatarMode;
typedef struct {
  bool raw, show_costs, native_equalities;
  TptpAvatarMode avatar;
  unsigned proof_depth_limit, match_budget;
  size_t boolean_budget, sharing_budget;
} TptpReplayOptions;
TptpReplayOptions tptp_replay_defaults(void);
/* Owns translation state and closes its proof scopes before returning.
 * Requires a fresh process-global prover. Loading another challenge in the
 * same process, concurrent runs and nested runs are unsupported by that prover.
 * Returns nonzero for file errors; invalid proofs use the prover's fatal
 * diagnostics. Options are borrowed and never modified. */
int tptp_replay(const char *challenge, const char *ir, const char *certificate,
               const TptpReplayOptions *options);
#endif
