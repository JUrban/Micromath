#ifndef MICROMATH_TPTP_AVATAR_PLAN_H
#define MICROMATH_TPTP_AVATAR_PLAN_H
#include "ir.h"
#include <stdint.h>
/* Scheduling only: no kernel facts or semantic claims are inferred here. */
typedef struct {
  bool candidate, guard;
  uint64_t rewrites, transports, operations, saving, boundary;
  size_t imports, literals;
} AvatarConflict;
typedef struct {
  AvatarConflict *records;
  size_t count, candidates, selected;
  uint64_t shared_setup;
} AvatarPlan;
/* exact_units enables savings from a model's common-fallback unit discharge. */
AvatarPlan avatar_plan(const Ir *, bool exact_units);
void avatar_plan_free(AvatarPlan *);
#endif
