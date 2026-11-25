#ifndef MICROMATH_SAT_LRAT_OPTIONS_H
#define MICROMATH_SAT_LRAT_OPTIONS_H
#include <stdbool.h>
/* Private session configuration. Read once, before any clause preparation;
 * proof routines must not change strategy when the process environment changes.
 * Boolean switches use 0=off, any other present value=on, or the stated default. */
enum SmallMode { SMALL_GENERIC, SMALL_LIGHT, SMALL_HEAVY, SMALL_AUTO };

typedef struct {
  bool filters, optimized, embedded, lifetimes, lazy;
  bool negative_and, binary, lazy_exchange;
  bool profile, clause_profile, orientation_profile;
  enum SmallMode small;
} LratOptions;

/* lrat-options.c */
const char *lrat_small_mode_name(enum SmallMode mode);
LratOptions lrat_read_options(void);

#endif
