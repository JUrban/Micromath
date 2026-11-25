#define _POSIX_C_SOURCE 200809L
#include "lrat-options.h"
#include "lrat.h"
#include <stdlib.h>
#include <string.h>

static bool environment_flag(const char *name, bool fallback) {
  const char *value = getenv(name);
  return value ? strcmp(value, "0") != 0 : fallback;
}

const char *lrat_small_mode_name(enum SmallMode mode) {
  static const char *names[] = {"generic", "light", "heavy", "auto"};
  return names[mode];
}

LratOptions lrat_read_options(void) {
  LratOptions o = {0};
  o.filters = environment_flag("MICROMATH_SAT_FILTERS", true);
  o.optimized = o.filters && !environment_flag("MICROMATH_FILTER_LEGACY", false);
  o.embedded = o.optimized && environment_flag("MICROMATH_FILTER_EMBED_CNF", true);
  o.lifetimes = o.optimized && !environment_flag("MICROMATH_FILTER_KEEP_PREPARATION", false);
  o.lazy_exchange = o.optimized && environment_flag("MICROMATH_FILTER_LAZY_EXCHANGE", false);
  o.lazy = o.optimized && !environment_flag("MICROMATH_FILTER_NO_LAZY", false);
  o.negative_and = environment_flag("MICROMATH_FILTER_AND_NEGATIVE", false);
  o.binary = environment_flag("MICROMATH_FILTER_BINARY", false);
  o.profile = environment_flag("MICROMATH_FILTER_PROFILE", false);
  o.clause_profile = environment_flag("MICROMATH_FILTER_CLAUSE_PROFILE", false);
  o.orientation_profile = environment_flag("MICROMATH_FILTER_ORIENTATION_PROFILE", false);
  o.small = o.optimized ? SMALL_AUTO : SMALL_GENERIC;
  if (o.optimized) {
    const char *mode = getenv("MICROMATH_FILTER_SMALL");
    if (mode) {
      unsigned i = 0;
      while (i < 4 && strcmp(mode, lrat_small_mode_name(i)))
        ++i;
      theory_require(i < 4, "MICROMATH_FILTER_SMALL must be auto, generic, light, or heavy");
      o.small = (enum SmallMode)i;
    }
    if (environment_flag("MICROMATH_FILTER_NO_SMALL", false))
      o.small = SMALL_GENERIC;
  }
  return o;
}

bool sat_lrat_filters_enabled(void) {
  return environment_flag("MICROMATH_SAT_FILTERS", true);
}
