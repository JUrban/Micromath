#ifndef DEFINITIONS_H
#define DEFINITIONS_H
#include "symbols.h"

/* Structural definition convention shared by construction and display.
 * The first equation with strictly smaller RHS IDs defines its output.
 * Earlier uses and nonqualifying equations do not consume that definition.
 * This describes equation shape, not how a theorem was admitted or proved. */
#define NO_DEFINITION UINT64_MAX

static inline bool definition_candidate(ThmBody h) {
  return h.out > Y && h.f < h.out && h.x < h.out && h.y < h.out;
}

/* Visit equations for one output in slot order, starting with NO_DEFINITION.
 * Slot zero is valid; it must not be used as the missing-definition marker. */
static inline void definition_select(ThmBody h, Theorem t, Theorem *first) {
  if (*first == NO_DEFINITION && definition_candidate(h)) *first = t;
}

/* Read only the specified kernel prefix; keep no parallel declaration table. */
static inline Theorem definition_find(Symbol s, Theorem limit) {
  Theorem first = NO_DEFINITION;
  for (Theorem t = 0; t < limit; ++t) {
    ThmBody h = *get_thm(t);
    if (h.out != s) continue;
    definition_select(h, t, &first);
    if (first != NO_DEFINITION) break;
  }
  return first;
}
#endif
