/* Shared private recipes for subarc and complementary-arc proofs. */
#ifndef MICROMATH_JORDAN_SUBARC_INTERNAL_H
#define MICROMATH_JORDAN_SUBARC_INTERNAL_H
#include "prover/topology/internal.h"
typedef struct {
  FolFold base[12], named[13];
} SubarcScopes;
Theorem subarc_unit_member(Symbol t);
Theorem subarc_real(Symbol t, Theorem unit);
Theorem subarc_inject(Symbol f, Symbol domain, Symbol a, Symbol b, Theorem inj,
                      Theorem am, Theorem bm, Theorem eq);
Theorem subarc_pair_member(Symbol p, Symbol a, Symbol b, Theorem equal,
                           bool second);
Theorem subarc_real_constant(Symbol x, Symbol g);
Theorem subarc_antisymmetric(Symbol a, Symbol b, Theorem ar, Theorem br,
                             Theorem ab, Theorem ba);
Theorem subarc_strict_from_unequal(Symbol a, Symbol b, Theorem ar, Theorem br,
                                   Theorem ab, Theorem ne);
Theorem subarc_half_parts(Symbol t, Theorem member);
Theorem subarc_half_intro(Symbol t, Theorem real, Theorem low, Theorem high);
Theorem subarc_unit_without_one(Symbol t, Theorem unit, Theorem ne);
Theorem subarc_interval_unit_subset(Symbol a, Symbol b, Theorem am, Theorem bm);
Theorem subarc_unit_intro(Symbol t, Theorem real, Theorem low, Theorem high);
Theorem subarc_unit_endpoint(Symbol t, Symbol g);
Theorem subarc_curve_image_union(Symbol f, Symbol a, Symbol b);
Theorem subarc_selected_image(Symbol f, Symbol a, Symbol b, Theorem condition, bool increasing);
Theorem subarc_ordered_image(Symbol f, Symbol a, Symbol b, Theorem order);
void subarc_begin(SubarcScopes *s);
void subarc_end(SubarcScopes *s);
#endif
