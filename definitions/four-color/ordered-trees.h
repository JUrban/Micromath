#ifndef MICROMATH_FOUR_COLOR_ORDERED_TREES_H
#define MICROMATH_FOUR_COLOR_ORDERED_TREES_H
#include "definitions/definition.h"
enum { OK_NAT, OK_EDGE, OK_NAME, OK_KINDS };
enum { OT_BIT_SCAN, OT_BIT_LESS, OT_EDGE_LESS, OT_NAME_LESS, OT_INTERSECTION, OT_GROUP_KEYS, OT_EDGE_KEYS, OT_GROUP_COUNT, OT_EDGE_COUNT, OT_OPS };
Symbol four_color_ordered_require(DefinitionState *, unsigned);
/* Shape-preserving map of toNat. Useful for index lists whose equality is
 * defined after totalization, unlike ordinary object-equality counts. */
Symbol four_color_natural_keys_require(DefinitionState *);
/* Equality of all element multiplicities, after the ordinary list guards.
 * Does not assert sortedness or equality of the original list order. */
Symbol four_color_list_count_same_require(DefinitionState *);
/* COVER((offset,list),tags): every (toNat(offset)+i,list[i]) occurs in tags.
 * VALUES projects the second component of each tagged occurrence. */
enum { IV_COVER, IV_VALUES, IV_OPS };
Symbol four_color_indexed_view_require(DefinitionState *,unsigned);
/* Fixed orders, not instance-specific comparisons. Summary=(strict nonempty,
 * (first,last)); invalid summaries do not license bounds or uniqueness. */
enum { OS_JOIN, OS_SUMMARY, OS_MIN, OS_MAX, OS_OPS };
Symbol four_color_ordered_summary_require(DefinitionState *, unsigned kind, unsigned op);
/* Generic adjacent-summary algebra. JOIN takes (left,right) and a comparison
 * body binding a pair of keys. FOLD takes a list and (leafBody,comparisonBody).
 * No transitivity/order hypothesis is needed for its constructor equations. */
enum { GS_JOIN, GS_FOLD, GS_VALID, GS_FAITHFUL, GS_STRICT_ORDER, GS_OPS };
Symbol four_color_summary_require(DefinitionState *,unsigned);
/* VALID(model): rounded comparison is irreflexive/transitive on all objects;
 * a leaf whose flag rounds to true has both endpoints equal to its input. */
/* FAITHFUL takes a leaf body; STRICT_ORDER takes a comparison body. Both
 * preserve that body's bound argument under their internal quantifiers. */
Symbol four_color_summary_model(DefinitionState *,unsigned kind);
#endif
