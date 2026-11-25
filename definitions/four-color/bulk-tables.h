#ifndef MICROMATH_FOUR_COLOR_BULK_TABLES_H
#define MICROMATH_FOUR_COLOR_BULK_TABLES_H
#include "definitions/definition.h"
/* Finite set-coded trees, independent of opaque logical pair membership.
 * Leaf payload=(key,value). Fork has two set-coded children. */
enum { BT_LEAF, BT_FORK, BT_VALUES, BT_LIST, BT_READ, BT_RANGE, BT_VALID, BT_COUNT };
Symbol four_color_bulk_require(DefinitionState *, unsigned);
/* Generic fold; algebra=(default,(leafBody,joinBody)), both bodies bind one value. */
Symbol four_color_bulk_fold_require(DefinitionState *);
/* One evaluation row: X=(node,valuation), Y=algebra binding one value. */
Symbol four_color_bulk_rule_require(DefinitionState *);
/* Binder body of the exact choice predicate used by bulkTreeFold(X,Y). */
Symbol four_color_bulk_predicate(DefinitionState *);
enum { NR_LEAF, NR_JOIN, NR_RANGE, NR_COUNT };
Symbol four_color_numeric_range_require(DefinitionState *, unsigned);
Symbol four_color_list_absent_require(DefinitionState *);
Symbol four_color_numeric_sorted_require(DefinitionState *);
enum { SV_ROW, SV_ALL, SV_CHECK, SV_COUNT };
Symbol four_color_sorted_view_require(DefinitionState *, unsigned);
enum { NS_JOIN, NS_SUMMARY, NS_COUNT };
Symbol four_color_sorted_summary_require(DefinitionState *, unsigned);
#endif
