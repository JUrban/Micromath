#ifndef MICROMATH_FOUR_COLOR_SEMANTIC_BOUND_H
#define MICROMATH_FOUR_COLOR_SEMANTIC_BOUND_H
#include "definitions/definition.h"
#include "guarded-bound.h"
/* These are semantic statements, not predicates checking a search program.
 * Model = pair(targetBoxes, sourceBoxes).
 * State = pair(box, excludedBoxes); exclusions contain boxes, not table IDs.
 * Node = pair(State, pair(positiveAllowance, negativeAllowance)).
 * Lists and allowances use their existing totalizations.
 */
Symbol require_local_state_allows(DefinitionState *); /* State, observation list */
Symbol require_local_charge_instance(DefinitionState *); /* Model, pair(Node, observations) */
Symbol require_local_charge_bound(DefinitionState *); /* Model, Node; all observations */
Symbol require_local_data_bound(DefinitionState *); /* original local data, Node */
Symbol require_local_count_upper(DefinitionState *); /* State, pair(box list, bound) */
Symbol require_local_count_lower(DefinitionState *);
Symbol require_local_count_equivalent(DefinitionState *); /* State, pair(tables) */
Symbol require_local_box_cover(DefinitionState *); /* parent box, pair(children) */
Symbol require_local_state_refines(DefinitionState *); /* parent, child */
Symbol require_local_exclusions_cover(DefinitionState *); /* every box in Y occurs in X */
Symbol require_local_box_splice(DefinitionState *); /* count, (box,(start,tail)) */
Symbol require_local_table_onto(DefinitionState *); /* rule list, (hub/site,tail) */
Symbol require_local_range_box(DefinitionState *); /* index, range; unconstrained prefix */
Symbol require_local_subset_offset(DefinitionState *); /* (box,index), constraint list */
Symbol require_local_range_within(DefinitionState *); /* box, (index, constraint) */
Symbol require_local_table_within(DefinitionState *); /* every box in table within one coordinate band */
Symbol require_local_universal_prefix(DefinitionState *); /* n unconstrained intervals before Y */
enum {NB_UPPER=GB_OPS,NB_LOWER,NB_CHARGE,NB_MATCH_BOX_ROW,NB_MATCH_BOX_ALL,
 NB_MATCH_HUB_ROW,NB_MATCH_HUB_ALL,NB_OPS};
Symbol four_color_semantic_bound_require(DefinitionState*,unsigned);
const char*four_color_semantic_bound_name(unsigned);
bool four_color_semantic_bound_fold(unsigned,unsigned*,unsigned*);
#endif
