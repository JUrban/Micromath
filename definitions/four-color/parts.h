#ifndef MICROMATH_FOUR_COLOR_PARTS_H
#define MICROMATH_FOUR_COLOR_PARTS_H
#include "definitions/definition.h"
/* Degree interval=(lower,upperExclusive), with upperExclusive=0 meaning
 * infinity. Both endpoints are normalized with toNat. Empty intervals are
 * allowed. A degree box is a list of intervals; absent constraints are [0,inf).
 * A reference sector occupies five cells: spoke, hat, fan1, fan2, fan3.
 * Omitted fans are unconstrained; explicit fans also fix the spoke arity.
 *
 * Certificate=(kind,(P,(Q,(R,(index,(cut,0)))))).
 * 0: P implies Q (Q can be shorter); 1: P,Q incompatible at index;
 * 2: R is intersection of P,Q; 3: Q,R split P at index <=cut / >cut;
 * 4: Q is P rotated left by cut cells (0<=cut<=length P).
 * Semantic conclusions quantify ALL natural-valued degree observations;
 * they do not assert realizability or properties of a minimal counterexample. */
enum { PT_EMPTY,PT_CONTAINS,PT_SUBSET,PT_DISJOINT,PT_MEET,PT_SAME,
 PT_AT,PT_ROT_INDEX,PT_SUB_ROW,PT_SUB_ALL,PT_MEET_ROW,PT_MEET_ALL,
 PT_SPLIT_ROW,PT_SPLIT_ALL,PT_ROT_ROW,PT_ROT_ALL,PT_FIT_ROW,PT_FIT_ALL,
 PT_SHIFT_ROW,PT_SHIFT_ALL,PT_CHECK,PT_FIT,PT_SHIFT_FIT,PT_INSTANCE,PT_CONCLUSION,PT_SAMPLE,PT_OPS };
Symbol four_color_parts_require(DefinitionState *,unsigned);
Symbol four_color_part_rotation_certificate(DefinitionState *,Symbol box,Symbol rotated,Symbol cut);
const char *four_color_parts_name(unsigned);
bool four_color_parts_fold(unsigned,unsigned *row,unsigned *mode);
Symbol require_part_observation_fit(DefinitionState *);
Symbol four_color_part_observation_fit_body(DefinitionState *);
Symbol four_color_part_observation_prefix_body(DefinitionState *);
#endif
