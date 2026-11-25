#ifndef MICROMATH_FOUR_COLOR_QUIZ_H
#define MICROMATH_FOUR_COLOR_QUIZ_H
#include "structure.h"
/* C=(structuralData,rows,leftRoot,rightRoot), False-tailed tuples.
 * row=(tag,arity,leftChild,rightChild,startDart,testDart).
 * Tags 0..6: Qask0, Qask1, L, R, LR, LL, RR from quiz.v.
 * Child indices are strictly smaller; every non-root has one parent.
 * This checks actual map traversal/face coverage, NOT ambient occurrence or
 * reducibility. Structural data is checked by the existing SC_CHECK too. */
enum { QZ_LEFT=SC_OPS,QZ_RIGHT,QZ_VISIT,QZ_PARENT_ROW,QZ_PARENT_COUNT,
 QZ_NODE_ROW,QZ_NODE_ALL,QZ_FACE_ROW,QZ_FACE_COUNT,QZ_COVER_ROW,QZ_COVER_ALL,
 QZ_CHECK,QZ_LOCAL,QZ_OPS };
Symbol four_color_quiz_require(DefinitionState *,unsigned);
const char *four_color_quiz_name(unsigned);
bool four_color_quiz_fold(unsigned,unsigned*,unsigned*);
/* Lists of counted keys, evaluated once per quiz instead of once per query.
 * A row contributes a child at most once, even if its two edges coincide. */
Symbol require_quiz_parent_keys_row(DefinitionState*);
Symbol require_quiz_parent_keys(DefinitionState*);
Symbol require_quiz_face_keys_row(DefinitionState*);
Symbol require_quiz_face_keys(DefinitionState*);
#endif
