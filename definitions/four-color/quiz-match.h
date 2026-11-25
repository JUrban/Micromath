#ifndef MICROMATH_FOUR_COLOR_QUIZ_MATCH_H
#define MICROMATH_FOUR_COLOR_QUIZ_MATCH_H
#include "quiz.h"
/* C=(quizCertificate,hub,degreeBox,locations). One location (kind,sector)
 * per question. Locations follow redpart.v's Znil,Zhub,...,Zfan3r, 0..14.
 * Additional kinds 15..19 denote F^(kind-13)(N(F^sector(anchor))).
 * They occur only at R roots on a known spoke of degree 5..8; their partners
 * are its incident hat/fan darts. Only exact arities are used; no upper-endpoint guesses or unchecked pop.
 * Direct computation certificate. Map transport and reducibility are NOT
 * consequences of this check until their global lemmas are proved. */
enum { QM_CELL=QZ_OPS,QM_ARITY,QM_NEXT,QM_PREV,QM_FAN,
 QM_INNER_DEGREE,QM_INNER_VALID,QM_ROOT_PARTNER,QM_STEP_L,QM_STEP_R,QM_RANGE,QM_SAME,QM_ROW,QM_ALL,QM_CHECK,QM_OPS };
Symbol four_color_quiz_match_require(DefinitionState *,unsigned);
const char *four_color_quiz_match_name(unsigned);
bool four_color_quiz_match_fold(unsigned,unsigned*,unsigned*);
#endif
