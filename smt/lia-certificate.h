#ifndef MICROMATH_LIA_CERTIFICATE_H
#define MICROMATH_LIA_CERTIFICATE_H
#include "lra-encoding.h"
#include <gmp.h>
/* Untrusted planning hint a <= b + offset. Replay proves its equivalence to
 * the original bound before using it; absent variables are the integer zero. */
typedef struct { bool valid;Symbol left,right,offset; } LiaDifference;
typedef struct { int literal;Symbol left,right;bool strict;LiaDifference difference; } LiaPremise;
typedef struct { size_t index;Symbol weight; } LiaReference;
typedef struct { LiaReference *references;size_t count;Symbol divisor,expression,bound,quotient,threshold,round_lower_divisor;LiaDifference difference; } LiaCut;
typedef struct { LiaPremise *premises;size_t count;LiaCut *cuts;size_t cut_count,conclusion; } LiaConflict;
typedef struct { LiaConflict *conflicts;size_t count; } LiaCertificate;
LiaCertificate lia_certificate_read(DefinitionState *,FILE *,const char *);
void lia_certificate_free(LiaCertificate *);
/* All symbols retained by this conflict, including optimization hints. Keep
 * the visitor in sync with Symbol fields when extending the certificate. */
void lia_conflict_visit_symbols(const LiaConflict *,SmtSymbolVisitor,void *context);
bool lia_chains_enabled(void);
#endif
