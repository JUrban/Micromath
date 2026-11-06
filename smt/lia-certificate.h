#ifndef MICROMATH_LIA_CERTIFICATE_H
#define MICROMATH_LIA_CERTIFICATE_H
#include "lra-encoding.h"
#include <gmp.h>
typedef struct { int literal;Symbol left,right;bool strict; } LiaPremise;
typedef struct { size_t index;Symbol weight; } LiaReference;
typedef struct { LiaReference *references;size_t count;Symbol divisor,expression,bound,quotient,threshold; } LiaCut;
typedef struct { LiaPremise *premises;size_t count;LiaCut *cuts;size_t cut_count,conclusion; } LiaConflict;
typedef struct { LiaConflict *conflicts;size_t count; } LiaCertificate;
LiaCertificate lia_certificate_read(DefinitionState *,FILE *,const char *);
void lia_certificate_free(LiaCertificate *);
#endif
