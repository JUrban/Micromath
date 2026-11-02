#ifndef SMT_ABSTRACTION_H
#define SMT_ABSTRACTION_H
#include "primo.h"
typedef struct { int64_t *literals; size_t count; } PrimoSatClause;
typedef struct {
  PrimoLiteral *atoms; size_t atom_count,variable_count;
  PrimoSatClause *clauses; size_t clause_count;
} PrimoAbstraction;
/* Same numbering for solver output and kernel replay. Original rows retain
 * false (0) and true (INT64_MIN); DIMACS drops false and emits v|!v for true. */
PrimoAbstraction primo_abstract(const Primo *p);
bool primo_write_dimacs(FILE *out,const Primo *p,const PrimoAbstraction *a);
void primo_abstraction_free(PrimoAbstraction *a);
#endif
