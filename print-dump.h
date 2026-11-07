#ifndef PRINT_DUMP_H
#define PRINT_DUMP_H
#include "theorem-dump.h"
typedef enum { PRINT_NAMES_NONE, PRINT_NAMES_ROLES, PRINT_NAMES_ALL, PRINT_NAMES_INFIX } PrintNames;
typedef enum { PRINT_TERMS_RAW, PRINT_TERMS_CLASSIFIED, PRINT_TERMS_EXPANDED,
               PRINT_TERMS_ARITY, PRINT_TERMS_CONTEXT, PRINT_TERMS_FULLCONTEXT } PrintTerms;
typedef struct {
  PrintNames names;
  PrintTerms terms;
  bool numbers,projections,omit_true;
} PrintOptions;
/* Presets supply defaults; callers may override any field independently. */
bool print_preset(const char *name,PrintOptions *);
/* Read-only display. Classification uses the first equation whose RHS IDs
 * are smaller than its LHS. Anonymous definitions expand from EXPANDED on.
 * Metadata names remain expansion boundaries even when their labels are hidden.
 * Diagnostics go to stderr; omitted-definition coverage only warns.
 * omit_true requires CLASSIFIED or above. No kernel state is modified. */
bool print_dump(FILE *,const TheoremMetadata *,const PrintOptions *,const char **error);
bool print_theorems(FILE *,const PrintName *,size_t);
bool print_theorems_expanded(FILE *,const PrintName *,size_t,const PrintInfix *,size_t,const char **);
#endif
