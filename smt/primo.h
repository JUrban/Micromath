#ifndef SMT_PRIMO_H
#define SMT_PRIMO_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef struct { char *name; size_t arity, line; bool boolean; } PrimoDecl;
typedef struct { size_t function, *args; uint64_t hash; } PrimoTerm;
enum { PRIMO_FALSE, PRIMO_TRUE, PRIMO_EQ, PRIMO_NEQ, PRIMO_BOOL, PRIMO_NOT_BOOL };
/* Paired kinds differ in their low bit. Boolean atoms use a as their
 * zero-argument term ID; b is unused. Conflicts only admit kinds through NEQ. */
typedef struct { unsigned kind; size_t a, b; } PrimoLiteral;
typedef struct { PrimoLiteral *literals; size_t count, line; } PrimoClause;
typedef struct {
  const char *path;
  PrimoDecl *decls; size_t decl_count;
  PrimoTerm *terms; size_t term_count;
  PrimoClause *clauses, *conflicts; size_t clause_count, conflict_count;
} Primo;

/* Fatal errors include the input path and line. No kernel dependencies. */
Primo primo_load(const char *path, bool read_conflicts);
void primo_free(Primo *p);
/* Detect existing hard-link aliases and normalized output-path aliases. */
bool primo_same_file(const char *a, const char *b);
void *primo_alloc(size_t count, size_t size);
void *primo_grow(void *ptr, size_t *capacity, size_t count, size_t size);
void primo_require(bool ok, const char *message);
void primo_print_term(FILE *out, const Primo *p, size_t term, bool json);
#endif
