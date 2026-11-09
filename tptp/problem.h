#ifndef TPTP_PROBLEM_H
#define TPTP_PROBLEM_H
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>

typedef enum {
  TP_VAR, TP_APP, TP_TRUE, TP_FALSE, TP_EQ, TP_NOT, TP_AND, TP_OR,
  TP_IMPL, TP_IFF, TP_XOR, TP_ALL, TP_EXISTS
} TpKind;
typedef struct TpNode TpNode;
struct TpNode {
  TpKind kind;
  char *name;
  bool distinct;
  size_t line, count, variable_count, declaration;
  TpNode **args;
  char **variables;
};
typedef struct {
  char *name, *role, *path;
  size_t line;
  size_t occurrence; /* Repeated input labels retain distinct premises. */
  bool cnf;
  TpNode *formula;
} TpStatement;
typedef struct { TpStatement *statements; size_t count; } TpProblem;

/* Expands includes and their selection lists. No kernel operations. */
TpProblem tptp_read(FILE *, const char *path, const char *include_root);
void tptp_free(TpProblem *);
void *tptp_alloc(size_t count, size_t size);
void *tptp_resize(void *, size_t count, size_t size);
/* Geometric growth for explicit traversal stacks. */
void *tptp_reserve(void *, size_t count, size_t *capacity, size_t size);
char *tptp_copy(const char *);
_Noreturn void tptp_error(const char *path, size_t line, const char *format, ...);
#endif
