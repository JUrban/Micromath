#ifndef MICROMATH_LRA_ENCODING_H
#define MICROMATH_LRA_ENCODING_H
#include "definitions/definition.h"
/* Shared statement/certificate syntax. This module only creates definitions;
 * it never admits axioms or proves clauses. One session may be open at a time. */
typedef struct LraExpr {
  char *text;bool quoted,string;size_t line,n,cap;struct LraExpr **items;
} LraExpr;
/* The numeric tag denotes Real in the LRA namespace, Int in LIA. */
typedef enum { LRA_REAL, LRA_BOOL } LraSort;
typedef struct { Symbol s;LraSort sort;int lit;bool constant,numeric,zero; } LraValue;
enum { LRA_LEAF, LRA_CONJ, LRA_DISJ, LRA_IMPLIES, LRA_EQUIV, LRA_CONDITIONAL, LRA_FIXED_FALSE, LRA_FIXED_TRUE };
typedef struct { Symbol s;int kind,a,b,c;int *inputs;size_t n; } LraBoolean;
/* AND/OR gates have a packed list of inputs. Clause rule zero is the long
 * gate clause; rules 1..n select its inputs. Other gates use fixed rules. */
typedef struct { int *literals;size_t n;bool global;Symbol s;size_t gate,rule;Symbol source; } LraClause;
/* Enumerate live C-side symbol handles without constructing proofs. Visitors
 * must not mutate the owning data. Duplicates and X/Y are permitted. */
typedef void (*SmtSymbolVisitor)(void *context,Symbol symbol);
/* Call after clausification; includes source data even when SAT omits it. */
void lra_encoding_visit_symbols(SmtSymbolVisitor,void *context);
LraExpr *lra_read(FILE *,const char *path);
/* Scan ignored top-level certificate CNF bodies without retaining their AST.
 * Section headers and all other syntax are retained; lexical checks remain. */
LraExpr *lra_read_certificate(FILE *,const char *path);
void lra_expr_free(LraExpr *);
bool lra_atom(const LraExpr *,const char *);
bool lra_form(const LraExpr *,const char *);
void lra_encoding_begin(DefinitionState *,TheoremMetadata *);
/* Same encoding, integer operations and separate metadata namespace. */
void lia_encoding_begin(DefinitionState *,TheoremMetadata *);
/* Two source passes: collect declarations, then compile/free one command at
 * a time. Nonseekable input is spooled. The caller owns the input stream. */
void lra_encoding_build(FILE *,const char *path);
void lra_encoding_import(void);
/* Reconstruct temporary SAT data; newly created definitions must be recorded. */
void lra_encoding_prepare(void);
void lra_encoding_end(void);
LraValue lra_compile(const LraExpr *);
size_t lra_variable_count(void);
/* Original source spelling; returns zero if absent, otherwise index+1. */
size_t lra_find_variable(const char *);
LraValue lra_variable(size_t);
const char *lra_variable_name(size_t);
size_t lra_boolean_count(void);
LraBoolean lra_boolean(size_t); /* Returned by value: compilation can grow arrays. */
LraValue lra_boolean_add(Symbol,int kind,int a,int b,int c);
Symbol lra_literal(int);
int lra_literal_for_symbol(Symbol);
/* Prover-side Boolean shape, justified separately by an exact theorem. */
void lra_boolean_define(size_t index,int kind,int a,int b,int c);
void lra_clausify(void); /* Append obligations for newly created Boolean gates. */
size_t lra_clause_count(void);
LraClause lra_clause(size_t);
Symbol lra_assertions(void);
Symbol lra_challenge(void);
void lra_write_cnf(FILE *);
#endif
