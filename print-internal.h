#ifndef PRINT_INTERNAL_H
#define PRINT_INTERNAL_H
#include "print-dump.h"
#include "definitions.h"
#define ABSENT UINT64_MAX
/* Shared data, not rendering policy. Binding contents belong to print-context. */
typedef struct { unsigned char *bytes;size_t bits,split;bool valid; } Number;
typedef struct {
  Symbol symbol;
  const char *name,*label,*infix;
  Theorem definition;
  unsigned arity,bind_mask;
  bool defined,covered,extra,seen;
  Number number;
} Node;
typedef struct Binding Binding;
typedef struct { unsigned depth,fresh;const Binding *values;bool explicit_maps; } Scope;
typedef enum { TOP,NESTED,BINDER_BODY,HEAD,DEFINITION_HEAD } Position;
typedef struct {
  FILE *out;Node *nodes;size_t count,capacity;Node **pending;size_t pending_count;
  PrintOptions options;
  Symbol p0,p1,bvar,lift,let,pair,comp,id,tail,keep;
  Symbol truth,falsity,singleton,two,add,mul,square,neg;
  bool numeral_error;
} Printer;
Node *print_node(Printer *,Symbol);
bool print_expandable(const Node *);
void print_expose(Printer *,Node *);
bool print_named_token(Printer *,Node *);
bool print_symbol(Printer *,Symbol,Scope,Position);
/* A variable path starts with X, Y, or B (bvar0), followed by projection bits. */
bool print_variable_path(Printer *,Symbol,char *,size_t *);
bool print_variable(Printer *,const char *,size_t,Scope,Position);
Symbol print_resolve(Printer *,const TheoremMetadata *,const char *key,const char *fallback);

bool print_context_argument(Printer *,Symbol,Scope);
void print_context_scopes(Printer *,ThmBody,Scope *,Scope *);
bool print_context_special(Printer *,ThmBody,Scope,Position,bool *handled);
bool print_context_variable(Printer *,const char *,size_t,Scope,Position);

bool print_numerals_prepare(Printer *,const TheoremMetadata *);
const Number *print_numeral(Printer *,Symbol);
const Number *print_negative_numeral(Printer *,Symbol);
bool print_numeral_base(Printer *,Symbol);
void print_numeral_cover(Printer *,Symbol);
bool print_number(FILE *,Printer *,const Number *);
bool print_numeral_body(Printer *,ThmBody,bool *handled);
#endif
