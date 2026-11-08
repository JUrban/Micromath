#ifndef MICROMATH_TPTP_TERM_LAYOUT_H
#define MICROMATH_TPTP_TERM_LAYOUT_H
#include "ir.h"
#include "symbols.h"
#include <stdint.h>
/* Translation-only information. No theorem is inferred by this module. */
typedef struct TermLayouts TermLayouts;
typedef struct {
  IrNode **variables;
  size_t count;
} TermSupport;
typedef struct {
  uint64_t support_nodes, cache_hits, cache_misses, match_nodes, reused;
} TermLayoutStats;
TermLayouts *term_layout_begin(const Ir *);
TermSupport term_support(TermLayouts *, IrNode *);
bool term_layout_lookup(TermLayouts *, IrNode *, unsigned mode, unsigned depth,
                        Symbol model, const Symbol *values, Symbol *result);
void term_layout_record(TermLayouts *, IrNode *, unsigned mode, unsigned depth,
                        Symbol model, const Symbol *values, size_t slots,
                        Symbol result);
/* Match a previous expression, with parameters mapped to its actual variable
 * positions. Only candidates compiled over the supplied standard selectors
 * are eligible; arbitrary witnesses are never used as formal parameters. */
bool term_layout_find(TermLayouts *, IrNode *body, unsigned mode,
                      IrNode **parameters, size_t count, Symbol **assignment,
                      size_t *slots, Symbol *result,
                      void (*selectors)(Symbol, Symbol *, size_t));
TermLayoutStats term_layout_stats(const TermLayouts *);
void term_layout_end(TermLayouts *);
#endif
