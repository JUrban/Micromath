#ifndef THEORY_H
#define THEORY_H

#include "symbols.h"

/* A scratch mark is a lifetime marker, not a theorem index. */
typedef size_t ScratchMark;

/* Shared storage, independent of the Boolean axioms and proving tools.
 * Law fields describe established facts; registration adds no theorems.
 * Returned records are copies and survive node-table reallocation. */
typedef struct {
  const char *name;
  Theorem definition, constant, unary;
} TheoryNode;

/* Call kernel init() once before using this API.
 * Failures terminate even in NDEBUG builds. Do not retain get_thm() pointers
 * across kernel calls. Names supplied to theory_opaque must outlive the theory. */
void theory_require(bool ok, const char *operation);
/* Protect a consecutive block. Unlike scratch, reserved slots survive resets.
 * Free-list selection/coalescing is constant-time; marking a block is linear
 * in its size, with amortized table growth. No address ordering is promised. */
Theorem theory_reserve(size_t count);
size_t theory_reserved_count(void);
bool theory_is_reserved(Theorem theorem);
/* Scratch uses any unreserved slots that are not currently live temporaries.
 * Resetting a mark releases temporaries created since that mark, without
 * clearing their kernel contents. Reserved slots are never released. */
ScratchMark theory_scratch_mark(void);
Theorem theory_scratch_reserve(size_t count);
void theory_scratch_reset(ScratchMark mark);
size_t theory_scratch_peak(void);
/* End a function's scratch frame, preserving only its returned theorem in
 * scratch (or returning an earlier theorem unchanged). No theorem is copied. */
Theorem theory_scratch_return(ScratchMark mark, Theorem result);
/* Preserve several results without copying; duplicates and older results are allowed. */
void theory_scratch_return_many(ScratchMark mark, size_t count, const Theorem *results);
/* Reserve an existing result in place so it survives scratch resets.
 * Already reserved results are returned unchanged; no theorem is copied. */
Theorem theory_keep(Theorem result);
size_t theory_symbol_count(void);
Symbol theory_opaque(const char *name);
TheoryNode theory_node(Symbol symbol);
/* Return out = f(x,y), reusing an existing definition when possible.
 * New definitions are retained; projection/reflexivity results are scratch. */
Theorem theory_define(Symbol f, Symbol x, Symbol y);
void theory_constant(Symbol symbol, Theorem two_consecutive_laws);
void theory_unary(Symbol symbol, Theorem diagonal_law);
/* Changes when registered normalization laws change; guards prover caches. */
uint64_t theory_metadata_epoch(void);

/* Import declarations made directly through the kernel before the theory
 * allocator starts. The prefix is reserved once; nodes are imported in
 * order, checking each definition against its actual kernel theorem.
 * Equal definition bodies may have different imported symbols: each keeps
 * its definition, while theory_define uses the first representative. */
void theory_import_begin(Theorem theorem_limit);
void theory_import_node(Symbol symbol, const char *name, Theorem definition);

#endif
