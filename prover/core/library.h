#ifndef MICROMATH_PROVER_CORE_LIBRARY_H
#define MICROMATH_PROVER_CORE_LIBRARY_H
#include "theorem-dump.h"

/* Attach once after importing a dump; no definitions or proof steps run.
 * Without a dump, the first getter imports identifiers from declarations. */
void prover_library_attach(TheoremMetadata *);
/* Syntax guides a requested proof; it never supplies a theorem. */
bool prover_library_syntax(Symbol,SymbolSyntax *);
Symbol prover_xor(void);
Symbol prover_iff(void);
Symbol prover_ctx_keep(void); /* Also derives its unary normalization law. */
Symbol prover_select(void);
Symbol prover_intersection(void);
/* Recognition never creates symbols. Useful when inspecting arbitrary terms
 * or instantiating recipes that may use optional library constructors. */
typedef enum { LIB_XOR, LIB_IFF, LIB_KEEP, LIB_SELECT, LIB_INTERSECTION, LIB_COUNT } LibrarySymbol;
bool prover_library_matches(Symbol, LibrarySymbol);
bool prover_library_constructor(Symbol);
#endif
