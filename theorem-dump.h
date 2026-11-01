#ifndef THEOREM_DUMP_H
#define THEOREM_DUMP_H

#include <stdio.h>
#include "symbols.h"

typedef struct { Symbol symbol; const char *name; } PrintName;
typedef struct { Symbol symbol; const char *text; } PrintInfix;
/* bind_mask bit 0/1 introduces one context variable in argument 0/1. */
typedef struct { Symbol symbol; unsigned char arity, bind_mask; } SymbolSyntax;

typedef struct { const char *key; uint64_t value; } TheoremProperty;

typedef struct {
  PrintName *names;
  size_t name_count;
  PrintInfix *infix;
  size_t infix_count;
  TheoremProperty *properties;
  size_t property_count;
  SymbolSyntax *syntax;
  size_t syntax_count;
} TheoremMetadata;

/* Micromath dump (.umd), sequentially with no seeking:
 *   8 bytes: 'M', 'L', 'M', 'E', 'T', 'A', 0, 1 (metadata format v1)
 *   unmodified dump_theorems output
 *   name count; name entries; infix count; infix entries
 * Each count is a little-endian uint64. An entry is a symbol ID, a byte
 * length (both little-endian uint64), and that many bytes without a NUL.
 * Infix strings preserve whitespace and UTF-8 verbatim.
 * The header is mandatory at byte zero, checked before loading kernel data.
 * Old dumps with the header after the kernel data must be converted/rebuilt.
 * Streams remain open, positioned immediately after the snapshot. */
bool dump_theorem_snapshot(FILE *out, const PrintName *names, size_t name_count,
                           const PrintInfix *infix, size_t infix_count);

/* With properties, metadata v2 appends a property count and entries after
 * the infix table. Each entry is uint64 value, uint64 key length, key bytes.
 * Keys are unique nonempty strings. Unknown keys are preserved. Without
 * properties or syntax this writes v1; syntax selects v3. The loader accepts
 * all three versions. */
bool dump_theorem_snapshot_metadata(FILE *out, const TheoremMetadata *metadata);
bool theorem_metadata_property(const TheoremMetadata *metadata, const char *key, uint64_t *value);
bool theorem_metadata_add_property(TheoremMetadata *metadata, const char *key, uint64_t value);

/* Restores the kernel and allocates metadata; no axioms or theory registry
 * are needed. Pass an empty/zeroed metadata record. On failure metadata is
 * empty and the kernel state must not be used until successful init/load.
 * The printer validates naming/notation conventions when the data is used. */
bool load_theorem_snapshot(FILE *in, TheoremMetadata *metadata);
void free_theorem_metadata(TheoremMetadata *metadata);
/* Exactly one matching name is required. Names identify roles, not proofs. */
bool theorem_metadata_symbol(const TheoremMetadata *metadata, const char *name, Symbol *symbol);
bool theorem_metadata_add_name(TheoremMetadata *metadata, Symbol symbol, const char *name);

/* Missing syntax means binary, with neither argument binding a context.
 * Version 3 appends a syntax count and (uint64 ID, byte arity, byte mask)
 * records after the property table (which is present even when empty). */
bool theorem_metadata_add_syntax(TheoremMetadata *, Symbol, unsigned arity, unsigned bind_mask);

#endif
