#ifndef THEOREM_DUMP_H
#define THEOREM_DUMP_H

#include <stdio.h>
#include "snapshot.h"

typedef struct { Symbol symbol; const char *name; } PrintName;
typedef struct { Symbol symbol; const char *text; } PrintInfix;
/* bind_mask bit 0/1 introduces one context variable in argument 0/1. */
typedef struct { Symbol symbol; unsigned char arity, bind_mask; } SymbolSyntax;

typedef struct { const char *key; uint64_t value; } TheoremProperty;

/* Stable lookup keys are independent of display names. Tables have unique,
 * nonempty keys; values refer to existing kernel symbols/theorem slots. */
typedef struct { const char *key; uint64_t value; } TheoremIdentifier;

typedef struct {
  SnapshotRoles roles;
  TheoremIdentifier *symbol_ids, *theorem_ids;
  size_t symbol_id_count, theorem_id_count;
  PrintName *names;
  size_t name_count;
  PrintInfix *infix;
  size_t infix_count;
  TheoremProperty *properties;
  size_t property_count;
  SymbolSyntax *syntax;
  size_t syntax_count;
  struct MetadataLookup *lookup; /* Private, nonserialized lookup/allocation state. */
} TheoremMetadata;

/* Version 4: header, unchanged kernel dump, three uint64 role IDs,
 * uint64 extension byte length, then names/infix/properties/syntax and
 * symbol/theorem identifier tables. All integers are little-endian.
 * Writers emit v4; the full loader also imports v1..3. See Formats.md. */
bool dump_theorem_snapshot(FILE *out, const PrintName *names, size_t name_count,
                           const PrintInfix *infix, size_t infix_count);

bool dump_theorem_snapshot_metadata(FILE *out, const TheoremMetadata *metadata);
bool theorem_metadata_property(const TheoremMetadata *metadata, const char *key, uint64_t *value);
bool theorem_metadata_add_property(TheoremMetadata *metadata, const char *key, uint64_t value);

/* Restores the kernel and allocates metadata; no axioms or theory registry
 * are needed. Pass an empty/zeroed metadata record. On failure metadata is
 * empty and the kernel state must not be used until successful init/load.
 * The printer validates naming/notation conventions when the data is used. */
bool load_theorem_snapshot(FILE *in, TheoremMetadata *metadata);
void free_theorem_metadata(TheoremMetadata *metadata);
/* Loaded metadata and add_* calls enable indexes automatically. Borrowed,
 * read-only table views can use the same getters without indexes. Tables may
 * be grown/appended directly; existing keys/order must stay unchanged.
 * Before editing/removing entries or shrinking allocations, discard indexes
 * (does not free the tables).
 * Metadata owns its indexes and must not be shallow-copied while indexed. */
bool theorem_metadata_index(TheoremMetadata *);
void theorem_metadata_unindex(TheoremMetadata *);
const char *theorem_metadata_name(const TheoremMetadata *, Symbol);
bool theorem_metadata_syntax(const TheoremMetadata *, Symbol, SymbolSyntax *);
/* Semantic names resolve exclusively through the role record. Other names
 * require exactly one matching display name. */
bool theorem_metadata_symbol(const TheoremMetadata *metadata, const char *name, Symbol *symbol);
/* Display-name collision check, including names with ambiguous bindings. */
bool theorem_metadata_name_exists(const TheoremMetadata *,const char *name);
bool theorem_metadata_add_name(TheoremMetadata *metadata, Symbol symbol, const char *name);

/* Reserved names cannot be installed as ordinary display names. */
bool theorem_metadata_set_role(TheoremMetadata *, const char *name, Symbol);
bool theorem_metadata_add_symbol_id(TheoremMetadata *, const char *key, Symbol);
bool theorem_metadata_add_theorem_id(TheoremMetadata *, const char *key, Theorem);
bool theorem_metadata_symbol_id(const TheoremMetadata *, const char *key, Symbol *);
bool theorem_metadata_theorem_id(const TheoremMetadata *, const char *key, Theorem *);
/* Apply optional state.definition.v1/<symbol> records to a definition index.
 * Every explicit handle must contain a qualifying definition of that symbol.
 * Other entries in the caller's index are left unchanged. No kernel mutations. */
bool theorem_metadata_restore_definitions(const TheoremMetadata *, Theorem *index, size_t count);

/* Missing syntax means binary, with neither argument binding a context.
 * The syntax table holds (uint64 ID, byte arity, byte mask) records. */
bool theorem_metadata_add_infix(TheoremMetadata *, Symbol, const char *);
bool theorem_metadata_add_syntax(TheoremMetadata *, Symbol, unsigned arity, unsigned bind_mask);

#endif
