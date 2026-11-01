#ifndef PRINT_DUMP_H
#define PRINT_DUMP_H
#include "theorem-dump.h"

/* Read-only presentation of the kernel's nonzero theorem slots.
 * Levels 0..8 are cumulative; see print-dump --help. Diagnostics go to stderr.
 * Definition = first equation whose RHS IDs are strictly smaller than its LHS.
 * Unnamed definitions expand at levels >=3; missing coverage only warns.
 * Named constants are declared before first use unless that line defines them.
 * Extra symbols always remain explicitly named. No kernel state is modified. */
bool print_dump(FILE *, const TheoremMetadata *, unsigned level, const char **error);

/* Small interfaces retained for callers printing in-memory theorem sets. */
bool print_theorems(FILE *, const PrintName *, size_t);
bool print_theorems_expanded(FILE *, const PrintName *, size_t,
                             const PrintInfix *, size_t, const char **);
#endif
