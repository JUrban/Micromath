#ifndef SNAPSHOT_H
#define SNAPSHOT_H
#include "symbols.h"

/* Zero means absent. Roles belong to the trusted starting snapshot, never
 * to the proof or to presentation names. */
typedef struct { Symbol truth, falsity, challenge; } SnapshotRoles;

/* Read the header and kernel, then the v4 roles and extension byte length.
 * Versions 1..3 are recognized for the general loader; they have no role
 * record or extension framing. The minimal checker requires version 4. */
bool snapshot_load_prefix(FILE *, unsigned *version, SnapshotRoles *, uint64_t *bytes);
bool snapshot_dump_prefix(FILE *, SnapshotRoles, uint64_t bytes);
bool snapshot_skip_metadata(FILE *, uint64_t bytes);
bool snapshot_roles_valid(SnapshotRoles);
#endif
