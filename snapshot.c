#include <string.h>
#include "snapshot.h"

static const unsigned char header[] = {'M','L','M','E','T','A',0,4};

bool snapshot_roles_valid(SnapshotRoles r) {
  Symbol ids[] = {r.truth, r.falsity, r.challenge};
  for (unsigned i=0; i<3; ++i) if (ids[i]) {
    if (ids[i] <= Y || ids[i] > get_last_const()) return false;
    for (unsigned j=0; j<i; ++j) if (ids[i] == ids[j]) return false;
  }
  return true;
}

bool snapshot_load_prefix(FILE *in, unsigned *version, SnapshotRoles *roles, uint64_t *bytes) {
  unsigned char h[8];
  *roles = (SnapshotRoles){0}; *bytes = 0;
  if (!in || fread(h,1,8,in)!=8 || memcmp(h,header,7) || h[7]<1 || h[7]>4) return false;
  *version=h[7];
  if (!load_theorems(in)) return false;
  if (*version<4) return true;
  return load_symbol(&roles->truth,in) && load_symbol(&roles->falsity,in) &&
    load_symbol(&roles->challenge,in) && load_symbol(bytes,in) && snapshot_roles_valid(*roles);
}

bool snapshot_dump_prefix(FILE *out, SnapshotRoles roles, uint64_t bytes) {
  return snapshot_roles_valid(roles) && fwrite(header,1,8,out)==8 && dump_theorems(out) &&
    dump_symbol(roles.truth,out) && dump_symbol(roles.falsity,out) &&
    dump_symbol(roles.challenge,out) && dump_symbol(bytes,out);
}

bool snapshot_skip_metadata(FILE *in, uint64_t bytes) {
  unsigned char buffer[4096];
  while (bytes) {
    size_t n=bytes<sizeof(buffer) ? (size_t)bytes : sizeof(buffer);
    if (fread(buffer,1,n,in)!=n) return false;
    bytes-=n;
  }
  return !ferror(in);
}
