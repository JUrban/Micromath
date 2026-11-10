#include <string.h>
#include "proof-stream.h"

bool proof_stream_header(FILE *f, bool writing) {
  const unsigned char magic[] = {'M','i','P','R','O','O','F',1};
  if (writing) return fwrite(magic, 1, sizeof(magic), f) == sizeof(magic);
  unsigned char actual[sizeof(magic)];
  return fread(actual, 1, sizeof(actual), f) == sizeof(actual) && !memcmp(actual, magic, sizeof(magic));
}

bool proof_stream_write(FILE *f, unsigned opcode, const uint64_t *args, size_t count) {
  unsigned char bytes[51]; /* One opcode and at most five 10-byte operands. */
  if (count > 5 || opcode > PROOF_SUB2) return false;
  size_t n = 0;
  bytes[n++] = (unsigned char)opcode;
  for (size_t i = 0; i < count; ++i) {
    uint64_t v = args[i];
    do {
      unsigned char b = v & 127;
      v >>= 7;
      bytes[n++] = b | (v ? 128 : 0);
    } while (v);
  }
  return fwrite(bytes, 1, n, f) == n;
}

bool proof_stream_read_number(FILE *f, uint64_t *number) {
  uint64_t v = 0;
  for (unsigned shift = 0; shift < 70; shift += 7) {
    int b = fgetc(f);
    if (b == EOF || (shift == 63 && b > 1)) return false;
    v |= (uint64_t)(b & 127) << shift;
    if (!(b & 128)) { *number = v; return true; }
  }
  return false;
}

bool proof_stream_replay(FILE *f, ThmBody *last) {
  if (!proof_stream_header(f, false)) return false;
  bool have_last = false;
  for (;;) {
    int op = fgetc(f);
    if (op == PROOF_END) return have_last && fgetc(f) == EOF && !ferror(f);
    if (op < PROOF_OPAQUE || op > PROOF_SUB2) return false;
    size_t count = op == PROOF_OPAQUE ? 1 : op == PROOF_REFL ? 2 :
                   op == PROOF_PROJ1 || op == PROOF_PROJ2 ? 3 : 5;
    uint64_t a[5];
    for (size_t i = 0; i < count; ++i)
      if (!proof_stream_read_number(f, &a[i])) return false;
    bool ok = false;
    switch (op) {
      case PROOF_OPAQUE: { Symbol s = new_node_opaque(); ok = s && s == a[0]; break; }
      case PROOF_DEFINE: { Symbol s = new_node_def(a[1],a[2],a[3],a[4]); ok = s && s == a[0]; break; }
      case PROOF_PROJ1: ok = rule_proj1(a[0],a[1],a[2]); break;
      case PROOF_PROJ2: ok = rule_proj2(a[0],a[1],a[2]); break;
      case PROOF_REFL: ok = rule_refl(a[0],a[1]); break;
      case PROOF_SUB1: ok = rule_substitute1(a[0],a[1],a[2],a[3],a[4]); break;
      case PROOF_SUB2: ok = rule_substitute2(a[0],a[1],a[2],a[3],a[4]); break;
    }
    if (!ok) return false;
    if (op != PROOF_OPAQUE) { *last = *get_thm(a[count-1]); have_last = true; }
  }
}
