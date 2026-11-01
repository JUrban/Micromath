#include <stdlib.h>
#include <string.h>
#include "print-dump.h"

static void check(bool ok, const char *what) {
  if (!ok) { fprintf(stderr, "%s\n", what); exit(EXIT_FAILURE); }
}

static FILE *temporary(void) {
  FILE *f = tmpfile();
  check(f != NULL, "temporary file");
  return f;
}

static unsigned char *contents(FILE *f, size_t *length) {
  check(fflush(f) == 0, "flush");
  long end = ftell(f);
  check(end >= 0, "tell");
  *length = (size_t)end;
  unsigned char *bytes = malloc(*length + 1);
  check(bytes != NULL && fseek(f, 0, SEEK_SET) == 0, "read allocation/seek");
  check(fread(bytes, 1, *length, f) == *length, "read bytes");
  return bytes;
}

static FILE *input(const unsigned char *bytes, size_t length) {
  FILE *f = temporary();
  check(fwrite(bytes, 1, length, f) == length && fseek(f, 0, SEEK_SET) == 0, "prepare input");
  return f;
}

static void rejected(const unsigned char *bytes, size_t length) {
  check(init(), "reset before rejected load");
  FILE *f = input(bytes, length);
  TheoremMetadata metadata = {0};
  check(!load_theorem_snapshot(f, &metadata), "reject malformed snapshot");
  check(!metadata.names && !metadata.infix && !metadata.name_count && !metadata.infix_count &&
        !metadata.properties && !metadata.property_count && !metadata.syntax && !metadata.syntax_count,
        "failed load frees all metadata");
  fclose(f);
}

static void rejected_header(const unsigned char *bytes, size_t length) {
  check(init(), "header rejection fixture");
  Symbol s = new_node_opaque();
  check(_set_thm(s, s, X, Y, 3), "header rejection sentinel");
  const ThmBody *before = get_thm(3);
  FILE *f = input(bytes, length);
  TheoremMetadata metadata = {0};
  check(!load_theorem_snapshot(f, &metadata), "reject invalid leading header");
  check(ftell(f) == (long)(length < 8 ? length : 8), "only header consumed");
  check(get_last_const() == s && get_thm_used_space() == 4 &&
        get_thm(3) == before && get_thm(3)->out == s,
        "header checked before loading or allocating kernel state");
  free_theorem_metadata(&metadata);
  fclose(f);
}

int main(void) {
  check(init(), "kernel initialization");
  Symbol a = new_node_opaque(), unused = new_node_opaque();
  Symbol d = new_node_def(a, X, Y, 0);
  check(a == 2 && unused == 3 && d == 4 && _set_thm(a, a, d, Y, 7), "fixture");
  PrintName names[] = {{X, "X"}, {Y, "Y"}, {a, "member"}, {unused, "unused"}, {d, "result"}};
  PrintInfix infix[] = {{a, " ∈ "}};
  FILE *snapshot = temporary(), *kernel = temporary(), *before = temporary();
  check(dump_theorem_snapshot(snapshot, names, 5, infix, 1), "dump snapshot");
  check(dump_theorems(kernel), "dump kernel alone");
  check(print_theorems_expanded(before, names, 5, infix, 1, NULL), "print before load");
  size_t size, kernel_size, before_size;
  unsigned char *bytes = contents(snapshot, &size), *kernel_bytes = contents(kernel, &kernel_size);
  unsigned char *before_bytes = contents(before, &before_size);
  check(kernel_size == 16 + 8 * 32 && size > kernel_size && !memcmp(bytes + 8, kernel_bytes, kernel_size),
        "unmodified kernel bytes follow the header");
  check(!memcmp(bytes, "MLMETA\0\1", 8), "mandatory header starts snapshot");
  fclose(snapshot); fclose(kernel); fclose(before);
  free(kernel_bytes);

  for (size_t length = 0; length < 8; ++length) rejected_header(bytes, length);
  rejected_header((const unsigned char *)"MLPROOF\1", 8);
  rejected_header((const unsigned char *)"p cnf 1 1\n1 0\n", 14);
  bytes[7] = 4;
  rejected_header(bytes, size);
  bytes[7] = 1;
  /* Old placement must not fall back to treating an arbitrary file as counts. */
  unsigned char *legacy = malloc(size);
  check(legacy != NULL, "old layout fixture");
  memcpy(legacy, bytes + 8, kernel_size);
  memcpy(legacy + kernel_size, bytes, 8);
  memcpy(legacy + kernel_size + 8, bytes + kernel_size + 8, size - kernel_size - 8);
  rejected_header(legacy, size);
  free(legacy);

  check(init(), "clear kernel before load");
  FILE *in = input(bytes, size);
  TheoremMetadata metadata = {0};
  check(load_theorem_snapshot(in, &metadata) && ftell(in) == (long)size, "load complete snapshot");
  check(metadata.name_count == 5 && metadata.infix_count == 1, "metadata counts");
  for (size_t i = 0; i < 5; ++i)
    check(metadata.names[i].symbol == names[i].symbol && !strcmp(metadata.names[i].name, names[i].name),
          "names, including unused opaque symbol, preserved");
  check(metadata.infix[0].symbol == a && !strcmp(metadata.infix[0].text, " ∈ "), "Unicode and spaces preserved");
  check(get_thm_used_space() == 8 && get_thm(0)->out == d && get_thm(1)->out == 0 && get_thm(7)->x == d,
        "theorem bodies and sparse slots restored");
  check(new_node_opaque() == 5, "symbol allocation state restored");
  FILE *after = temporary();
  check(print_theorems_expanded(after, metadata.names, metadata.name_count,
                                metadata.infix, metadata.infix_count, NULL), "print restored state");
  size_t after_size;
  unsigned char *after_bytes = contents(after, &after_size);
  check(after_size == before_size && !memcmp(after_bytes, before_bytes, after_size), "same expanded output");
  free(after_bytes); free(before_bytes); fclose(after); fclose(in);
  free_theorem_metadata(&metadata);
  check(!metadata.names && !metadata.infix && !metadata.name_count && !metadata.infix_count, "metadata release");

  for (size_t length = 0; length < size; ++length) rejected(bytes, length);
  bytes[7] = 4;
  rejected(bytes, size); /* Unsupported metadata version. */
  bytes[7] = 1;
  unsigned char saved_count[8];
  memcpy(saved_count, bytes + kernel_size + 8, 8);
  memset(bytes + kernel_size + 8, 255, 8);
  rejected(bytes, size); /* Count overflows the allocation size. */
  memcpy(bytes + kernel_size + 8, saved_count, 8);
  bytes[kernel_size + 32] = 0; /* Embedded NUL in first name. */
  rejected(bytes, size);
  free(bytes);

  check(init(), "empty kernel");
  snapshot = temporary();
  check(dump_theorem_snapshot(snapshot, NULL, 0, NULL, 0), "empty snapshot");
  long end = ftell(snapshot);
  check(fputc('!', snapshot) != EOF && fseek(snapshot, 0, SEEK_SET) == 0, "append another record");
  check(load_theorem_snapshot(snapshot, &metadata) && ftell(snapshot) == end && fgetc(snapshot) == '!',
        "loader stops exactly after metadata");
  check(get_thm_used_space() == 0 && new_node_opaque() == 2, "empty state restored");
  free_theorem_metadata(&metadata);
  fclose(snapshot);

  check(init(), "property fixture kernel");
  TheoremMetadata extended = {0};
  check(theorem_metadata_add_property(&extended, "sat.variables", 0) &&
        theorem_metadata_add_property(&extended, "future.option", UINT64_MAX), "add properties");
  check(!theorem_metadata_add_property(&extended, "sat.variables", 1) &&
        !theorem_metadata_add_property(&extended, "", 1), "reject duplicate/empty property keys");
  snapshot = temporary();
  check(dump_theorem_snapshot_metadata(snapshot, &extended), "dump properties");
  bytes = contents(snapshot, &size);
  check(bytes[7] == 2, "properties select metadata v2");
  fclose(snapshot);
  free_theorem_metadata(&extended);
  in = input(bytes, size);
  check(load_theorem_snapshot(in, &metadata) && ftell(in) == (long)size, "read properties sequentially");
  uint64_t value;
  check(metadata.property_count == 2 && theorem_metadata_property(&metadata, "sat.variables", &value) &&
        value == 0 && theorem_metadata_property(&metadata, "future.option", &value) && value == UINT64_MAX,
        "zero and unknown full-width values preserved");
  snapshot = temporary();
  check(dump_theorem_snapshot_metadata(snapshot, &metadata), "rewrite properties");
  size_t rewritten_size;
  unsigned char *rewritten = contents(snapshot, &rewritten_size);
  check(rewritten_size == size && !memcmp(rewritten, bytes, size), "exact property round trip");
  free(rewritten); fclose(snapshot); fclose(in); free_theorem_metadata(&metadata);
  for (size_t length = 0; length < size; ++length) rejected(bytes, length);
  /* Empty kernel, empty names/infix: count at 40, first key at 64. */
  memcpy(bytes + 64 + 16 + strlen("sat.variables"), "sat.variables", strlen("sat.variables"));
  rejected(bytes, size); /* Duplicate property key. */
  free(bytes);
  check(init(), "syntax fixture");
  check(theorem_metadata_add_syntax(&metadata, 2, 0, 0) &&
        theorem_metadata_add_syntax(&metadata, 3, 1, 1) &&
        theorem_metadata_add_syntax(&metadata, 4, 2, 2), "add arity and binder metadata");
  check(!theorem_metadata_add_syntax(&metadata, 2, 1, 0) &&
        !theorem_metadata_add_syntax(&metadata, 5, 3, 0) &&
        !theorem_metadata_add_syntax(&metadata, 5, 0, 1) &&
        !theorem_metadata_add_syntax(&metadata, 5, 1, 2), "reject invalid syntax hints");
  snapshot = temporary();
  check(dump_theorem_snapshot_metadata(snapshot, &metadata), "dump syntax");
  bytes = contents(snapshot, &size);
  check(bytes[7] == 3, "syntax selects metadata v3");
  fclose(snapshot); free_theorem_metadata(&metadata);
  in = input(bytes, size);
  check(load_theorem_snapshot(in, &metadata) && ftell(in) == (long)size, "load syntax sequentially");
  check(metadata.syntax_count == 3 && metadata.syntax[0].arity == 0 &&
        metadata.syntax[1].bind_mask == 1 && metadata.syntax[2].bind_mask == 2 &&
        !metadata.property_count, "syntax and empty properties preserved");
  snapshot = temporary();
  check(dump_theorem_snapshot_metadata(snapshot, &metadata), "rewrite syntax");
  rewritten = contents(snapshot, &rewritten_size);
  check(rewritten_size == size && !memcmp(bytes, rewritten, size), "exact syntax round trip");
  free(rewritten); fclose(snapshot); fclose(in); free_theorem_metadata(&metadata);
  for (size_t length = 0; length < size; ++length) rejected(bytes, length);
  bytes[size-1] = 4;
  rejected(bytes, size); /* Unknown binder bit. */
  bytes[size-1] = 2; bytes[size-2] = 3;
  rejected(bytes, size); /* Arity outside 0..2. */
  bytes[size-2] = 2; bytes[size-10] = 3;
  rejected(bytes, size); /* Duplicate syntax symbol. */
  free(bytes);
  puts("Snapshot round-trip, metadata, leading header, truncation and malformed-input checks passed.");
  return 0;
}
