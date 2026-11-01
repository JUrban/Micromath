#include <stdlib.h>
#include <string.h>
#include "print-dump.h"

static void check(bool ok, const char *message) {
  if (!ok) { fprintf(stderr, "%s\n", message); exit(EXIT_FAILURE); }
}

static void expect(const PrintName *names, size_t count, const char *expected) {
  FILE *out = tmpfile();
  check(out != NULL, "temporary output");
  check(print_theorems(out, names, count), "print theorems");
  check(fflush(out) == 0 && fseek(out, 0, SEEK_SET) == 0, "rewind output");
  char actual[512];
  size_t n = fread(actual, 1, sizeof(actual) - 1, out);
  actual[n] = '\0';
  check(!ferror(out) && feof(out) && !strcmp(actual, expected), "exact output");
  check(fclose(out) == 0, "close output");
}

int main(void) {
  check(init(), "kernel initialization");
  expect(NULL, 0, "");
  Symbol a = new_node_opaque(), b = new_node_opaque();
  check(a == 2 && b == 3, "symbol IDs");
  check(_set_thm(a, b, X, Y, 0), "slot zero");
  check(_set_thm(b, a, b, a, 1200), "sparse slot beyond initial capacity");
  check(_set_thm(a, b, X, Y, 1201), "duplicate body is retained");
  check(_set_thm(0, 0, 0, 0, 1400), "trailing empty slot");
  Theorem used = get_thm_used_space(), capacity = get_thm_limit();
  check(used == 1202 && capacity > 1400, "kernel used range");
  expect(NULL, 0, "axiom s2 = s3 X Y\naxiom s3 = s2 s3 s2\naxiom s2 = s3 X Y\n");
  PrintName names[] = {{X, "X"}, {Y, "Y"}, {a, "value"}};
  expect(names, 3, "declare value\naxiom value = s3 X Y\naxiom s3 = value s3 value\naxiom value = s3 X Y\n");
  check(get_thm_used_space() == used && get_thm_limit() == capacity, "printing preserves storage");
  check(get_thm(0)->out == a && get_thm(1200)->f == a, "printing preserves bodies");
  check(new_node_opaque() == 4, "printing allocates no symbols");

  const PrintName invalid[][2] = {
    {{a, "first"}, {a, "second"}},
    {{a, "s3"}, {b, "fine"}}, {{a, "two words"}, {b, "fine"}},
    {{a, NULL}, {b, "fine"}}, {{a, ""}, {b, "fine"}}
  };
  FILE *out = tmpfile();
  check(out != NULL, "temporary output for rejection");
  for (size_t i = 0; i < sizeof(invalid) / sizeof(*invalid); ++i)
    check(!print_theorems(out, invalid[i], 2) && ftell(out) == 0, "reject names before writing");
  check(!print_theorems(out, NULL, 1), "reject missing name table");
  check(fclose(out) == 0, "close rejection output");

  check(init(), "classification fixture");
  a = new_node_opaque(); b = new_node_opaque();
  Symbol c = new_node_opaque();
  check(_set_thm(c, a, c, X, 0) &&  /* Self-reference is not a definition. */
        _set_thm(c, a, X, Y, 1) &&  /* First qualifying definition. */
        _set_thm(c, a, X, Y, 2) &&  /* Repeated body is an axiom. */
        _set_thm(X, a, X, Y, 3) &&  /* X/Y never have definitions. */
        _set_thm(b, a, c, Y, 4) &&  /* A larger RHS prevents definition. */
        _set_thm(b, a, X, Y, 5) &&
        _set_thm(UINT64_MAX, a, X, Y, 6), "classification equations");
  expect(NULL, 0,
         "axiom s4 = s2 s4 X\ndef s4 = s2 X Y\naxiom s4 = s2 X Y\n"
         "axiom X = s2 X Y\naxiom s3 = s2 s4 Y\ndef s3 = s2 X Y\n"
         "def s18446744073709551615 = s2 X Y\n");
  puts("Kernel-only theorem printer checks passed.");
  return 0;
}
