#include <stdlib.h>
#include <string.h>
#include "print-dump.h"

static void check(bool ok, const char *message) {
  if (!ok) { fprintf(stderr, "%s\n", message); exit(EXIT_FAILURE); }
}

static void put(Theorem t, Symbol out, Symbol f, Symbol x, Symbol y) {
  check(_set_thm(out, f, x, y, t), "set up printer fixture");
}

static void clear(void) {
  for (Theorem t = 0; t < 12; ++t) put(t, 0, 0, 0, 0);
}

static void expect(const PrintName *names, size_t count,
                   const PrintInfix *infix, size_t infix_count,
                   const char *expected, const char *expected_error) {
  FILE *out = tmpfile();
  check(out != NULL, "temporary output");
  const char *error = NULL;
  bool ok = print_theorems_expanded(out, names, count, infix, infix_count, &error);
  if (expected_error) {
    check(!ok && error && strstr(error, expected_error), "specific expansion error");
    check(ftell(out) == 0, "invalid expansion rejected before writing");
  } else {
    if (!ok) fprintf(stderr, "Unexpected printer error: %s\n", error);
    check(ok && !error, "expanded print");
    check(fflush(out) == 0 && fseek(out, 0, SEEK_SET) == 0, "rewind output");
    char actual[2048];
    size_t n = fread(actual, 1, sizeof(actual) - 1, out);
    actual[n] = 0;
    if (strcmp(actual, expected)) fprintf(stderr, "Actual output:\n%s", actual);
    check(!ferror(out) && feof(out) && !strcmp(actual, expected), "exact expanded output");
  }
  check(fclose(out) == 0, "close output");
}

int main(void) {
  check(init(), "kernel initialization");
  Symbol f = new_node_opaque(), g = new_node_opaque();
  Symbol a = new_node_opaque(), b = new_node_opaque();
  PrintName names[] = {{X, "X"}, {Y, "Y"}, {f, "f"}, {g, "g"}};
  PrintInfix infix[] = {{f, " && "}};
  expect(names, 4, infix, 1, "", NULL);
  put(0, a, f, X, Y); /* First definition can occupy slot zero. */
  put(3, b, g, a, a); /* Coverage through another expansion; unary notation. */
  put(8, g, f, b, a);
  put(9, a, f, X, Y); /* Only the first defining equation is omitted. */
  put(10, f, g, f, Y); /* Operator as a value and as theorem output. */
  put(11, g, f, X, X); /* Repeated arguments to an infix operator. */
  expect(names, 4, infix, 1,
         "declare g\ndeclare (X && Y)\n"
         "axiom g = ((g (X && Y)) && (X && Y))\n"
         "axiom (X && Y) = (X && Y)\n"
         "axiom (X && Y) = g (X && Y) Y\n"
         "def g = (X && X)\n", NULL);
  expect(names, 4, NULL, 0,
         "declare g\ndeclare f\n"
         "axiom g = f (g (f X Y)) (f X Y)\n"
         "axiom (f X Y) = f X Y\n"
         "axiom f = g f Y\n"
         "def g = f X\n", NULL);
  check(get_thm_used_space() == 12 && get_thm(3)->out == b, "read-only expansion");

  clear();
  PrintInfix unicode[] = {{f, " ∈ "}, {g, " ⊆ "}};
  put(0, g, f, X, Y);
  expect(names, 4, unicode, 2, "declare (X ∈ Y)\ndef (X ⊆ Y) = (X ∈ Y)\n", NULL);

  clear();
  put(0, a, f, X, Y);
  expect(names, 4, infix, 1, "", NULL); /* Warning only; success with no output. */
  put(2, g, g, X, Y);
  expect(names, 4, infix, 1, "declare g\naxiom g = g X Y\n", NULL); /* Other equations still print. */
  put(2, 0, 0, 0, 0);
  /* Naming the otherwise lost symbol retains its defining equation. */
  PrintName more[] = {{X, "X"}, {Y, "Y"}, {f, "f"}, {g, "g"}, {a, "a"}};
  expect(more, 5, infix, 1, "declare (X && Y)\ndef a = (X && Y)\n", NULL);

  clear();
  put(0, g, f, a, Y);
  expect(names, 4, infix, 1, "declare g\ndeclare (X && Y)\naxiom g = (s4 && Y)\n", NULL);
  put(3, a, f, X, Y); /* Forward reference is fine, once defined. */
  expect(names, 4, infix, 1, "declare g\ndeclare (X && Y)\naxiom g = ((X && Y) && Y)\n", NULL);

  clear();
  put(0, a, f, a, X);
  put(1, g, a, X, Y);
  expect(names, 4, infix, 1, "declare (X && Y)\naxiom s4 = (s4 && X)\ndeclare g\naxiom g = s4 X Y\n", NULL);
  put(0, a, f, b, X);
  put(2, b, g, a, Y);
  expect(names, 4, infix, 1, "declare (X && Y)\ndeclare g\naxiom s4 = ((g s4 Y) && X)\naxiom g = s4 X Y\n", NULL);
  expect(more, 5, infix, 1, "declare a\ndeclare (X && Y)\ndeclare g\naxiom a = ((g a Y) && X)\naxiom g = a X Y\n", NULL);
  expect(names + 1, 3, infix, 1, "declare (X && Y)\ndeclare g\naxiom s4 = ((g s4 Y) && X)\naxiom g = s4 X Y\n", NULL);

  clear();
  PrintName all[] = {{X, "X"}, {Y, "Y"}, {f, "f"}, {g, "g"}, {a, "a"}, {b, "b"}};
  put(0, a, f, X, Y);
  put(2, b, f, a, Y);
  put(3, g, f, b, a);
  put(4, a, g, X, Y); /* Already has a definition. */
  put(5, f, g, X, Y); /* RHS function is newer than the LHS. */
  expect(all, 6, NULL, 0,
         "declare f\ndef a = f X Y\ndef b = f a Y\ndeclare g\naxiom g = f b a\n"
         "axiom a = g X Y\naxiom f = g X Y\n", NULL);
  clear();
  put(0, X, f, f, f); /* Built-ins are never fresh definitions. */
  put(1, g, f, g, X); /* LHS occurs in the first argument. */
  put(2, a, f, X, a); /* LHS occurs in the second argument. */
  put(3, b, b, X, Y); /* LHS occurs as the function. */
  expect(all, 6, NULL, 0,
         "declare f\naxiom X = f f\ndeclare g\naxiom g = f g X\ndeclare a\naxiom a = f X a\ndeclare b\naxiom b = b X Y\n", NULL);

  clear();
  PrintName not_names[] = {{X, "X"}, {Y, "Y"}, {f, "not"}, {g, "g"}};
  put(0, a, f, a, a); /* An opaque a = not(a,a) is not a definition. */
  expect(not_names, 4, NULL, 0, "declare not\naxiom s4 = not s4\n", NULL);
  expect(NULL, 0, NULL, 0, "axiom s4 = s2 s4\n", NULL);
  put(2, a, g, X, Y); /* First qualifying definition, after an axiom. */
  put(3, a, f, X, Y); /* Another qualifying body must remain an axiom. */
  expect(not_names, 4, NULL, 0,
         "declare g\ndeclare not\naxiom (g X Y) = not (g X Y)\naxiom (g X Y) = not X Y\n", NULL);
  expect(all, 6, NULL, 0,
         "declare a\ndeclare f\naxiom a = f a\ndeclare g\ndef a = g X Y\naxiom a = f X Y\n", NULL);

  /* A named larger RHS symbol must not make an otherwise acyclic equation
   * eligible for expansion, in any of the three RHS positions. */
  PrintName named_b[] = {{X, "X"}, {Y, "Y"}, {f, "f"}, {g, "g"}, {b, "b"}};
  const char *larger_rhs[] = {
    "declare b\naxiom s4 = b X Y\ndeclare g\naxiom g = s4 X Y\n",
    "declare f\ndeclare b\naxiom s4 = f b Y\ndeclare g\naxiom g = s4 X Y\n",
    "declare f\ndeclare b\naxiom s4 = f X b\ndeclare g\naxiom g = s4 X Y\n"
  };
  for (unsigned field = 0; field < 3; ++field) {
    clear();
    Symbol rhs[] = {f, X, Y};
    rhs[field] = b;
    put(0, a, rhs[0], rhs[1], rhs[2]);
    put(1, g, a, X, Y);
    expect(named_b, 5, NULL, 0, larger_rhs[field], NULL);
  }

  clear();
  put(0, a, f, X, Y);
  put(1, b, g, a, a);
  /* Merely appearing in another omitted definition is not coverage. */
  expect(names, 4, NULL, 0, "", NULL); /* Warn about both omitted definitions. */
  expect(named_b, 5, NULL, 0, "declare g\ndeclare f\ndef b = g (f X Y)\n", NULL);

  clear();
  put(0, f, f, X, Y);
  PrintName only_f[] = {{f, "f"}};
  expect(only_f, 1, infix, 1, "declare (X && Y)\naxiom (X && Y) = (X && Y)\n", NULL);
  clear();
  put(0, a, X, f, f); /* Named unit/empty clause alias. */
  put(1, b, Y, X, a); /* Both built-in projections select their argument. */
  expect(all, 6, NULL, 0, "declare f\ndef a = f\ndef b = a\n", NULL);
  expect(all, 6, infix, 1, "declare (X && Y)\ndef a = (X && Y)\ndef b = a\n", NULL);
  clear();
  put(0, 6, f, X, Y); /* Future symbol must retain its automatic name. */
  put(1, g, f, 6, 6);
  expect(names, 4, NULL, 0, "declare f\ndef s6 = f X Y\ndeclare g\naxiom g = f s6\n", NULL);
  check(get_last_const() == 5 && get_thm_used_space() == 2 && get_thm(0)->out == 6,
        "extra-symbol inspection leaves kernel unchanged");
  check(new_node_opaque() == 6, "expansion allocated no kernel symbols");
  puts("Expanded printer checks passed, including ordered definitions, coverage, and Unicode infix notation.");
  return 0;
}
