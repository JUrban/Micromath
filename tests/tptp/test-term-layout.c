/* These are translator data-structure tests: no kernel state or assumptions. */
#include "tptp/term-layout.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static Ir ir;
static IrNode *node(const char *name, size_t n, IrNode **args) {
  IrNode *p = calloc(1, sizeof(*p));
  assert(p);
  p->name = strdup(name);
  p->n = n;
  p->id = ir.count;
  p->args = calloc(n ? n : 1, sizeof(*p->args));
  assert(p->name && p->args);
  if (n)
    memcpy(p->args, args, n * sizeof(*args));
  ir.nodes = realloc(ir.nodes, (ir.count + 1) * sizeof(*ir.nodes));
  assert(ir.nodes);
  ir.nodes[ir.count++] = p;
  return p;
}
static IrNode *one(const char *name, IrNode *a) { return node(name, 1, &a); }
static IrNode *two(const char *name, IrNode *a, IrNode *b) {
  IrNode *args[] = {a, b};
  return node(name, 2, args);
}
static void positions(Symbol root, Symbol *out, size_t n) {
  assert(root == X);
  for (size_t i = 0; i < n; ++i)
    out[i] = n == 1 ? X : 1000 + i;
}
int main(void) {
  /* IR depth measures proof syntax, not mathematical clause width. Parsing
   * long lambda/application spines must not consume the C call stack. */
  FILE *deep = tmpfile();
  assert(deep);
  for (size_t i = 0; i < 100000; ++i) fputs("f(", deep);
  fputs("a", deep);
  for (size_t i = 0; i < 100000; ++i) fputc(')', deep);
  fputs(".\n", deep); rewind(deep);
  Ir parsed = ir_read(deep, "deep IR");
  assert(parsed.record_count == 1);
  IrNode *cursor = parsed.records[0];
  for (size_t i = 0; i < 100000; ++i) {
    assert(ir_is(cursor, "f", 1)); cursor = cursor->args[0];
  }
  assert(ir_is(cursor, "a", 0));
  ir_free(&parsed); fclose(deep);
  IrNode *v = one("$VAR", node("0", 0, NULL));
  IrNode *a = one("$VAR", node("7", 0, NULL));
  IrNode *b = one("$VAR", node("8", 0, NULL));
  IrNode *bound = one("$BOUND", node("0", 0, NULL));
  IrNode *candidate = v, *pattern = a;
  enum { DEPTH = 256 };
  for (size_t i = 0; i < DEPTH; ++i) {
    candidate = two("f", candidate, candidate);
    pattern = two("f", pattern, pattern);
  }
  IrNode *same = two("g", v, v), *different = two("g", a, b);
  IrNode *repeated = two("g", a, a);
  IrNode *sort = node("$i", 0, NULL), *binder = two(":", bound, sort);
  IrNode *q = two("!", one("[]", binder), two("r", v, bound));
  TermLayouts *layouts = term_layout_begin(&ir);
  TermSupport support = term_support(layouts, q);
  assert(support.count == 1 && support.variables[0] == v);
  support = term_support(layouts, candidate);
  assert(support.count == 1 && support.variables[0] == v);
  Symbol values[] = {1000}, found = 0;
  term_layout_record(layouts, candidate, 1, 0, Y, values, 3, 4242);
  IrNode *parameters[] = {a, b};
  Symbol *assignment = NULL;
  size_t slots = 0;
  assert(term_layout_find(layouts, pattern, 1, parameters, 1, &assignment,
                          &slots, &found, positions));
  assert(assignment[0] == 1000 && slots == 3 && found == 4242);
  free(assignment);
  TermLayoutStats initial = term_layout_stats(layouts);
  assert(initial.match_nodes <= DEPTH + 2);
  for (size_t i = 0; i < 10000; ++i) {
    assert(term_layout_lookup(layouts, candidate, 1, 0, Y, values, &found));
    assert(found == 4242);
    assert(term_support(layouts, pattern).count == 1);
  }
  TermLayoutStats repeated_stats = term_layout_stats(layouts);
  assert(repeated_stats.support_nodes == initial.support_nodes);
  assert(repeated_stats.match_nodes == initial.match_nodes);
  assert(repeated_stats.cache_hits == initial.cache_hits + 10000);
  Symbol changed[] = {1001};
  assert(!term_layout_lookup(layouts, candidate, 1, 0, Y, changed, &found));
  assert(!term_layout_lookup(layouts, candidate, 1, 1, Y, values, &found));
  assert(!term_layout_lookup(layouts, candidate, 1, 0, 123, values, &found));
  assert(!term_layout_lookup(layouts, candidate, 0, 0, Y, values, &found));
  term_layout_record(layouts, same, 0, 0, Y, values, 3, 77);
  assert(!term_layout_find(layouts, different, 0, parameters, 2, &assignment,
                           &slots, &found, positions));
  assert(term_layout_find(layouts, repeated, 0, parameters, 2, &assignment,
                          &slots, &found, positions));
  assert(assignment[0] == 1000 && assignment[1] == UINT64_MAX);
  free(assignment);
  term_layout_end(layouts);
  ir_free(&ir);
  printf("Term layouts: depth %u DAG matched in %llu visits; 10000 cache hits "
         "with no repeated dependency checks\n",
         DEPTH, (unsigned long long)initial.match_nodes);
  return 0;
}
