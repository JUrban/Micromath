#include "term-layout.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct Entry {
  IrNode *node;
  unsigned mode, depth;
  Symbol model, result;
  size_t slots;
  Symbol *values;
  struct Entry *next, *shape_next;
} Entry;
struct TermLayouts {
  const Ir *ir;
  TermSupport *support;
  bool *ready;
  uint64_t *shape;
  Entry **table, **shapes;
  size_t capacity, count;
  TermLayoutStats stats;
};
static void *alloc(size_t n, size_t size) {
  if (n && size > SIZE_MAX / n)
    abort();
  void *p = calloc(n ? n : 1, size);
  if (!p)
    abort();
  return p;
}
static uint64_t mix(uint64_t a, uint64_t b) {
  return (a ^ (b + UINT64_C(0x9e3779b97f4a7c15) + (a << 6) + (a >> 2)));
}
static bool persistent(const TermLayouts *l, IrNode *n) {
  return n->id < l->ir->count && l->ir->nodes[n->id] == n;
}
TermLayouts *term_layout_begin(const Ir *ir) {
  TermLayouts *l = alloc(1, sizeof(*l));
  l->ir = ir;
  l->support = alloc(ir->count, sizeof(*l->support));
  l->ready = alloc(ir->count, sizeof(*l->ready));
  l->shape = alloc(ir->count, sizeof(*l->shape));
  l->capacity = 1024;
  l->table = alloc(l->capacity, sizeof(*l->table));
  l->shapes = alloc(l->capacity, sizeof(*l->shapes));
  return l;
}
static int variable_order(const void *left, const void *right) {
  size_t a = (*(IrNode *const *)left)->id, b = (*(IrNode *const *)right)->id;
  return (a > b) - (a < b);
}
static bool contains(TermSupport s, IrNode *v) {
  size_t lo = 0, hi = s.count;
  while (lo < hi) {
    size_t mid = lo + (hi - lo) / 2;
    if (s.variables[mid]->id < v->id)
      lo = mid + 1;
    else
      hi = mid;
  }
  return lo < s.count && s.variables[lo] == v;
}
TermSupport term_support(TermLayouts *l, IrNode *n) {
  /* Synthetic scoped quantifier nodes are not retained in this cache. The
   * caller only requests support for persistent expression nodes. */
  if (!persistent(l, n))
    abort();
  if (l->ready[n->id])
    return l->support[n->id];
  ++l->stats.support_nodes;
  TermSupport s = {0};
  uint64_t shape = 123;
  bool variable = ir_is(n, "$VAR", 1) || ir_is(n, "$BOUND", 1);
  if (variable) {
    s.variables = alloc(1, sizeof(*s.variables));
    s.variables[s.count++] = n;
    shape = ir_is(n, "$VAR", 1) ? 17 : 19;
  } else {
    for (const char *p = n->name; *p; ++p)
      shape = mix(shape, (unsigned char)*p);
    bool quant = ir_is(n, "!", 2) || ir_is(n, "?", 2);
    size_t capacity = 0;
    TermSupport bound = {0};
    for (size_t i = 0; i < n->n; ++i) {
      TermSupport child = term_support(l, n->args[i]);
      shape = mix(shape, l->shape[n->args[i]->id]);
      if (quant && i == 0) {
        bound = child;
        continue;
      }
      if (child.count > SIZE_MAX - s.count)
        abort();
      size_t needed = s.count + child.count;
      if (needed > capacity) {
        if (needed > SIZE_MAX / (2 * sizeof(*s.variables)))
          abort();
        capacity = 2 * needed;
        IrNode **more = realloc(s.variables, capacity * sizeof(*more));
        if (!more)
          abort();
        s.variables = more;
      }
      for (size_t j = 0; j < child.count; ++j)
        if (!quant || !contains(bound, child.variables[j]))
          s.variables[s.count++] = child.variables[j];
    }
  }
  if (s.count > 1) {
    qsort(s.variables, s.count, sizeof(*s.variables), variable_order);
    size_t count = 1;
    for (size_t i = 1; i < s.count; ++i)
      if (s.variables[i] != s.variables[count - 1])
        s.variables[count++] = s.variables[i];
    s.count = count;
  }
  l->shape[n->id] = mix(shape, n->n);
  l->support[n->id] = s;
  l->ready[n->id] = true;
  return s;
}
static uint64_t hash(TermLayouts *l, IrNode *n, unsigned mode, unsigned depth,
                     Symbol model, const Symbol *values) {
  uint64_t h = mix(mix(mix(n->id, mode), depth), model);
  TermSupport s = term_support(l, n);
  for (size_t i = 0; i < s.count; ++i)
    h = mix(h, values[i]);
  return h;
}
bool term_layout_lookup(TermLayouts *l, IrNode *n, unsigned mode,
                        unsigned depth, Symbol model, const Symbol *values,
                        Symbol *result) {
  if (!persistent(l, n))
    return false;
  TermSupport s = term_support(l, n);
  size_t k = hash(l, n, mode, depth, model, values) & (l->capacity - 1);
  for (Entry *e = l->table[k]; e; e = e->next)
    if (e->node == n && e->mode == mode && e->depth == depth &&
        e->model == model &&
        (!s.count || !memcmp(e->values, values, s.count * sizeof(*values)))) {
      *result = e->result;
      ++l->stats.cache_hits;
      return true;
    }
  ++l->stats.cache_misses;
  return false;
}
static void index_entry(TermLayouts *l, Entry *e) {
  size_t k = hash(l, e->node, e->mode, e->depth, e->model, e->values) &
             (l->capacity - 1);
  e->next = l->table[k];
  l->table[k] = e;
  k = mix(l->shape[e->node->id], e->mode) & (l->capacity - 1);
  e->shape_next = l->shapes[k];
  l->shapes[k] = e;
}
void term_layout_record(TermLayouts *l, IrNode *n, unsigned mode,
                        unsigned depth, Symbol model, const Symbol *values,
                        size_t slots, Symbol result) {
  if (!persistent(l, n))
    return;
  if (l->count >= l->capacity) {
    Entry **old = l->table;
    size_t size = l->capacity;
    l->capacity *= 2;
    l->table = alloc(l->capacity, sizeof(*l->table));
    free(l->shapes);
    l->shapes = alloc(l->capacity, sizeof(*l->shapes));
    for (size_t i = 0; i < size; ++i)
      for (Entry *e = old[i], *next; e; e = next) {
        next = e->next;
        index_entry(l, e);
      }
    free(old);
  }
  Entry *e = alloc(1, sizeof(*e));
  *e = (Entry){.node = n,
               .mode = mode,
               .depth = depth,
               .model = model,
               .slots = slots,
               .result = result};
  TermSupport s = term_support(l, n);
  e->values = alloc(s.count, sizeof(*values));
  if (s.count)
    memcpy(e->values, values, s.count * sizeof(*values));
  index_entry(l, e);
  ++l->count;
}
/* Cache successful structural pairs within one match. A shared subtree is
 * checked once even when it occurs exponentially often in the printed tree. */
typedef struct {
  IrNode *a, *b;
} Matched;
typedef struct {
  Matched *table;
  size_t count, capacity;
} MatchMemo;
static bool match(TermLayouts *l, IrNode *a, IrNode *b, IrNode **ps,
                  size_t count, IrNode **map, MatchMemo *memo) {
  if (!memo->capacity || memo->count * 2 >= memo->capacity) {
    size_t size = memo->capacity ? memo->capacity * 2 : 64;
    Matched *t = alloc(size, sizeof(*t));
    for (size_t i = 0; i < memo->capacity; ++i)
      if (memo->table[i].a) {
        Matched p = memo->table[i];
        size_t k = mix(p.a->id, p.b->id) & (size - 1);
        while (t[k].a)
          k = (k + 1) & (size - 1);
        t[k] = p;
      }
    free(memo->table);
    memo->table = t;
    memo->capacity = size;
  }
  size_t k = mix(a->id, b->id) & (memo->capacity - 1);
  while (memo->table[k].a) {
    if (memo->table[k].a == a && memo->table[k].b == b)
      return true;
    k = (k + 1) & (memo->capacity - 1);
  }
  ++l->stats.match_nodes;
  bool param = false;
  for (size_t i = 0; i < count; ++i)
    if (a == ps[i]) {
      if (!ir_is(b, "$VAR", 1) || (map[i] && map[i] != b))
        return false;
      map[i] = b;
      param = true;
      break;
    }
  if (!param) {
    if (a->n != b->n || strcmp(a->name, b->name))
      return false;
    for (size_t i = 0; i < a->n; ++i)
      if (!match(l, a->args[i], b->args[i], ps, count, map, memo))
        return false;
  }
  /* Recursion may have resized the table. */
  k = mix(a->id, b->id) & (memo->capacity - 1);
  while (memo->table[k].a)
    k = (k + 1) & (memo->capacity - 1);
  memo->table[k] = (Matched){a, b};
  ++memo->count;
  return true;
}
bool term_layout_find(TermLayouts *l, IrNode *body, unsigned mode, IrNode **ps,
                      size_t count, Symbol **assignment, size_t *slots,
                      Symbol *result,
                      void (*selectors)(Symbol, Symbol *, size_t)) {
  term_support(l, body);
  size_t k = mix(l->shape[body->id], mode) & (l->capacity - 1);
  for (Entry *e = l->shapes[k]; e; e = e->shape_next) {
    if (e->mode != mode || e->depth || e->model != Y ||
        l->shape[body->id] != l->shape[e->node->id])
      continue;
    IrNode **map = alloc(count, sizeof(*map));
    MatchMemo memo = {0};
    bool ok = match(l, body, e->node, ps, count, map, &memo);
    free(memo.table);
    Symbol *values = alloc(count, sizeof(*values));
    Symbol *positions = alloc(e->slots, sizeof(*positions));
    selectors(X, positions, e->slots);
    TermSupport s = term_support(l, e->node);
    for (size_t i = 0; ok && i < count; ++i) {
      values[i] = UINT64_MAX;
      if (!map[i])
        continue;
      for (size_t j = 0; j < s.count; ++j)
        if (s.variables[j] == map[i])
          values[i] = e->values[j];
      bool found = false;
      for (size_t j = 0; j < e->slots; ++j)
        if (values[i] == positions[j])
          found = true;
      if (!found)
        ok = false;
      /* Distinct live parameters cannot be identified by a template. */
      for (size_t j = 0; j < i; ++j)
        if (values[i] == values[j])
          ok = false;
    }
    free(positions);
    free(map);
    if (!ok) {
      free(values);
      continue;
    }
    *assignment = values;
    *slots = e->slots;
    *result = e->result;
    ++l->stats.reused;
    return true;
  }
  return false;
}
TermLayoutStats term_layout_stats(const TermLayouts *l) { return l->stats; }
void term_layout_end(TermLayouts *l) {
  for (size_t i = 0; i < l->capacity; ++i)
    for (Entry *e = l->table[i], *next; e; e = next) {
      next = e->next;
      free(e->values);
      free(e);
    }
  for (size_t i = 0; i < l->ir->count; ++i)
    free(l->support[i].variables);
  free(l->support);
  free(l->ready);
  free(l->shape);
  free(l->table);
  free(l->shapes);
  free(l);
}
