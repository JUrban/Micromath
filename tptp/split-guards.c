#include "split-guards.h"
#include "prover/core/recipes.h"
#include <stdlib.h>
#include <string.h>

struct SplitGuard {
  size_t id, count;
  Symbol value, *literals;
  Theorem mask, base, independent, *members;
  struct SplitGuard *next;
};
typedef struct Inclusion {
  SplitGuard *from, *to;
  Theorem theorem;
  struct Inclusion *next;
} Inclusion;
struct SplitGuards {
  Symbol base;
  struct SplitGuards *independence_owner;
  SplitGuard **table;
  Inclusion **inclusions;
  size_t capacity, count, inclusion_count;
  Theorem *independent;
  size_t independent_capacity;
  SplitGuardStats stats;
};
static void *allocate(size_t n, size_t z) {
  theory_require(!n || z <= SIZE_MAX / n, "split guard allocation size");
  void *p = calloc(n ? n : 1, z);
  theory_require(p != NULL, "split guard allocation");
  return p;
}
static uint64_t hash(const Symbol *a, size_t n) {
  uint64_t h = 0;
  for (size_t i = 0; i < n; ++i)
    h = (h ^ a[i]) * UINT64_C(1099511628211);
  return h;
}
static size_t pair_hash(SplitGuard *a, SplitGuard *b, size_t capacity) {
  return (a->id * UINT64_C(0x9e3779b97f4a7c15) + b->id) & (capacity - 1);
}
static void grow(SplitGuards *s) {
  size_t old = s->capacity;
  theory_require(old <= SIZE_MAX / 2, "split guard table size");
  size_t n = old ? old * 2 : 128;
  SplitGuard **table = allocate(n, sizeof(*table));
  Inclusion **inclusions = allocate(n, sizeof(*inclusions));
  for (size_t i = 0; i < old; ++i) {
    for (SplitGuard *g = s->table[i], *next; g; g = next) {
      next = g->next;
      size_t k = hash(g->literals, g->count) & (n - 1);
      g->next = table[k]; table[k] = g;
    }
    for (Inclusion *p = s->inclusions[i], *next; p; p = next) {
      next = p->next;
      size_t k = pair_hash(p->from, p->to, n);
      p->next = inclusions[k]; inclusions[k] = p;
    }
  }
  free(s->table); free(s->inclusions);
  s->table = table; s->inclusions = inclusions; s->capacity = n;
}
/* Each expression node is checked once, including shared component bodies. */
static Theorem independent(SplitGuards *s, Symbol value) {
  s=s->independence_owner;
  if (value < s->independent_capacity && s->independent[value])
    return s->independent[value];
  TheoryNode node = theory_node(value);
  Theorem result;
  if (value == Y || node.constant)
    result = proof_app(value, Y, Y);
  else {
    theory_require(value != X && node.definition, "closed split guard expected");
    ThmBody h = *get_thm(node.definition);
    Theorem a = independent(s, h.x), b = independent(s, h.y);
    result = theory_scratch_reserve(1);
    theory_require(rule_substitute2(node.definition, a, b, node.definition, result),
                   "split guard independent of object variables");
  }
  if (value >= s->independent_capacity) {
    size_t old = s->independent_capacity, n = old ? old : 1024;
    while (value >= n) {
      theory_require(n <= SIZE_MAX / 2, "split independence table size");
      n *= 2;
    }
    theory_require(n <= SIZE_MAX / sizeof(*s->independent), "split independence allocation size");
    s->independent = realloc(s->independent, n * sizeof(*s->independent));
    theory_require(s->independent != NULL, "split independence cache");
    memset(s->independent + old, 0, (n - old) * sizeof(*s->independent));
    s->independent_capacity = n;
  }
  return s->independent[value] = theory_retain(result);
}
SplitGuards *split_guards_begin(Symbol base, Theorem law) {
  ThmBody h = *get_thm(law);
  theory_require(h.out == base && h.f == base && h.x == Y && h.y == Y,
                 "base guard independence law");
  SplitGuards *s = allocate(1, sizeof(*s)); s->base = base;
  s->independence_owner=s;
  s->independent_capacity = base + 1;
  s->independent = allocate(base + 1, sizeof(*s->independent));
  s->independent[base] = theory_retain(law);
  grow(s);
  return s;
}
SplitGuards *split_guards_with_base(SplitGuards *parent, Symbol base) {
  SplitGuards *s=allocate(1,sizeof(*s));
  s->base=base;s->independence_owner=parent->independence_owner;
  independent(s,base);
  grow(s);return s;
}
static int compare(const void *a, const void *b) {
  Symbol x = *(const Symbol *)a, y = *(const Symbol *)b;
  return (x > y) - (x < y);
}
static Symbol conjunction(const Symbol *a, size_t n) {
  if (n == 1) return *a;
  size_t k = (n + 1) / 2;
  return term(boolean.And, conjunction(a, k), conjunction(a + k, n - k));
}
static void project(Theorem parent, Theorem *out, size_t n, const MeetDescent *d) {
  if (n == 1) { *out = theory_retain(parent); return; }
  ThmBody h = *get_thm(parent);
  Theorem both = meet_descend_both(d, parent, theory_node(h.y).definition);
  size_t k = (n + 1) / 2;
  project(both, out, k, d);
  project(both + 1, out + k, n - k, d);
}
SplitGuard *split_guard_intern(SplitGuards *s, const Symbol *values, size_t n) {
  Symbol *a = allocate(n, sizeof(*a));
  if (n) memcpy(a, values, n * sizeof(*a));
  qsort(a, n, sizeof(*a), compare);
  size_t count = 0;
  for (size_t i = 0; i < n; ++i)
    if (!count || a[i] != a[count - 1]) a[count++] = a[i];
  if (s->count + s->inclusion_count >= s->capacity) grow(s);
  size_t k = hash(a, count) & (s->capacity - 1);
  for (SplitGuard *g = s->table[k]; g; g = g->next)
    if (g->count == count && !memcmp(g->literals, a, count * sizeof(*a))) {
      free(a); ++s->stats.intern_hits; return g;
    }
  SplitGuard *g = allocate(1, sizeof(*g));
  *g = (SplitGuard){.id = ++s->count, .count = count, .literals = a,
                    .value = s->base, .next = s->table[k]};
  s->table[k] = g; ++s->stats.sets;
  if (!count) {
    g->base = theory_retain(proof_as_application(
        proof_symm(bool_and_idempotent(s->base)), boolean.And, s->base, s->base));
  } else {
    Symbol deps = conjunction(a, count);
    g->mask = theory_retain(proof_app(boolean.And, s->base, deps));
    g->value = get_thm(g->mask)->out;
    g->base = theory_retain(meet_projection(s->base, deps, false));
    g->members = allocate(count, sizeof(*g->members));
    MeetDescent d = meet_prepare_descent();
    project(meet_projection(s->base, deps, true), g->members, count, &d);
  }
  g->independent = independent(s, g->value);
  /* The instance supplies its checked application as an exact recipe fact. */
  if (count) proof_recipes_add_constructor(g->value);
  return g;
}
Symbol split_guard_value(const SplitGuard *g) { return g->value; }
Theorem split_guard_mask(const SplitGuard *g) { return g->mask; }
Theorem split_guard_base(const SplitGuard *g) { return g->base; }
size_t split_guard_size(const SplitGuard *g) { return g->count; }
Symbol split_guard_literal(const SplitGuard *g, size_t i) {
  theory_require(i < g->count, "split guard literal index"); return g->literals[i];
}
Theorem split_guard_member(const SplitGuard *g, size_t i) {
  theory_require(i < g->count, "split guard member index"); return g->members[i];
}
static Theorem conjoin(const Theorem *a, size_t n) {
  if (n == 1) return *a;
  size_t k = (n + 1) / 2;
  return meet_conjoin(conjoin(a, k), conjoin(a + k, n - k));
}
Theorem split_guard_conjoin(const SplitGuard *g, Theorem base, const Theorem *a) {
  Theorem result = g->count ? meet_conjoin(base, conjoin(a, g->count)) : base;
  theory_require(get_thm(result)->y == g->value, "assembled split guard");
  return result;
}
Theorem split_guard_inclusion(SplitGuards *s, SplitGuard *from, SplitGuard *to) {
  if (!to->count) return from->base;
  if (from->count < to->count) return 0;
  size_t k = pair_hash(from, to, s->capacity);
  for (Inclusion *p = s->inclusions[k]; p; p = p->next)
    if (p->from == from && p->to == to) {
      ++s->stats.inclusion_hits; return p->theorem;
    }
  Theorem *a = allocate(to->count, sizeof(*a));
  size_t i = 0;
  for (size_t j = 0; j < to->count; ++j) {
    while (i < from->count && from->literals[i] < to->literals[j]) ++i;
    if (i == from->count || from->literals[i] != to->literals[j]) {
      free(a); return 0;
    }
    a[j] = from->members[i];
  }
  Theorem result = split_guard_conjoin(to, from->base, a);
  free(a);
  Inclusion *p = allocate(1, sizeof(*p));
  *p = (Inclusion){from, to, theory_retain(result), s->inclusions[k]};
  s->inclusions[k] = p; ++s->inclusion_count; ++s->stats.inclusions;
  return p->theorem;
}
Theorem split_guard_instance(const SplitGuard *g, Symbol arguments) {
  Theorem y = proof_app(Y, arguments, Y), result = theory_scratch_reserve(1);
  theory_require(rule_substitute2(g->independent, y, y, g->independent, result),
                 "instantiate closed split guard");
  return result;
}
SplitGuardStats split_guards_stats(const SplitGuards *s) { return s->stats; }
void split_guards_end(SplitGuards *s) {
  for (size_t i = 0; i < s->capacity; ++i) {
    for (SplitGuard *g = s->table[i], *next; g; g = next) {
      next = g->next;
      if (g->mask) theory_release(g->mask);
      theory_release(g->base);
      for (size_t j = 0; j < g->count; ++j) theory_release(g->members[j]);
      free(g->members); free(g->literals); free(g);
    }
    for (Inclusion *p = s->inclusions[i], *next; p; p = next) {
      next = p->next; theory_release(p->theorem); free(p);
    }
  }
  if(s->independence_owner==s) {
    for (size_t i = 0; i < s->independent_capacity; ++i)
      if (s->independent[i]) theory_release(s->independent[i]);
    free(s->independent);
  }
  free(s->table); free(s->inclusions); free(s);
}
