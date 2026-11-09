#include "avatar-plan.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static void *array(size_t n, size_t size) {
  if (size && n > SIZE_MAX / size) {
    fputs("AVATAR plan too large\n", stderr);
    exit(1);
  }
  void *p = calloc(n ? n : 1, size);
  if (!p) {
    fputs("Could not allocate AVATAR plan\n", stderr);
    exit(1);
  }
  return p;
}
/* Saturation makes the estimate safe for adversarially shared proof DAGs. */
static uint64_t add(uint64_t a, uint64_t b) {
  return a > UINT64_MAX - b ? UINT64_MAX : a + b;
}
static uint64_t times(uint64_t a, uint64_t b) {
  return b && a > UINT64_MAX / b ? UINT64_MAX : a * b;
}
typedef struct Transport {
  IrNode *motive, *variable, *evidence;
  struct Transport *next;
} Transport;
typedef struct {
  const Ir *ir;
  size_t *seen, *term_seen, *imports, stamp, term_stamp;
  bool *dependent, *defined, *propositional, *split;
  Transport **table;
  size_t capacity, count;
  AvatarConflict *cost;
} Scan;
static size_t bucket(IrNode *m, IrNode *v, IrNode *e, size_t size) {
  return ((m->id * UINT64_C(1099511628211) ^ v->id) * UINT64_C(1099511628211) ^
          e->id) &
         (size - 1);
}
static bool first_transport(Scan *s, IrNode *m, IrNode *v, IrNode *e) {
  if (s->count == s->capacity) {
    size_t cap = s->capacity ? s->capacity * 2 : 64;
    if (cap < s->capacity) {
      fputs("AVATAR transport table too large\n", stderr);
      exit(1);
    }
    Transport **table = array(cap, sizeof(*table));
    for (size_t i = 0; i < s->capacity; ++i)
      for (Transport *p = s->table[i], *next; p; p = next) {
        next = p->next;
        size_t b = bucket(p->motive, p->variable, p->evidence, cap);
        p->next = table[b];
        table[b] = p;
      }
    free(s->table);
    s->table = table;
    s->capacity = cap;
  }
  size_t b = bucket(m, v, e, s->capacity);
  for (Transport *p = s->table[b]; p; p = p->next)
    if (p->motive == m && p->variable == v && p->evidence == e)
      return false;
  Transport *p = array(1, sizeof(*p));
  *p = (Transport){m, v, e, s->table[b]};
  s->table[b] = p;
  ++s->count;
  return true;
}
static bool dependent(Scan *s, IrNode *n, IrNode *v, unsigned depth) {
  if (n == v)
    return true;
  if (s->term_seen[n->id] == s->term_stamp)
    return s->dependent[n->id];
  s->term_seen[n->id] = s->term_stamp;
  if (depth > 512)
    return false; /* Bound this cost estimate; replay has its own limits. */
  bool yes = false;
  for (size_t i = 0; i < n->n; ++i)
    yes |= dependent(s, n->args[i], v, depth + 1);
  if (yes)
    s->cost->operations = add(s->cost->operations, 1);
  return s->dependent[n->id] = yes;
}
static void proof(Scan *s, IrNode *n, unsigned depth) {
  if (s->seen[n->id] == s->stamp || depth > 512)
    return;
  s->seen[n->id] = s->stamp;
  if (ir_is(n, "rewrite", 4)) {
    ++s->cost->rewrites;
    if (ir_is(n->args[0], ":", 2) &&
        first_transport(s, n->args[1], n->args[0]->args[0], n->args[2])) {
      ++s->cost->transports;
      ++s->term_stamp;
      dependent(s, n->args[1], n->args[0]->args[0], 0);
    }
    proof(s, n->args[2], depth + 1);
    proof(s, n->args[3], depth + 1);
  } else if (ir_is(n, "lam", 3))
    proof(s, n->args[2], depth + 1);
  else if (ir_is(n, "let", 4)) {
    proof(s, n->args[2], depth + 1);
    proof(s, n->args[3], depth + 1);
  } else if (ir_is(n, "app", 3)) {
    IrNode *head = n->args[0];
    if (head->n == 0 && s->defined[head->id] &&
        s->imports[head->id] != s->stamp) {
      s->imports[head->id] = s->stamp;
      ++s->cost->imports;
      if (!s->propositional[head->id])
        s->cost->candidate = true;
    }
    for (size_t i = 0; i < n->args[2]->n; ++i)
      proof(s, n->args[2]->args[i], depth + 1);
  }
}
static void clear_transports(Scan *s) {
  for (size_t i = 0; i < s->capacity; ++i) {
    for (Transport *p = s->table[i], *next; p; p = next) {
      next = p->next;
      free(p);
    }
    s->table[i] = NULL;
  }
  s->count = 0;
}
/* Extra model data adds projection work during source preprocessing too.
 * Count shared object applications once across the actual input formulas. */
static uint64_t source_work(IrNode *n, const bool *objects, bool *seen,
                            unsigned depth) {
  if (seen[n->id] || depth > 512)
    return 0;
  seen[n->id] = true;
  uint64_t count = n->n && objects[n->id];
  for (size_t i = 0; i < n->n; ++i)
    count = add(count, source_work(n->args[i], objects, seen, depth + 1));
  return count;
}
AvatarPlan avatar_plan(const Ir *ir, bool exact_units) {
  AvatarPlan plan = {.count = ir->record_count};
  plan.records = array(plan.count, sizeof(*plan.records));
  Scan s = {.ir = ir};
  s.seen = array(ir->count, sizeof(*s.seen));
  s.term_seen = array(ir->count, sizeof(*s.term_seen));
  s.imports = array(ir->count, sizeof(*s.imports));
  s.dependent = array(ir->count, sizeof(*s.dependent));
  s.defined = array(ir->count, sizeof(*s.defined));
  s.propositional = array(ir->count, sizeof(*s.propositional));
  s.split = array(ir->count, sizeof(*s.split));
  bool *object_names = array(ir->count, sizeof(*object_names));
  bool *objects = array(ir->count, sizeof(*objects)),
       *source_seen = array(ir->count, sizeof(*source_seen));
  for (size_t i = 0; i < ir->record_count; ++i) {
    IrNode *r = ir->records[i];
    if (ir_is(r, "signature", 4) && ir_is(r->args[3], "$i", 0))
      object_names[r->args[0]->id] = true;
  }
  size_t name_capacity = 1;
  while (name_capacity < ir->count)
    name_capacity *= 2;
  IrNode **names = array(name_capacity, sizeof(*names));
  for (size_t i = 0; i < ir->count; ++i)
    if (object_names[i]) {
      IrNode *n = ir->nodes[i];
      uint64_t hash = 0;
      for (const unsigned char *p = (unsigned char *)n->name; *p; ++p)
        hash = (hash ^ *p) * UINT64_C(1099511628211);
      size_t slot = hash & (name_capacity - 1);
      while (names[slot])
        slot = (slot + 1) & (name_capacity - 1);
      names[slot] = n;
    }
  for (size_t i = 0; i < ir->count; ++i)
    if (ir->nodes[i]->n) {
      IrNode *n = ir->nodes[i];
      uint64_t hash = 0;
      for (const unsigned char *p = (unsigned char *)n->name; *p; ++p)
        hash = (hash ^ *p) * UINT64_C(1099511628211);
      size_t slot = hash & (name_capacity - 1);
      while (names[slot] && strcmp(names[slot]->name, n->name))
        slot = (slot + 1) & (name_capacity - 1);
      objects[i] = names[slot] != NULL;
    }
  free(names);
  free(object_names);
  size_t splits = 0, quantified = 0;
  uint64_t source_apps = 0;
  uint64_t saving = 0;
  for (size_t i = 1; i + 1 < ir->record_count; ++i) {
    IrNode *r = ir->records[i];
    if (!ir_is(r, "ir_step", 3))
      continue;
    IrNode *statement = r->args[1], *reason = r->args[2];
    if (ir_is(reason, "input", 2) || ir_is(reason, "conjecture", 3))
      source_apps =
          add(source_apps, source_work(statement, objects, source_seen, 0));
    if (ir_is(reason, "split_def", 2)) {
      s.split[reason->args[0]->id] = true;
      ++splits;
      if (ir_is(reason->args[1], "clause", 2) && reason->args[1]->args[0]->n)
        ++quantified;
    }
    bool prop = ir_is(statement, "clause", 2);
    if (prop)
      for (size_t k = 0; k < statement->args[1]->n; ++k) {
        IrNode *lit = statement->args[1]->args[k];
        if (ir_is(lit, "~", 1))
          lit = lit->args[0];
        if (!s.split[lit->id])
          prop = false;
      }
    if (prop && statement->args[1]->n && ir_is(reason, "proof", 1)) {
      s.cost = plan.records + i;
      s.stamp = i;
      s.cost->literals = statement->args[1]->n;
      proof(&s, reason->args[0], 0);
      if (s.cost->candidate) {
        ++plan.candidates;
        /* Approximate measured conditional/native transport difference.
         * Count shared transport DAGs once, not the size of every occurrence.
         */
        s.cost->saving = exact_units?add(times(22, s.cost->operations),
                             times(16, s.cost->rewrites - s.cost->transports)):0;
        s.cost->boundary = add(
            300, add(times(40, s.cost->imports), times(60, s.cost->literals)));
        if (s.cost->saving > s.cost->boundary) {
          s.cost->guard = true;
          ++plan.selected;
          saving = add(saving, s.cost->saving - s.cost->boundary);
        }
      }
      clear_transports(&s);
    }
    s.defined[r->args[0]->id] = true;
    s.propositional[r->args[0]->id] = prop;
  }
  plan.shared_setup =
      add(times(100, source_apps),
          add(600, add(times(400, splits), times(500, quantified))));
  free(objects);
  free(source_seen);
  if (saving <= plan.shared_setup) {
    plan.selected = 0;
    for (size_t i = 0; i < plan.count; ++i)
      plan.records[i].guard = false;
  }
  free(s.table);
  free(s.seen);
  free(s.term_seen);
  free(s.imports);
  free(s.dependent);
  free(s.defined);
  free(s.propositional);
  free(s.split);
  return plan;
}
void avatar_plan_free(AvatarPlan *p) {
  free(p->records);
  memset(p, 0, sizeof(*p));
}
