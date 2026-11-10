#include <stdlib.h>
#include <string.h>
#include "encoding.h"
#include "definitions.h"

void sat_encoding_free(SatEncoding *e) {
  for (size_t i = 0; i < e->count; ++i) free(e->clauses[i].literals);
  free(e->clauses); free(e->variables);
  *e = (SatEncoding){0};
}

static bool variable_path(const SatClauses *s, Symbol node, Symbol root,
                          size_t count, size_t index, Symbol p0, Symbol p1) {
  Symbol path[sizeof(size_t) * 8];
  size_t length = 0;
  while (count > 1) {
    size_t left = count / 2 + count % 2;
    bool right = index >= left;
    path[length++] = right ? p1 : p0;
    if (right) { index -= left; count -= left; } else count = left;
  }
  while (length) {
    Theorem d = s->definitions[node];
    if (d==NO_DEFINITION) return false;
    ThmBody h = *get_thm(d);
    if (h.f != path[--length] || h.x != h.y) return false;
    node = h.x;
  }
  return node == root;
}

/* Counts are computed once for shared nodes. Check balance before recursing,
 * so even malformed input cannot produce a deep recursive walk. */
static bool flatten(const SatClauses *s, Symbol node, size_t count,
                    const size_t *sizes, const int64_t *leaf, int64_t *out) {
  if (count == 1) { *out = leaf[node]; return *out != 0; }
  ThmBody h = *get_thm(s->definitions[node]);
  size_t left = count / 2 + count % 2;
  return sizes[h.x] == left && sizes[h.y] == count - left &&
         flatten(s, h.x, left, sizes, leaf, out) &&
         flatten(s, h.y, count - left, sizes, leaf, out + left);
}

bool sat_encoding_read(const SatClauses *s, SatEncoding *e, const char **error) {
  *e = (SatEncoding){0};
  *error = "SAT dump needs sat.variables metadata; rebuild it with sat/build-challenge";
  uint64_t nv;
  if (!theorem_metadata_property(&s->metadata, "sat.variables", &nv)) return false;
  *error = "invalid SAT variable count";
  if (nv > INT64_MAX || nv > SIZE_MAX / sizeof(Symbol) || nv > SIZE_MAX / 2 ||
      nv > s->last_symbol + 1) return false;
  e->nvars = (size_t)nv;
  Symbol p0, p1, negation, disjunction, falsity;
  *error = "missing SAT operation names";
  if (!theorem_metadata_symbol_id(&s->metadata, "bool.P0", &p0) ||
      !theorem_metadata_symbol_id(&s->metadata, "bool.P1", &p1) ||
      !theorem_metadata_symbol_id(&s->metadata, "bool.Not", &negation) ||
      !theorem_metadata_symbol_id(&s->metadata, "bool.Or", &disjunction) ||
      !theorem_metadata_symbol(&s->metadata, "false", &falsity)) return false;
  size_t nodes = (size_t)s->last_symbol + 1;
  size_t *sizes = calloc(nodes, sizeof(*sizes));
  int64_t *leaf = calloc(nodes, sizeof(*leaf));
  e->variables = calloc(e->nvars ? e->nvars : 1, sizeof(*e->variables));
  e->clauses = calloc(s->count ? s->count : 1, sizeof(*e->clauses));
  *error = "SAT decoding allocation failure";
  if (!sizes || !leaf || !e->variables || !e->clauses) goto fail;
  e->count = s->count;
  *error = "invalid SAT variable names or projection paths";
  for (size_t i = 0; i < s->metadata.name_count; ++i) {
    PrintName n = s->metadata.names[i];
    if (n.name[0] != 'x' || n.name[1] < '0' || n.name[1] > '9') continue;
    if (n.name[1] == '0') goto fail;
    size_t id = 0;
    for (const char *p = n.name + 1; *p; ++p) {
      if (*p < '0' || *p > '9' || id > (SIZE_MAX - (*p - '0')) / 10) goto fail;
      id = id * 10 + (*p - '0');
    }
    if (!id || id > e->nvars || n.symbol <= Y || e->variables[id - 1]) goto fail;
    e->variables[id - 1] = n.symbol;
  }
  size_t left = e->nvars / 2 + e->nvars % 2;
  for (size_t i = 0; i < e->nvars; ++i) {
    size_t count = i < left ? left : e->nvars - left;
    Symbol root = i < left ? X : Y;
    if (count == 1) {
      if (e->variables[i]) goto fail;
      e->variables[i] = root;
    } else if (!e->variables[i]) goto fail;
    Symbol node = e->variables[i];
    if (leaf[node] || !variable_path(s, node, root, count, i < left ? i : i - left, p0, p1)) goto fail;
    leaf[node] = (int64_t)i + 1;
  }
  for (Symbol node = 0; node < nodes; ++node) {
    if (leaf[node]) { sizes[node] = 1; continue; }
    Theorem d = s->definitions[node];
    if (d==NO_DEFINITION) continue;
    ThmBody h = *get_thm(d);
    if (h.f == negation && h.x == h.y && leaf[h.x] > 0) {
      leaf[node] = -leaf[h.x]; sizes[node] = 1;
    } else if (h.f == disjunction && sizes[h.x] && sizes[h.y] &&
               sizes[h.x] <= SIZE_MAX - sizes[h.y]) {
      sizes[node] = sizes[h.x] + sizes[h.y];
    }
  }
  *error = "invalid SAT clause definition";
  for (size_t i = 0; i < e->count; ++i) {
    Symbol node = s->clauses[i];
    ThmBody h = *get_thm(s->definitions[node]);
    if (h.f == X && h.x == h.y) {
      node = h.x;
      if (node == falsity) continue;
      if (!leaf[node]) goto fail;
    } else if (h.f != disjunction) goto fail;
    size_t count = sizes[node];
    if (!count || count > SIZE_MAX / sizeof(int64_t)) goto fail;
    e->clauses[i].literals = malloc(count * sizeof(int64_t));
    if (!e->clauses[i].literals) { *error = "SAT clause allocation failure"; goto fail; }
    e->clauses[i].count = count;
    if (!flatten(s, node, count, sizes, leaf, e->clauses[i].literals)) goto fail;
  }
  free(sizes); free(leaf);
  *error = NULL;
  return true;
fail:
  free(sizes); free(leaf); sat_encoding_free(e);
  return false;
}
