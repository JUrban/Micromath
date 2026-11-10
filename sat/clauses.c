#include "cli-file.h"
#include <stdlib.h>
#include <string.h>
#include "clauses.h"
#include "definitions.h"

static bool clause_name(const char *name) {
  if (strncmp(name,"cl",2) || !name[2]) return false;
  for (const char *p=name+2;*p;++p) if (*p<'0' || *p>'9') return false;
  return true;
}

static bool tree(const SatClauses *s, Symbol node, size_t first, size_t count, Symbol truth) {
  if (!count || count == 1) {
    ThmBody h = *get_thm(s->definitions[node]);
    Symbol value = count ? s->clauses[first] : truth;
    return h.out == node && h.f == X && h.x == value && h.y == value;
  }
  ThmBody h = *get_thm(s->definitions[node]);
  if (h.out != node || h.f != s->conjunction) return false;
  size_t left = count / 2 + count % 2, right = count - left;
  return (left == 1 ? h.x == s->clauses[first] : tree(s, h.x, first, left, truth)) &&
         (right == 1 ? h.y == s->clauses[first + left] : tree(s, h.y, first + left, right, truth));
}

void sat_clauses_free(SatClauses *s) {
  free_theorem_metadata(&s->metadata);
  free(s->clauses); free(s->definitions);
  *s = (SatClauses){0};
}

bool sat_clauses_load(const char *path, SatClauses *s) {
  *s = (SatClauses){0};
  FILE *in = cli_fopen(path, "rb");
  if (!in) return false;
  bool ok = load_theorem_snapshot(in, &s->metadata) && fgetc(in) == EOF && !ferror(in);
  if (ok) s->last_symbol = get_last_const();
  if (fclose(in)) ok = false;
  if (!ok || s->last_symbol >= SIZE_MAX / sizeof(Theorem)) goto fail;
  Symbol truth, negation, challenge;
  if (!theorem_metadata_symbol(&s->metadata, "cnf", &s->cnf) ||
      !theorem_metadata_symbol_id(&s->metadata, "bool.And", &s->conjunction) ||
      !theorem_metadata_symbol(&s->metadata, "true", &truth) ||
      !theorem_metadata_symbol_id(&s->metadata, "bool.Not", &negation) ||
      !theorem_metadata_symbol(&s->metadata, "challenge", &challenge)) goto fail;
  for (size_t i = 0; i < s->metadata.name_count; ++i) {
    PrintName n = s->metadata.names[i];
    if (n.symbol > s->last_symbol) goto fail;
    if (clause_name(n.name)) ++s->count;
  }
  s->clauses = calloc(s->count ? s->count : 1, sizeof(*s->clauses));
  s->definitions = calloc((size_t)s->last_symbol + 1, sizeof(*s->definitions));
  if (!s->clauses || !s->definitions) goto fail;
  for (size_t i = 0; i < s->metadata.name_count; ++i) {
    PrintName n = s->metadata.names[i];
    if (!clause_name(n.name)) continue;
    if (n.name[2] < '1' || n.name[2] > '9') goto fail;
    size_t id = 0;
    for (const char *p = n.name + 2; *p; ++p) {
      if (*p < '0' || *p > '9' || id > (SIZE_MAX - (size_t)(*p - '0')) / 10) goto fail;
      id = id * 10 + (size_t)(*p - '0');
    }
    if (!id || id > s->count || s->clauses[id - 1] || n.symbol <= Y) goto fail;
    s->clauses[id - 1] = n.symbol;
  }
  for (Symbol sidx=0;sidx<=s->last_symbol;++sidx) s->definitions[sidx]=NO_DEFINITION;
  for (Theorem t = 0, end = get_thm_used_space(); t < end; ++t) {
    ThmBody h = *get_thm(t);
    if (h.out <= s->last_symbol && definition_candidate(h) &&
        s->definitions[h.out]==NO_DEFINITION) s->definitions[h.out] = t;
  }
  for (size_t i = 0; i < s->count; ++i)
    if (!s->clauses[i] || s->definitions[s->clauses[i]]==NO_DEFINITION) goto fail;
  ThmBody h = *get_thm(s->definitions[challenge]);
  if (h.out != challenge || h.f != negation || h.x != s->cnf || h.y != s->cnf ||
      !tree(s, s->cnf, 0, s->count, truth)) goto fail;
  return true;
fail:
  fprintf(stderr, "Could not load SAT challenge '%s': invalid, incomplete, or unreadable snapshot\n", path);
  sat_clauses_free(s);
  return false;
}
