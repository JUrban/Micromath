#define _POSIX_C_SOURCE 200809L
#include "lrat-internal.h"
#include "filter-backend.h"
#include <time.h>

/* Common parsing for the dependency scan and replay. Even discarded rows
 * must have valid syntax, vocabulary, and supported (positive RUP) hints. */
bool lrat_read_step(Reader *r, LratStep *step, bool positions) {
  char *w = word(r);
  if (!w)
    return false;
  *step = (LratStep){0};
  int64_t id = integer(r, w);
  if (id <= 0)
    fail(r, "invalid LRAT ID");
  step->id = (uint64_t)id;
  w = word(r);
  if (!w)
    fail(r, "incomplete LRAT line");
  if (!strcmp(w, "d")) {
    step->deletion = true;
    step->hints = numbers(r);
    return true;
  }
  int64_t first = integer(r, w);
  if (first) {
    step->literals = numbers(r);
    Numbers *a = &step->literals;
    theory_require(a->n < SIZE_MAX / sizeof(*a->v) - 1, "LRAT literal count");
    int64_t *p = realloc(a->v, (a->n + 1) * sizeof(*p));
    theory_require(p != NULL, "LRAT literal allocation");
    memmove(p + 1, p, a->n * sizeof(*p));
    p[0] = first;
    a->v = p;
    ++a->n;
  }
  for (size_t i = 0; i < step->literals.n; ++i) {
    int64_t lit = step->literals.v[i];
    uint64_t v = (uint64_t)(lit < 0 ? -lit : lit);
    if (v > lrat_state.nvars)
      fail(r, "fresh SAT variables are unsupported by RUP replay; regenerate CaDiCaL LRAT with "
              "--no-factor");
    lrat_literal_key(lit);
  }
  if (positions) {
    off_t end = ftello(r->f);
    if (end < 0)
      fail(r, "cannot locate LRAT hints");
    /* getline has read the whole current line. Its unconsumed suffix has
     * not yet been tokenized, so its length recovers the next byte offset. */
    step->hint_position = end - (off_t)strlen(r->cursor);
    step->hint_line = r->number;
  }
  step->hints = numbers(r);
  for (size_t i = 0; i < step->hints.n; ++i)
    if (step->hints.v[i] < 0)
      fail(r, "RAT hints are not supported; expected positive RUP hints");
  return true;
}

/* This is a clause-level plan, independent of kernel recording. Monotone
 * addition IDs let one reverse traversal mark all ancestors of the target.
 * Store only offsets and marks per clause; reread needed hint lists from disk.
 * Learned units are also roots: replay may use their global certificates
 * without an explicit LRAT hint. Only the first unit of each polarity matters.
 * Nonseekable input retains the original one-pass behavior. */
static bool plan_dependencies(FILE *file, const char *path, uint64_t initial) {
  off_t start = ftello(file);
  if (start < 0) {
    clearerr(file);
    return false;
  }
  Reader r = {.path = path, .f = file};
  LratStep step;
  uint64_t last = initial;
  Clause *target = NULL;
  bool *units = alloc(2 * lrat_state.nvars, sizeof(*units));
  for (size_t i = 0; i < 2 * lrat_state.nvars; ++i)
    units[i] = lrat_state.global[i] != 0;
  if (lrat_state.declared_inputs)
    for (uint64_t id = 1; id <= initial; ++id) {
      Clause *c = lrat_clause_find(id);
      bool empty = true, tautology = false;
      for (size_t j = 0; j < c->literals.n; ++j) {
        empty &= c->literals.v[j] == 0;
        tautology |= c->literals.v[j] == INT64_MIN;
      }
      if (empty)
        c->needed = true;
      else if (!tautology && c->literals.n == 1) {
        size_t k = lrat_literal_key(-c->literals.v[0]);
        if (!units[k]) {
          c->needed = true;
          units[k] = true;
        }
      }
    }
  while (lrat_read_step(&r, &step, true)) {
    if (step.deletion) {
      for (size_t i = 0; i < step.hints.n; ++i)
        lrat_active_clause(&r, step.hints.v[i], true)->active = false;
    } else {
      if (step.id <= last)
        fail(&r, "addition IDs must increase");
      /* Validate before insertion, rejecting forward and self references. */
      for (size_t i = 0; i < step.hints.n; ++i)
        lrat_active_clause(&r, step.hints.v[i], false);
      Clause *c = alloc(1, sizeof(*c));
      c->id = step.id;
      c->active = true;
      c->hint_position = step.hint_position;
      c->hint_line = step.hint_line;
      lrat_clause_insert(c);
      if (!target && !step.literals.n)
        target = c;
      if (!target && step.literals.n == 1) {
        size_t k = lrat_literal_key(-step.literals.v[0]);
        if (!units[k]) {
          c->needed = true;
          units[k] = true;
        }
      }
      last = step.id;
    }
    free(step.literals.v);
    free(step.hints.v);
  }
  free(units);
  if (target)
    target->needed = true;
  for (Clause *c = lrat_state.all_clauses; c && c->id > initial; c = c->next) {
    /* Traces may finish with opposing units instead of an explicit empty
     * clause. Preserve the existing replay in that case. */
    if (!target)
      c->needed = true;
    if (!c->needed)
      continue;
    if (fseeko(file, c->hint_position, SEEK_SET))
      fail(&r, "cannot seek to LRAT hints");
    r.cursor = NULL;
    r.number = c->hint_line - 1;
    Numbers hints = numbers(&r);
    for (size_t i = 0; i < hints.n; ++i) {
      Clause *parent = lrat_clause_find((uint64_t)hints.v[i]);
      theory_require(parent && parent->id < c->id, "RUP dependency order");
      parent->needed = true;
    }
    free(hints.v);
  }
  for (Clause *c = lrat_state.all_clauses; c; c = c->next)
    c->active = c->id <= initial;
  if (fseeko(file, start, SEEK_SET))
    fail(&r, "cannot rewind LRAT input");
  free(r.line);
  return true;
}

/* Proof-free lookahead. Predictions affect layout only; all actual hints are
 * still checked by replay. Keep active literals, not a copy of the LRAT DAG. */
static void goal_add(Clause *c, int64_t literal) {
  if (!c->goal_bits) {
    c->goal_words = c->literals.n / 64 + (c->literals.n % 64 != 0);
    c->goal_bits = alloc(c->goal_words, sizeof(*c->goal_bits));
  }
  for (size_t i = 0; i < c->literals.n; ++i)
    if (c->literals.v[i] == literal)
      c->goal_bits[i / 64] |= UINT64_C(1) << (i % 64);
}

static bool goal_known(size_t k, const size_t *seen, size_t round, const bool *units) {
  return units[k] || seen[k] == round;
}

static void goal_register(Clause *c, Numbers literals, bool *units, bool *contradiction) {
  bool empty = true;
  for (size_t i = 0; i < literals.n; ++i)
    empty &= literals.v[i] == 0;
  if (empty) {
    *contradiction = true;
    return;
  }
  if (literals.n != 1 || lrat_constant_literal(literals.v[0]))
    return;
  size_t k = lrat_literal_key(literals.v[0]);
  /* Conservatively include possible implicit global-unit materializations. */
  goal_add(c, literals.v[0]);
  units[k] = true;
  if (units[k ^ 1])
    *contradiction = true;
}

static bool plan_goals(FILE *file, const char *path, uint64_t initial) {
  clock_t begin = clock();
  size_t live_literals = 0, peak_literals = 0, output_count = 0, output_bytes = 0;
  off_t start = ftello(file);
  theory_require(start >= 0, "seekable goal plan");
  Reader r = {.path = path, .f = file};
  LratStep step;
  bool *units = alloc(2 * lrat_state.nvars, sizeof(*units)), global_false = false, valid = true;
  size_t *seen = alloc(2 * lrat_state.nvars, sizeof(*seen)), round = 0;
  for (Clause *c = lrat_state.all_clauses; c; c = c->next) {
    c->active = c->id <= initial;
    if (c->id <= initial) {
      if (!lrat_state.declared_inputs || c->needed)
        goal_register(c, c->literals, units, &global_false);
    }
  }
  while (valid && lrat_read_step(&r, &step, false)) {
    if (step.deletion) {
      for (size_t i = 0; i < step.hints.n; ++i) {
        Clause *c = lrat_active_clause(&r, step.hints.v[i], true);
        c->active = false;
        if (c->id > initial) {
          filter_small_plan_record(c);
          live_literals -= c->literals.n;
          free(c->literals.v);
          c->literals = (Numbers){0};
        }
      }
      free(step.hints.v);
      continue;
    }
    Clause *c = lrat_clause_find(step.id);
    theory_require(c && !c->active, "goal plan addition");
    c->active = true;
    if (!c->needed) {
      free(step.literals.v);
      free(step.hints.v);
      continue;
    }
    c->literals = step.literals;
    live_literals += step.literals.n;
    if (live_literals > peak_literals)
      peak_literals = live_literals;
    if (++round == 0) {
      memset(seen, 0, 2 * lrat_state.nvars * sizeof(*seen));
      ++round;
    }
    bool contradiction = global_false;
    for (size_t i = 0; i < step.literals.n; ++i) {
      size_t k = lrat_literal_key(-step.literals.v[i]);
      seen[k] = round;
      contradiction |= goal_known(k ^ 1, seen, round, units);
    }
    for (size_t i = 0; i < step.hints.n; ++i) {
      Clause *used = lrat_active_clause(&r, step.hints.v[i], false);
      if (contradiction)
        continue;
      int64_t unit = 0;
      bool satisfied = false, multiple = false;
      for (size_t j = 0; j < used->literals.n; ++j) {
        int64_t literal = used->literals.v[j];
        if (literal == INT64_MIN) {
          satisfied = true;
          break;
        }
        if (!literal)
          continue;
        if (goal_known(lrat_literal_key(literal), seen, round, units)) {
          satisfied = true;
          break;
        }
        if (!goal_known(lrat_literal_key(-literal), seen, round, units)) {
          multiple |= unit && unit != literal;
          unit = literal;
        }
      }
      if (satisfied)
        continue;
      if (multiple) {
        valid = false;
        break;
      } /* Leave semantic rejection to replay. */
      if (!used->first_proof_use)
        used->first_proof_use = step.id;
      used->last_proof_use = step.id;
      ++used->proof_uses;
      if (!unit) {
        used->conflict_needed = true;
        contradiction = true;
      } else {
        goal_add(used, unit);
        seen[lrat_literal_key(unit)] = round;
      }
    }
    if (!contradiction)
      valid = false;
    if (valid)
      goal_register(c, c->literals, units, &global_false);
    free(step.hints.v);
  }
  free(units);
  free(seen);
  free(r.line);
  for (Clause *c = lrat_state.all_clauses; c; c = c->next) {
    for (size_t i = 0; i < c->goal_words; ++i)
      output_count += (size_t)__builtin_popcountll(c->goal_bits[i]);
    output_bytes += c->goal_words * sizeof(*c->goal_bits);
    if (c->id > initial) {
      if (valid)
        filter_small_plan_record(c);
      free(c->literals.v);
      c->literals = (Numbers){0};
    }
    c->active = c->id <= initial;
    if (!valid) {
      c->small_counted = false;
      free(c->goal_bits);
      c->goal_bits = NULL;
      c->goal_words = 0;
    }
  }
  if (!valid)
    filter_small_plan_clear();
  if (fseeko(file, start, SEEK_SET))
    fail(&r, "cannot rewind goal plan");
  if (lrat_state.options.profile)
    fprintf(stderr,
            "Filter goal plan %s: %.6f CPU seconds; peak learned literals %zu; "
            "output bits %zu; bitvector bytes %zu\n",
            valid ? "complete" : "fallback", (double)(clock() - begin) / CLOCKS_PER_SEC,
            peak_literals, output_count, output_bytes);
  return valid;
}

bool sat_lrat_plan(FILE *file, const char *path) {
  theory_require(!lrat_state.plan_attempted, "single LRAT dependency plan");
  lrat_state.initial_count = lrat_state.table_used;
  lrat_state.planned_file = file;
  lrat_state.plan_attempted = true;
  lrat_state.dependencies_planned = plan_dependencies(file, path, lrat_state.initial_count);
  if (lrat_state.options.optimized && lrat_state.dependencies_planned)
    lrat_state.goals_planned = plan_goals(file, path, lrat_state.initial_count);
  /* Planning is the last consumer of unused declared input literals. Keep
   * their IDs/active flags for LRAT validation, but release the duplicate
   * literal lists; the source statement belongs to the caller. */
  if (lrat_state.declared_inputs && lrat_state.dependencies_planned)
    for (Clause *c = lrat_state.all_clauses; c; c = c->next)
      if (c->id <= lrat_state.initial_count && !c->needed) {
        free(c->literals.v);
        c->literals = (Numbers){0};
      }
  return lrat_state.dependencies_planned;
}

bool sat_lrat_needed(uint64_t id) {
  theory_require(lrat_state.plan_attempted && id && id <= lrat_state.initial_count,
                 "planned initial clause");
  return !lrat_state.dependencies_planned || lrat_clause_find(id)->needed;
}
