/* Proof-free lookahead. Predictions affect layout only; all actual hints are
 * still checked by replay. Keep active literals, not a copy of the LRAT DAG. */
#include <time.h>
static void goal_add(Clause *c, int64_t literal) {
  if (!c->goal_bits) {
    c->goal_words = c->literals.n / 64 + (c->literals.n % 64 != 0);
    c->goal_bits = alloc(c->goal_words, sizeof(*c->goal_bits));
  }
  for (size_t i = 0; i < c->literals.n; ++i)
    if (c->literals.v[i] == literal)
      c->goal_bits[i / 64] |= UINT64_C(1) << (i % 64);
}
static bool goal_known(size_t k, const size_t *seen, size_t round,
                       const bool *units) {
  return units[k] || seen[k] == round;
}
static void goal_register(Clause *c, Numbers literals, bool *units,
                          bool *contradiction) {
  bool empty = true;
  for (size_t i = 0; i < literals.n; ++i)
    empty &= literals.v[i] == 0;
  if (empty) {
    *contradiction = true;
    return;
  }
  if (literals.n != 1 || constant_literal(literals.v[0]))
    return;
  size_t k = key(literals.v[0]);
  /* Conservatively include possible implicit global-unit materializations. */
  goal_add(c, literals.v[0]);
  units[k] = true;
  if (units[k ^ 1])
    *contradiction = true;
}
static bool plan_goals(FILE *file, const char *path, uint64_t initial) {
  clock_t begin = clock();
  size_t live_literals = 0, peak_literals = 0, output_count = 0,
         output_bytes = 0;
  off_t start = ftello(file);
  theory_require(start >= 0, "seekable goal plan");
  Reader r = {.path = path, .f = file};
  LratStep step;
  bool *units = alloc(2 * nvars, sizeof(*units)), global_false = false,
       valid = true;
  size_t *seen = alloc(2 * nvars, sizeof(*seen)), round = 0;
  for (Clause *c = all_clauses; c; c = c->next) {
    c->active = c->id <= initial;
    if (c->id <= initial) {
      if (!declared_inputs || c->needed)
        goal_register(c, c->literals, units, &global_false);
    }
  }
  while (valid && read_step(&r, &step, false)) {
    if (step.deletion) {
      for (size_t i = 0; i < step.hints.n; ++i) {
        Clause *c = active_clause(&r, step.hints.v[i], true);
        c->active = false;
        if (c->id > initial) {
          fsmall_plan_record(c);
          live_literals -= c->literals.n;
          free(c->literals.v);
          c->literals = (Numbers){0};
        }
      }
      free(step.hints.v);
      continue;
    }
    Clause *c = lookup(step.id);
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
      memset(seen, 0, 2 * nvars * sizeof(*seen));
      ++round;
    }
    bool contradiction = global_false;
    for (size_t i = 0; i < step.literals.n; ++i) {
      size_t k = key(-step.literals.v[i]);
      seen[k] = round;
      contradiction |= goal_known(k ^ 1, seen, round, units);
    }
    for (size_t i = 0; i < step.hints.n; ++i) {
      Clause *used = active_clause(&r, step.hints.v[i], false);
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
        if (goal_known(key(literal), seen, round, units)) {
          satisfied = true;
          break;
        }
        if (!goal_known(key(-literal), seen, round, units)) {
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
      if(!used->first_proof_use) used->first_proof_use=step.id;
      used->last_proof_use = step.id;
      ++used->proof_uses;
      if (!unit) {
        used->conflict_needed = true;
        contradiction = true;
      } else {
        goal_add(used, unit);
        seen[key(unit)] = round;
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
  for (Clause *c = all_clauses; c; c = c->next) {
    for (size_t i = 0; i < c->goal_words; ++i)
      output_count += (size_t)__builtin_popcountll(c->goal_bits[i]);
    output_bytes += c->goal_words * sizeof(*c->goal_bits);
    if (c->id > initial) {
      if(valid)fsmall_plan_record(c);
      free(c->literals.v);
      c->literals = (Numbers){0};
    }
    c->active = c->id <= initial;
    if (!valid) {
      c->small_counted=false;
      free(c->goal_bits);
      c->goal_bits = NULL;
      c->goal_words = 0;
    }
  }
  if(!valid)fsmall_plan_clear();
  if (fseeko(file, start, SEEK_SET))
    fail(&r, "cannot rewind goal plan");
  if (getenv("MICROMATH_FILTER_PROFILE"))
    fprintf(stderr,
            "Filter goal plan %s: %.6f CPU seconds; peak learned literals %zu; "
            "output bits %zu; bitvector bytes %zu\n",
            valid ? "complete" : "fallback",
            (double)(clock() - begin) / CLOCKS_PER_SEC, peak_literals,
            output_count, output_bytes);
  return valid;
}
