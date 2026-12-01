#define _POSIX_C_SOURCE 200809L
#include "lrat-internal.h"
#include "filter-backend.h"

LratSession lrat_state;
/* The clause index borrows stable records owned by the session. */
static Clause **table;
static size_t table_size;
static TheoryRoots *variable_roots, *cnf_roots;

void lrat_clause_insert(Clause *c) {
  if (!table_size || lrat_state.table_used >= table_size / 2) {
    size_t next = table_size ? table_size * 2 : 32;
    theory_require(next > table_size, "LRAT clause table capacity");
    Clause **more = alloc(next, sizeof(*more));
    for (size_t i = 0; i < table_size; ++i)
      if (table[i]) {
        size_t j = lrat_hash(table[i]->id) & (next - 1);
        while (more[j])
          j = (j + 1) & (next - 1);
        more[j] = table[i];
      }
    free(table);
    table = more;
    table_size = next;
  }
  size_t j = lrat_hash(c->id) & (table_size - 1);
  while (table[j]) {
    theory_require(table[j]->id != c->id, "duplicate LRAT clause ID");
    j = (j + 1) & (table_size - 1);
  }
  table[j] = c;
  ++lrat_state.table_used;
  c->next = lrat_state.all_clauses;
  lrat_state.all_clauses = c;
}

Clause *lrat_clause_find(uint64_t id) {
  if (!table_size)
    return NULL;
  size_t j = lrat_hash(id) & (table_size - 1);
  while (table[j] && table[j]->id != id)
    j = (j + 1) & (table_size - 1);
  return table[j];
}

static void rup(Reader *r, Clause *c, Numbers hints) {
  proof_share_begin();
  if (lrat_state.options.filters)
    filter_rup(r, c, hints);
  else
    lrat_signed_rup(r, c, hints);
  proof_share_end();
}

void sat_lrat_begin(Symbol formula, size_t count, const Symbol *atoms) {
  theory_require(!table && !lrat_state.global, "LRAT session already active");
  theory_require(count <= SIZE_MAX / 2 && count <= INT64_MAX, "SAT variable capacity");
  lrat_state.cnf = formula;
  lrat_state.nvars = count;
  lrat_state.variables = atoms;
  lrat_state.options = lrat_read_options();
  if (lrat_state.options.filters)
    filter_begin();
  variable_roots = theory_roots(lrat_state.variables, lrat_state.nvars);
  cnf_roots = theory_roots(&lrat_state.cnf, 1);
  lrat_state.global = alloc(2 * lrat_state.nvars, sizeof(*lrat_state.global));
  lrat_state.local = alloc(2 * lrat_state.nvars, sizeof(*lrat_state.local));
  lrat_state.epoch = alloc(2 * lrat_state.nvars, sizeof(*lrat_state.epoch));
  lrat_signed_begin();
}

void sat_lrat_declare(uint64_t id, const int64_t *lits, size_t count) {
  theory_require(!lrat_state.plan_attempted &&
                     (lrat_state.declared_inputs || !lrat_state.table_used) &&
                     id == lrat_state.table_used + 1,
                 "initial clause declaration order");
  lrat_state.declared_inputs = true;
  Clause *c = alloc(1, sizeof(*c));
  c->id = id;
  c->active = true;
  c->literals = (Numbers){.v = alloc(count, sizeof(*lits)), .n = count};
  if (count)
    memcpy(c->literals.v, lits, count * sizeof(*lits));
  for (size_t i = 0; i < count; ++i)
    if (!lrat_constant_literal(lits[i]))
      lrat_literal_key(lits[i]);
  lrat_clause_insert(c);
}

void sat_lrat_add(uint64_t id, const int64_t *lits, size_t count, Symbol symbol, Theorem premise,
                  bool truth) {
  theory_require(lrat_state.declared_inputs
                     ? lrat_state.plan_attempted && id <= lrat_state.initial_count &&
                           sat_lrat_needed(id)
                     : !lrat_state.plan_attempted && id == lrat_state.table_used + 1,
                 "initial clause proof order");
  Numbers list = {.v = alloc(count, sizeof(*lits)), .n = count};
  if (count)
    memcpy(list.v, lits, count * sizeof(*lits));
  ScratchMark mark = theory_scratch_mark();
  Clause *c;
  if (lrat_state.declared_inputs) {
    c = lrat_clause_find(id);
    theory_require(c && !c->proof && c->literals.n == count &&
                       (!count || !memcmp(c->literals.v, lits, count * sizeof(*lits))),
                   "proof matches declared clause");
    free(c->literals.v);
    lrat_signed_build(c, list, symbol);
  } else
    c = lrat_signed_new(id, list, symbol);
  ThmBody h = *get_thm(premise);
  if (truth) {
    theory_require(h.out == boolean.True && h.f == symbol && h.x == X && h.y == Y,
                   "global clause theorem");
    Theorem converted = c->proof->conversion ? proof_trans(premise, c->proof->conversion) : premise;
    if (c->proof->nodes[c->proof->root].negative) {
      Theorem absorption = signed_truth(lrat_state.cnf, converted);
      Theorem negation = sat_not(c->proof->symbol);
      c->proof->absorption = theory_retain(signed_negative_unit(absorption, negation));
    } else
      c->proof->truth = theory_retain(converted);
  } else {
    theory_require(h.out == lrat_state.cnf && h.f == boolean.And && h.x == lrat_state.cnf &&
                       h.y == symbol,
                   "initial clause absorption");
    Theorem converted =
        c->proof->conversion
            ? proof_rewrite_arguments(premise, proof_refl(lrat_state.cnf), c->proof->conversion)
            : premise;
    if (c->proof->nodes[c->proof->root].negative)
      converted = signed_negative_unit(converted, sat_not(c->proof->symbol));
    c->proof->absorption = theory_retain(converted);
  }
  c->proof->conversion = 0;
  lrat_signed_learn(c);
  if (lrat_state.options.filters)
    filter_note_input(c);
  theory_scratch_reset(mark);
}

bool sat_lrat_input_usage(uint64_t id,uint64_t *uses,bool *conflict) {
  Clause *c=lrat_clause_find(id);
  theory_require(lrat_state.plan_attempted && c && id<=lrat_state.initial_count && uses && conflict,
                 "native filter input usage query");
  if(!lrat_state.goals_planned)return false;
  *uses=c->proof_uses;*conflict=c->conflict_needed;return true;
}

size_t sat_lrat_filter_order(uint64_t id,size_t count,size_t *positions) {
  Clause *c=lrat_clause_find(id);
  theory_require(lrat_state.plan_attempted && c && id<=lrat_state.initial_count &&
                 c->literals.n==count && positions,"native filter output plan");
  size_t n=0;
  if(lrat_state.goals_planned)for(size_t i=0;i<count;++i)
    if(c->goal_bits && (c->goal_bits[i/64] & (UINT64_C(1)<<(i%64))))positions[n++]=i;
  size_t active=n;
  for(size_t i=0;i<count;++i)
    if(!lrat_state.goals_planned || !c->goal_bits ||
       !(c->goal_bits[i/64] & (UINT64_C(1)<<(i%64))))positions[n++]=i;
  theory_require(n==count,"complete native filter order");return active;
}

void sat_lrat_add_filter(uint64_t id,const int64_t *lits,size_t count,Theorem zero) {
  sat_lrat_add_filter_ordered(id,lits,count,NULL,zero);
}
static void add_native_filter(uint64_t id,const int64_t *lits,size_t count,
                                const size_t *positions,Theorem zero,bool unit) {
  theory_require(lrat_state.options.filters && lrat_state.options.embedded &&
                 lrat_state.declared_inputs && lrat_state.plan_attempted &&
                 id <= lrat_state.initial_count && sat_lrat_needed(id),
                 "native filter input requires planned embedded replay");
  Clause *c=lrat_clause_find(id);
  theory_require(c && !c->proof && count>=2 &&
                 c->literals.n==count && !memcmp(c->literals.v,lits,count*sizeof(*lits)),
                 "native filter proof matches declared clause");
  ScratchMark mark=theory_scratch_mark();
  if(positions) {
    bool *seen=alloc(count,sizeof(*seen));
    for(size_t i=0;i<count;++i) {
      theory_require(positions[i]<count && !seen[positions[i]],"native filter position permutation");
      seen[positions[i]]=true;
    }
    free(seen);
  }
  if(unit){
    theory_require(lrat_state.goals_planned && c->proof_uses==1 && !c->conflict_needed,
                   "native unit input used once for propagation");
    size_t outputs=0;
    for(size_t i=0;i<count;++i)if(c->goal_bits && (c->goal_bits[i/64]&(UINT64_C(1)<<(i%64)))){
      ++outputs;}
    theory_require(outputs==1,"native unit input has one output");
  }
  lrat_clause_prepare(c);
  filter_native_input(c,positions,zero,unit);
  c->native_input=true;
  theory_scratch_reset(mark);
}

void sat_lrat_add_filter_ordered(uint64_t id,const int64_t *lits,size_t count,const size_t *positions,Theorem zero){
  add_native_filter(id,lits,count,positions,zero,false);
}
void sat_lrat_add_filter_unit(uint64_t id,const int64_t *lits,size_t count,const size_t *positions,Theorem zero){
  add_native_filter(id,lits,count,positions,zero,true);
}

void lrat_clause_prepare(Clause *c) {
  if (!c->proof) {
    c->proof = alloc(1, sizeof(*c->proof));
    if (++lrat_state.proof_payloads > lrat_state.peak_proof_payloads)
      lrat_state.peak_proof_payloads = lrat_state.proof_payloads;
  }
}

void lrat_clause_release(Clause *c) {
  if (!c->proof) {
    free(c->literals.v);
    c->literals = (Numbers){0};
    return;
  }
  if (c->proof->pins)
    return;
  filter_release_clause(c);
  theory_release(c->proof->absorption);
  c->proof->absorption = 0;
  theory_release(c->proof->truth);
  c->proof->truth = 0;
  for (size_t i = 0; c->proof->nodes && i < c->proof->used; ++i) {
    signed_packing_release(&c->proof->nodes[i].cache);
    theory_release(c->proof->nodes[i].definition);
  }
  free(c->literals.v);
  c->literals = (Numbers){0};
  free(c->proof->nodes);
  free(c->proof);
  c->proof = NULL;
  --lrat_state.proof_payloads;
}

Clause *lrat_active_clause(Reader *r, int64_t id, bool deletion) {
  Clause *c = id > 0 ? lrat_clause_find((uint64_t)id) : NULL;
  if (!c || !c->active)
    fail(r, deletion ? "deleting unknown or deleted clause"
                     : "unknown, deleted, or self-referencing hint");
  return c;
}

Theorem sat_lrat_replay(FILE *file, const char *path) {
  if (!lrat_state.plan_attempted)
    sat_lrat_plan(file, path);
  theory_require(file == lrat_state.planned_file, "replay planned LRAT input");
  if (lrat_state.declared_inputs) {
    for (uint64_t id = 1; id <= lrat_state.initial_count; ++id) {
      Clause *c = lrat_clause_find(id);
      theory_require(!sat_lrat_needed(id) ||
                         (c->proof && (c->proof->nodes || (c->native_input && c->proof->filtered))),
                       "needed input clause has a proof");
    }
  }
  uint64_t setup_end = record_proof_input_steps(), last_id = lrat_state.initial_count;
  bool planned = lrat_state.dependencies_planned;
  Reader lrat = {.path = path, .f = file};
  LratStep step;
  while (lrat_read_step(&lrat, &step, false)) {
    if (step.deletion) {
      for (size_t i = 0; i < step.hints.n; ++i) {
        Clause *c = lrat_active_clause(&lrat, step.hints.v[i], true);
        c->active = false;
        ++lrat_state.deletions;
        lrat_clause_release(c);
      }
      free(step.hints.v);
      theory_collect_definitions(false);
      theory_report_slots("rup-delete", step.id);
      continue;
    }
    if (step.id <= last_id)
      fail(&lrat, "addition IDs must increase");
    Clause *c = planned ? lrat_clause_find(step.id) : NULL;
    last_id = step.id;
    lrat_state.replay_row = step.id;
    if (planned) {
      theory_require(c && !c->active, "planned LRAT addition");
      c->active = true;
      if (!c->needed) {
        free(step.literals.v);
        free(step.hints.v);
        ++lrat_state.unused_additions;
        continue;
      }
      if (lrat_state.options.filters) {
        lrat_clause_prepare(c);
        c->literals = step.literals;
      } else
        lrat_signed_build(c, step.literals, 0);
    } else if (lrat_state.options.filters) {
      c = alloc(1, sizeof(*c));
      c->id = step.id;
      c->active = true;
      lrat_clause_prepare(c);
      c->literals = step.literals;
      lrat_clause_insert(c);
    } else
      c = lrat_signed_new(step.id, step.literals, 0);
    if (!filter_lazy_defer(&lrat, c, &step.hints))
      rup(&lrat, c, step.hints);
    if (lrat_state.options.lifetimes && lrat_state.goals_planned) {
      for (size_t i = 0; i < step.hints.n; ++i)
        filter_retire_clause(lrat_clause_find(step.hints.v[i]), c->id);
      filter_retire_clause(c, c->id);
    }
    free(step.hints.v);
    ++lrat_state.additions;
    theory_collect_definitions(false);
    theory_report_slots("rup-clause", c->id);
  }
  if (!(lrat_state.cnf_false || (lrat_state.options.filters && filter_has_contradiction())))
    fail(&lrat, "no empty clause or global contradiction was proved");
  free(lrat.line);
  if (lrat_state.options.filters && !lrat_state.cnf_false)
    lrat_state.cnf_false = theory_retain(filter_finish());
  lrat_state.rup_steps = record_proof_input_steps() - setup_end;
  return lrat_state.cnf_false;
}

SatLratStats sat_lrat_stats(void) {
  return (SatLratStats){.additions = lrat_state.additions,
                        .deletions = lrat_state.deletions,
                        .unit_hints = lrat_state.unit_count,
                        .unused_additions = lrat_state.unused_additions,
                        .conflicts = lrat_state.conflict_count,
                        .redundant_hints = lrat_state.skipped_count,
                        .global_clause_hints = lrat_state.global_hint_count,
                        .kernel_steps = lrat_state.rup_steps,
                        .or_nodes = lrat_state.join_count,
                        .or_steps = lrat_state.join_steps};
}

void sat_lrat_end(void) {
  if (lrat_state.options.profile)
    fprintf(stderr, "LRAT storage: %zu headers of %zu bytes; peak %zu payloads of %zu bytes\n",
            lrat_state.table_used, sizeof(Clause), lrat_state.peak_proof_payloads,
            sizeof(ClauseProof));
  /* Teardown releases all records together, without walking recipe edges. */
  for (Clause *c = lrat_state.all_clauses; c; c = c->next) {
    if (c->proof) {
      free(c->proof->deferred.v);
      c->proof->deferred = (Numbers){0};
      c->proof->pins = 0;
    }
  }
  while (lrat_state.all_clauses) {
    Clause *c = lrat_state.all_clauses;
    lrat_state.all_clauses = c->next;
    lrat_clause_release(c);
    free(c->goal_bits);
    free(c);
  }
  theory_require(!lrat_state.proof_payloads, "all LRAT payloads released");
  for (size_t i = 0; i < 2 * lrat_state.nvars; ++i)
    theory_release(lrat_state.global[i]);
  theory_roots_end(variable_roots);
  theory_roots_end(cnf_roots);
  variable_roots = cnf_roots = NULL;
  free(table);
  table = NULL;
  table_size = lrat_state.table_used = 0;
  free(lrat_state.global);
  lrat_state.global = NULL;
  free(lrat_state.local);
  free(lrat_state.epoch);
  lrat_signed_end();
  if (lrat_state.options.filters)
    filter_end();
  signed_end();
  lrat_state = (LratSession){0};
}
