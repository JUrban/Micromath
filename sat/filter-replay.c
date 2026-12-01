#define _POSIX_C_SOURCE 200809L
#include "filter-internal.h"

FilterSession filter_state;

static uint64_t filter_hot_steps;
static uint64_t filter_hot_uses;
static uint64_t native_once_units,native_once_unit_steps,native_once_conflicts,native_once_conflict_steps,native_once_materialized;
static uint64_t filter_assumption_steps;

static uint64_t filter_replay_tree;
static uint64_t filter_replay_orientation;
static uint64_t filter_replay_hot;
static uint64_t filter_replay_other;

/* Sparse undo log for nested RUP contexts. No copies of the SAT assignment
 * arrays, and no C recursion proportional to the deferred dependency depth. */
typedef struct {
  size_t key, epoch;
  Theorem fact;
} FilterUndo;

static FilterUndo *filter_undo;

static size_t filter_undo_capacity;

void filter_set_local(size_t k, Theorem fact) {
  if (filter_state.context_depth) {
    if (filter_state.undo_size == filter_undo_capacity) {
      size_t n = filter_undo_capacity ? 2 * filter_undo_capacity : 64;
      theory_require(n > filter_undo_capacity && n <= SIZE_MAX / sizeof(*filter_undo),
                     "filter context capacity");
      FilterUndo *p = realloc(filter_undo, n * sizeof(*p));
      theory_require(p != NULL, "filter context allocation");
      filter_undo = p;
      filter_undo_capacity = n;
    }
    filter_undo[filter_state.undo_size++] =
        (FilterUndo){k, lrat_state.epoch[k], lrat_state.local[k]};
  }
  lrat_state.local[k] = fact;
  lrat_state.epoch[k] = lrat_state.round_id;
}

void filter_context_restore(size_t mark) {
  while (filter_state.undo_size > mark) {
    FilterUndo u = filter_undo[--filter_state.undo_size];
    lrat_state.local[u.key] = u.fact;
    lrat_state.epoch[u.key] = u.epoch;
  }
}

void filter_assumptions(Filter *f, Theorem fact) {
  if (!f->left) {
    if (f == filter_state.cnf) {
      filter_state.base = fact;
      return;
    }
    if (f->literal) {
      filter_set_local(f->literal_index, fact);
      if (lrat_state.options.embedded && !filter_state.base)
        filter_state.base =
            filter_substitute1(filter_cnf_fixed(f), filter_state.projection, fact, fact);
    }
    return;
  }
  unsigned scope = proof_export_profile_scope(5);
  Theorem l = filter_substitute1(filter_split(f, 0), filter_state.projection, fact, fact),
          r = filter_substitute1(filter_split(f, 1), filter_state.projection, fact, fact);
  proof_export_profile_scope(scope);
  filter_assumptions(f->left, l);
  filter_assumptions(f->right, r);
}

static uint64_t filter_materialization_steps;

bool filter_global_known(size_t k) {
  return (filter_state.globals[k] || lrat_state.global[k ^ 1]) &&
         filter_state.global_ids[k] < filter_state.global_cutoff;
}

static bool fknown(size_t k) {
  return lrat_state.epoch[k] == lrat_state.round_id || filter_global_known(k);
}

Theorem filter_evaluate(Filter *f) {
  if (!f->left) {
    if (f == filter_state.cnf)
      return filter_state.base;
    if (f->literal) {
      size_t i = f->literal_index;
      if (lrat_state.epoch[i] != lrat_state.round_id) {
        theory_require(filter_global_known(i), "filter known leaf");
        uint64_t start = record_proof_input_steps();
        filter_set_local(i, filter_substitute1(filter_global_law(i), filter_state.projection,
                                               filter_state.base, filter_state.base));
        filter_materialization_steps += record_proof_input_steps() - start;
      }
      return lrat_state.local[i];
    }
    theory_require(f->p == boolean.True, "identity filter leaf");
    return filter_fold(
        f, filter_state.mask,
        proof_as_application(filter_boolean_law(FL_TRUE_LEFT, filter_state.mask, Y, Y), boolean.And,
                             f->p, filter_state.mask));
  }
  Theorem l = filter_evaluate(f->left), r = filter_evaluate(f->right);
  return filter_substitute2(f->definition, filter_state.projection, r, l);
}

Theorem filter_close_zero(Filter *f, Theorem zero) {
  unsigned scope = proof_export_profile_scope(8);
  Theorem evaluated = filter_evaluate(f);
  Theorem app = filter_substitute2(zero, filter_state.projection,
                                   proof_app(Y, X, filter_state.mask), evaluated);
  Theorem result = filter_substitute2(app, proof_refl(X), proof_refl(filter_state.mask),
                                      proof_app(boolean.False, X, filter_state.mask));
  proof_export_profile_scope(scope);
  return result;
}

static Theorem ftrue_predicate(Filter *f) {
  if (!f->left) {
    theory_require(f->p == boolean.True, "empty clause predicate");
    return proof_refl(boolean.True);
  }
  Theorem e = proof_congruence(boolean.And, ftrue_predicate(f->left), ftrue_predicate(f->right));
  return proof_trans(e, proof_symm(filter_boolean_law(FL_AND_TRUE, boolean.True, Y, Y)));
}

static void fregister(Clause *c) {
  bool empty = true;
  for (size_t i = 0; i < c->literals.n; ++i)
    empty &= c->literals.v[i] == 0;
  if (empty) {
    Filter *tree = c->proof->filtered->tree;
    Theorem e = filter_form_equation(tree, false);
    if (tree != filter_state.cnf) {
      theory_require(tree->left == filter_state.cnf, "empty clause CNF factor");
      Theorem pred = proof_congruence(boolean.And, proof_refl(filter_state.cnf->p),
                                      ftrue_predicate(tree->right));
      pred =
          proof_trans(pred, proof_symm(filter_boolean_law(FL_AND_TRUE, filter_state.cnf->p, Y, Y)));
      e = proof_trans(e, proof_congruence(boolean.And, pred, proof_refl(Y)));
    }
    e = proof_trans(e, filter_form_equation(filter_state.cnf, true));
    theory_release(filter_state.contradiction);
    filter_state.contradiction = theory_retain(proof_trans(c->proof->filtered->zero, e));
    return;
  }
  if (c->literals.n != 1 || lrat_constant_literal(c->literals.v[0]))
    return;
  size_t k = lrat_literal_key(c->literals.v[0]);
  Filter *literal = filter_literal(c->literals.v[0]);
  filter_drop(literal);
  if (!filter_state.globals[k] && !lrat_state.global[k ^ 1]) {
    filter_state.global_ids[k] = c->id;
    filter_state.globals[k] = alloc(1, sizeof(**filter_state.globals));
    filter_state.globals[k]->tree = filter_hold(c->proof->filtered->tree);
    filter_state.globals[k]->zero = theory_retain(c->proof->filtered->zero);
  }
  if (lrat_state.global[k] && (lrat_state.global[k ^ 1] || filter_state.globals[k])) {
    Theorem p = filter_global_signed(k & ~(size_t)1), n = filter_global_signed(k | 1);
    theory_release(lrat_state.cnf_false);
    lrat_state.cnf_false = theory_retain(signed_refute(p, n));
  }
  if (filter_state.globals[k] && filter_state.globals[k ^ 1]) {
    size_t pos = k & ~(size_t)1;
    int64_t l = (int64_t)(pos / 2 + 1);
    Orientation *op = filter_orientation(filter_state.globals[pos], l),
                *on = filter_orientation(filter_state.globals[pos + 1], -l);
    Symbol m = filter_state.cnf->s;
    theory_release(filter_state.contradiction);
    filter_state.contradiction = theory_retain(filter_pair_refute(pos, m, op->law, on->law));
  }
}

/* Preparation trees are mutable and carry algebra used to create directions.
 * Execution DAGs retain only composition facts and leaf identities. The table
 * owns no references: dead programs disappear as soon as their clauses do. */
struct FilterProgram {
  Symbol symbol;
  Theorem definition;
  FilterProgram *left, *right, *next;
  Filter *leaf;
  size_t refs, leaves;
  bool constants;
};

static FilterProgram **filter_programs;

static size_t filter_program_capacity;
static size_t filter_program_count;
static size_t filter_program_peak;

static size_t filter_sealed_clauses;
static size_t filter_retired_clauses;

static void fprogram_grow(void) {
  size_t n = filter_program_capacity ? 2 * filter_program_capacity : 1024;
  theory_require(n > filter_program_capacity, "filter execution table capacity");
  FilterProgram **next = alloc(n, sizeof(*next));
  for (size_t i = 0; i < filter_program_capacity; ++i) {
    FilterProgram *p = filter_programs[i];
    while (p) {
      FilterProgram *following = p->next;
      size_t at = lrat_hash(p->symbol) & (n - 1);
      p->next = next[at];
      next[at] = p;
      p = following;
    }
  }
  free(filter_programs);
  filter_programs = next;
  filter_program_capacity = n;
}

static FilterProgram *fprogram_compile(Filter *f) {
  FilterProgram *left = f->left ? fprogram_compile(f->left) : NULL;
  FilterProgram *right = f->right ? fprogram_compile(f->right) : NULL;
  Filter *leaf = f->left ? NULL : f;
  if (!filter_program_capacity || filter_program_count >= filter_program_capacity)
    fprogram_grow();
  size_t at = lrat_hash(f->s) & (filter_program_capacity - 1);
  for (FilterProgram *p = filter_programs[at]; p; p = p->next)
    if (p->symbol == f->s && p->left == left && p->right == right && p->leaf == leaf) {
      ++p->refs;
      filter_program_drop(left);
      filter_program_drop(right);
      return p;
    }
  FilterProgram *p = alloc(1, sizeof(*p));
  p->symbol = f->s;
  p->refs = 1;
  p->leaves = f->leaves;
  p->constants = f->constants;
  if (f->left) {
    p->definition = theory_retain(f->definition);
    p->left = left;
    p->right = right;
  } else
    p->leaf = filter_hold(f);
  /* Recursive compilation may grow the table. */
  at = lrat_hash(f->s) & (filter_program_capacity - 1);
  p->next = filter_programs[at];
  filter_programs[at] = p;
  if (++filter_program_count > filter_program_peak)
    filter_program_peak = filter_program_count;
  return p;
}

void filter_program_drop(FilterProgram *p) {
  if (!p || --p->refs)
    return;
  size_t at = lrat_hash(p->symbol) & (filter_program_capacity - 1);
  FilterProgram **link = &filter_programs[at];
  while (*link != p)
    link = &(*link)->next;
  *link = p->next;
  --filter_program_count;
  filter_program_drop(p->left);
  filter_program_drop(p->right);
  filter_drop(p->leaf);
  theory_release(p->definition);
  free(p);
}

static Theorem fprogram_evaluate(FilterProgram *p) {
  if (p->leaf)
    return filter_evaluate(p->leaf);
  Theorem l = fprogram_evaluate(p->left), r = fprogram_evaluate(p->right);
  return filter_substitute2(p->definition, filter_state.projection, r, l);
}

static Theorem fprogram_close(FilterProgram *p, Theorem zero) {
  theory_require(p != NULL, "prepared conflict evaluation");
  unsigned scope = proof_export_profile_scope(8);
  Theorem evaluated = fprogram_evaluate(p);
  Theorem app = filter_substitute2(zero, filter_state.projection,
                                   proof_app(Y, X, filter_state.mask), evaluated);
  Theorem result = filter_substitute2(app, proof_refl(X), proof_refl(filter_state.mask),
                                      proof_app(boolean.False, X, filter_state.mask));
  proof_export_profile_scope(scope);
  return result;
}

static void fseal_clause(Clause *c) {
  struct FilterClause *f = c->proof->filtered;
  /* Preserve inputs, unit/global certificates and the conservative fallback.
   * Only learned clauses with exact output planning are sealed. */
  if (!lrat_state.options.lifetimes || !lrat_state.goals_planned ||
      c->id <= lrat_state.initial_count || c->literals.n < 2 || !f->target_layout)
    return;
  for (size_t i = 0; i < c->literals.n; ++i)
    if (c->goal_bits && (c->goal_bits[i / 64] & (UINT64_C(1) << (i % 64))))
      (void)filter_orientation(f, c->literals.v[i]);
  for (Orientation *o = f->orientations; o; o = o->next)
    o->program = fprogram_compile(o->tree);
  if (c->conflict_needed)
    f->program = fprogram_compile(f->tree);
  else {
    theory_release(f->zero);
    f->zero = 0;
  }
  for (Orientation *o = f->orientations; o; o = o->next) {
    filter_drop(o->tree);
    o->tree = NULL;
  }
  filter_small_free(f->small);
  f->small = NULL;
  filter_drop(f->tree);
  f->tree = NULL;
  free(f->buckets);
  f->buckets = NULL;
  free(f->index);
  f->index = NULL;
  f->sealed = true;
  ++filter_sealed_clauses;
}

void filter_retire_clause(Clause *c, uint64_t round) {
  /* Native theory inputs have complete planned certificates and can retire
   * after their last use too. Keep ordinary source data, logical records, and
   * units (which can have implicit uses outside explicit hints). */
  if (!c->proof || c->proof->pins || (c->id <= lrat_state.initial_count && !c->native_input) ||
      c->literals.n < 2 || c->last_proof_use > round || !c->proof->filtered)
    return;
  filter_clause_free(c->proof->filtered);
  c->proof->filtered = NULL;
  ++filter_retired_clauses;
}

static void fprogram_end(void) {
  theory_require(!filter_program_count, "all filter execution programs released");
  if (lrat_state.options.profile)
    fprintf(stderr, "Filter lifetimes sealed %zu; retired %zu; peak execution nodes %zu\n",
            filter_sealed_clauses, filter_retired_clauses, filter_program_peak);
  free(filter_programs);
  filter_programs = NULL;
  filter_program_capacity = filter_program_peak = 0;
  filter_sealed_clauses = filter_retired_clauses = 0;
}

/* Single-use learned clauses are RUP recipes rather than reusable filter
 * trees. Hint validity is checked at their original position; physical pins
 * preserve dependencies across later LRAT deletions. */
static Symbol lazy_first;
static Symbol lazy_second;

static Theorem lazy_pair_and;

static uint64_t lazy_deferred;
static uint64_t lazy_units;
static uint64_t lazy_conflicts;
static uint64_t lazy_lift_steps;
static uint64_t lazy_enter_steps;
static uint64_t lazy_exit_steps;
static uint64_t lazy_schema_steps;

static size_t lazy_hint_count;
static size_t lazy_peak_hints;
static size_t lazy_peak_depth;

static void flazy_schema(Filter *f) {
  if (f->lazy_law)
    return;
  uint64_t start = record_proof_input_steps();
  ScratchMark mark = theory_scratch_mark();
  if (!lazy_pair_and) {
    lazy_first = unary(boolean.P0, Y);
    lazy_second = unary(boolean.P1, Y);
    lazy_pair_and = theory_retain(theory_define(boolean.And, lazy_first, lazy_second));
  }
  Symbol w = get_thm(lazy_pair_and)->out;
  f->lazy_u = theory_retain(theory_define(f->s, X, lazy_first));
  f->lazy_v = theory_retain(theory_define(boolean.And, get_thm(f->lazy_u)->out, lazy_second));
  Theorem uf = filter_substitute1(f->form, filter_unary_at(f, lazy_first),
                                  proof_app(Y, X, lazy_first), f->lazy_u);
  Theorem expanded = proof_congruence(boolean.And, proof_equation(uf), proof_refl(lazy_second));
  Theorem assoc =
      proof_equation(proof_instantiate3(boolean.associative, f->p, lazy_first, lazy_second));
  Theorem normal = proof_as_application(proof_trans(expanded, assoc), boolean.And, f->p, w);
  f->lazy_law =
      theory_retain(filter_substitute2(f->form, filter_unary_at(f, w), proof_app(Y, X, w), normal));
  theory_scratch_reset(mark);
  lazy_schema_steps += record_proof_input_steps() - start;
}

typedef struct LazyFrame {
  struct LazyFrame *parent;
  Clause *clause;
  Numbers hints;
  size_t at, undo, round;
  Symbol mask;
  Theorem projection, base, contradiction, new_mask;
  uint64_t cutoff;
  int64_t output;
  ScratchMark scratch;
} LazyFrame;

typedef struct {
  Theorem x, first, second, w, normal, new_mask, projection;
  Filter *negative;
} LazyPack;

static Theorem flazy_lift(Filter *f, Theorem old, LazyPack p) {
  if (p.negative) {
    /* N = neg(X,M), M = f(X,M). Substitute through
     * neg(X,f) = f(X,neg); no tuple packing or predicate conversion. */
    uint64_t before = record_proof_input_steps();
    Theorem exchange = filter_exchange_law(p.negative, f);
    lazy_schema_steps += record_proof_input_steps() - before;
    before = record_proof_input_steps();
    Theorem definition = theory_node(get_thm(exchange)->out).definition;
    Theorem instance = filter_substitute2(definition, p.projection, old, p.new_mask);
    Theorem result = filter_substitute1(exchange, p.projection, p.new_mask, instance);
    lazy_lift_steps += record_proof_input_steps() - before;
    return result;
  }
  flazy_schema(f);
  uint64_t start = record_proof_input_steps();
  Theorem u = filter_substitute2(f->lazy_u, p.x, p.first, old);
  Theorem v = filter_substitute2(f->lazy_v, u, p.second, p.normal);
  Theorem result = filter_substitute1(f->lazy_law, p.x, p.w, v);
  lazy_lift_steps += record_proof_input_steps() - start;
  return result;
}

static LazyFrame *flazy_enter(LazyFrame *parent, Clause *c, int64_t output) {
  /* Materialize caller facts before the child scratch scope. Only the original
   * clause assumptions are inherited; extra caller facts would change its
   * planned hint directions and could require discarded orientations. */
  Theorem *facts = alloc(c->literals.n, sizeof(*facts));
  for (size_t i = 0; i < c->literals.n; ++i)
    if (c->literals.v[i] != output) {
      Filter *f = filter_literal(-c->literals.v[i]);
      facts[i] = filter_evaluate(f);
      filter_drop(f);
    }
  LazyFrame *frame = alloc(1, sizeof(*frame));
  *frame = (LazyFrame){.parent = parent,
                       .clause = c,
                       .hints = c->proof->deferred,
                       .undo = filter_state.undo_size,
                       .round = lrat_state.round_id,
                       .mask = filter_state.mask,
                       .projection = filter_state.projection,
                       .base = filter_state.base,
                       .cutoff = filter_state.global_cutoff,
                       .output = output,
                       .scratch = theory_scratch_mark()};
  uint64_t start = record_proof_input_steps(), schemas = lazy_schema_steps, lifts = lazy_lift_steps;
  LazyPack pack = {0};
  Theorem assumption = 0;
  if (output) {
    Filter *neg = filter_literal(-output);
    frame->new_mask = theory_define(neg->s, X, frame->mask);
    Symbol n = get_thm(frame->new_mask)->out;
    assumption = filter_substitute1(filter_cached_idempotent(neg), frame->projection,
                                    frame->new_mask, frame->new_mask);
    if (lrat_state.options.lazy_exchange) {
      pack.negative = filter_hold(neg);
      pack.new_mask = frame->new_mask;
      pack.projection = frame->projection;
    } else {
      Theorem normal = filter_substitute1(neg->form, filter_unary_at(neg, frame->mask),
                                          proof_app(Y, X, frame->mask), frame->new_mask);
      /* Filter application is !d && M; the shared lifting schema consumes M && !d. */
      normal = proof_as_application(
          proof_trans(proof_equation(normal),
                      proof_equation(proof_instantiate(boolean.commutative, neg->p, frame->mask))),
          boolean.And, frame->mask, neg->p);
      flazy_schema(filter_state.cnf);
      Theorem pair = theory_define(boolean.Pair, frame->mask, neg->p);
      Symbol q = get_thm(pair)->out;
      Theorem y = proof_app(Y, X, q);
      Theorem a = filter_substitute1(boolean.pair1, pair, pair, proof_app(X, frame->mask, neg->p));
      Theorem b = filter_substitute1(boolean.pair2, pair, pair, proof_app(Y, frame->mask, neg->p));
      pack.first = filter_substitute2(theory_node(lazy_first).definition, y, y, a);
      pack.second = filter_substitute2(theory_node(lazy_second).definition, y, y, b);
      pack.x = proof_app(X, X, q);
      pack.normal = normal;
      pack.w = filter_substitute2(lazy_pair_and, pack.first, pack.second, normal);
    }
    filter_state.mask = n;
    filter_state.projection = proof_app(X, X, n);
    filter_state.base = flazy_lift(filter_state.cnf, frame->base, pack);
    filter_drop(neg);
    ++lazy_units;
  } else
    ++lazy_conflicts;
  ++filter_state.context_depth;
  if (filter_state.context_depth > lazy_peak_depth)
    lazy_peak_depth = filter_state.context_depth;
  theory_require(lrat_state.round_id < SIZE_MAX, "nested filter round capacity");
  ++lrat_state.round_id;
  /* Units learned after this recipe was recorded must not affect its trace. */
  filter_state.global_cutoff = c->id;
  for (size_t i = 0; i < c->literals.n; ++i) {
    int64_t lit = -c->literals.v[i];
    Theorem fact = assumption;
    if (c->literals.v[i] != output) {
      fact = facts[i];
      if (output) {
        Filter *f = filter_literal(lit);
        fact = flazy_lift(f, fact, pack);
        filter_drop(f);
      }
    }
    filter_set_local(lrat_literal_key(lit), fact);
  }
  filter_drop(pack.negative);
  free(facts);
  lazy_enter_steps += record_proof_input_steps() - start - (lazy_schema_steps - schemas) -
                      (lazy_lift_steps - lifts);
  for (size_t i = 0; i < c->literals.n && !frame->contradiction; ++i) {
    size_t k = lrat_literal_key(-c->literals.v[i]);
    if (fknown(k ^ 1)) {
      Filter *p = filter_literal((int64_t)(k / 2 + 1)), *n = filter_literal(-(int64_t)(k / 2 + 1));
      frame->contradiction = filter_pair_refute(k & ~(size_t)1, filter_state.mask,
                                                filter_evaluate(p), filter_evaluate(n));
      filter_drop(p);
      filter_drop(n);
    }
  }
  return frame;
}

static Theorem flazy_exit(LazyFrame *frame) {
  uint64_t start = record_proof_input_steps();
  Theorem result = frame->contradiction;
  theory_require(result != 0, "deferred RUP contradiction");
  if (frame->output) {
    Theorem zero =
        filter_substitute1(frame->new_mask, proof_refl(X), proof_refl(frame->mask), result);
    Filter *pos = filter_literal(frame->output);
    result = filter_prepare_output_zero(pos, frame->mask, zero, frame->base);
    filter_drop(pos);
  }
  filter_context_restore(frame->undo);
  --filter_state.context_depth;
  lrat_state.round_id = frame->round;
  filter_state.mask = frame->mask;
  filter_state.projection = frame->projection;
  filter_state.base = frame->base;
  filter_state.global_cutoff = frame->cutoff;
  lazy_exit_steps += record_proof_input_steps() - start;
  return theory_scratch_return(frame->scratch, result);
}

void filter_lazy_discard(Clause *c) {
  Numbers hints = c->proof->deferred;
  c->proof->deferred = (Numbers){0};
  lazy_hint_count -= hints.n;
  for (size_t i = 0; i < hints.n; ++i) {
    Clause *used = lrat_clause_find(hints.v[i]);
    theory_require(used && used->proof && used->proof->pins, "deferred dependency pin");
    --used->proof->pins;
    if (!used->active)
      lrat_clause_release(used);
    /* A later hint in the same outer row may still need this dependency. */
    else if (lrat_state.options.lifetimes)
      filter_retire_clause(used, lrat_state.replay_row - 1);
  }
  free(hints.v);
}

void filter_lazy_global(Clause *c, int64_t output) {
  if (output) {
    ++lazy_units;
    ++lrat_state.unit_count;
  } else {
    ++lazy_conflicts;
    ++lrat_state.conflict_count;
  }
  filter_lazy_discard(c);
}

bool filter_lazy_defer(Reader *r, Clause *c, Numbers *hints) {
  if (!lrat_state.options.lazy || !lrat_state.goals_planned || c->literals.n < 2 ||
      c->proof_uses != 1 || !hints->n)
    return false;
  /* Syntax/activity validation remains at the declaration, even for hints
   * after the conflict. Logical deletion is never postponed. */
  for (size_t i = 0; i < hints->n; ++i) {
    Clause *used = lrat_clause_find(hints->v[i]);
    if (!used || !used->active || used == c)
      fail(r, "unknown, deleted, or self-referencing hint");
    theory_require(used->proof!=NULL, "deferred dependency has a proof payload");
    ++used->proof->pins;
  }
  c->proof->deferred = *hints;
  *hints = (Numbers){0};
  lazy_hint_count += c->proof->deferred.n;
  if (lazy_hint_count > lazy_peak_hints)
    lazy_peak_hints = lazy_hint_count;
  ++lazy_deferred;
  return true;
}

/* An explicit stack handles arbitrarily long chains of lonely clauses. */
static Theorem flazy_trace(Reader *r, Clause *c, Numbers hints, Theorem contradiction) {
  LazyFrame root = {.clause = c, .hints = hints, .contradiction = contradiction};
  LazyFrame *frame = &root;
  for (;;) {
    if (frame->at == frame->hints.n) {
      if (!frame->contradiction)
        fail(r, "RUP hints do not establish a contradiction");
      if (frame == &root)
        return frame->contradiction;
      Theorem result = flazy_exit(frame);
      LazyFrame *parent = frame->parent;
      if (frame->output) {
        filter_set_local(lrat_literal_key(frame->output), result);
        ++lrat_state.unit_count;
      } else {
        parent->contradiction = result;
        ++lrat_state.conflict_count;
      }
      filter_lazy_discard(frame->clause);
      free(frame);
      frame = parent;
      continue;
    }
    int64_t id = frame->hints.v[frame->at++];
    Clause *used = lrat_clause_find(id);
    if (id < 0)
      fail(r, "RAT unsupported");
    if (!used || used == frame->clause || (frame == &root && !used->active))
      fail(r, "unknown, deleted, or self-referencing hint");
    if (frame->contradiction)
      continue;
    int64_t unit = 0;
    bool sat = false, multiple = false;
    for (size_t j = 0; j < used->literals.n; ++j) {
      int64_t lit = used->literals.v[j];
      if (lit == INT64_MIN) {
        sat = true;
        break;
      }
      if (lit == 0)
        continue;
      if (fknown(lrat_literal_key(lit))) {
        sat = true;
        break;
      }
      if (!fknown(lrat_literal_key(-lit))) {
        if (unit && unit != lit)
          multiple = true;
        unit = lit;
      }
    }
    if (sat) {
      ++lrat_state.skipped_count;
      continue;
    }
    if (multiple)
      fail(r, "hint is neither unit nor conflicting");
    theory_require(used->proof!=NULL, "replay hint has a proof payload");
    if (!used->proof->filtered && used->proof->nodes) {
      Theorem direct = filter_input_use(used, unit);
      if (direct) {
        if (unit) {
          filter_set_local(lrat_literal_key(unit), direct);
          ++lrat_state.unit_count;
        } else {
          frame->contradiction = direct;
          ++lrat_state.conflict_count;
        }
        continue;
      }
    }
    if (used->proof->deferred.n) {
      frame = flazy_enter(frame, used, unit);
      continue;
    }
    theory_require(used->proof->filtered &&
                       (used->proof->filtered->zero || used->proof->filtered->sealed),
                   "filter input certificate");
    if (!unit) {
      theory_require(used->proof->filtered->zero, "prepared filter conflict exists");
      uint64_t start=record_proof_input_steps(),materialized=filter_materialization_steps;
      frame->contradiction = used->proof->filtered->sealed
                                 ? fprogram_close(used->proof->filtered->program, used->proof->filtered->zero)
                                 : filter_close_zero(used->proof->filtered->tree, used->proof->filtered->zero);
      if(used->native_input && used->proof_uses==1){++native_once_conflicts;
        native_once_materialized+=filter_materialization_steps-materialized;
        native_once_conflict_steps+=record_proof_input_steps()-start-(filter_materialization_steps-materialized);}
      ++lrat_state.conflict_count;
    } else {
      Orientation *o = filter_orientation(used->proof->filtered, unit);
      unsigned scope = proof_export_profile_scope(7);
      uint64_t start = record_proof_input_steps(), materialized = filter_materialization_steps;
      Theorem v = o->program ? fprogram_evaluate(o->program) : filter_evaluate(o->tree);
      filter_set_local(lrat_literal_key(unit),
                       filter_substitute1(o->law, filter_state.projection, v, v));
      uint64_t steps =
          record_proof_input_steps() - start - (filter_materialization_steps - materialized);
      theory_require((o->program ? o->program->constants || steps == o->program->leaves
                                 : o->tree->constants || steps == o->tree->leaves),
                     "filter width application count");
      if(used->native_input && used->proof_uses==1){++native_once_units;native_once_unit_steps+=steps;
        native_once_materialized+=filter_materialization_steps-materialized;}
      filter_hot_steps += steps;
      ++filter_hot_uses;
      ++lrat_state.unit_count;
      proof_export_profile_scope(scope);
    }
  }
}

static void flazy_end(void) {
  theory_require(!filter_state.context_depth && !filter_state.undo_size, "closed lazy contexts");
  if (lrat_state.options.profile)
    fprintf(stderr,
            "Filter lazy deferred %llu; unit %llu; conflict %llu; schemas %llu; "
            "lifting %llu; enter %llu; exit %llu; peak hints %zu; peak depth %zu\n",
            (unsigned long long)lazy_deferred, (unsigned long long)lazy_units,
            (unsigned long long)lazy_conflicts, (unsigned long long)lazy_schema_steps,
            (unsigned long long)lazy_lift_steps, (unsigned long long)lazy_enter_steps,
            (unsigned long long)lazy_exit_steps, lazy_peak_hints, lazy_peak_depth);
  theory_release(lazy_pair_and);
  lazy_pair_and = 0;
  lazy_first = lazy_second = 0;
  free(filter_undo);
  filter_undo = NULL;
  filter_undo_capacity = 0;
  lazy_deferred = lazy_units = lazy_conflicts = lazy_lift_steps = 0;
  lazy_enter_steps = lazy_exit_steps = lazy_schema_steps = 0;
  lazy_hint_count = lazy_peak_hints = lazy_peak_depth = 0;
  filter_state.global_cutoff = 0;
}

void filter_rup(Reader *r, Clause *c, Numbers hints) {
  if (filter_global_rup(r, c, hints))
    return;
  uint64_t replay_start = record_proof_input_steps(),
           orientation_start = filter_state.orientation_steps, hot_start = filter_hot_steps;
  ScratchMark mark = theory_scratch_mark();
  ++lrat_state.round_id;
  filter_state.global_cutoff = c->id;
  uint64_t tree_begin = record_proof_input_steps();
  if (!filter_state.cnf)
    filter_state.cnf = filter_lift(lrat_state.cnf);
  c->proof->filtered = filter_candidate(c);
  uint64_t tree_steps = record_proof_input_steps() - tree_begin;
  filter_state.mask = c->proof->filtered->tree->s;
  filter_state.projection = proof_app(X, X, filter_state.mask);
  filter_state.base = 0;
  uint64_t as = record_proof_input_steps();
  uint64_t split_calls = filter_state.split_calls, split_bool = filter_state.split_boolean,
           split_finish = filter_state.split_finish;
  BooleanProverStats bs = boolean_prover_stats();
  Filter *root_tree = c->proof->filtered->tree;
  uint64_t root_steps = 0;
  if (c->proof->filtered->small) {
    filter_state.base = filter_small_assumptions(c->proof->filtered->small);
  } else if (root_tree->left) {
    /* The root's split laws already have exactly the current-mask shape.
     * Re-instantiating them through root idempotence produces the same facts. */
    Theorem left = filter_split(root_tree, 0), right = filter_split(root_tree, 1);
    filter_assumptions(root_tree->left, left);
    filter_assumptions(root_tree->right, right);
  } else {
    Theorem root = filter_idempotent(root_tree);
    root_steps = record_proof_input_steps() - as;
    filter_assumptions(root_tree, root);
  }
  uint64_t assumption_steps = record_proof_input_steps() - as;
  filter_assumption_steps += assumption_steps;
  if (lrat_state.options.clause_profile) {
    BooleanProverStats be = boolean_prover_stats();
    fprintf(
        stderr,
        "Filter setup id=%llu width=%zu tree=%llu root=%llu split_calls=%llu split_boolean=%llu "
        "split_finish=%llu edges=%llu assumptions=%llu bool_builds=%llu bool_hits=%llu "
        "bool_work=%llu\n",
        (unsigned long long)c->id, c->literals.n, (unsigned long long)tree_steps,
        (unsigned long long)root_steps,
        (unsigned long long)(filter_state.split_calls - split_calls),
        (unsigned long long)(filter_state.split_boolean - split_bool),
        (unsigned long long)(filter_state.split_finish - split_finish),
        (unsigned long long)(assumption_steps - root_steps -
                             (filter_state.split_boolean - split_bool) -
                             (filter_state.split_finish - split_finish)),
        (unsigned long long)assumption_steps, (unsigned long long)(be.builds - bs.builds),
        (unsigned long long)(be.cache_hits - bs.cache_hits),
        (unsigned long long)(be.work - bs.work));
  }
  Theorem contradiction = filter_state.contradiction
                              ? filter_close_zero(filter_state.cnf, filter_state.contradiction)
                              : 0;
  /* Opposing global facts are handled when registered. Any new opposition
   * here must involve a clause assumption: scan the clause, not all variables. */
  for (size_t i = 0; i < c->literals.n && !contradiction; ++i) {
    size_t k = lrat_literal_key(c->literals.v[i]) & ~(size_t)1;
    if (fknown(k) && fknown(k + 1)) {
      Filter *p = filter_literal((int64_t)(k / 2 + 1)), *n = filter_literal(-(int64_t)(k / 2 + 1));
      contradiction =
          filter_pair_refute(k, filter_state.mask, filter_evaluate(p), filter_evaluate(n));
      filter_drop(p);
      filter_drop(n);
    }
  }
  contradiction = flazy_trace(r, c, hints, contradiction);
  if (!contradiction)
    fail(r, "RUP hints do not establish a contradiction");
  c->proof->filtered->zero = theory_retain(contradiction);
  fregister(c);
  if (!c->literals.n) {
    theory_release(filter_state.contradiction);
    filter_state.contradiction = theory_retain(contradiction);
  }
  fseal_clause(c);
  uint64_t orientations = filter_state.orientation_steps - orientation_start,
           hot = filter_hot_steps - hot_start;
  uint64_t total = record_proof_input_steps() - replay_start;
  theory_require(total >= tree_steps + assumption_steps + orientations + hot,
                 "filter phase accounting");
  filter_replay_tree += tree_steps;
  filter_replay_orientation += orientations;
  filter_replay_hot += hot;
  filter_replay_other += total - tree_steps - assumption_steps - orientations - hot;
  theory_scratch_reset(mark);
}

Theorem filter_finish(void) {
  theory_require(filter_state.contradiction, "filter final contradiction");
  Symbol pair = term(boolean.Pair, X, Y);
  Theorem bp =
      filter_substitute2(proof_app(lrat_state.cnf, boolean.P0, boolean.P1),
                         proof_app(boolean.P0, pair, boolean.True),
                         proof_app(boolean.P1, pair, boolean.True), proof_refl(lrat_state.cnf));
  Theorem identity = proof_instantiate(boolean.identity, lrat_state.cnf, Y);
  Theorem v =
      filter_substitute2(filter_state.cnf->form, bp, proof_app(Y, pair, boolean.True), identity);
  Theorem z = filter_substitute1(filter_state.contradiction, proof_app(X, pair, boolean.True),
                                 proof_app(Y, pair, boolean.True),
                                 proof_app(boolean.False, pair, boolean.True));
  return filter_substitute2(v, proof_refl(pair), proof_refl(boolean.True), z);
}

void filter_begin(void) {
  filter_algebra_begin();
  filter_state.globals = alloc(2 * lrat_state.nvars, sizeof(*filter_state.globals));
  filter_input_begin();
  filter_state.global_ids = alloc(2 * lrat_state.nvars, sizeof(*filter_state.global_ids));
}

void filter_note_input(Clause *c) {
  if (c->literals.n == 1 && !lrat_constant_literal(c->literals.v[0]))
    filter_state.global_ids[lrat_literal_key(c->literals.v[0])] = c->id;
}

bool filter_has_contradiction(void) {
  return filter_state.contradiction != 0;
}

void filter_release_clause(Clause *c) {
  filter_lazy_discard(c);
  filter_clause_free(c->proof->filtered);
  c->proof->filtered = NULL;
  theory_release(c->proof->input_law);
  c->proof->input_law = 0;
}

void filter_end(void) {
  if(lrat_state.options.profile)fprintf(stderr,"Filter native once: units %llu / %llu calls; conflicts %llu / %llu calls; global materialization %llu calls\n",
      (unsigned long long)native_once_units,(unsigned long long)native_once_unit_steps,
      (unsigned long long)native_once_conflicts,(unsigned long long)native_once_conflict_steps,
      (unsigned long long)native_once_materialized);
  native_once_units=native_once_unit_steps=native_once_conflicts=native_once_conflict_steps=native_once_materialized=0;
  filter_input_end();
  flazy_end();
  fprogram_end();
  filter_small_end();
  if (lrat_state.options.profile)
    fprintf(stderr,
            "Filter applications %llu: %llu kernel steps; orientation preparation %llu; "
            "assumptions %llu\n",
            (unsigned long long)filter_hot_uses, (unsigned long long)filter_hot_steps,
            (unsigned long long)filter_state.orientation_steps,
            (unsigned long long)filter_assumption_steps);
  if (lrat_state.options.profile)
    fprintf(stderr,
            "Filter replay tree %llu; assumptions %llu; orientations %llu; propagation %llu; other "
            "%llu\n",
            (unsigned long long)filter_replay_tree, (unsigned long long)filter_assumption_steps,
            (unsigned long long)filter_replay_orientation, (unsigned long long)filter_replay_hot,
            (unsigned long long)filter_replay_other);
  filter_replay_tree = filter_replay_orientation = filter_replay_hot = filter_replay_other = 0;
  filter_hot_steps = filter_hot_uses = filter_state.orientation_steps = filter_assumption_steps =
      filter_materialization_steps = 0;

  for (size_t i = 0; i < 2 * lrat_state.nvars; ++i)
    filter_clause_free(filter_state.globals[i]);
  free(filter_state.globals);
  free(filter_state.global_ids);
  theory_release(filter_state.contradiction);
  filter_algebra_end();
  filter_state = (FilterSession){0};
}
