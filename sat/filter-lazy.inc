/* Single-use learned clauses are RUP recipes rather than reusable filter
 * trees. Hint validity is checked at their original position; physical pins
 * preserve dependencies across later LRAT deletions. */
static Symbol lazy_first, lazy_second;
static Theorem lazy_pair_and;
static uint64_t lazy_deferred, lazy_units, lazy_conflicts, lazy_lift_steps,
                lazy_enter_steps, lazy_exit_steps, lazy_schema_steps;
static size_t lazy_hint_count, lazy_peak_hints, lazy_peak_depth;

static void flazy_schema(Filter *f) {
  if (f->lazy_law) return;
  uint64_t start = record_proof_input_steps();
  ScratchMark mark = theory_scratch_mark();
  if (!lazy_pair_and) {
    lazy_first = unary(boolean.P0, Y); lazy_second = unary(boolean.P1, Y);
    lazy_pair_and = theory_retain(theory_define(boolean.And, lazy_first, lazy_second));
  }
  Symbol w = get_thm(lazy_pair_and)->out;
  f->lazy_u = theory_retain(theory_define(f->s, X, lazy_first));
  f->lazy_v = theory_retain(theory_define(boolean.And, get_thm(f->lazy_u)->out, lazy_second));
  Theorem uf = fs1(f->form, f_unary_at(f, lazy_first), proof_app(Y, X, lazy_first), f->lazy_u);
  Theorem expanded = proof_congruence(boolean.And, proof_equation(uf), proof_refl(lazy_second));
  Theorem assoc = proof_equation(proof_instantiate3(boolean.associative, f->p, lazy_first, lazy_second));
  Theorem normal = proof_as_application(proof_trans(expanded, assoc), boolean.And, f->p, w);
  f->lazy_law = theory_retain(fs2(f->form, f_unary_at(f, w), proof_app(Y, X, w), normal));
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

typedef struct { Theorem x, first, second, w, normal; } LazyPack;
static Theorem flazy_lift(Filter *f, Theorem old, LazyPack p) {
  flazy_schema(f);
  uint64_t start = record_proof_input_steps();
  Theorem u = fs2(f->lazy_u, p.x, p.first, old);
  Theorem v = fs2(f->lazy_v, u, p.second, p.normal);
  Theorem result = fs1(f->lazy_law, p.x, p.w, v);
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
      Filter *f = fliteral(-c->literals.v[i]);
      facts[i] = fevaluate(f); fdrop(f);
    }
  LazyFrame *frame = alloc(1, sizeof(*frame));
  *frame = (LazyFrame){.parent=parent, .clause=c, .hints=c->deferred,
      .undo=filter_undo_size, .round=round_id, .mask=filter_mask,
      .projection=filter_projection, .base=filter_base, .cutoff=filter_global_cutoff,
      .output=output, .scratch=theory_scratch_mark()};
  uint64_t start = record_proof_input_steps(), schemas = lazy_schema_steps,
           lifts = lazy_lift_steps;
  LazyPack pack = {0};
  Theorem assumption = 0;
  if (output) {
    Filter *neg = fliteral(-output);
    frame->new_mask = theory_define(neg->s, X, frame->mask);
    Symbol n = get_thm(frame->new_mask)->out;
    assumption = fs1(fcached_idempotent(neg), frame->projection, frame->new_mask, frame->new_mask);
    Theorem normal = fs1(neg->form, f_unary_at(neg, frame->mask),
                        proof_app(Y, X, frame->mask), frame->new_mask);
    /* Filter application is !d && M; the shared lifting schema consumes M && !d. */
    normal = proof_as_application(proof_trans(proof_equation(normal),
        proof_equation(proof_instantiate(boolean.commutative, neg->p, frame->mask))),
        boolean.And, frame->mask, neg->p);
    flazy_schema(filter_cnf);
    Theorem pair = theory_define(boolean.Pair, frame->mask, neg->p);
    Symbol q = get_thm(pair)->out;
    Theorem y = proof_app(Y, X, q);
    Theorem a = fs1(boolean.pair1, pair, pair, proof_app(X, frame->mask, neg->p));
    Theorem b = fs1(boolean.pair2, pair, pair, proof_app(Y, frame->mask, neg->p));
    pack.first = fs2(theory_node(lazy_first).definition, y, y, a);
    pack.second = fs2(theory_node(lazy_second).definition, y, y, b);
    pack.x = proof_app(X, X, q); pack.normal = normal;
    pack.w = fs2(lazy_pair_and, pack.first, pack.second, normal);
    filter_mask = n;
    filter_projection = proof_app(X, X, n);
    filter_base = flazy_lift(filter_cnf, frame->base, pack);
    fdrop(neg);
    ++lazy_units;
  } else ++lazy_conflicts;
  ++filter_context_depth;
  if (filter_context_depth > lazy_peak_depth) lazy_peak_depth = filter_context_depth;
  theory_require(round_id < SIZE_MAX, "nested filter round capacity");
  ++round_id;
  /* Units learned after this recipe was recorded must not affect its trace. */
  filter_global_cutoff = c->id;
  for (size_t i = 0; i < c->literals.n; ++i) {
    int64_t lit = -c->literals.v[i];
    Theorem fact = assumption;
    if (c->literals.v[i] != output) {
      fact = facts[i];
      if (output) {
        Filter *f = fliteral(lit); fact = flazy_lift(f, fact, pack); fdrop(f);
      }
    }
    fset_local(key(lit), fact);
  }
  free(facts);
  lazy_enter_steps += record_proof_input_steps() - start -
                      (lazy_schema_steps - schemas) - (lazy_lift_steps - lifts);
  for (size_t i = 0; i < c->literals.n && !frame->contradiction; ++i) {
    size_t k = key(-c->literals.v[i]);
    if (fknown(k ^ 1)) {
      Filter *p = fliteral((int64_t)(k / 2 + 1)), *n = fliteral(-(int64_t)(k / 2 + 1));
      frame->contradiction = fpair_refute(k & ~(size_t)1, filter_mask, fevaluate(p), fevaluate(n));
      fdrop(p); fdrop(n);
    }
  }
  return frame;
}
static Theorem flazy_exit(LazyFrame *frame) {
  uint64_t start = record_proof_input_steps();
  Theorem result = frame->contradiction;
  theory_require(result != 0, "deferred RUP contradiction");
  if (frame->output) {
    Theorem zero = fs1(frame->new_mask, proof_refl(X), proof_refl(frame->mask), result);
    Filter *pos = fliteral(frame->output);
    result = fprepare_output_zero(pos, frame->mask, zero, frame->base);
    fdrop(pos);
  }
  fcontext_restore(frame->undo);
  --filter_context_depth;
  round_id = frame->round; filter_mask = frame->mask;
  filter_projection = frame->projection; filter_base = frame->base;
  filter_global_cutoff = frame->cutoff;
  lazy_exit_steps += record_proof_input_steps() - start;
  return theory_scratch_return(frame->scratch, result);
}
static void flazy_discard(Clause *c) {
  Numbers hints = c->deferred;
  c->deferred = (Numbers){0};
  lazy_hint_count -= hints.n;
  for (size_t i = 0; i < hints.n; ++i) {
    Clause *used = lookup(hints.v[i]);
    theory_require(used && used->pins, "deferred dependency pin");
    --used->pins;
    if (!used->active) release_clause(used);
    /* A later hint in the same outer row may still need this dependency. */
    else if (filter_lifetimes) fretire_clause(used, replay_row - 1);
  }
  free(hints.v);
}
static void flazy_global(Clause *c,int64_t output) {
  if(output) { ++lazy_units; ++unit_count; }
  else { ++lazy_conflicts; ++conflict_count; }
  flazy_discard(c);
}
static bool flazy_defer(Reader *r, Clause *c, Numbers *hints) {
  if (!filter_lazy || !goals_planned || c->literals.n < 2 ||
      c->proof_uses != 1 || !hints->n) return false;
  /* Syntax/activity validation remains at the declaration, even for hints
   * after the conflict. Logical deletion is never postponed. */
  for (size_t i = 0; i < hints->n; ++i) {
    Clause *used = lookup(hints->v[i]);
    if (!used || !used->active || used == c)
      fail(r, "unknown, deleted, or self-referencing hint");
    ++used->pins;
  }
  c->deferred = *hints; *hints = (Numbers){0};
  lazy_hint_count += c->deferred.n;
  if (lazy_hint_count > lazy_peak_hints) lazy_peak_hints = lazy_hint_count;
  ++lazy_deferred;
  return true;
}
/* An explicit stack handles arbitrarily long chains of lonely clauses. */
static Theorem flazy_trace(Reader *r, Clause *c, Numbers hints, Theorem contradiction) {
  LazyFrame root = {.clause=c, .hints=hints, .contradiction=contradiction};
  LazyFrame *frame = &root;
  for (;;) {
    if (frame->at == frame->hints.n) {
      if (!frame->contradiction) fail(r, "RUP hints do not establish a contradiction");
      if (frame == &root) return frame->contradiction;
      Theorem result = flazy_exit(frame);
      LazyFrame *parent = frame->parent;
      if (frame->output) {
        fset_local(key(frame->output), result); ++unit_count;
      } else { parent->contradiction = result; ++conflict_count; }
      flazy_discard(frame->clause);
      free(frame); frame = parent;
      continue;
    }
    int64_t id = frame->hints.v[frame->at++];
    Clause *used = lookup(id);
    if (id < 0) fail(r, "RAT unsupported");
    if (!used || used == frame->clause || (frame == &root && !used->active))
      fail(r, "unknown, deleted, or self-referencing hint");
    if (frame->contradiction) continue;
    int64_t unit = 0;
    bool sat = false, multiple = false;
    for (size_t j = 0; j < used->literals.n; ++j) {
      int64_t lit = used->literals.v[j];
      if (lit == INT64_MIN) { sat = true; break; }
      if (lit == 0) continue;
      if (fknown(key(lit))) { sat = true; break; }
      if (!fknown(key(-lit))) {
        if (unit && unit != lit) multiple = true;
        unit = lit;
      }
    }
    if (sat) { ++skipped_count; continue; }
    if (multiple) fail(r, "hint is neither unit nor conflicting");
    if (!used->filtered && used->nodes) {
      Theorem direct=finput_use(used,unit);
      if(direct) {
        if(unit) { fset_local(key(unit),direct); ++unit_count; }
        else { frame->contradiction=direct; ++conflict_count; }
        continue;
      }
    }
    if (used->deferred.n) {
      frame = flazy_enter(frame, used, unit);
      continue;
    }
    theory_require(used->filtered && (used->filtered->zero || used->filtered->sealed), "filter input certificate");
    if (!unit) {
      theory_require(used->filtered->zero, "prepared filter conflict exists");
      frame->contradiction = used->filtered->sealed
          ? fprogram_close(used->filtered->program, used->filtered->zero)
          : fclose_zero(used->filtered->tree, used->filtered->zero);
      ++conflict_count;
    } else {
      Orientation *o = forientation(used->filtered, unit);
      unsigned scope = proof_export_profile_scope(7);
      uint64_t start = record_proof_input_steps(), materialized = filter_materialization_steps;
      Theorem v = o->program ? fprogram_evaluate(o->program) : fevaluate(o->tree);
      fset_local(key(unit), fs1(o->law, filter_projection, v, v));
      uint64_t steps = record_proof_input_steps() - start - (filter_materialization_steps - materialized);
      theory_require((o->program ? o->program->constants || steps == o->program->leaves
                                 : o->tree->constants || steps == o->tree->leaves), "filter width application count");
      filter_hot_steps += steps;
      ++filter_hot_uses; ++unit_count;
      proof_export_profile_scope(scope);
    }
  }
}
static void flazy_end(void) {
  theory_require(!filter_context_depth && !filter_undo_size, "closed lazy contexts");
  if (getenv("MICROMATH_FILTER_PROFILE"))
    fprintf(stderr, "Filter lazy deferred %llu; unit %llu; conflict %llu; schemas %llu; "
            "lifting %llu; enter %llu; exit %llu; peak hints %zu; peak depth %zu\n",
            (unsigned long long)lazy_deferred, (unsigned long long)lazy_units,
            (unsigned long long)lazy_conflicts, (unsigned long long)lazy_schema_steps,
            (unsigned long long)lazy_lift_steps, (unsigned long long)lazy_enter_steps,
            (unsigned long long)lazy_exit_steps, lazy_peak_hints, lazy_peak_depth);
  theory_release(lazy_pair_and); lazy_pair_and=0; lazy_first=lazy_second=0;
  free(filter_undo); filter_undo=NULL; filter_undo_capacity=0;
  lazy_deferred=lazy_units=lazy_conflicts=lazy_lift_steps=0;
  lazy_enter_steps=lazy_exit_steps=lazy_schema_steps=0;
  lazy_hint_count=lazy_peak_hints=lazy_peak_depth=0; filter_global_cutoff=0;
}
