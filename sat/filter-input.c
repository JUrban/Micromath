#define _POSIX_C_SOURCE 200809L
#include "filter-internal.h"

static Theorem *filter_global_laws;

/* Scalar global facts do not require filter objects. Conversion is cached
 * only when an actual filter-context proof requests a global fact. */
static uint64_t input_converted;
static uint64_t input_removed;
static uint64_t input_direct;
static uint64_t global_direct;
static uint64_t input_prepare_steps;
static uint64_t global_recipes;

static Theorem foperator(Filter *f) {
  if (f->signed_form)
    return f->signed_form;
  bool negative = f->literal && (f->literal_index & 1);
  Symbol p = negative ? filter_state.literals[f->literal_index ^ 1]->p : f->p;
  if (negative) {
    Theorem op = proof_app(signed_filter(true), Y, p);
    if (get_thm(op)->out != f->s) {
      Theorem swapped =
          proof_trans(filter_form_equation(f, false),
                      proof_equation(proof_instantiate(boolean.commutative, f->p, Y)));
      op = proof_as_application(
          proof_trans(swapped, proof_symm(proof_expand(signed_filter(true), Y, p))),
          signed_filter(true), Y, p);
    }
    f->signed_form = theory_retain(op);
  } else {
    Theorem swap = proof_equation(proof_instantiate(boolean.commutative, p, Y));
    f->signed_form = theory_retain(
        proof_as_application(proof_trans(filter_form_equation(f, false), swap), boolean.And, Y, p));
  }
  theory_require(get_thm(f->signed_form)->out == f->s, "signed filter operator view");
  return f->signed_form;
}

static Theorem fto_signed(Filter *f, Symbol mask, Theorem fact) {
  if (f->plain) {
    Filter *p = filter_state.literals[f->literal_index & ~(size_t)1]->plain;
    return filter_substitute1(filter_signed_identity(f), fact, filter_unary_at(p, mask), fact);
  }
  Filter *p =
      (f->literal && (f->literal_index & 1)) ? filter_state.literals[f->literal_index ^ 1] : f;
  return filter_substitute1(foperator(f), proof_app(Y, X, mask), filter_unary_at(p, mask), fact);
}

static Theorem ffrom_signed(Filter *f, Symbol mask, Theorem fact) {
  if (f->plain) {
    Filter *p = filter_state.literals[f->literal_index & ~(size_t)1]->plain;
    if (!f->embedded) {
      Theorem d = theory_define(f->plain->s, X, filter_state.cnf->s);
      Theorem form =
          filter_substitute1(f->plain->form, filter_unary_at(f->plain, filter_state.cnf->s),
                             filter_argument(filter_state.cnf, true), d);
      Theorem e = proof_trans(proof_equation(form),
                              proof_congruence(boolean.And, proof_refl(f->plain->p),
                                               filter_form_equation(filter_state.cnf, false)));
      Symbol atoms[] = {filter_state.cnf->p, f->plain->p, Y};
      e = proof_trans(filter_form_equation(f, false),
                      proof_trans(boolean_equation(filter_and(f->p, Y), get_thm(e)->f, 3, atoms),
                                  proof_symm(e)));
      f->embedded = theory_retain(proof_as_application(e, f->plain->s, X, filter_state.cnf->s));
    }
    /* This bridge is only requested at the global CNF mask. */
    theory_require(mask == filter_state.cnf->s, "global embedded bridge mask");
    Theorem op;
    if (f->literal_index & 1) {
      Theorem e =
          proof_trans(filter_form_equation(f->plain, false),
                      proof_equation(proof_instantiate(boolean.commutative, f->plain->p, Y)));
      e = proof_trans(e, proof_symm(proof_expand(signed_filter(true), Y, p->p)));
      op = proof_as_application(e, signed_filter(true), Y, p->p);
    } else
      op = foperator(f->plain);
    Theorem plain = filter_substitute2(op, proof_app(Y, X, mask), filter_unary_at(p, mask), fact);
    return filter_substitute2(f->embedded, filter_argument(filter_state.cnf, false),
                              filter_cnf_fixed(filter_state.cnf), plain);
  }
  Filter *p =
      (f->literal && (f->literal_index & 1)) ? filter_state.literals[f->literal_index ^ 1] : f;
  return filter_substitute2(foperator(f), proof_app(Y, X, mask), filter_unary_at(p, mask), fact);
}

static Theorem flift_global(int64_t lit, Theorem fact) {
  if (!filter_state.cnf)
    filter_state.cnf = filter_lift(lrat_state.cnf);
  Filter *f = filter_literal(lit);
  Theorem cp = proof_app(lrat_state.cnf, boolean.P0, boolean.P1);
  Theorem vp = proof_app(lrat_atom(lit), boolean.P0, boolean.P1);
  Theorem lifted = filter_substitute1(fact, cp, vp, cp);
  Theorem weak = signed_weaken(lifted, filter_state.cnf->form);
  Theorem result = ffrom_signed(f, filter_state.cnf->s, weak);
  filter_drop(f);
  return result;
}

Theorem filter_global_law(size_t k) {
  if (filter_global_laws[k])
    return filter_global_laws[k];
  int64_t lit = (int64_t)(k / 2 + 1) * (k & 1 ? -1 : 1);
  if (lrat_state.global[k ^ 1])
    filter_global_laws[k] = theory_retain(flift_global(lit, lrat_state.global[k ^ 1]));
  else {
    theory_require(filter_state.globals[k] != NULL, "known global filter fact");
    filter_global_laws[k] = theory_retain(filter_orientation(filter_state.globals[k], lit)->law);
  }
  return filter_global_laws[k];
}

Theorem filter_global_signed(size_t k) {
  if (lrat_state.global[k ^ 1])
    return lrat_state.global[k ^ 1];
  int64_t lit = (int64_t)(k / 2 + 1) * (k & 1 ? -1 : 1);
  Filter *f = filter_literal(lit);
  Theorem fact = fto_signed(f, filter_state.cnf->s, filter_global_law(k));
  Symbol pair = term(boolean.Pair, X, Y);
  Theorem a = proof_app(boolean.P0, pair, boolean.True),
          b = proof_app(boolean.P1, pair, boolean.True);
  /* Match filter_lift's normalized application, including a CNF/atom already
   * known to be constant. A fresh definition would give a different function
   * symbol from the one in the filter's form theorem. */
  Theorem cp = filter_substitute2(proof_app(lrat_state.cnf, boolean.P0, boolean.P1), a, b,
                                  proof_refl(lrat_state.cnf));
  Theorem vp = filter_substitute2(proof_app(lrat_atom(lit), boolean.P0, boolean.P1), a, b,
                                  proof_refl(lrat_atom(lit)));
  Theorem cf = filter_substitute2(filter_state.cnf->form, cp, proof_app(Y, pair, boolean.True),
                                  proof_instantiate(boolean.identity, lrat_state.cnf, Y));
  lrat_state.global[k ^ 1] = theory_retain(filter_substitute1(fact, cf, vp, cf));
  filter_drop(f);
  return lrat_state.global[k ^ 1];
}

/* Direct global UP on an original clause. The fixed global cutoff prevents
 * later learned units from changing a deferred recipe's historical trace. */
static Theorem finput_propagate(Clause *c, int64_t output) {
  size_t saved_round = lrat_state.round_id, undo = filter_state.undo_size;
  Symbol saved_environment = lrat_state.environment;
  Theorem saved_app = lrat_state.environment_app;
  ++filter_state.context_depth;
  ++lrat_state.round_id;
  lrat_state.environment = lrat_state.cnf;
  lrat_state.environment_app = 0;
  for (size_t i = 0; i < c->literals.n; ++i) {
    int64_t lit = c->literals.v[i];
    if (!lrat_constant_literal(lit) && lit != output) {
      theory_require(filter_global_known(lrat_literal_key(-lit)), "global input reduction premise");
      filter_set_local(lrat_literal_key(lit), filter_global_signed(lrat_literal_key(-lit)));
    }
  }
  Theorem result = lrat_signed_propagate(c, output);
  filter_context_restore(undo);
  --filter_state.context_depth;
  lrat_state.round_id = saved_round;
  lrat_state.environment = saved_environment;
  lrat_state.environment_app = saved_app;
  return result;
}

static void *finput_grow(void *data, size_t *capacity, size_t element_size) {
  size_t next = *capacity ? 2 * *capacity : 8;
  theory_require(next > *capacity && next <= SIZE_MAX / element_size, "global replay capacity");
  void *more = realloc(data, next * element_size);
  theory_require(more != NULL, "global replay allocation");
  *capacity = next;
  return more;
}

typedef struct {
  Clause *clause;
  int64_t output;
} GlobalStep;

typedef struct {
  Clause *clause;
  Numbers hints;
  size_t at;
  int64_t goal;
} GlobalFrame;

bool filter_global_rup(Reader *r, Clause *c, Numbers hints) {
  filter_state.global_cutoff = c->id;
  if (!lrat_state.cnf_false && c->literals.n > 1)
    return false;
  /* Trace activity is checked now, including redundant trailing hints. Saved
   * recipe references were checked at declaration and are physically pinned. */
  for (size_t i = 0; i < hints.n; ++i) {
    Clause *u = lrat_clause_find(hints.v[i]);
    if (!u || !u->active || u == c)
      fail(r, "unknown, deleted, or self-referencing hint");
  }
  if (lrat_state.cnf_false)
    return true;
  int64_t target = c->literals.n ? c->literals.v[0] : 0;
  bool already = target && filter_global_known(lrat_literal_key(target));
  size_t saved_round = lrat_state.round_id, undo = filter_state.undo_size;
  ++filter_state.context_depth;
  ++lrat_state.round_id;
  GlobalStep *steps = NULL;
  size_t count = 0, capacity = 0;
  GlobalFrame *frames = alloc(1, sizeof(*frames));
  size_t depth = 1, frame_capacity = 1;
  GlobalStep *recipes = NULL;
  size_t recipe_count = 0, recipe_capacity = 0;
  frames[0] = (GlobalFrame){c, hints, 0, target};
  bool done = already, possible = true;
  while (depth && !done && possible) {
    GlobalFrame *frame = frames + depth - 1;
    if (frame->at == frame->hints.n) {
      possible = false;
      break;
    }
    Clause *u = lrat_clause_find(frame->hints.v[frame->at++]);
    theory_require(u && u != frame->clause, "saved global RUP reference");
    bool satisfied = false, multiple = false;
    int64_t out = 0;
    for (size_t j = 0; j < u->literals.n; ++j) {
      int64_t lit = u->literals.v[j];
      if (lit == INT64_MIN ||
          (lit && (lrat_state.epoch[lrat_literal_key(-lit)] == lrat_state.round_id ||
                   filter_global_known(lrat_literal_key(lit))))) {
        satisfied = true;
        break;
      }
      if (lit && lrat_state.epoch[lrat_literal_key(lit)] != lrat_state.round_id &&
          !filter_global_known(lrat_literal_key(-lit))) {
        multiple |= out && out != lit;
        out = lit;
      }
    }
    if (satisfied)
      continue;
    if (multiple || !u->proof) {
      possible = false;
      continue;
    }
    if (u->proof->deferred.n) {
      if (depth == frame_capacity)
        frames = finput_grow(frames, &frame_capacity, sizeof(*frames));
      if (recipe_count == recipe_capacity)
        recipes = finput_grow(recipes, &recipe_capacity, sizeof(*recipes));
      recipes[recipe_count++] = (GlobalStep){u, out};
      frames[depth++] = (GlobalFrame){u, u->proof->deferred, 0, out};
      continue;
    }
    if (!u->proof->nodes || (!u->proof->absorption && !u->proof->truth)) {
      possible = false;
      continue;
    }
    if (count == capacity)
      steps = finput_grow(steps, &capacity, sizeof(*steps));
    steps[count++] = (GlobalStep){u, out};
    if (out)
      filter_set_local(lrat_literal_key(-out), 0);
    done = !out || out == target;
    while (!done && depth > 1 && out == frames[depth - 1].goal)
      --depth;
  }
  free(frames);
  filter_context_restore(undo);
  --filter_state.context_depth;
  lrat_state.round_id = saved_round;
  if (!possible || !done) {
    free(steps);
    free(recipes);
    return false;
  }
  ScratchMark mark = theory_scratch_mark();
  Symbol saved_environment = lrat_state.environment;
  Theorem saved_app = lrat_state.environment_app;
  ++filter_state.context_depth;
  ++lrat_state.round_id;
  lrat_state.environment = lrat_state.cnf;
  lrat_state.environment_app = 0;
  Theorem result = already ? filter_global_signed(lrat_literal_key(target)) : 0;
  bool conflict = false;
  for (size_t i = 0; i < count; ++i) {
    Clause *u = steps[i].clause;
    int64_t out = steps[i].output;
    for (size_t j = 0; j < u->literals.n; ++j) {
      int64_t lit = u->literals.v[j];
      if (lit && lit != out && lrat_state.epoch[lrat_literal_key(lit)] != lrat_state.round_id)
        filter_set_local(lrat_literal_key(lit), filter_global_signed(lrat_literal_key(-lit)));
    }
    Theorem fact = lrat_signed_propagate(u, out);
    if (!out) {
      result = fact;
      conflict = true;
      ++lrat_state.conflict_count;
    } else {
      filter_set_local(lrat_literal_key(-out), fact);
      ++lrat_state.unit_count;
      if (out == target)
        result = fact;
    }
  }
  theory_require(result != 0, "direct global RUP result");
  filter_context_restore(undo);
  --filter_state.context_depth;
  lrat_state.round_id = saved_round;
  lrat_state.environment = saved_environment;
  lrat_state.environment_app = saved_app;
  if (conflict) {
    theory_release(lrat_state.cnf_false);
    lrat_state.cnf_false = theory_retain(result);
  } else {
    if (!c->proof->nodes)
      lrat_signed_build(c, c->literals, 0);
    c->proof->absorption = theory_retain(result);
    size_t k = lrat_literal_key(target);
    if (!lrat_state.global[k ^ 1]) {
      lrat_state.global[k ^ 1] = theory_retain(result);
      filter_state.global_ids[k] = c->id;
    }
    if (filter_global_known(k ^ 1))
      (void)filter_global_signed(k ^ 1);
    lrat_signed_learn(c);
  }
  /* Drop inner recipes first, so deletion cleanup also avoids C recursion. */
  global_recipes += recipe_count;
  while (recipe_count) {
    GlobalStep step = recipes[--recipe_count];
    filter_lazy_global(step.clause, step.output);
  }
  free(steps);
  free(recipes);
  ++global_direct;
  theory_scratch_reset(mark);
  return true;
}

/* Application-form conversion: pack the remaining negative literals once,
 * then carry that mask through the original signed source tree. Each internal
 * node uses a fixed local join; no expanded De Morgan equality tree is built. */
static Theorem finput_false(Clause *c, size_t at, Theorem mask) {
  Node *n = c->proof->nodes + at;
  if (n->left == SIZE_MAX) {
    int64_t lit = n->index == SIZE_MAX ? 0 : c->literals.v[n->index];
    if (!lit)
      return signed_false(filter_state.mask);
    theory_require(lit != INT64_MIN, "non-tautological input use");
    if (filter_global_known(lrat_literal_key(-lit))) {
      Theorem cp = proof_app(lrat_state.cnf, boolean.P0, boolean.P1),
              vp = proof_app(n->symbol, boolean.P0, boolean.P1);
      return signed_weaken(
          filter_substitute1(filter_global_signed(lrat_literal_key(-lit)), cp, vp, cp), mask);
    }
    Filter *f = filter_literal(-lit);
    Theorem result = fto_signed(f, filter_state.mask, filter_evaluate(f));
    filter_drop(f);
    return result;
  }
  Theorem left = finput_false(c, n->left, mask), right = finput_false(c, n->right, mask);
  Theorem def = filter_substitute1(
      n->definition, proof_app(c->proof->nodes[n->left].symbol, boolean.P0, boolean.P1),
      proof_app(c->proof->nodes[n->right].symbol, boolean.P0, boolean.P1),
      proof_app(n->symbol, boolean.P0, boolean.P1));
  return signed_join(n->signs, def, left, right, NULL);
}

typedef struct {
  Filter *tree;
  Theorem lifted, unary, negative;
} InputPacked;

/* Pack and prove falsity together. A child certificate is transported through
 * its parent's absorption in two substitutions; the signed node is joined
 * locally. There is no separate expanded complement of the source tree. */
static InputPacked finput_pack(Clause *c, size_t at) {
  Node n = c->proof->nodes[at];
  InputPacked out = {0};
  out.lifted = proof_app(n.symbol, boolean.P0, boolean.P1);
  out.unary = filter_substitute2(out.lifted, boolean.p0_unary, boolean.p1_unary, out.lifted);
  if (n.left == SIZE_MAX) {
    int64_t lit = n.index == SIZE_MAX ? 0 : c->literals.v[n.index];
    out.tree = filter_literal(filter_neg(lit));
    if (!lit)
      out.negative = signed_false(out.tree->s);
    else {
      if (out.tree->plain)
        (void)filter_signed_identity(out.tree);
      else if (!out.tree->signed_idempotent)
        out.tree->signed_idempotent = theory_retain(signed_block(foperator(out.tree)));
      out.negative = out.tree->signed_idempotent;
    }
    return out;
  }
  InputPacked l = finput_pack(c, n.left), r = finput_pack(c, n.right);
  out.tree = filter_compose(l.tree, r.tree);
  Theorem x = filter_argument(out.tree, false), la = filter_split(out.tree, 0),
          ra = filter_split(out.tree, 1);
  Theorem left = filter_substitute1(l.negative, la, filter_substitute2(l.unary, x, x, l.unary), la);
  Theorem right =
      filter_substitute1(r.negative, ra, filter_substitute2(r.unary, x, x, r.unary), ra);
  Theorem def = filter_substitute1(n.definition, l.lifted, r.lifted, out.lifted);
  out.negative = signed_join(n.signs, def, left, right, NULL);
  filter_drop(l.tree);
  filter_drop(r.tree);
  return out;
}

static bool finput_distinct(Clause *c) {
  size_t cap = 1;
  while (cap < 2 * c->literals.n + 1)
    cap *= 2;
  Symbol *seen = alloc(cap, sizeof(*seen));
  bool distinct = true;
  for (size_t i = 0; i < c->literals.n; ++i) {
    Symbol s = filter_state.literals[lrat_literal_key(filter_neg(c->literals.v[i]))]->s;
    size_t at = lrat_hash(s) & (cap - 1);
    while (seen[at] && seen[at] != s)
      at = (at + 1) & (cap - 1);
    if (seen[at]) {
      distinct = false;
      break;
    }
    seen[at] = s;
  }
  free(seen);
  return distinct;
}

static void finput_packed(Clause *c) {
  InputPacked source = finput_pack(c, c->proof->root);
  struct FilterClause *fc = alloc(1, sizeof(*fc));
  c->proof->filtered = fc;
  Theorem denied, mask;
  if (lrat_state.options.embedded && !source.tree->constants && finput_distinct(c)) {
    fc->tree = filter_hold(source.tree);
    denied = source.negative;
    mask =
        filter_substitute1(filter_state.cnf->form, filter_unary_at(filter_state.cnf, fc->tree->s),
                           filter_argument(fc->tree, true), filter_cnf_fixed(fc->tree));
    /* A non-CNF root must be factored in operator form in either direction. */
    fc->target_layout = true;
  } else {
    fc->tree = filter_compose(filter_state.cnf, source.tree);
    Theorem x = filter_argument(fc->tree, false), tail = filter_split(fc->tree, 1);
    denied = filter_substitute1(source.negative, tail,
                                filter_substitute2(source.unary, x, x, source.unary), tail);
    mask = filter_substitute1(filter_state.cnf->form,
                              filter_unary_at(filter_state.cnf, source.tree->s),
                              proof_app(Y, X, source.tree->s), fc->tree->definition);
  }
  Theorem premise;
  if (c->proof->truth) {
    Theorem truth = filter_substitute1(c->proof->truth, proof_app(X, boolean.P0, boolean.P1),
                                       proof_app(Y, boolean.P0, boolean.P1),
                                       proof_app(boolean.True, boolean.P0, boolean.P1));
    truth =
        filter_substitute2(source.lifted, proof_refl(boolean.P0), proof_refl(boolean.P1), truth);
    premise = signed_truth(fc->tree->s, truth);
  } else {
    Theorem cp = proof_app(lrat_state.cnf, boolean.P0, boolean.P1);
    premise = signed_weaken(filter_substitute1(c->proof->absorption, cp, source.lifted, cp), mask);
  }
  fc->zero = theory_retain(
      lrat_signed_contradiction(premise, denied, c->proof->nodes[c->proof->root].negative));
  filter_index(fc);
  filter_drop(source.tree);
}

void filter_native_input(Clause *c,const size_t *positions,Theorem zero,bool unit) {
  if(!filter_state.cnf)filter_state.cnf=filter_lift(lrat_state.cnf);
  for(size_t i=0;i<c->literals.n;++i) {
    theory_require(!lrat_constant_literal(c->literals.v[i]),"native input nonconstant literal");
    Filter *leaf=filter_literal(-c->literals.v[i]);filter_drop(leaf);
  }
  theory_require(finput_distinct(c),"native input distinct filter symbols");
  Filter *tree=NULL;
  for(size_t i=c->literals.n;i-->0;) {
    Filter *leaf=filter_literal(-c->literals.v[positions?positions[i]:i]);
    Filter *next=filter_compose_unfolded(leaf,tree);filter_drop(leaf);filter_drop(tree);tree=next;
  }
  ThmBody h=*get_thm(zero);
  struct FilterClause *fc=alloc(1,sizeof(*fc));
  if(unit){
    theory_require(h.out==boolean.False && h.f==boolean.And && h.x==boolean.True && h.y==tree->s,
                   "native unit input exact wrapped filter falsity");
    size_t selected=0;
    while(selected<c->literals.n && !(c->goal_bits[selected/64]&(UINT64_C(1)<<(selected%64))))++selected;
    theory_require(selected<c->literals.n,"native unit output position");
    fc->tree=tree;fc->target_layout=true;filter_index(fc);
    fc->orientations=filter_wrapped_orientation(fc,c->literals.v[selected],zero);
    filter_drop(tree);fc->tree=NULL;
    free(fc->index);free(fc->buckets);fc->index=NULL;fc->buckets=NULL;fc->index_size=fc->index_used=0;
    // Only this exact orientation is available. A later contradictory use or
    // different direction must fail instead of fabricating a general clause.
    fc->sealed=true;fc->target_layout=true;
  }else{
    theory_require(h.out==boolean.False && h.f==tree->s && h.x==X && h.y==Y,
                   "native input exact filter falsity");
    fc->tree=tree;fc->zero=theory_retain(zero);fc->target_layout=true;filter_index(fc);
  }
  c->proof->filtered=fc;
}

static void finput_prepare(Clause *c) {
  uint64_t start = record_proof_input_steps();
  ScratchMark mark = theory_scratch_mark();
  /* Use only globals available at EVERY original use of this clause. A later
   * lazy replay can revisit an older context after this certificate is cached. */
  uint64_t saved_cutoff = filter_state.global_cutoff;
  if (c->first_proof_use && c->first_proof_use < filter_state.global_cutoff)
    filter_state.global_cutoff = c->first_proof_use;
  Numbers residual = {.v = alloc(c->literals.n, sizeof(int64_t))};
  uint64_t *goals = alloc(c->goal_words, sizeof(*goals));
  for (size_t i = 0; i < c->literals.n; ++i) {
    int64_t lit = c->literals.v[i];
    if (!lit || (lit != INT64_MIN && filter_global_known(lrat_literal_key(-lit)))) {
      ++input_removed;
      continue;
    }
    if (c->goal_bits && (c->goal_bits[i / 64] & (UINT64_C(1) << (i % 64))))
      goals[residual.n / 64] |= UINT64_C(1) << (residual.n % 64);
    residual.v[residual.n++] = lit;
  }
  if (!filter_state.cnf)
    filter_state.cnf = filter_lift(lrat_state.cnf);
  if (residual.n == c->literals.n) {
    finput_packed(c);
    free(residual.v);
    free(goals);
    filter_state.global_cutoff = saved_cutoff;
    ++input_converted;
    input_prepare_steps += record_proof_input_steps() - start;
    theory_scratch_reset(mark);
    return;
  }
  Clause shortened = *c;
  shortened.literals = residual;
  shortened.goal_bits = goals;
  c->proof->filtered = filter_candidate(&shortened);
  free(residual.v);
  free(goals);
  size_t saved_round = lrat_state.round_id, undo = filter_state.undo_size;
  Symbol saved_mask = filter_state.mask;
  Theorem saved_projection = filter_state.projection, saved_base = filter_state.base;
  ++filter_state.context_depth;
  ++lrat_state.round_id;
  Filter *root = c->proof->filtered->tree;
  filter_state.mask = root->s;
  filter_state.projection = proof_app(X, X, filter_state.mask);
  filter_state.base = 0;
  if (c->proof->filtered->small) {
    filter_state.base = filter_small_assumptions(c->proof->filtered->small);
  } else if (root->left) {
    filter_assumptions(root->left, filter_split(root, 0));
    filter_assumptions(root->right, filter_split(root, 1));
  } else
    filter_assumptions(root, filter_idempotent(root));
  Theorem base = fto_signed(filter_state.cnf, filter_state.mask, filter_state.base);
  /* M=And(M,C) is also a valid weakening mask after commuting its arguments. */
  Theorem mask = proof_as_application(
      proof_trans(proof_equation(base),
                  proof_equation(proof_instantiate(boolean.commutative, filter_state.mask,
                                                   filter_state.cnf->p))),
      boolean.And, filter_state.cnf->p, filter_state.mask);
  Theorem denied = finput_false(c, c->proof->root, mask), premise;
  Theorem cp = proof_app(lrat_state.cnf, boolean.P0, boolean.P1),
          sp = proof_app(c->proof->symbol, boolean.P0, boolean.P1);
  if (c->proof->truth) {
    Theorem truth = filter_substitute1(c->proof->truth, proof_app(X, boolean.P0, boolean.P1),
                                       proof_app(Y, boolean.P0, boolean.P1),
                                       proof_app(boolean.True, boolean.P0, boolean.P1));
    truth = filter_substitute2(sp, proof_refl(boolean.P0), proof_refl(boolean.P1), truth);
    premise = signed_truth(filter_state.mask, truth);
  } else
    premise = signed_weaken(filter_substitute1(c->proof->absorption, cp, sp, cp), mask);
  c->proof->filtered->zero = theory_retain(
      lrat_signed_contradiction(premise, denied, c->proof->nodes[c->proof->root].negative));
  filter_context_restore(undo);
  --filter_state.context_depth;
  lrat_state.round_id = saved_round;
  filter_state.mask = saved_mask;
  filter_state.projection = saved_projection;
  filter_state.base = saved_base;
  filter_state.global_cutoff = saved_cutoff;
  ++input_converted;
  input_prepare_steps += record_proof_input_steps() - start;
  theory_scratch_reset(mark);
}

Theorem filter_input_use(Clause *c, int64_t output) {
  int64_t remaining = 0;
  bool multiple = false;
  for (size_t i = 0; i < c->literals.n; ++i) {
    int64_t lit = c->literals.v[i];
    if (!lit || (lit != INT64_MIN && filter_global_known(lrat_literal_key(-lit))))
      continue;
    multiple |= lit == INT64_MIN || (remaining && remaining != lit);
    remaining = lit;
  }
  if (!multiple) {
    Theorem result = finput_propagate(c, remaining);
    ++input_direct;
    if (!remaining) {
      /* False=C lifted into the existing filter context. */
      Theorem cp = proof_app(lrat_state.cnf, boolean.P0, boolean.P1);
      Theorem zero =
          filter_substitute2(cp, proof_refl(boolean.P0), proof_refl(boolean.P1),
                             filter_substitute1(result, proof_app(X, boolean.P0, boolean.P1),
                                                proof_app(Y, boolean.P0, boolean.P1),
                                                proof_app(boolean.False, boolean.P0, boolean.P1)));
      Theorem false_cnf =
          proof_rewrite_arguments(filter_state.cnf->form, proof_symm(zero), proof_refl(Y));
      false_cnf =
          proof_trans(proof_equation(false_cnf), filter_boolean_law(FL_FALSE_LEFT, Y, Y, Y));
      return filter_close_zero(filter_state.cnf, proof_symm(false_cnf));
    }
    if (!c->proof->input_law || c->proof->input_output != remaining) {
      theory_release(c->proof->input_law);
      c->proof->input_law = theory_retain(flift_global(remaining, result));
      c->proof->input_output = remaining;
    }
    Theorem fact = filter_substitute1(c->proof->input_law, filter_state.projection,
                                      filter_state.base, filter_state.base);
    if (output) {
      theory_require(output == remaining, "global residual output");
      return fact;
    }
    Filter *opposite = filter_literal(-remaining);
    Theorem other = filter_evaluate(opposite);
    filter_drop(opposite);
    size_t k = lrat_literal_key(remaining);
    return filter_pair_refute(k & ~(size_t)1, filter_state.mask, k & 1 ? other : fact,
                              k & 1 ? fact : other);
  }
  finput_prepare(c);
  return 0;
}

void filter_input_end(void) {
  size_t literals = 0, facts = 0;
  for (size_t k = 0; k < 2 * lrat_state.nvars; ++k) {
    literals += filter_state.literals[k] != NULL;
    facts += filter_global_laws[k] != 0;
  }
  if (lrat_state.options.profile)
    fprintf(stderr,
            "Filter input conversions %llu; removed literals %llu; direct uses %llu; direct global "
            "RUP %llu; conversion steps %llu; literal filters %zu; global filter facts %zu; global "
            "recipes %llu\n",
            (unsigned long long)input_converted, (unsigned long long)input_removed,
            (unsigned long long)input_direct, (unsigned long long)global_direct,
            (unsigned long long)input_prepare_steps, literals, facts,
            (unsigned long long)global_recipes);
  for (size_t i = 0; i < 2 * lrat_state.nvars; ++i)
    theory_release(filter_global_laws[i]);
  free(filter_global_laws);
  filter_global_laws = NULL;
  input_converted = input_removed = input_direct = global_direct = input_prepare_steps =
      global_recipes = 0;
}

void filter_input_begin(void) {
  filter_global_laws = alloc(2 * lrat_state.nvars, sizeof(*filter_global_laws));
}
