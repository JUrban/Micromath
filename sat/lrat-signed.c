#define _POSIX_C_SOURCE 200809L
#include "lrat-internal.h"

static size_t *lift_epoch, hint_id;
static Theorem *lifted;

static size_t node(Clause *c, Symbol symbol, Theorem d, size_t left, size_t right, size_t index,
                   bool negative, unsigned signs) {
  size_t i = c->proof->used++;
  c->proof->nodes[i] = (Node){.symbol = symbol,
                              .definition = d ? theory_retain(d) : 0,
                              .left = left,
                              .right = right,
                              .index = index,
                              .negative = negative,
                              .signs = signs};
  return i;
}

/* Keep the source OR tree, attaching its signed view once. A literal can
 * itself be defined by OR, so literal identity takes precedence over descent.
 * Learned clauses below still use balanced trees. */
static size_t import_tree(Clause *c, Symbol loaded, bool root, size_t *position,
                          Theorem *conversion) {
  theory_require(*position < c->literals.n || (!c->literals.n && root),
                 "snapshot clause has too many literals");
  int64_t lit = c->literals.n ? c->literals.v[*position] : 0;
  Symbol value = lrat_atom(lit);
  bool neg = !lrat_constant_literal(lit) && lit < 0;
  Theorem d = theory_node(loaded).definition;
  ThmBody h = d ? *get_thm(d) : (ThmBody){0};
  if (root && c->literals.n <= 1 && loaded != value && d && h.f == X && h.x == h.y) {
    size_t leaf = import_tree(c, h.x, true, position, conversion);
    *conversion = proof_trans(proof_equation(d), *conversion);
    return leaf;
  }
  bool matches = neg ? d && h.f == boolean.Not && h.x == value && h.y == value : loaded == value;
  if (matches) {
    size_t index = c->literals.n ? (*position)++ : SIZE_MAX;
    if (conversion)
      *conversion = neg ? proof_equation(d) : proof_refl(value);
    return node(c, value, 0, SIZE_MAX, SIZE_MAX, index, neg, 0);
  }
  theory_require(d && h.f == boolean.Or, "snapshot clause tree matches its literals");
  size_t a = import_tree(c, h.x, false, position, NULL);
  size_t b = import_tree(c, h.y, false, position, NULL);
  Node na = c->proof->nodes[a], nb = c->proof->nodes[b];
  unsigned signs = na.negative + 2 * nb.negative;
  if (conversion)
    *conversion = 0;
  Theorem body = signed_import(signs, d, na.symbol, nb.symbol);
  return node(c, loaded, body, a, b, SIZE_MAX, false, signs);
}

static size_t build_tree(Clause *c, size_t first, size_t count) {
  if (count < 2) {
    int64_t lit = count ? c->literals.v[first] : 0;
    Symbol value = lrat_atom(lit);
    bool neg = count && !lrat_constant_literal(lit) && lit < 0;
    return node(c, value, 0, SIZE_MAX, SIZE_MAX, count ? first : SIZE_MAX, neg, 0);
  }
  size_t left = count / 2 + count % 2;
  size_t a = build_tree(c, first, left), b = build_tree(c, first + left, count - left);
  Node na = c->proof->nodes[a], nb = c->proof->nodes[b];
  unsigned signs = na.negative + 2 * nb.negative;
  Theorem d = proof_app(signed_operator(signs), na.symbol, nb.symbol);
  Symbol result = get_thm(d)->out;
  return node(c, result, d, a, b, SIZE_MAX, false, signs);
}

void lrat_signed_build(Clause *c, Numbers list, Symbol loaded) {
  lrat_clause_prepare(c);
  c->literals = list;
  theory_require(list.n <= (SIZE_MAX - 3) / 2, "clause tree capacity");
  c->proof->nodes = alloc(2 * list.n + 3, sizeof(*c->proof->nodes));
  if (loaded) {
    size_t position = 0;
    c->proof->root = import_tree(c, loaded, true, &position, &c->proof->conversion);
    theory_require(position == list.n, "snapshot clause has too few literals");
  } else
    c->proof->root = build_tree(c, 0, list.n);
  c->proof->symbol = c->proof->nodes[c->proof->root].symbol;
}

Clause *lrat_signed_new(uint64_t id, Numbers list, Symbol loaded) {
  Clause *c = alloc(1, sizeof(*c));
  c->id = id;
  c->active = true;
  lrat_signed_build(c, list, loaded);
  lrat_clause_insert(c);
  return c;
}

static bool known(int64_t lit) {
  if (lrat_constant_literal(lit))
    return lit == 0;
  size_t k = lrat_literal_key(lit);
  return lrat_state.epoch[k] == lrat_state.round_id || lrat_state.global[k];
}

static Theorem known_fact(int64_t lit) {
  if (lit == 0)
    return signed_false(lrat_state.environment);
  size_t k = lrat_literal_key(lit);
  if (lrat_state.epoch[k] != lrat_state.round_id) {
    theory_require(lrat_state.global[k] != 0, "missing unit propagation premise");
    lrat_state.local[k] = signed_weaken(lrat_state.global[k], lrat_state.environment_app);
    lrat_state.epoch[k] = lrat_state.round_id;
    theory_require(get_thm(lrat_state.local[k])->out == lrat_state.environment,
                   "global literal weakening mask");
  }
  return lrat_state.local[k];
}

static void assumptions(Clause *c, size_t i, Theorem fact) {
  Node *n = c->proof->nodes + i;
  if (n->left == SIZE_MAX) {
    if (n->index != SIZE_MAX) {
      int64_t lit = c->literals.v[n->index];
      if (!lrat_constant_literal(lit)) {
        size_t k = lrat_literal_key(lit);
        if (lrat_state.epoch[k] != lrat_state.round_id) {
          lrat_state.local[k] = fact;
          lrat_state.epoch[k] = lrat_state.round_id;
        }
      }
    }
  } else {
    Theorem children[2];
    signed_split(n->signs, n->definition, fact, &n->cache, children);
    assumptions(c, n->left, children[0]);
    assumptions(c, n->right, children[1]);
  }
}

static Theorem collapse(Clause *c, size_t i, Symbol mask) {
  ScratchMark mark = theory_scratch_mark();
  Node *n = c->proof->nodes + i;
  Theorem result;
  if (n->left == SIZE_MAX) {
    if (n->index == SIZE_MAX || c->literals.v[n->index] == 0)
      result = signed_false(mask);
    else {
      size_t k = lrat_literal_key(c->literals.v[n->index]);
      theory_require(lift_epoch[k] == hint_id, "prepared signed leaf fact");
      result = lifted[k];
    }
  } else {
    Theorem left = collapse(c, n->left, mask), right = collapse(c, n->right, mask);
    uint64_t start = record_proof_input_steps();
    result = signed_join(n->signs, n->definition, left, right, &n->cache);
    lrat_state.join_steps += record_proof_input_steps() - start;
    ++lrat_state.join_count;
  }
  return theory_scratch_return(mark, result);
}

static Theorem descend_unit(Clause *c, size_t i, size_t target, Theorem premise) {
  ScratchMark mark = theory_scratch_mark();
  Node *n = c->proof->nodes + i;
  if (i == target)
    return theory_scratch_return(mark, premise);
  bool right = target > n->left;
  size_t selected = right ? n->right : n->left, sibling = right ? n->left : n->right;
  Theorem known = collapse(c, sibling, lrat_state.environment);
  Theorem result = signed_unit(n->signs, n->definition, known, premise, right, &n->cache);
  if (selected != target)
    result = descend_unit(c, selected, target, result);
  return theory_scratch_return(mark, result);
}

Theorem lrat_signed_contradiction(Theorem truth, Theorem falsity, bool negative) {
  return signed_refute(negative ? falsity : truth, negative ? truth : falsity);
}

static Theorem clause_premise(Clause *c) {
  if (c->proof->truth)
    return signed_truth(lrat_state.environment, c->proof->truth);
  return signed_weaken(c->proof->absorption, lrat_state.environment_app);
}

/* Units and all intermediate selected branches stay in their signed
 * absorption form. Only a completed contradiction is an exact False=M. */
Theorem lrat_signed_propagate(Clause *c, int64_t unit) {
  size_t occurrences = 0, target = SIZE_MAX;
  for (size_t i = 0; i < c->literals.n; ++i) {
    if (c->literals.v[i] == unit && unit)
      ++occurrences;
    else if (c->literals.v[i])
      known_fact(c->literals.v[i]);
  }
  ScratchMark mark = theory_scratch_mark();
  Theorem premise = (unit && occurrences == 1 && c->proof->nodes[c->proof->root].left != SIZE_MAX &&
                     c->proof->truth)
                        ? c->proof->truth
                        : clause_premise(c);
  theory_require(++hint_id != 0, "hint generation overflow");
  if (!unit || occurrences == 1) {
    for (size_t i = 0; i < c->proof->used; ++i) {
      Node n = c->proof->nodes[i];
      if (n.index == SIZE_MAX)
        continue;
      int64_t lit = c->literals.v[n.index];
      if (unit && lit == unit)
        target = i;
      else if (lit) {
        size_t k = lrat_literal_key(lit);
        lifted[k] = known_fact(lit);
        lift_epoch[k] = hint_id;
      }
    }
    Theorem result;
    if (unit) {
      theory_require(target != SIZE_MAX, "unit descent target");
      result = descend_unit(c, c->proof->root, target, premise);
    } else
      result =
          lrat_signed_contradiction(premise, collapse(c, c->proof->root, lrat_state.environment),
                                    c->proof->nodes[c->proof->root].negative);
    return theory_scratch_return(mark, result);
  }
  /* Repeated unknown occurrences can straddle both branches. Falsify the
   * unit once, weaken the other facts, and close that additional assumption. */
  Symbol atom = lrat_atom(unit);
  Theorem mask = proof_app(signed_filter(unit > 0), lrat_state.environment, atom);
  Symbol extended = get_thm(mask)->out;
  for (size_t i = 0; i < c->literals.n; ++i) {
    int64_t lit = c->literals.v[i];
    if (!lit)
      continue;
    size_t k = lrat_literal_key(lit);
    if (lift_epoch[k] == hint_id)
      continue;
    lifted[k] = lit == unit ? signed_block(mask) : signed_weaken(known_fact(lit), mask);
    lift_epoch[k] = hint_id;
  }
  Theorem false_clause = collapse(c, c->proof->root, extended),
          true_clause = signed_weaken(premise, mask);
  Theorem zero = lrat_signed_contradiction(true_clause, false_clause,
                                           c->proof->nodes[c->proof->root].negative);
  zero = sat_false_unfold(zero, mask);
  return theory_scratch_return(mark, signed_finish(lrat_state.environment, atom, unit < 0, zero));
}

static Theorem opposites(int64_t lit) {
  size_t v = lrat_literal_key(lit) / 2;
  return signed_refute(known_fact(-((int64_t)v + 1)), known_fact((int64_t)v + 1));
}

void lrat_signed_learn(Clause *c) {
  for (size_t i = 0; i < c->literals.n; ++i)
    if (c->literals.v[i] == INT64_MIN)
      return;
  bool empty = true;
  for (size_t i = 0; i < c->literals.n; ++i)
    empty &= c->literals.v[i] == 0;
  if (empty) {
    lrat_state.environment = lrat_state.cnf;
    lrat_state.environment_app = 0;
    lrat_state.cnf_false = theory_keep(lrat_signed_propagate(c, 0));
  } else if (c->literals.n == 1) {
    size_t k = lrat_literal_key(-c->literals.v[0]);
    if (!lrat_state.global[k]) {
      lrat_state.environment = lrat_state.cnf;
      lrat_state.environment_app = 0;
      lrat_state.global[k] = theory_retain(clause_premise(c));
    }
    if (lrat_state.global[k ^ 1])
      lrat_state.cnf_false =
          theory_keep(signed_refute(lrat_state.global[k | 1], lrat_state.global[k & ~(size_t)1]));
  }
}

/* If the first effective hint directly proves the proposed unit from global
 * facts, use the CNF itself as the environment. No negated-unit assumption is
 * needed. This read-only lookahead performs no kernel work; the ordinary hint
 * loop still validates every ID, including hints after the conclusion. */
static bool direct_binary_unit(Clause *c, Numbers hints) {
  int64_t target = c->literals.v[0];
  for (size_t i = 0; i < hints.n; ++i) {
    if (hints.v[i] <= 0)
      return false;
    Clause *used = lrat_clause_find((uint64_t)hints.v[i]);
    if (!used || !used->active || used == c)
      return false;
    bool satisfied = false;
    for (size_t j = 0; j < used->literals.n; ++j) {
      int64_t lit = used->literals.v[j];
      if (lit == INT64_MIN || (!lrat_constant_literal(lit) && known(-lit))) {
        satisfied = true;
        break;
      }
    }
    if (satisfied)
      continue;
    if (used->literals.n != 2)
      return false;
    bool found = false;
    for (unsigned j = 0; j < 2; ++j) {
      int64_t lit = used->literals.v[j];
      if (lit == target && !known(lit))
        found = true;
      else if (!known(lit))
        return false;
    }
    return found;
  }
  return false;
}

void lrat_signed_rup(Reader *r, Clause *c, Numbers hints) {
  ScratchMark mark = theory_scratch_mark();
  theory_require(++lrat_state.round_id != 0, "RUP generation overflow");
  bool singleton = c->literals.n == 1, empty = c->literals.n == 0;
  bool direct = singleton && !lrat_state.cnf_false && direct_binary_unit(c, hints);
  Theorem env_app = (empty || direct)
                        ? 0
                        : proof_app(signed_filter(!c->proof->nodes[c->proof->root].negative),
                                    lrat_state.cnf, c->proof->symbol);
  lrat_state.environment_app = env_app;
  lrat_state.environment = (empty || direct) ? lrat_state.cnf : get_thm(env_app)->out;
  Theorem contradiction = 0, direct_result = 0;
  if (lrat_state.cnf_false && empty)
    contradiction = lrat_state.cnf_false;
  else if (lrat_state.cnf_false) {
    direct_result = signed_exfalso(lrat_state.cnf_false, c->proof->symbol,
                                   c->proof->nodes[c->proof->root].negative);
  } else if (!direct) {
    if (!empty)
      assumptions(c, c->proof->root, signed_block(env_app));
    for (size_t i = 0; i < c->literals.n && !contradiction; ++i)
      if (known(-c->literals.v[i]))
        contradiction = opposites(c->literals.v[i]);
  }
  for (size_t i = 0; i < hints.n; ++i) {
    if (hints.v[i] < 0)
      fail(r, "RAT hints are not supported; expected positive RUP hints");
    Clause *used = lrat_clause_find((uint64_t)hints.v[i]);
    if (!used || !used->active || used == c)
      fail(r, "unknown, deleted, or self-referencing hint");
    if (contradiction || direct_result)
      continue;
    int64_t unit = 0;
    bool satisfied = false, multiple = false;
    for (size_t j = 0; j < used->literals.n; ++j) {
      int64_t lit = used->literals.v[j];
      if (lit == INT64_MIN || (!lrat_constant_literal(lit) && known(-lit))) {
        satisfied = true;
        break;
      }
      if (!known(lit)) {
        if (unit && unit != lit)
          multiple = true;
        unit = lit;
      }
    }
    if (satisfied) {
      ++lrat_state.skipped_count;
      continue;
    } /* Already justified by a global/unit theorem. */
    if (multiple)
      fail(r, "hint is neither unit nor conflicting");
    Theorem result = lrat_signed_propagate(used, unit);
    if (used->proof->truth)
      ++lrat_state.global_hint_count;
    if (!unit) {
      ++lrat_state.conflict_count;
      contradiction = result;
    } else {
      ++lrat_state.unit_count;
      if (direct) {
        theory_require(unit == c->literals.v[0], "direct binary learned unit");
        direct_result = result;
        continue;
      }
      size_t k = lrat_literal_key(-unit);
      lrat_state.local[k] = result;
      lrat_state.epoch[k] = lrat_state.round_id;
      if (known(unit))
        contradiction = opposites(unit);
    }
    theory_collect_definitions(false);
  }
  if (!contradiction && !direct_result)
    fail(r, "RUP hints do not establish a contradiction");
  if (empty) {
    lrat_state.cnf_false = theory_keep(contradiction);
    theory_scratch_reset(mark);
    return;
  }
  Theorem learned;
  if (direct_result)
    learned = direct_result;
  else {
    Theorem zero = sat_false_unfold(contradiction, env_app);
    learned = signed_finish(lrat_state.cnf, c->proof->symbol,
                            c->proof->nodes[c->proof->root].negative, zero);
  }
  if (singleton) {
    size_t k = lrat_literal_key(-c->literals.v[0]);
    if (!lrat_state.global[k])
      lrat_state.global[k] = theory_retain(learned);
    lrat_signed_learn(c);
    theory_scratch_reset(mark);
    return;
  }
  c->proof->absorption = theory_retain(learned);
  ThmBody h = *get_thm(c->proof->absorption);
  theory_require(h.out == lrat_state.cnf &&
                     h.f == signed_filter(c->proof->nodes[c->proof->root].negative) &&
                     h.x == lrat_state.cnf && h.y == c->proof->symbol,
                 "learned signed clause absorption");
  lrat_signed_learn(c);
  theory_scratch_reset(mark);
}

void lrat_signed_begin(void) {
  lift_epoch = alloc(2 * lrat_state.nvars, sizeof(*lift_epoch));
  lifted = alloc(2 * lrat_state.nvars, sizeof(*lifted));
}

void lrat_signed_end(void) {
  free(lift_epoch);
  lift_epoch = NULL;
  free(lifted);
  lifted = NULL;
  hint_id = 0;
}
