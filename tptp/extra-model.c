#include "extra-model.h"
#include "model-substitution.h"
#include "prover/core/library.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/logic/binder.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"
#include <stdlib.h>

typedef struct Entry {
  Symbol a, b;
  Theorem proof;
  struct Entry *next;
} Entry;
typedef struct ParameterNode {
  Symbol source, body;
  unsigned depth;
  bool dependent, ready;
  Theorem evaluation;
  struct ParameterNode *next;
} ParameterNode;
struct ExtraModel {
  ParameterNode **parameter_bodies;
  Symbol condition, data;
  ExtraExpand expand;
  ExtraMatch match;
  ExtraCongruence congruence;
  Entry **comparisons, **rounds, **normal, **agreements, **parameter_equalities;
  Entry **operators;
  Symbol baseline, deriving;
  ExtraCanonical canonical;
  void (*context_gates)(void);
  Entry *gates;
  Entry **pads, **units;
  ExtraModelStats stats;
};
enum { BUCKETS = 2048 };
static size_t hash(Symbol a, Symbol b) {
  return (a * UINT64_C(1099511628211) ^ b) & (BUCKETS - 1);
}
static Theorem find(Entry **table, Symbol a, Symbol b) {
  for (Entry *p = table[hash(a, b)]; p; p = p->next)
    if (p->a == a && p->b == b)
      return p->proof;
  return 0;
}
static Theorem save(Entry **table, Symbol a, Symbol b, Theorem proof) {
  Entry *p = malloc(sizeof(*p));
  theory_require(p != NULL, "guarded unit cache");
  size_t i = hash(a, b);
  *p = (Entry){a, b, theory_retain(proof), table[i]};
  table[i] = p;
  return p->proof;
}
ExtraModel *extra_model_begin(Symbol c, Symbol data, ExtraExpand expand,
                              ExtraMatch match, ExtraCongruence congruence) {
  ExtraModel *m = calloc(1, sizeof(*m));
  theory_require(m != NULL, "persistent model cache");
  m->condition = c;
  m->data = data;
  m->expand = expand;
  m->match = match;
  m->congruence = congruence;
  m->parameter_bodies = calloc(BUCKETS, sizeof(*m->parameter_bodies));
  m->parameter_equalities = calloc(BUCKETS, sizeof(Entry *));
  m->operators = calloc(BUCKETS, sizeof(Entry *));
  m->agreements = calloc(BUCKETS, sizeof(Entry *));
  m->pads = calloc(BUCKETS, sizeof(Entry *));
  m->units = calloc(BUCKETS, sizeof(Entry *));
  m->normal = calloc(BUCKETS, sizeof(Entry *));
  m->comparisons = calloc(BUCKETS, sizeof(Entry *));
  m->rounds = calloc(BUCKETS, sizeof(Entry *));
  theory_require(m->pads && m->units && m->comparisons && m->rounds &&
                     m->normal && m->agreements && m->operators &&
                     m->parameter_equalities && m->parameter_bodies,
                 "persistent model tables");
  extra_model_gate(m, logic_assume(c));
  return m;
}
/* Try value=ite(C,value,true). Follow only the outer operator definition; object
 * arguments and arbitrary function bodies stay folded. Cache both generic
 * operator laws and their instances. Guard-independent interpretations need
 * not have this common fallback; return zero and retain conditional rewriting. */
static Theorem pad(ExtraModel *m, Symbol value) {
  Theorem t = find(m->pads, value, 0);
  if (t)
    return t;
  Symbol c = m->condition;
  if (value == boolean.True)
    t = proof_symm(ite_diagonal(c, value));
  else {
    TheoryNode node = theory_node(value);
    if(!node.definition)return 0;
    ThmBody h = *get_thm(node.definition);
    if (h.f == conditional.Ite) {
      ThmBody branches = *get_thm(theory_node(h.y).definition);
      if(branches.f != boolean.Pair || branches.y != boolean.True)return 0;
      if(h.x!=c && (h.x==boolean.True || h.x==boolean.False))return 0;
      Theorem gate=fol_match(h.x,c);
      if(!gate)return 0;
      Theorem d = proof_equation(node.definition);
      d = proof_trans(d, ite_rewrite(gate, proof_refl(branches.x),
                                     proof_refl(boolean.True)));
      t = proof_trans(d, proof_symm(ite_same_then(c, branches.x, boolean.True,
                                                  boolean.True)));
      t = proof_trans(t, ite_rewrite(proof_refl(c), proof_symm(d),
                                     proof_refl(boolean.True)));
    } else if (h.f == X || h.f == Y) {
      Theorem d = proof_equation(node.definition);
      t=pad(m,get_thm(d)->f);if(!t)return 0;
      t = proof_trans(d, t);
      t = proof_trans(t, ite_rewrite(proof_refl(c), proof_symm(d),
                                     proof_refl(boolean.True)));
    } else {
      /* Application of a named projected operator. Its generic law can be
       * instantiated without opening either the argument or the model. */
      Symbol generic =
          theory_node(h.f).unary ? unary(h.f, m->data) : term(h.f, X, m->data);
      if (value != generic && h.y == m->data) {
        Theorem law = pad(m, generic);
        if(!law)return 0;
        t = proof_template_instantiate(law, h.x, Y);
      } else {
        Theorem d = m->expand(h.f, h.x, h.y);
        theory_require(get_thm(d)->f != value,
                       "projected object fallback progresses");
        t=pad(m,get_thm(d)->f);if(!t)return 0;
        t = proof_trans(d, t);
        t = proof_trans(t, ite_rewrite(proof_refl(c), proof_symm(d),
                                       proof_refl(boolean.True)));
      }
    }
  }
  theory_require(get_thm(t)->out == value &&
                     get_thm(t)->f == ite(c, value, boolean.True),
                 "persistent padding endpoints");
  return save(m->pads, value, 0, t);
}
Theorem extra_model_exact(ExtraModel *m, Theorem known) {
  ThmBody h = *get_thm(known);
  if (h.out != m->condition || h.f != boolean.And || h.x != h.out)
    return 0;
  TheoryNode n = theory_node(h.y);
  if (!n.definition)
    return 0;
  ThmBody e = *get_thm(n.definition);
  if (e.f != equality_axioms.Eq)
    return 0;
  ++m->stats.units;
  Theorem t = find(m->units, e.x, e.y);
  if (t) {
    ++m->stats.hits;
    return t;
  }
  t = find(m->units, e.y, e.x);
  if (t) {
    ++m->stats.hits;
    return save(m->units, e.x, e.y, proof_symm(t));
  }
  uint64_t start = record_proof_input_steps();
  Theorem a = pad(m, e.x), b = a?pad(m, e.y):0;
  m->stats.preparation += record_proof_input_steps() - start;
  if(!b)return 0;
  start = record_proof_input_steps();
  Theorem selected = eq_conditional_select_meet(known);
  t = proof_symm(ite_same_then(m->condition, e.x, e.y, boolean.True));
  t = proof_trans(t, ite_rewrite(proof_refl(m->condition), selected,
                                 proof_refl(boolean.True)));
  t = proof_trans(a, proof_trans(t, proof_symm(b)));
  m->stats.applications += record_proof_input_steps() - start;
  return save(m->units, e.x, e.y, t);
}
ExtraModelStats extra_model_stats(const ExtraModel *m) { return m->stats; }
void extra_model_end(ExtraModel *m) {
  for (size_t i = 0; i < BUCKETS; ++i) {
    Entry **tables[] = {
        m->pads,   m->units,      m->comparisons,         m->rounds,
        m->normal, m->agreements, m->parameter_equalities};
    for (size_t j = 0; j < sizeof(tables)/sizeof(*tables); ++j)
      for (Entry *p = tables[j][i], *next; p; p = next) {
        next = p->next;
        theory_release(p->proof);
        free(p);
      }
  }
  for (Entry *p = m->gates, *next; p; p = next) {
    next = p->next;
    theory_release(p->proof);
    free(p);
  }
  for (size_t i = 0; i < BUCKETS; ++i)
    for (Entry *p = m->operators[i], *next; p; p = next) {
      next = p->next;
      free(p);
    }
  for (size_t i = 0; i < BUCKETS; ++i)
    for (ParameterNode *p = m->parameter_bodies[i], *next; p; p = next) {
      next = p->next;
      if (p->evaluation)
        theory_release(p->evaluation);
      free(p);
    }
  free(m->parameter_bodies);
  free(m->parameter_equalities);
  free(m->operators);
  free(m->agreements);
  free(m->pads);
  free(m->units);
  free(m->comparisons);
  free(m->rounds);
  free(m->normal);
  free(m);
}

void extra_model_canonical(ExtraModel *m, ExtraCanonical canonical) {
  m->canonical = canonical;
}
void extra_model_context_gates(ExtraModel *m, void (*prepare)(void)) {
  m->context_gates = prepare;
}
void extra_model_gate(ExtraModel *m, Theorem support) {
  ThmBody h = *get_thm(support);
  theory_require(h.out == boolean.True && h.f == boolean.Impl &&
                     h.x == m->condition,
                 "persistent gate support");
  Entry *p = malloc(sizeof(*p));
  theory_require(p != NULL, "persistent gate allocation");
  *p = (Entry){h.y, 0, theory_retain(support), m->gates};
  m->gates = p;
}
static Theorem exact(ExtraModel *m, Theorem equation) {
  return logic_from_truth(m->condition, proof_equation(eq_introduce(equation)));
}
static Theorem rounded(ExtraModel *m, Symbol value) {
  Theorem t = find(m->rounds, value, 0);
  if (t)
    return t;
  if (logic_proposition_available(value))
    t = logic_proposition(value);
  else {
    TheoryNode n = theory_node(value);
    theory_require(n.definition != 0, "rounded model gate");
    ThmBody h = *get_thm(n.definition);
    if (h.f == boolean.Not || h.f == boolean.And || h.f == boolean.Or ||
        h.f == boolean.Impl) {
      Theorem a = rounded(m, h.x), b = h.x == h.y ? a : rounded(m, h.y);
      t = proof_trans(proof_congruence(h.f, a, b),
                      proof_symm(ite_round_boolean(h.f, h.x, h.y)));
    } else {
      Theorem d =
          h.f <= Y ? proof_equation(n.definition) : m->expand(h.f, h.x, h.y);
      theory_require(get_thm(d)->f != value, "gate rounding progress");
      t = proof_trans(d, rounded(m, get_thm(d)->f));
      t = proof_trans(t, ite_rewrite(proof_symm(d), proof_refl(boolean.True),
                                     proof_refl(boolean.False)));
    }
  }
  return save(m->rounds, value, 0, t);
}
/* Reduce context plumbing before comparing interpretations. In particular,
 * normalize projections AFTER reducing a context extension; comparing whole
 * environments instead would incorrectly demand pair eta. */
typedef struct {
  Symbol value;
  ThmBody h;
  Theorem definition, prefix, first;
  enum { NORMAL_START, NORMAL_TRANS, NORMAL_ENV, NORMAL_BODY,
         NORMAL_FIRST, NORMAL_SECOND } state;
} NormalFrame;
static void normal_push(NormalFrame **frames, size_t *count, size_t *capacity,
                        Symbol value) {
  if (*count == *capacity) {
    size_t next = *capacity ? 2 * *capacity : 64;
    theory_require(next > *capacity && next <= SIZE_MAX / sizeof(**frames),
                   "model normalization stack capacity");
    NormalFrame *grown = realloc(*frames, next * sizeof(**frames));
    theory_require(grown != NULL, "model normalization stack allocation");
    *frames = grown; *capacity = next;
  }
  (*frames)[(*count)++] = (NormalFrame){.value = value};
}
static Theorem normal(ExtraModel *m, Symbol value) {
  /* Context reassociation can take more steps than the input formula's depth.
   * Keep pending compositions on the heap instead of imposing a 512-frame
   * C recursion limit. Each completed subproblem keeps its existing memo. */
  NormalFrame *frames = NULL;
  size_t count = 0, capacity = 0;
  Theorem result = 0;
  normal_push(&frames, &count, &capacity, value);
#define NORMAL_DESCEND(child, continuation) do { \
  Symbol next = (child); f->state = (continuation); \
  normal_push(&frames, &count, &capacity, next); goto next_frame; \
} while (0)
  while (count) {
    NormalFrame *f = frames + count - 1;
    ThmBody h = f->h;
    switch (f->state) {
    case NORMAL_START: {
      result = find(m->normal, f->value, 0);
      if (result) { --count; goto next_frame; }
      TheoryNode node = theory_node(f->value);
      f->prefix = proof_refl(f->value);
      if (!node.definition || f->value <= Y || node.constant) goto complete;
      f->definition = node.definition;
      f->h = h = *get_thm(node.definition);
      Theorem update = model_update_application(h.f, h.x, h.y);
      if (update) {
        f->prefix = proof_equation_symm(update);
        NORMAL_DESCEND(get_thm(f->prefix)->f, NORMAL_TRANS);
      }
      if (h.f == context.Comp || h.f == context.Let) {
        if (h.f == context.Comp) {
          if (h.y == context.Id) {
            f->prefix = ctx_right_identity(h.x);
            NORMAL_DESCEND(h.x, NORMAL_TRANS);
          }
          TheoryNode left = theory_node(h.x);
          if (left.definition) {
            ThmBody a = *get_thm(left.definition);
            if (a.f == context.Comp || a.f == context.Lift) {
              Symbol map = a.f == context.Lift ? context.Tail : a.y;
              Theorem t = a.f == context.Lift ?
                  proof_congruence(context.Comp, proof_expand(context.Lift, a.x, a.y),
                                   proof_refl(h.y)) : proof_refl(f->value);
              f->prefix = proof_trans(t, ctx_associative(a.x, map, h.y));
              NORMAL_DESCEND(get_thm(f->prefix)->f, NORMAL_TRANS);
            }
          }
          NORMAL_DESCEND(h.y, NORMAL_ENV);
        }
        goto compose;
      }
      if (h.f == context.Lift || prover_library_matches(h.f, LIB_KEEP)) {
        f->prefix = m->expand(h.f, h.x, h.y);
        NORMAL_DESCEND(get_thm(f->prefix)->f, NORMAL_TRANS);
      }
      if (h.f == X || h.f == Y) {
        f->prefix = proof_equation(node.definition);
        NORMAL_DESCEND(get_thm(f->prefix)->f, NORMAL_TRANS);
      }
      NORMAL_DESCEND(h.x, NORMAL_FIRST);
    }
    case NORMAL_TRANS:
      f->prefix = proof_trans(f->prefix, result);
      goto complete;
    case NORMAL_ENV:
      if (get_thm(result)->f != h.y) {
        f->prefix = proof_congruence(context.Comp, proof_refl(h.x), result);
        NORMAL_DESCEND(get_thm(f->prefix)->f, NORMAL_TRANS);
      }
      NORMAL_DESCEND(h.x, NORMAL_BODY);
    case NORMAL_BODY:
      if (get_thm(result)->f != h.x) {
        f->prefix = proof_congruence(context.Comp, result, proof_refl(h.y));
        NORMAL_DESCEND(get_thm(f->prefix)->f, NORMAL_TRANS);
      }
      goto compose;
    case NORMAL_FIRST:
      f->first = result;
      if (h.x != h.y) NORMAL_DESCEND(h.y, NORMAL_SECOND);
      /* Equal arguments share their normalization proof. */
      /* fall through */
    case NORMAL_SECOND:
      f->prefix = proof_trans(proof_equation(f->definition),
                             proof_congruence(h.f, f->first, result));
      if (h.f == boolean.P0 || h.f == boolean.P1) {
        Symbol a = get_thm(f->first)->f, b = get_thm(result)->f;
        Theorem app = model_update_application(h.f, a, b);
        if (!app) app = proof_app(h.f, a, b);
        f->prefix = proof_trans(f->prefix, proof_equation_symm(app));
      }
      goto complete;
    }
  compose: {
      Theorem t = h.f == context.Comp ? fol_compose(h.x, h.y) : fol_value(h.x, h.y);
      if (get_thm(t)->f != f->value) {
        f->prefix = t;
        NORMAL_DESCEND(get_thm(t)->f, NORMAL_TRANS);
      }
      /* A Comp environment has already normalized to itself in NORMAL_ENV. */
    }
  complete:
    result = save(m->normal, f->value, 0, f->prefix);
    --count;
  next_frame:;
  }
#undef NORMAL_DESCEND
  free(frames);
  return result;
}
/* round(g) -> eq(ite(g,a,b),a), independent of the problem/model. */
static Theorem select_law(Symbol g, Symbol a, Symbol b) {
  Theorem t = proof_trans(ite_same_then(g, a, b, a), ite_diagonal(g, a));
  return eq_conditional_intro(g, ite(g, a, b), a, t);
}
static Theorem refold(Theorem fact, Theorem left, Theorem right) {
  return logic_rewrite(fact,
                       proof_congruence(equality_axioms.Eq, proof_symm(left),
                                        proof_symm(right)));
}
static Theorem selected(ExtraModel *m, ThmBody h, Symbol *result) {
  if (h.f != conditional.Ite)
    return 0;
  Theorem normalized = 0;
  for (Entry *p = m->gates; p; p = p->next)
    if (p->a == h.x) {
      normalized = proof_refl(h.x);
      break;
    }
  if (!normalized) {
    TheoryNode n = theory_node(h.x);
    if (!n.definition || get_thm(n.definition)->f != boolean.And)
      return 0;
    if (m->context_gates) {
      void (*prepare)(void) = m->context_gates;
      m->context_gates = NULL;
      prepare();
    }
    normalized = normal(m, h.x);
  }
  for (Entry *p = m->gates; p; p = p->next) {
    if (p->a != get_thm(normalized)->f)
      continue;
    Theorem same = normalized;
    ThmBody branches = *get_thm(theory_node(h.y).definition);
    theory_require(branches.f == boolean.Pair, "model selection pair");
    Theorem support = logic_rewrite(p->proof, proof_symm(same));
    support = logic_rewrite(support, rounded(m, h.x));
    static const ProofRecipe recipe = {
        .name = "TPTP known ite guard.v1", .arity = 3, .derive = select_law};
    Theorem e = bool_implication_transitive(
        support, proof_recipe_apply(&recipe, h.x, branches.x, branches.y));
    *result = branches.x;
    return e;
  }
  return 0;
}
static bool primitive(Symbol op) {
  return op == boolean.Not || op == boolean.And || op == boolean.Or ||
         op == boolean.Impl || op == boolean.Pair || op == boolean.P0 ||
         op == boolean.P1 || op == equality_axioms.Eq ||
         op == conditional.Ite || op == conditional.RoundBool;
}
static Theorem quantifier_law(Symbol op, Symbol a, Symbol b, Symbol unused) {
  (void)unused;
  if (op == quantifiers.Choice)
    return quant_choice_equal_body(a, b);
  Theorem propagation = op == quantifiers.All ? quant_all_context(X, Y)
                                              : quant_exists_context(X, Y);
  return binder_extensionality((BinderPropagation){op, propagation}, a, b);
}
static Entry *operator_info(ExtraModel *m, Symbol operation) {
  for (Entry *p = m->operators[hash(operation, 0)]; p; p = p->next)
    if (p->a == operation)
      return p;
  return NULL;
}
void extra_model_operator(ExtraModel *m, Symbol operation, Symbol baseline,
                          bool unary_op) {
  theory_require(!m->baseline || m->baseline == baseline,
                 "fixed agreement baseline");
  m->baseline = baseline;
  if (operator_info(m, operation))
    return;
  Entry *p = malloc(sizeof(*p));
  theory_require(p != NULL, "agreement operator");
  size_t slot = hash(operation, 0);
  *p = (Entry){operation, unary_op, 0, m->operators[slot]};
  m->operators[slot] = p;
}
static Theorem compare(ExtraModel *, Symbol, Symbol, unsigned);
/* Keep X free in the cached theorem. Instantiating it changes only the
 * object argument; the fixed baseline and symbolic extra slot stay untouched.
 */
static Theorem operator_agreement(ExtraModel *m, Symbol a, Symbol b, ThmBody x,
                                  ThmBody y, unsigned depth) {
  if (!x.f || x.f != y.f || m->deriving == x.f)
    return 0;
  Entry *op = operator_info(m, x.f);
  if (!op)
    return 0;
  bool unary_op = op->b != 0;
  Symbol d = unary_op ? x.x : x.y, e = unary_op ? y.x : y.y;
  if (d == e)
    return 0;
  if (d == m->data && e == m->baseline)
    return logic_eq_symmetry(operator_agreement(m, b, a, y, x, depth));
  if (d != m->baseline || e != m->data)
    return 0;
  Theorem law = find(m->agreements, x.f, 0);
  if (!law) {
    ++m->stats.agreements;
    Symbol previous = m->deriving;
    m->deriving = x.f;
    Theorem l = m->expand(x.f, unary_op ? m->baseline : X, m->baseline);
    Theorem r = m->expand(x.f, unary_op ? m->data : X, m->data);
    law = refold(compare(m, get_thm(l)->f, get_thm(r)->f, depth + 1), l, r);
    m->deriving = previous;
    law = save(m->agreements, x.f, 0, law);
  } else
    ++m->stats.agreement_hits;
  Theorem result = law;
  if (!unary_op && x.x != X) {
    result = proof_template_instantiate(proof_equation(law), x.x, Y);
    ThmBody h = *get_thm(theory_node(get_thm(result)->f).definition);
    theory_require(h.f == boolean.Impl && h.x == m->condition,
                   "agreement instance guard");
    result = proof_as_application(result, h.f, h.x, h.y);
  }
  if (!unary_op && x.x != y.x) {
    Theorem args = compare(m, x.x, y.x, depth + 1);
    result = logic_eq_transitive(
        result, bool_implication_transitive(
                    args, m->congruence(x.f, x.x, y.x, m->data)));
  }
  return result;
}
static Theorem compare(ExtraModel *m, Symbol a, Symbol b, unsigned depth) {
  theory_require(depth < 512, "model boundary comparison depth");
  Theorem t = find(m->comparisons, a, b);
  if (t)
    return t;
  Theorem match = a == b ? proof_refl(a) : 0;
  if (match)
    t = exact(m, match);
  else {
    ThmBody x = {0}, y = {0};
    if (theory_node(a).definition)
      x = *get_thm(theory_node(a).definition);
    if (theory_node(b).definition)
      y = *get_thm(theory_node(b).definition);
    Entry *operator_a = operator_info(m, a), *operator_b = operator_info(m, b);
    if (operator_a)
      x = (ThmBody){a, a, X, operator_a->b ? X : Y};
    if (operator_b)
      y = (ThmBody){b, b, X, operator_b->b ? X : Y};
    if (x.f == boolean.P0 || x.f == boolean.P1 || x.f == context.Comp ||
        x.f == context.Let || y.f == boolean.P0 || y.f == boolean.P1 ||
        y.f == context.Comp || y.f == context.Let) {
      Theorem na = normal(m, a), nb = normal(m, b);
      if (get_thm(na)->f != a || get_thm(nb)->f != b) {
        t = refold(compare(m, get_thm(na)->f, get_thm(nb)->f, depth + 1), na,
                   nb);
        return save(m->comparisons, a, b, t);
      }
    }
    Entry *op = x.f == y.f ? operator_info(m, x.f) : NULL;
    if (op && m->canonical && !m->deriving) {
      Symbol ad = op->b ? x.x : x.y, bd = op->b ? y.x : y.y;
      Theorem ca = 0, cb = 0;
      if (ad != m->baseline && ad != m->data) {
        ca = m->canonical(a, x, op->b, m->baseline);
        if (!ca)
          ca = m->canonical(a, x, op->b, m->data);
      }
      if (bd != m->baseline && bd != m->data) {
        cb = m->canonical(b, y, op->b, m->data);
        if (!cb)
          cb = m->canonical(b, y, op->b, m->baseline);
      }
      if (ca || cb) {
        if (!ca)
          ca = proof_refl(a);
        if (!cb)
          cb = proof_refl(b);
        t = refold(compare(m, get_thm(ca)->f, get_thm(cb)->f, depth + 1), ca,
                   cb);
        return save(m->comparisons, a, b, t);
      }
    }
    Theorem agreement = operator_agreement(m, a, b, x, y, depth);
    if (agreement) {
      theory_require(get_thm(agreement)->y == eq_value(a, b),
                     "agreement endpoints");
      return save(m->comparisons, a, b, agreement);
    }
    Symbol next = 0;
    Theorem selection = selected(m, x, &next);
    if (selection)
      t = logic_eq_transitive(selection, compare(m, next, b, depth + 1));
    else if ((selection = selected(m, y, &next)))
      t = logic_eq_transitive(compare(m, a, next, depth + 1),
                              logic_eq_symmetry(selection));
    else if (x.f && x.f == y.f &&
             (x.f == quantifiers.All || x.f == quantifiers.Exists ||
              x.f == quantifiers.Choice)) {
      if (m->context_gates) {
        void (*prepare)(void) = m->context_gates;
        m->context_gates = NULL;
        prepare();
      }
      Symbol all = quant_all(eq_value(x.x, y.x)), w = fol_witness(all, false);
      Theorem left = fol_value(w, x.x), right = fol_value(w, y.x);
      Theorem at = compare(m, get_thm(left)->f, get_thm(right)->f, depth + 1);
      Theorem both = fol_all_intro(all, at);
      ProofRecipe r = {.name = "TPTP model binder comparison.v1",
                       .arity = 2,
                       .parameter = x.f,
                       .derive_for = quantifier_law};
      t = bool_implication_transitive(both,
                                      proof_recipe_apply(&r, x.x, y.x, Y));
    } else if (x.f && x.f == y.f && (x.f == boolean.P0 || x.f == boolean.P1)) {
      Theorem left = proof_equation_symm(proof_app(x.f, x.x, x.y));
      Theorem right = proof_equation_symm(proof_app(y.f, y.x, y.y));
      if (get_thm(left)->f != a || get_thm(right)->f != b) {
        t = logic_eq_transitive(
            exact(m, left),
            compare(m, get_thm(left)->f, get_thm(right)->f, depth + 1));
        t = logic_eq_transitive(t, logic_eq_symmetry(exact(m, right)));
      } else
        t = logic_eq_congruence(x.f, compare(m, x.x, y.x, depth + 1),
                                compare(m, x.y, y.y, depth + 1));
    } else if (x.f && x.f == y.f && primitive(x.f)) {
      Theorem left = compare(m, x.x, y.x, depth + 1),
              right = x.x == x.y && y.x == y.y
                          ? left
                          : compare(m, x.y, y.y, depth + 1);
      t = logic_eq_congruence(x.f, left, right);
    } else if (x.f == context.Let && y.f == context.Let && x.y == y.y) {
      t = bool_implication_transitive(compare(m, x.x, y.x, depth + 1),
                                      eq_let_substitution(x.x, y.x, x.y));
    } else if (x.f && x.f == y.f && x.y == y.y && x.f > Y &&
               x.f != context.Comp && x.f != context.Let) {
      Theorem args = compare(m, x.x, y.x, depth + 1);
      t = bool_implication_transitive(args, m->congruence(x.f, x.x, y.x, x.y));
    } else if (x.f > Y && x.f == y.f && theory_node(x.f).definition &&
               x.f != context.Comp && x.f != context.Let) {
      Theorem left = m->expand(x.f, x.x, x.y), right = m->expand(y.f, y.x, y.y);
      theory_require(get_thm(left)->f != a || get_thm(right)->f != b,
                     "parallel model unfolding progress");
      t = refold(compare(m, get_thm(left)->f, get_thm(right)->f, depth + 1),
                 left, right);
    } else {
      Theorem na = normal(m, a), nb = normal(m, b);
      if (get_thm(na)->f != a || get_thm(nb)->f != b) {
        t = refold(compare(m, get_thm(na)->f, get_thm(nb)->f, depth + 1), na,
                   nb);
        return save(m->comparisons, a, b, t);
      }
      Theorem same = fol_match(a, b);
      if (same)
        t = exact(m, same);
      else {
        /* Open only the differing outer definitions. Context maps are
         * evaluated with proved binder transport before comparing bodies. */
        bool left = x.f && (!y.f || a >= b);
        ThmBody h = left ? x : y;
        Symbol old = left ? a : b;
        theory_require(h.f != 0, "model boundary has incompatible atoms");
        Theorem d = h.f <= Y ? proof_equation(theory_node(old).definition)
                    : h.f == context.Let  ? fol_value(h.x, h.y)
                    : h.f == context.Comp ? fol_compose(h.x, h.y)
                                          : m->expand(h.f, h.x, h.y);
        if (get_thm(d)->f == old) {
          left = !left;
          h = left ? x : y;
          old = left ? a : b;
          theory_require(h.f != 0, "model boundary has incompatible atom");
          d = h.f <= Y             ? proof_equation(theory_node(old).definition)
              : h.f == context.Let ? fol_value(h.x, h.y)
              : h.f == context.Comp ? fol_compose(h.x, h.y)
                                    : m->expand(h.f, h.x, h.y);
        }
        theory_require(get_thm(d)->f != old,
                       "model boundary unfolding progress");
        t = left ? logic_eq_transitive(exact(m, d),
                                       compare(m, get_thm(d)->f, b, depth + 1))
                 : logic_eq_transitive(compare(m, a, get_thm(d)->f, depth + 1),
                                       logic_eq_symmetry(exact(m, d)));
      }
    }
  }
  if (get_thm(t)->y != eq_value(a, b)) {
    ThmBody e = *get_thm(theory_node(get_thm(t)->y).definition);
    theory_require(e.f == equality_axioms.Eq, "model boundary result equality");
    t = logic_rewrite(t, proof_congruence(equality_axioms.Eq, m->match(e.x, a),
                                          m->match(e.y, b)));
  }
  theory_require(get_thm(t)->y == eq_value(a, b),
                 "model boundary comparison endpoints");
  return save(m->comparisons, a, b, t);
}
Theorem extra_model_compare(ExtraModel *m, Symbol a, Symbol b) {
  return compare(m, a, b, 0);
}

Theorem extra_model_round(ExtraModel *m, Symbol a) { return rounded(m, a); }

Theorem extra_model_normal(ExtraModel *m, Symbol a) { return normal(m, a); }

/* Exact matching for the body invariance equation. Visit changed branches
 * first, so lifting an unchanged source assumption never unfolds it. */
static Theorem parameter_equal(ExtraModel *m, Symbol a, Symbol b,
                               unsigned depth) {
  theory_require(depth < 256, "parameter invariance depth");
  if (a == b)
    return proof_refl(a);
  Theorem cached = find(m->parameter_equalities, a, b);
  if (cached)
    return cached;
  TheoryNode an = theory_node(a), bn = theory_node(b);
  if (an.definition && bn.definition) {
    ThmBody x = *get_thm(an.definition), y = *get_thm(bn.definition);
    if (x.f == y.f && x.f > Y) {
      Theorem l = parameter_equal(m, x.x, y.x, depth + 1);
      if (l) {
        Theorem r = x.x == x.y && y.x == y.y
                        ? l
                        : parameter_equal(m, x.y, y.y, depth + 1);
        if (r)
          return save(m->parameter_equalities, a, b,
                      proof_trans(proof_equation(an.definition),
                                  proof_trans(proof_congruence(x.f, l, r),
                                              proof_symm(proof_equation(
                                                  bn.definition)))));
      }
    }
  }
  Theorem na = normal(m, a), nb = normal(m, b);
  Theorem same = fol_match(get_thm(na)->f, get_thm(nb)->f);
  return same ? save(m->parameter_equalities, a, b,
                     proof_trans(na, proof_trans(same, proof_symm(nb))))
              : 0;
}

/* Insert a parameter underneath depth existing binders. An evaluation proves
 * body ** keep^depth(pair(round(e),Id)) = source ** keep^depth(Id).
 * keep^depth(Id) is deliberately not replaced by Id: pair eta is not an axiom.
 * Independent subterms are composed with keep^depth(Tail), without opening
 * them. Analysis is memoized first, then proofs are built only where needed. */
typedef struct {
  Symbol body;
  Theorem evaluation;
  bool dependent;
} ParameterBody;
static Symbol parameter_keep(Symbol map) {
  return term(boolean.Pair, context.Bvar0, ctx_lift(map));
}
static Symbol parameter_map(Symbol base, unsigned depth) {
  while (depth--)
    base = parameter_keep(base);
  return base;
}
static Symbol parameter_round(void) {
  return ite_round(unary(boolean.P1, unary(boolean.P0, Y)));
}
static Theorem parameter_maps_equal(ExtraModel *m, Symbol a, Symbol b) {
  Theorem x = normal(m, a), y = normal(m, b);
  Theorem same = fol_match(get_thm(x)->f, get_thm(y)->f);
  theory_require(same != 0, "parameter context maps");
  return proof_trans(x, proof_trans(same, proof_symm(y)));
}
static ParameterBody parameter_independent(ExtraModel *m, Symbol value,
                                           unsigned depth) {
  Symbol erase = parameter_map(context.Tail, depth),
         map = parameter_map(ctx_extend(parameter_round()), depth),
         id = parameter_map(context.Id, depth), body = ctx_comp(value, erase);
  Theorem t = ctx_associative(value, erase, map);
  t = proof_trans(
      t, proof_congruence(context.Comp, proof_refl(value),
                          parameter_maps_equal(m, ctx_comp(erase, map), id)));
  return (ParameterBody){body, t, false};
}
static Theorem parameter_propagate(Symbol op, Symbol a, Symbol b, Symbol env) {
  if (op == context.Let)
    return ctx_let_context(a, b, env);
  if (op == quantifiers.All)
    return quant_all_context(a, env);
  if (op == quantifiers.Exists)
    return quant_exists_context(a, env);
  if (op == quantifiers.Choice)
    return quant_choice_context(a, env);
  unsigned mask;
  if (fol_fold_signature(op, &mask))
    return fol_fold_context(op, a, b, env);
  return ctx_congruence(op, a, b, env);
}
static ParameterBody parameter_body_impl(ExtraModel *, Symbol, unsigned,
                                         unsigned, bool);
static ParameterBody parameter_body(ExtraModel *m, Symbol value, unsigned depth,
                                    unsigned fuel, bool proof) {
  size_t slot = hash(value, depth);
  ParameterNode *p = m->parameter_bodies[slot];
  while (p && (p->source != value || p->depth != depth))
    p = p->next;
  if (!p) {
    p = calloc(1, sizeof(*p));
    theory_require(p != NULL, "parameter body cache");
    ++m->stats.parameter_nodes;
    p->source = value;
    p->depth = depth;
    p->next = m->parameter_bodies[slot];
    m->parameter_bodies[slot] = p;
    ParameterBody a = parameter_body_impl(m, value, depth, fuel, false);
    p->dependent = a.dependent;
    p->body = a.dependent ? a.body
                          : ctx_comp(value, parameter_map(context.Tail, depth));
    p->ready = true;
  } else
    ++m->stats.parameter_hits;
  theory_require(p->ready, "acyclic parameter body");
  if (proof && !p->evaluation) {
    ParameterBody a = p->dependent
                          ? parameter_body_impl(m, value, depth, fuel, true)
                          : parameter_independent(m, value, depth);
    theory_require(a.body == p->body, "stable parameter body");
    p->evaluation = theory_retain(a.evaluation);
  }
  return (ParameterBody){p->body, p->evaluation, p->dependent};
}
static ParameterBody parameter_body_impl(ExtraModel *m, Symbol value,
                                         unsigned depth, unsigned fuel,
                                         bool proof) {
  theory_require(fuel < 256, "parameter body depth");
  Symbol r = parameter_round(), map = parameter_map(ctx_extend(r), depth),
         id = parameter_map(context.Id, depth);
  Symbol tail = context.Id;
  for (unsigned i = 0; i < depth; ++i)
    tail = ctx_comp(context.Tail, tail);
  Symbol needle = get_thm(normal(m, ctx_comp(r, tail)))->f;
  if (value == needle || value == ctx_comp(r, tail) || (!depth && value == r)) {
    Symbol body = ctx_bvar(depth);
    Theorem t = proof ? parameter_maps_equal(m, ctx_comp(body, map),
                                             ctx_comp(value, id))
                      : 0;
    return (ParameterBody){body, t, true};
  }
  ThmBody h = {0};
  Entry *op = operator_info(m, value);
  if (op)
    h = (ThmBody){value, value, X, op->b ? X : Y};
  else if (theory_node(value).definition)
    h = *get_thm(theory_node(value).definition);
  if (h.f == conditional.Ite &&
      h.y == term(boolean.Pair, boolean.True, boolean.False)) {
    Theorem normalized = normal(m, value);
    if (get_thm(normalized)->f == needle) {
      Symbol body = ctx_bvar(depth);
      Theorem t = proof ? parameter_maps_equal(m, ctx_comp(body, map),
                                               ctx_comp(value, id))
                        : 0;
      return (ParameterBody){body, t, true};
    }
  }
  if (depth && h.f == context.Lift) {
    ParameterBody inner = parameter_body(m, h.x, depth - 1, fuel + 1, proof);
    if (!inner.dependent)
      return proof ? parameter_independent(m, value, depth)
                   : (ParameterBody){0, 0, false};
    if (!proof)
      return (ParameterBody){ctx_lift(inner.body), 0, true};
    Symbol prev = parameter_map(ctx_extend(r), depth - 1),
           pid = parameter_map(context.Id, depth - 1);
    Theorem t = ctx_lift_context(inner.body, prev);
    t = proof_trans(
        t, proof_congruence(context.Lift, inner.evaluation, inner.evaluation));
    t = proof_trans(t, proof_symm(ctx_lift_context(h.x, pid)));
    return (ParameterBody){ctx_lift(inner.body), t, true};
  }
  if (h.f == context.Comp || h.f == context.Lift ||
      prover_library_matches(h.f, LIB_KEEP) || h.f == boolean.P0 ||
      h.f == boolean.P1) {
    Theorem reduction = normal(m, value);
    Symbol reduced = get_thm(reduction)->f;
    if (reduced != value) {
      ParameterBody body = parameter_body(m, reduced, depth, fuel + 1, proof);
      if (proof)
        body.evaluation =
            proof_trans(body.evaluation,
                        proof_congruence(context.Comp, proof_symm(reduction),
                                         proof_refl(id)));
      return body;
    }
  }
  if (operator_info(m, h.f) || h.f == m->condition ||
      h.f == conditional.RoundBool) {
    Theorem expanded = m->expand(h.f, h.x, h.y);
    if (get_thm(expanded)->f != value) {
      ParameterBody body =
          parameter_body(m, get_thm(expanded)->f, depth, fuel + 1, proof);
      if (proof)
        body.evaluation =
            proof_trans(body.evaluation,
                        proof_congruence(context.Comp, proof_symm(expanded),
                                         proof_refl(id)));
      return body;
    }
  }
  if (h.f > Y && h.f != context.Comp && h.f != context.Lift &&
      !prover_library_matches(h.f, LIB_KEEP)) {
    unsigned mask = 0;
    if (h.f == quantifiers.All || h.f == quantifiers.Exists ||
        h.f == quantifiers.Choice)
      mask = 3;
    else if (h.f == context.Let)
      mask = 2;
    else
      fol_fold_signature(h.f, &mask);
    theory_require(mask < 4, "parameter body ordinary argument shape");
    ParameterBody a =
        parameter_body(m, h.x, depth + !!(mask & 1), fuel + 1, proof);
    ParameterBody b =
        h.x == h.y && !!(mask & 1) == !!(mask & 2)
            ? a
            : parameter_body(m, h.y, depth + !!(mask & 2), fuel + 1, proof);
    if (a.dependent || b.dependent) {
      Symbol body = term(h.f, a.body, b.body);
      if (!proof)
        return (ParameterBody){body, 0, true};
      Theorem t = parameter_propagate(h.f, a.body, b.body, map);
      t = proof_trans(t, proof_congruence(h.f, a.evaluation, b.evaluation));
      t = proof_trans(t, proof_symm(parameter_propagate(h.f, h.x, h.y, id)));
      t = proof_trans(t, proof_congruence(context.Comp,
                                          proof_symm(proof_equation(
                                              theory_node(value).definition)),
                                          proof_refl(id)));
      return (ParameterBody){body, t, true};
    }
  }
  return proof ? parameter_independent(m, value, depth)
               : (ParameterBody){0, 0, false};
}

Theorem extra_model_parameter(ExtraModel *m, Symbol current, Symbol baseline) {
  uint64_t start = record_proof_input_steps();
  ++m->stats.parameters;
  Symbol e = unary(boolean.P1, unary(boolean.P0, Y));
  ParameterBody compiled = parameter_body(m, current, 0, 0, true);
  Symbol body = compiled.body;
  Theorem l = proof_trans(proof_expand(context.Let, ite_round(e), body),
                          compiled.evaluation);
  l = proof_trans(l, ctx_right_identity(current));
  Symbol baseline_data = model_update(boolean.True,Y);
  /* Check that the abstract body no longer depends on the extra slot. Then
   * specialize its evaluation theorem, rather than evaluating it a second time.
   * These are boundary-local equations, not a change to the live model. */
  ModelSubstitution *baseline_sub=model_baseline_substitution();
  Theorem invariant = model_substitution_term(baseline_sub,body);
  if (get_thm(invariant)->out != body) {
    Theorem same = parameter_equal(m, body, get_thm(invariant)->out, 0);
    theory_require(same != 0, "parameter body excludes extra slot");
    invariant = proof_as_application(
        proof_trans(same, proof_equation(invariant)), body, X, baseline_data);
  }
  Symbol lhs = get_thm(l)->out;
  Theorem raw = model_substitution_term(baseline_sub,ite_round(e));
  Theorem reduction = ite_true(boolean.True, boolean.False);
  if (get_thm(reduction)->out != get_thm(raw)->out)
    reduction = proof_trans(ite_round_definition(boolean.True), reduction);
  Theorem rounded = proof_as_application(
      proof_trans(proof_symm(reduction), proof_equation(raw)), ite_round(e), X,
      baseline_data);
  Theorem out = proof_app(context.Let, boolean.True, body),
          sub = theory_scratch_reserve(1);
  theory_require(rule_substitute2(theory_node(lhs).definition, rounded,
                                  invariant, out, sub),
                 "parameter evaluated specialization");
  Theorem x = proof_app(X, X, baseline_data),
          y = proof_app(Y, X, baseline_data),
          instance = theory_scratch_reserve(1);
  theory_require(rule_substitute1(l, x, y, sub, instance),
                 "parameter representation specialization");
  Theorem right = model_substitution_term(baseline_sub,current);
  Theorem r =
      proof_trans(proof_equation(instance), proof_symm(proof_equation(right)));
  theory_require(get_thm(r)->f == baseline,
                 "parameter specialization endpoint");
  m->stats.parameter_setup += record_proof_input_steps() - start;
  start = record_proof_input_steps();
  Theorem premise = logic_and_right(logic_assume(m->condition));
  Theorem applied = eq_let_round_true(e, body);
  premise = logic_rewrite(premise, proof_symm(ite_round_definition(e)));
  Theorem result = bool_implication_transitive(premise, applied);
  ThmBody endpoints = *get_thm(theory_node(get_thm(result)->y).definition);
  l = proof_trans(
      proof_congruence(context.Let, ite_round_definition(e), proof_refl(body)),
      l);
  r = proof_trans(fol_equal(endpoints.y, get_thm(r)->out), r);
  result = logic_rewrite(result, proof_congruence(equality_axioms.Eq, l, r));
  result = logic_eq_symmetry(result);
  m->stats.parameter_transport += record_proof_input_steps() - start;
  return save(m->comparisons, baseline, current, result);
}
