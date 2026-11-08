#include "model-substitution.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include <stdlib.h>

/* Replace only the extra slot of ((objects, extra), functions). Keeping this
 * as a constructor makes every branch data value a shared U(e,Y) application. */
static Symbol update;
static ModelSubstitution *baseline;
void model_update_init(void) {
  update = term(boolean.Pair,
                term(boolean.Pair, unary(boolean.P0, unary(boolean.P0, Y)), X),
                unary(boolean.P1, Y));
  proof_recipes_add_constructor(update);
}
Symbol model_update_operator(void) { return update; }
Symbol model_update(Symbol e, Symbol data) { return term(update, e, data); }
ModelSubstitution *model_baseline_substitution(void) {
  if (!baseline)
    baseline = model_substitution_begin(model_update(boolean.True, Y));
  return baseline;
}
void model_update_end(void) {
  if (baseline)
    model_substitution_end(baseline);
  baseline = NULL;
  update = 0;
}
static Theorem update_projection(Symbol op, Symbol e, Symbol data,
                                 Symbol side) {
  Symbol projection = side ? boolean.P1 : boolean.P0;
  Theorem expanded = proof_expand(op, e, data);
  Theorem t = proof_diagonal_congruence(projection, expanded);
  return t;
}
static Theorem update_left(Symbol op, Symbol e, Symbol data, Symbol unused) {
  (void)unused;
  return update_projection(op, e, data, 0);
}
static Theorem update_right(Symbol op, Symbol e, Symbol data, Symbol unused) {
  (void)unused;
  return update_projection(op, e, data, 1);
}
static Theorem update_project(bool second, Symbol e, Symbol data) {
  /* Pack e and data into projections. With the two formals X,Y, U(X,Y)
   * would collapse to U itself and hide the application from the template. */
  ProofRecipe r = {.name = second ? "TPTP model update functions.v1"
                                  : "TPTP model update objects.v1",
                   .arity = 3,
                   .equation = true,
                   .parameter = update,
                   .derive_for = second ? update_right : update_left};
  return proof_recipe_apply(&r, e, data, Y);
}
static Theorem update_overwrite(Symbol op, Symbol a, Symbol b, Symbol data) {
  Symbol inner = term(op, b, data);
  Theorem left = proof_expand(op, a, inner), right = proof_expand(op, a, data);
  Theorem objects =
      proof_diagonal_congruence(boolean.P0, update_project(false, b, data));
  Theorem args = proof_congruence(boolean.Pair, objects, proof_refl(a));
  Theorem t =
      proof_congruence(boolean.Pair, args, update_project(true, b, data));
  return proof_trans(left, proof_trans(t, proof_symm(right)));
}
Theorem model_update_application(Symbol f, Symbol x, Symbol y) {
  if (!update)
    return 0;
  Symbol inner = f == update ? y : x;
  TheoryNode n = theory_node(inner);
  if (!n.definition)
    return 0;
  ThmBody h = *get_thm(n.definition);
  if (h.f != update)
    return 0;
  Theorem t;
  if (f == update) {
    ProofRecipe r = {.name = "TPTP model update overwrite.v1",
                     .arity = 3,
                     .equation = true,
                     .parameter = update,
                     .derive_for = update_overwrite};
    t = proof_recipe_apply(&r, x, h.x, h.y);
  } else if (x == y && (f == boolean.P0 || f == boolean.P1))
    t = update_project(f == boolean.P1, h.x, h.y);
  else
    return 0;
  return proof_as_application(proof_symm(t), f, x, y);
}

typedef struct Node {
  Symbol source, arguments;
  Theorem proof;
  bool expanded;
  struct Node *next;
} Node;
typedef struct Fact {
  ThmBody source;
  bool equation;
  Theorem proof;
  struct Fact *next;
} Fact;
struct ModelSubstitution {
  Symbol data;
  Node **table;
  size_t count, capacity;
  Fact **facts;
  size_t fact_capacity, fact_count;
  ModelSubstitutionStats stats;
};
/* Account a recursive operation once, including its checked child instances. */
typedef struct {
  uint64_t recorded, accounted;
} Cost;
static Cost cost_begin(ModelSubstitution *s) {
  return (Cost){record_proof_input_steps(), s->stats.steps};
}
static void cost_end(ModelSubstitution *s, Cost start) {
  s->stats.steps =
      start.accounted + record_proof_input_steps() - start.recorded;
}
ModelSubstitutionStats model_substitution_stats(const ModelSubstitution *s) {
  ModelSubstitutionStats result = s->stats;
  result.terms = s->count;
  result.facts = s->fact_count;
  return result;
}
static size_t hash(Symbol s, size_t size) {
  s ^= s >> 30;
  s *= UINT64_C(0xbf58476d1ce4e5b9);
  s ^= s >> 27;
  return (s * UINT64_C(0x94d049bb133111eb)) & (size - 1);
}
ModelSubstitution *model_substitution_begin(Symbol data) {
  ModelSubstitution *s = calloc(1, sizeof(*s));
  theory_require(s != NULL, "model substitution allocation");
  s->data = data;
  s->capacity = 256;
  s->table = calloc(s->capacity, sizeof(*s->table));
  s->fact_capacity = 256;
  s->facts = calloc(s->fact_capacity, sizeof(*s->facts));
  theory_require(s->table != NULL && s->facts != NULL,
                 "model substitution table");
  return s;
}
static Theorem save(ModelSubstitution *s, Symbol source, Symbol arguments,
                    Theorem proof, bool expanded) {
  size_t slot = hash(source ^ hash(arguments, s->capacity), s->capacity);
  for (Node *n = s->table[slot]; n; n = n->next)
    if (n->source == source && n->arguments == arguments) {
      theory_require(get_thm(n->proof)->out == get_thm(proof)->out,
                     "stable model substitution normal form");
      n->expanded |= expanded;
      return n->proof;
    }
  if (s->count == s->capacity) {
    size_t capacity = s->capacity * 2;
    theory_require(capacity > s->capacity &&
                       capacity <= SIZE_MAX / sizeof(Node *),
                   "model substitution capacity");
    Node **table = calloc(capacity, sizeof(*table));
    theory_require(table != NULL, "model substitution growth");
    for (size_t i = 0; i < s->capacity; ++i)
      for (Node *n = s->table[i], *next; n; n = next) {
        next = n->next;
        size_t slot = hash(n->source ^ hash(n->arguments, capacity), capacity);
        n->next = table[slot];
        table[slot] = n;
      }
    free(s->table);
    s->table = table;
    s->capacity = capacity;
  }
  Node *n = malloc(sizeof(*n));
  theory_require(n != NULL, "model substitution node");
  slot = hash(source ^ hash(arguments, s->capacity), s->capacity);
  *n =
      (Node){source, arguments, theory_retain(proof), expanded, s->table[slot]};
  s->table[slot] = n;
  ++s->count;
  return n->proof;
}
Theorem model_substitution_term_at(ModelSubstitution *s, Symbol source,
                                   Symbol arguments) {
  for (Node *n =
           s->table[hash(source ^ hash(arguments, s->capacity), s->capacity)];
       n; n = n->next)
    if (n->source == source && n->arguments == arguments) {
      ++s->stats.hits;
      return n->proof;
    }
  Cost cost = cost_begin(s);
  ScratchMark mark = theory_scratch_mark();
  TheoryNode node = theory_node(source);
  Theorem result;
  if (proof_template_constructor(source) || node.constant || !node.definition) {
    result = model_update_application(source, arguments, s->data);
    if (!result)
      result = proof_app(source, arguments, s->data);
  } else {
    ThmBody h = *get_thm(node.definition);
    Theorem x = model_substitution_term_at(s, h.x, arguments),
            y = h.x == h.y ? x : model_substitution_term_at(s, h.y, arguments);
    Theorem app =
        model_update_application(h.f, get_thm(x)->out, get_thm(y)->out);
    if (!app)
      app = proof_app(h.f, get_thm(x)->out, get_thm(y)->out);
    result = theory_scratch_reserve(1);
    theory_require(rule_substitute2(node.definition, x, y, app, result),
                   "shared model term substitution");
  }
  result = save(s, source, arguments, result, false);
  theory_scratch_reset(mark);
  cost_end(s, cost);
  return result;
}
Theorem model_substitution_term(ModelSubstitution *s, Symbol source) {
  return model_substitution_term_at(s, source, X);
}
void model_substitution_define(ModelSubstitution *s, Theorem definition) {
  ThmBody h = *get_thm(definition);
  size_t slot = hash(h.out ^ hash(X, s->capacity), s->capacity);
  for (Node *n = s->table[slot]; n; n = n->next)
    if (n->source == h.out && n->arguments == X && n->expanded) {
      ++s->stats.hits;
      return;
    }
  Cost cost = cost_begin(s);
  Theorem a = model_substitution_term(s, h.x),
          b = model_substitution_term(s, h.y),
          app = proof_app(h.f, get_thm(a)->out, get_thm(b)->out),
          result = theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition, a, b, app, result),
                 "model mask definition substitution");
  save(s, h.out, X, result, true);
  cost_end(s, cost);
}
static size_t fact_hash(ThmBody h, bool equation, size_t capacity) {
  return hash(h.out ^ hash(h.f, capacity) ^ hash(h.x, capacity) ^ h.y ^
                  equation,
              capacity);
}
static Theorem fact_find(ModelSubstitution *s, ThmBody h, bool equation) {
  for (Fact *p = s->facts[fact_hash(h, equation, s->fact_capacity)]; p;
       p = p->next)
    if (p->equation == equation && p->source.out == h.out &&
        p->source.f == h.f && p->source.x == h.x && p->source.y == h.y)
      return p->proof;
  return 0;
}
static Theorem fact_save(ModelSubstitution *s, ThmBody h, bool equation,
                         Theorem proof) {
  if (s->fact_count == s->fact_capacity) {
    size_t capacity = s->fact_capacity * 2;
    theory_require(capacity > s->fact_capacity &&
                       capacity <= SIZE_MAX / sizeof(Fact *),
                   "model fact capacity");
    Fact **table = calloc(capacity, sizeof(*table));
    theory_require(table != NULL, "model fact growth");
    for (size_t i = 0; i < s->fact_capacity; ++i)
      for (Fact *p = s->facts[i], *next; p; p = next) {
        next = p->next;
        size_t slot = fact_hash(p->source, p->equation, capacity);
        p->next = table[slot];
        table[slot] = p;
      }
    free(s->facts);
    s->facts = table;
    s->fact_capacity = capacity;
  }
  Fact *p = malloc(sizeof(*p));
  theory_require(p != NULL, "model fact cache");
  size_t slot = fact_hash(h, equation, s->fact_capacity);
  *p = (Fact){h, equation, theory_retain(proof), s->facts[slot]};
  s->facts[slot] = p;
  ++s->fact_count;
  return p->proof;
}
Theorem model_substitution_equation(ModelSubstitution *s, Theorem equation) {
  ThmBody h = *get_thm(equation);
  theory_require(h.x == X && h.y == Y, "model equation shape");
  Theorem cached = fact_find(s, h, true);
  if (cached) {
    ++s->stats.hits;
    return cached;
  }
  Cost cost = cost_begin(s);

  Theorem x = proof_app(X, X, s->data), y = proof_app(Y, X, s->data),
          out = model_substitution_term(s, h.out),
          rhs = model_substitution_term(s, h.f);
  Theorem result = theory_scratch_reserve(1);
  theory_require(rule_substitute1(equation, x, y, out, result),
                 "shared model equation substitution");
  result = fact_save(
      s, h, true,
      proof_trans(proof_equation(result), proof_symm(proof_equation(rhs))));
  cost_end(s, cost);
  return result;
}
Theorem model_substitution_fact(ModelSubstitution *s, Theorem fact) {
  ThmBody h = *get_thm(fact);
  Theorem cached = fact_find(s, h, false);
  if (cached) {
    ++s->stats.hits;
    return cached;
  }
  Cost cost = cost_begin(s);

  Theorem a = model_substitution_term(s, h.x),
          b = h.x == h.y ? a : model_substitution_term(s, h.y),
          out = model_substitution_term(s, h.out);
  Theorem result = theory_scratch_reserve(1);
  theory_require(rule_substitute1(fact, a, b, out, result),
                 "shared model fact substitution");
  result = fact_save(s, h, false, result);
  cost_end(s, cost);
  return result;
}
void model_substitution_end(ModelSubstitution *s) {
  for (size_t i = 0; i < s->capacity; ++i)
    for (Node *n = s->table[i], *next; n; n = next) {
      next = n->next;
      theory_release(n->proof);
      free(n);
    }
  for (size_t i = 0; i < s->fact_capacity; ++i)
    for (Fact *p = s->facts[i], *next; p; p = next) {
      next = p->next;
      theory_release(p->proof);
      free(p);
    }
  free(s->facts);
  free(s->table);
  free(s);
}
