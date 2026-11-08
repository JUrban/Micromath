#include "cli-file.h"
#include "avatar-plan.h"
#include "extra-model.h"
#include "ir.h"
#include "proof-forms.h"
#include "model-substitution.h"
#include "preprocess.h"
#include "prover/core/cache.h"
#include "prover/core/definition-state.h"
#include "prover/core/library.h"
#include "prover/core/load-axioms.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/setup.h"
#include "prover/core/state.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/binder.h"
#include "prover/logic/fol.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/meet-equality.h"
#include "prover/logic/meet-quant.h"
#include "prover/logic/signed.h"
#include "split-guards.h"
#include "term-layout.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  const char *name;
  size_t arity;
  bool predicate, skolem, abbreviation;
  Symbol component_value;
  Theorem component_bridge, component_reverse;
  IrNode *component; /* AVATAR: universally closed clause, shared SAT atom. */
  Symbol *layout; /* UINT64_MAX for an unused formal parameter. */
  size_t slots;
  Symbol op;
  Theorem input, output;
} Decl;
typedef struct {
  IrNode *name, *binders, *literals, *formula;
  Theorem fact, full_fact;
  SplitGuard *guard; /* Non-null for a mixed FO/split clause. */
  size_t *activation; /* Literal -> sorted guard member, SIZE_MAX for FO. */
  size_t plain_count;
  Symbol full_value;
  bool propositional;
} Step;
typedef struct Binding {
  IrNode *name, *annotation;
  Symbol value;
  Theorem proof;
  bool object;
  unsigned depth;
  struct Binding *next;
} Binding;
static TheoremMetadata metadata;
static Decl *decls;
static size_t decl_count;
static size_t *split_index; /* IR atom -> declaration index + 1. */
static Step *steps;
static size_t step_count;
/* A proof DAG is read once. Release clause facts after their last consumer. */
typedef struct {
  size_t *ids, count;
} Dependencies;
static Dependencies *dependencies;
static size_t *step_index, *last_use, current_record;
static Binding *bindings;
static Symbol C, toU, model_data;
static ModelSubstitution *model_substitution;
static ModelSubstitutionStats model_stats;
static SplitGuards *split_guards;
static SplitGuard *base_guard, *active_split_guard;
static uint64_t split_definition_steps, split_first_order_steps,
                split_propositional_steps;
static size_t split_count, mixed_count, split_propositional_count;
static Decl *split_reference(IrNode *);
static unsigned context_depth;
static TermLayouts *layouts;
static const Ir *input_ir;
static bool *validated_objects;
static size_t layout_slots;
static uint64_t alias_calls, alias_hits, alias_folded, alias_identity;
static size_t abbreviation_count;
typedef struct AliasInstance {
  Decl *decl;
  Symbol model, result, argument;
  Symbol *values;
  struct AliasInstance *next;
} AliasInstance;
static AliasInstance **alias_table;
static size_t alias_capacity, alias_count;

static DefinitionState *definitions;
static FolFold *folds;
static size_t fold_count;
static IrNode *conjecture_record;
static const char *current_step = "header";
static void require(bool, const char *);
static bool show_costs, use_extra_model, use_split_model;
static bool restrict_avatar = true, native_equalities = true;
static bool automatic_avatar=true;
static AvatarPlan avatar_schedule;
/* Passive extra assumptions use the original conditional split replay.
 * Baseline split atoms additionally need agreement laws; only restricted
 * replay instantiates the extra slot at conflict entry. Automatic replay plans
 * those entries before preparation; an individual rewrite never changes it. */
static ExtraModel *extra_model;
static bool model_boundary_prepared;
static uint64_t native_rewrites, branch_entries, branch_entry_steps,
    branch_exit_steps;
static ExtraModelStats branch_model_stats;
static Theorem branch_support,projection_idempotent;
static Symbol baseline_data(void);
static Theorem operator_congruence(Symbol,Symbol,Symbol,Symbol);
static unsigned recipe_depth;
static uint64_t recipe_start, recipe_steps, recipe_last, recipe_library_steps;
static bool recipe_symbol_stack[512];
static void recipe_cost(const ProofRecipe *r, bool entering) {
  uint64_t now = record_proof_input_steps();
  if (recipe_depth && !recipe_symbol_stack[recipe_depth - 1])
    recipe_library_steps += now - recipe_last;
  recipe_last = now;
  if (entering) {
    require(recipe_depth < 512, "recipe profiling depth");
    recipe_symbol_stack[recipe_depth] =
        r->parameter && !prover_foundation_symbol(r->parameter);
    if (!recipe_depth++)
      recipe_start = record_proof_input_steps();
  } else {
    require(recipe_depth != 0, "recipe profiling balance");
    if (!--recipe_depth)
      recipe_steps += record_proof_input_steps() - recipe_start;
  }
}
static void require(bool b, const char *msg) {
  if (!b) {
    fprintf(stderr, "Isinglass step %s: %s\n", current_step, msg);
    exit(1);
  }
}
static void *allocate(size_t n, size_t size) {
  require(!n || size <= SIZE_MAX / n, "allocation size overflow");
  void *p = calloc(n ? n : 1, size);
  require(p != NULL, "allocation failed");
  return p;
}
static Symbol id(const char *key) {
  Symbol s;
  require(theorem_metadata_symbol_id(&metadata, key, &s), key);
  return s;
}
static Theorem lemma(const char *key) {
  Theorem t;
  require(theorem_metadata_theorem_id(&metadata, key, &t), key);
  return t;
}
static char *key(const char *prefix, const char *name) {
  size_t n = strlen(name), p = strlen(prefix);
  require(n <= (SIZE_MAX - p - 1) / 2, "name length");
  char *r = allocate(p + 2 * n + 1, 1);
  memcpy(r, prefix, p);
  for (size_t i = 0; i < n; ++i)
    sprintf(r + p + 2 * i, "%02x", (unsigned char)name[i]);
  return r;
}
static Symbol tuple(const Symbol *s, size_t n) {
  if (!n)
    return X;
  if (n == 1)
    return s[0];
  size_t k = (n + 1) / 2;
  return term(boolean.Pair, tuple(s, k), tuple(s + k, n - k));
}
static void selectors(Symbol root, Symbol *out, size_t n) {
  if (!n)
    return;
  if (n == 1) {
    *out = root;
    return;
  }
  size_t k = (n + 1) / 2;
  selectors(unary(boolean.P0, root), out, k);
  selectors(unary(boolean.P1, root), out + k, n - k);
}
static Symbol neg(Symbol a) {
  if (a == boolean.True)
    return boolean.False;
  if (a == boolean.False)
    return boolean.True;
  Theorem t = theory_node(a).definition;
  if (t && get_thm(t)->f == boolean.Not)
    return get_thm(t)->x;
  return unary(boolean.Not, a);
}
static Decl *declaration(const char *n, size_t arity, bool predicate) {
  for (size_t i = 0; i < decl_count; ++i)
    if (!strcmp(n, decls[i].name)) {
      require(decls[i].arity == arity && decls[i].predicate == predicate,
              "symbol arity/sort mismatch");
      require(decls[i].op != 0 || decls[i].abbreviation,
              "undefined or forward symbol");
      return decls + i;
    }
  require(false, "undeclared source symbol");
  return NULL;
}
/* An unused argument still has to be a well-formed object, but need not
 * allocate a Micromath term. Free-variable scope is checked by compile()'s
 * support key; this cache checks only the stable symbol/sort structure. */
static void validate_object(IrNode *n) {
  if (validated_objects[n->id])
    return;
  if (ir_is(n, "$VAR", 1) || ir_is(n, "$BOUND", 1)) {
  } else if (ir_is(n, "$inhabited", 1)) {
    require(ir_is(n->args[0], "$i", 0), "only individual inhabitant supported");
  } else {
    (void)declaration(n->name, n->n, false);
    for (size_t i = 0; i < n->n; ++i)
      validate_object(n->args[i]);
  }
  validated_objects[n->id] = true;
}
static Binding *binding(IrNode *n, bool object) {
  for (Binding *b = bindings; b; b = b->next)
    if (b->name == n) {
      require(b->object == object, "object/proof binding mismatch");
      return b;
    }
  require(false, "unbound variable or hypothesis");
  return NULL;
}
static bool defined_head(Symbol s, ThmBody *h) {
  for (size_t i = 0; i < decl_count; ++i)
    if (!decls[i].abbreviation && decls[i].op && s == decls[i].op) {
      *h = (ThmBody){s, s, X, decls[i].arity ? Y : X};
      return true;
    }
  if (s == toU) {
    *h = (ThmBody){s, s, X, Y};
    return true;
  }
  if (s <= Y || s == boolean.True || s == boolean.False)
    return false;
  Theorem t = theory_node(s).definition;
  if (!t)
    return false;
  *h = *get_thm(t);
  if (h->f == X || h->f == Y)
    return defined_head(h->f == X ? h->x : h->y, h);
  return true;
}
static Symbol lift(Symbol s, unsigned count) {
  while (count--)
    s = ctx_lift(s);
  return s;
}
/* Keep tuple selectors outside lifts, matching the challenge encoder. */
static Symbol lift_variable(Symbol s, unsigned depth) {
  ThmBody h;
  if (s != context.Bvar0 && defined_head(s, &h) &&
      (h.f == boolean.P0 || h.f == boolean.P1))
    return unary(h.f, lift_variable(h.x, depth));
  return lift(s, depth);
}
static Symbol model(void) {
  Symbol data=model_data?model_data:Y;
  if (!context_depth)
    return data;
  Symbol tail = context.Id;
  for (unsigned i = 0; i < context_depth; ++i)
    tail = tail == context.Id ? context.Tail : ctx_comp(context.Tail, tail);
  return term(boolean.Pair, lift(unary(boolean.P0,data), context_depth),
              ctx_comp(unary(boolean.P1,data),ctx_keep(tail)));
}
static Symbol formula(IrNode *n);
static Symbol object(IrNode *n, bool project);
static Symbol formula_uncached(IrNode *n);
static Symbol object_uncached(IrNode *n, bool project);
/* Cache compilation by the free variables of the IR DAG node, rather than
 * the complete scope. Synthetic scoped annotations are deliberately bypassed.
 */
static Symbol compile(IrNode *n, unsigned mode) {
  if (!layouts || n->id >= input_ir->count || input_ir->nodes[n->id] != n)
    return mode == 2 ? formula_uncached(n) : object_uncached(n, mode == 1);
  TermSupport support = term_support(layouts, n);
  Symbol *values = allocate(support.count, sizeof(*values));
  for (size_t i = 0; i < support.count; ++i) {
    Binding *b = binding(support.variables[i], true);
    require(context_depth >= b->depth, "cached object context scope");
    values[i] = lift_variable(b->value, context_depth - b->depth);
  }
  if(model_substitution) {
    /* Compile one formal template, then apply exactly the same substitution
     * as imported facts. Actual object arguments are plugged atomically. */
    Symbol arguments=tuple(values,support.count);
    Symbol *formal=allocate(support.count,sizeof(*formal));
    selectors(X,formal,support.count);
    Binding *saved=bindings,*generic=allocate(support.count,sizeof(*generic));
    for(size_t i=0;i<support.count;++i) {
      generic[i]=(Binding){.name=support.variables[i],.value=formal[i],
                          .object=true,.depth=context_depth,.next=bindings};
      bindings=generic+i;
    }
    Symbol saved_data=model_data;ModelSubstitution *sub=model_substitution;
    model_data=0;model_substitution=NULL;
    Symbol raw=compile(n,mode);
    model_data=saved_data;model_substitution=sub;bindings=saved;
    Symbol result=get_thm(model_substitution_term_at(sub,raw,arguments))->out;
    free(generic);free(formal);free(values);return result;
  }
  Symbol result, data = model();
  if (!term_layout_lookup(layouts, n, mode, context_depth, data, values,
                          &result)) {
    result = mode == 2 ? formula_uncached(n) : object_uncached(n, mode == 1);
    term_layout_record(layouts, n, mode, context_depth, data, values,
                       layout_slots, result);
  }
  free(values);
  return result;
}
static Symbol formula(IrNode *n) { return compile(n, 2); }
static Symbol object(IrNode *n, bool project) {
  return compile(n, project ? 1 : 0);
}
static uint64_t alias_hash(Decl *d, Symbol data, const Symbol *values) {
  uint64_t h = (uint64_t)(d - decls) * UINT64_C(0x9e3779b97f4a7c15) ^ data;
  for (size_t i = 0; i < d->arity; ++i)
    if (d->layout[i] != UINT64_MAX)
      h = (h ^ values[i]) * UINT64_C(1099511628211);
  return h;
}
static Symbol abbreviation(Decl *d, const Symbol *values) {
  ++alias_calls;
  Symbol data = model();
  if (!alias_capacity || alias_count >= alias_capacity) {
    size_t old = alias_capacity;
    AliasInstance **previous = alias_table;
    alias_capacity = old ? old * 2 : 128;
    alias_table = allocate(alias_capacity, sizeof(*alias_table));
    for (size_t i = 0; i < old; ++i)
      for (AliasInstance *e = previous[i], *next; e; e = next) {
        next = e->next;
        size_t k =
            alias_hash(e->decl, e->model, e->values) & (alias_capacity - 1);
        e->next = alias_table[k];
        alias_table[k] = e;
      }
    free(previous);
  }
  size_t k = alias_hash(d, data, values) & (alias_capacity - 1);
  for (AliasInstance *e = alias_table[k]; e; e = e->next) {
    if (e->decl != d || e->model != data)
      continue;
    bool same = true;
    for (size_t i = 0; i < d->arity; ++i)
      if (d->layout[i] != UINT64_MAX && e->values[i] != values[i])
        same = false;
    if (same) {
      ++alias_hits;
      return e->result;
    }
  }
  bool identity = data == Y;
  for (size_t i = 0; i < d->arity; ++i)
    if (d->layout[i] != UINT64_MAX && d->layout[i] != values[i])
      identity = false;
  Symbol argument = X, result;
  if (identity) {
    result = d->op;
    ++alias_identity;
  } else {
    Symbol *slots = allocate(d->slots, sizeof(*slots));
    selectors(X, slots, d->slots);
    for (size_t i = 0; i < d->slots; ++i)
      for (size_t j = 0; j < d->arity; ++j)
        if (slots[i] == d->layout[j]) {
          slots[i] = values[j];
          break;
        }
    argument = tuple(slots, d->slots);
    free(slots);
    result = term(d->op, argument, data);
    ++alias_folded;
  }
  AliasInstance *e = allocate(1, sizeof(*e));
  *e = (AliasInstance){.decl = d,
                       .model = data,
                       .argument = argument,
                       .result = result,
                       .next = alias_table[k]};
  e->values = allocate(d->arity, sizeof(*e->values));
  if (d->arity)
    memcpy(e->values, values, d->arity * sizeof(*values));
  alias_table[k] = e;
  ++alias_count;
  return result;
}

/* Adjacent equal quantifiers share one balanced tuple binder. */
static Symbol quantified_formula(IrNode *n) {
  const char *kind = n->name;
  IrNode *body = n;
  size_t count = 0;
  while (ir_is(body, kind, 2)) {
    require(!strcmp(body->args[0]->name, "[]") && body->args[0]->n,
            "nonempty quantifier binders");
    count += body->args[0]->n;
    body = body->args[1];
  }
  Binding *saved = bindings, *bs = allocate(count, sizeof(*bs));
  Symbol *values = allocate(count, sizeof(*values));
  selectors(context.Bvar0, values, count);
  ++context_depth;
  size_t at = 0;
  for (IrNode *q = n; q != body; q = q->args[1])
    for (size_t i = 0; i < q->args[0]->n; ++i) {
      IrNode *b = q->args[0]->args[i];
      require(ir_is(b, ":", 2) && ir_is(b->args[0], "$BOUND", 1) &&
                  ir_is(b->args[1], "$i", 0),
              "individual quantifier binder");
      for (size_t j = 0; j < at; ++j)
        require(bs[j].name != b->args[0], "duplicate quantifier binder");
      bs[at] = (Binding){.name = b->args[0],
                         .value = values[at],
                         .object = true,
                         .depth = context_depth,
                         .next = bindings};
      bindings = bs + at++;
    }
  Symbol result = formula(body);
  --context_depth;
  bindings = saved;
  free(values);
  free(bs);
  return !strcmp(kind, "!") ? quant_all(result) : quant_exists(result);
}
typedef struct {
  IrNode **binders, *body;
  size_t count;
  bool exists;
} QuantBlock;
static QuantBlock quant_block(IrNode *n) {
  require(ir_is(n, "!", 2) || ir_is(n, "?", 2), "quantifier syntax required");
  QuantBlock q = {.exists = ir_is(n, "?", 2)};
  const char *kind = n->name;
  while (ir_is(n, kind, 2)) {
    IrNode *bs = n->args[0];
    require(!strcmp(bs->name, "[]") && bs->n, "nonempty quantifier block");
    q.binders = realloc(q.binders, (q.count + bs->n) * sizeof(*q.binders));
    require(q.binders != NULL, "quantifier block allocation");
    for (size_t i = 0; i < bs->n; ++i)
      q.binders[q.count++] = bs->args[i];
    n = n->args[1];
  }
  q.body = n;
  return q;
}
/* Prefix values live outside the remaining packed binder. */
static Symbol residual_formula(QuantBlock *q, const Symbol *prefix,
                               size_t used) {
  require(used <= q->count, "quantifier prefix size");
  size_t rest = q->count - used;
  unsigned depth = context_depth;
  Binding *saved = bindings, *bs = allocate(q->count, sizeof(*bs));
  Symbol *values = allocate(rest, sizeof(*values));
  selectors(context.Bvar0, values, rest);
  if (rest)
    ++context_depth;
  for (size_t i = 0; i < q->count; ++i) {
    IrNode *b = q->binders[i];
    require(ir_is(b, ":", 2) && ir_is(b->args[0], "$BOUND", 1) &&
                ir_is(b->args[1], "$i", 0),
            "individual quantified parameter");
    bs[i] = (Binding){.name = b->args[0],
                      .value = i < used ? prefix[i] : values[i - used],
                      .object = true,
                      .depth = i < used ? depth : context_depth,
                      .next = bindings};
    bindings = bs + i;
  }
  Symbol result = formula(q->body);
  bindings = saved;
  context_depth = depth;
  free(bs);
  free(values);
  return rest ? (q->exists ? quant_exists(result) : quant_all(result)) : result;
}
static Symbol object(IrNode *n, bool project);
static Symbol formula_connective(IrNode *n) {
  if (ir_is(n, "|", 2)) return boolean.Or;
  if (ir_is(n, "&", 2)) return boolean.And;
  if (ir_is(n, "=>", 2)) return boolean.Impl;
  if (ir_is(n, "<=>", 2)) return prover_iff();
  return 0;
}
static Symbol formula_uncached(IrNode *n) {
  if (ir_is(n, "!", 2) || ir_is(n, "?", 2))
    return quantified_formula(n);
  if (ir_is(n, "$true", 0))
    return boolean.True;
  if (ir_is(n, "$false", 0))
    return boolean.False;
  if (ir_is(n, "~", 1))
    return neg(formula(n->args[0]));
  if (ir_is(n, "$=", 3)) {
    require(ir_is(n->args[0], "$i", 0),
            "only individual equality is supported");
    return eq_value(object(n->args[1], true), object(n->args[2], true));
  }
  Symbol op = formula_connective(n);
  if (op)
    return term(op, formula(n->args[0]), formula(n->args[1]));
  Decl *d = declaration(n->name, n->n, true);
  if (use_split_model && d->component) {
    if(!context_depth)return d->op;
    Symbol saved=model_data;model_data=0;
    Symbol result=abbreviation(d,NULL);model_data=saved;return result;
  }
  Symbol *a = allocate(n->n, sizeof(*a));
  for (size_t i = 0; i < n->n; ++i) {
    if (d->abbreviation && d->layout[i] == UINT64_MAX) {
      validate_object(n->args[i]);
      a[i] = X;
    } else
      a[i] = object(n->args[i], false);
  }
  Symbol out = d->abbreviation ? abbreviation(d, a)
               : n->n          ? term(d->op, tuple(a, n->n), model())
                               : unary(d->op, model());
  free(a);
  return out;
}
static Symbol object_uncached(IrNode *n, bool project) {
  if (ir_is(n, "$VAR", 1) || ir_is(n, "$BOUND", 1)) {
    Binding *b = binding(n, true);
    require(context_depth >= b->depth, "object context scope");
    Symbol value = lift_variable(b->value, context_depth - b->depth);
    return project ? term(toU, value, model()) : value;
  }
  if (ir_is(n, "$inhabited", 1)) {
    require(ir_is(n->args[0], "$i", 0), "only individual inhabitant supported");
    return term(toU, boolean.False, model());
  }
  Decl *d = declaration(n->name, n->n, false);
  Symbol *a = allocate(n->n, sizeof(*a));
  for (size_t i = 0; i < n->n; ++i) {
    if (d->abbreviation && d->layout[i] == UINT64_MAX) {
      validate_object(n->args[i]);
      a[i] = X;
    } else
      a[i] = object(n->args[i], false);
  }
  Symbol out = d->abbreviation ? abbreviation(d, a)
               : n->n          ? term(d->op, tuple(a, n->n), model())
                               : unary(d->op, model());
  free(a);
  return out;
}
/* Proof terms distinguish ~ ~ A as a function type, even though the
 * signed kernel judgement immediately simplifies its Boolean value. */
static Symbol formula_type(IrNode *n) {
  if (ir_is(n, "~", 1))
    return unary(boolean.Not, formula_type(n->args[0]));
  if (ir_is(n, "=>", 2))
    return term(boolean.Impl, formula_type(n->args[0]),
                formula_type(n->args[1]));
  return formula(n);
}
static Symbol canonical_type(Symbol type) {
  ThmBody h;
  if (defined_head(type, &h) && h.f == boolean.Not)
    return neg(canonical_type(h.x));
  return type;
}
static bool connective(Symbol op) {
  return op == boolean.Not || op == boolean.Or || op == boolean.And ||
         op == boolean.Impl || prover_library_matches(op, LIB_IFF);
}
/* Canonicalize the retraction boundary: function arguments are projected;
 * projected object results and already projected variables are not projected
 * twice. Every removal is justified by a saved kernel equation. */
static Theorem *normal_cache;
static size_t normal_capacity;
static Symbol *normal_touched;
static size_t normal_count, normal_touched_capacity;
static void clear_normalization(void) {
  while (normal_count) {
    Symbol s = normal_touched[--normal_count];
    normal_cache[s] = 0;
  }
}
static Theorem normalize(Symbol s);
static Decl *operator_decl(Symbol op) {
  for (size_t i = 0; i < decl_count; ++i)
    if (!decls[i].abbreviation && decls[i].op == op)
      return decls + i;
  return NULL;
}
static Theorem expand_operator(Symbol, Symbol, Symbol);
static bool abbreviation_operator(Symbol op) {
  for (size_t i = 0; i < decl_count; ++i)
    if (decls[i].abbreviation && decls[i].op == op)
      return true;
  return false;
}
/* Folded context transport at ctxId is an identity for BOTH model shapes.
 * Use this cached equation rather than asking general binder equality to
 * unfold a projected operator and rediscover the same fact at every call. */
static Theorem model_identity(Symbol op,Symbol a,Symbol data,Symbol unused) {
  (void)unused;
  bool unary_op=theory_node(op).unary!=0;
  Symbol first=unary_op?data:a,call=term(op,first,data);
  Theorem t=proof_trans(proof_symm(ctx_right_identity(call)),fol_fold_context(op,first,data,context.Id));
  ThmBody rhs=*get_thm(theory_node(get_thm(t)->f).definition);
  Theorem x=unary_op?proof_refl(rhs.x):ctx_right_identity(a),y=unary_op?ctx_right_identity(data):proof_refl(rhs.y);
  t=proof_trans(t,proof_congruence(op,x,y));
  rhs=*get_thm(theory_node(get_thm(t)->f).definition);
  t=proof_trans(t,proof_equation_symm(proof_app(op,rhs.x,rhs.y)));
  return t;
}
static Theorem canonical_model_at(Symbol value,ThmBody h,bool unary_op,Symbol desired) {
  Symbol actual=unary_op?h.x:h.y;
  if(!extra_model)extra_model=extra_model_begin(C,desired,expand_operator,fol_equal,operator_congruence);
  Symbol rebased=term(boolean.Pair,ctx_comp(unary(boolean.P0,desired),context.Id),
                       ctx_comp(unary(boolean.P1,desired),ctx_keep(context.Id)));
  Theorem a=extra_model_normal(extra_model,actual),b=extra_model_normal(extra_model,rebased);
  Theorem same=fol_match(get_thm(a)->f,get_thm(b)->f);
  if(!same)return 0;
  same=proof_trans(a,proof_trans(same,proof_symm(b)));
  Theorem t=proof_congruence(h.f,unary_op?same:proof_refl(h.x),same);
  t=proof_trans(proof_equation(theory_node(value).definition),t);
  ProofRecipe r={.name="TPTP model identity context.v1",.arity=2,.parameter=h.f,.derive_for=model_identity,.equation=true};
  Theorem identity=proof_recipe_apply(&r,h.x,desired,Y);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(identity)->f));
  return proof_trans(t,proof_symm(identity));
}
/* Symbol laws retain their original-Y templates. Specialize only the laws
 * actually used in this branch; the model cache owns their checked instances. */
static Theorem model_equation(Theorem t) {
  return model_substitution?model_substitution_equation(model_substitution,t):t;
}
static Symbol model_value(Symbol s) {
  return model_substitution?get_thm(model_substitution_term(model_substitution,s))->out:s;
}
static Theorem model_fact(Theorem t) {
  return model_substitution?model_substitution_fact(model_substitution,t):t;
}
static Theorem normalize_uncached(Symbol s) {
  if (use_split_model)
    for (size_t i = 0; i < decl_count; ++i)
      if (decls[i].component && s == decls[i].op)
        return proof_refl(s);
  ThmBody h;
  if (!defined_head(s, &h))
    return proof_refl(s);
  if (h.f == signed_filter(true)) {
    Theorem expanded = proof_expand(h.f, h.x, h.y);
    return proof_trans(expanded, normalize(get_thm(expanded)->f));
  }
  Decl *d = operator_decl(h.f);
  if (!d && abbreviation_operator(h.f)) {
    Theorem expanded =
        proof_equation_symm(proof_template_substitute(h.f, h.x, h.y));
    if (get_thm(expanded)->out != s)
      expanded = proof_trans(fol_equal(s, get_thm(expanded)->out), expanded);
    if (get_thm(expanded)->f != s)
      return proof_trans(expanded, normalize(get_thm(expanded)->f));
  }
  if (!d && h.f != toU && h.f != equality_axioms.Eq && !connective(h.f) &&
      h.f != boolean.Pair && h.f != boolean.P0 && h.f != boolean.P1)
    return proof_refl(s);
  if ((d && !d->arity && h.x != (model_data ? model_data : Y)) ||
      ((d || h.f == toU) && (!d || d->arity) &&
       h.y != (model_data ? model_data : Y))) {
    Theorem canonical=canonical_model_at(s,h,d&&!d->arity,model_data?model_data:Y);
    return canonical?proof_trans(canonical,normalize(get_thm(canonical)->f)):proof_refl(s);
  }
  if (d && d->skolem) {
    Theorem expanded = expand_operator(h.f, h.x, h.y);
    ThmBody body;
    if (defined_head(get_thm(expanded)->f, &body) && body.f == context.Let)
      expanded = proof_trans(expanded, fol_value(body.x, body.y));
    return proof_trans(expanded, normalize(get_thm(expanded)->f));
  }
  Theorem a = normalize(h.x), b = h.x == h.y ? a : normalize(h.y);
  Theorem t = proof_congruence(h.f, a, b);
  Symbol value = get_thm(t)->f;
  if (get_thm(t)->out != s)
    t = proof_trans(fol_equal(s, get_thm(t)->out), t);
  if (h.f == toU && get_thm(b)->f == (model_data?model_data:Y)) {
    ThmBody inner;
    Symbol v = get_thm(a)->f;
    if (defined_head(v, &inner)) {
      Decl *target = operator_decl(inner.f);
      Theorem law = 0;
      if (inner.f == toU && inner.y == (model_data?model_data:Y))
        law = proof_template_instantiate(model_equation(projection_idempotent),
                                         inner.x, Y);
      else if (target && !target->predicate && inner.y == (model_data?model_data:Y))
        law = proof_template_instantiate(model_equation(target->output),
                                         target->arity ? inner.x : X, Y);
      if (law) {
        if (get_thm(law)->out != value)
          law = proof_trans(fol_equal(value, get_thm(law)->out), law);
        return proof_trans(t, law);
      }
    }
  }
  if (d && d->arity && get_thm(b)->f == (model_data?model_data:Y)) {
    Theorem law = proof_template_instantiate(model_equation(d->input), get_thm(a)->f, Y);
    if (get_thm(law)->f != value)
      law = proof_trans(law, fol_equal(get_thm(law)->f, value));
    t = proof_trans(t, proof_symm(law));
    ThmBody projected;
    require(defined_head(get_thm(t)->f, &projected) && projected.f == d->op,
            "input retraction shape");
    return proof_trans(
        t, proof_congruence(d->op, normalize(projected.x), proof_refl(model_data?model_data:Y)));
  }
  return t;
}
static Theorem normalize(Symbol s) {
  if (s < normal_capacity && normal_cache[s])
    return normal_cache[s];
  Theorem result = normalize_uncached(s);
  if (s >= normal_capacity) {
    size_t old = normal_capacity, n = old ? old : 1024;
    while (n <= s) {
      require(n <= SIZE_MAX / 2, "normalization cache size");
      n *= 2;
    }
    normal_cache = realloc(normal_cache, n * sizeof(*normal_cache));
    require(normal_cache != NULL, "normalization cache");
    memset(normal_cache + old, 0, (n - old) * sizeof(*normal_cache));
    normal_capacity = n;
  }
  if (normal_count == normal_touched_capacity) {
    normal_touched_capacity =
        normal_touched_capacity ? 2 * normal_touched_capacity : 128;
    normal_touched = realloc(normal_touched,
                             normal_touched_capacity * sizeof(*normal_touched));
    require(normal_touched != NULL, "normalization scope");
  }
  normal_touched[normal_count++] = s;
  normal_cache[s] = result;
  return result;
}
/* Local proof-side traversals must respect sharing too: unequal branches
 * can share a large descendant (e.g. a Fibonacci DAG). */
typedef struct {
  Symbol key;
  uint64_t value;
} WalkEntry;
typedef struct {
  WalkEntry *entries;
  size_t capacity, count;
} WalkMemo;
static size_t walk_hash(Symbol s) {
  s ^= s >> 30;
  s *= UINT64_C(0xbf58476d1ce4e5b9);
  s ^= s >> 27;
  return (size_t)s;
}
static WalkEntry *walk_entry(WalkMemo *m, Symbol s) {
  if (!m->capacity || m->count * 2 >= m->capacity) {
    size_t size = m->capacity ? m->capacity * 2 : 32;
    WalkEntry *entries = allocate(size, sizeof(*entries));
    for (size_t i = 0; i < m->capacity; ++i)
      if (m->entries[i].key) {
        WalkEntry e = m->entries[i];
        size_t k = walk_hash(e.key - 1) & (size - 1);
        while (entries[k].key)
          k = (k + 1) & (size - 1);
        entries[k] = e;
      }
    free(m->entries);
    m->entries = entries;
    m->capacity = size;
  }
  size_t k = walk_hash(s) & (m->capacity - 1);
  while (m->entries[k].key && m->entries[k].key != s + 1)
    k = (k + 1) & (m->capacity - 1);
  if (!m->entries[k].key) {
    m->entries[k].key = s + 1;
    ++m->count;
  }
  return m->entries + k;
}
static void atoms(Symbol s, Symbol **out, size_t *n, size_t *cap,
                  WalkMemo *seen, bool opaque) {
  WalkEntry *entry = walk_entry(seen, s);
  if (entry->value)
    return;
  entry->value = 1;
  if (s == boolean.True || s == boolean.False)
    return;
  ThmBody h;
  if ((!opaque || !abbreviation_operator(s)) && defined_head(s, &h) &&
      connective(h.f)) {
    atoms(h.x, out, n, cap, seen, opaque);
    if (h.x != h.y)
      atoms(h.y, out, n, cap, seen, opaque);
    return;
  }
  if (*n == *cap) {
    *cap = *cap ? 2 * *cap : 16;
    *out = realloc(*out, *cap * sizeof(**out));
    require(*out != NULL, "atom allocation");
  }
  (*out)[(*n)++] = s;
}
/* Lookup is bounded by the split vocabulary, not by the number of visited
 * terms. Failed lookups do not insert entries. */
static WalkMemo split_atoms;
static bool contains_split_atom(const Symbol *atoms, size_t count) {
  if (!split_atoms.capacity)
    return false;
  for (size_t i = 0; i < count; ++i) {
    size_t k = walk_hash(atoms[i]) & (split_atoms.capacity - 1);
    while (split_atoms.entries[k].key) {
      if (split_atoms.entries[k].key == atoms[i] + 1)
        return true;
      k = (k + 1) & (split_atoms.capacity - 1);
    }
  }
  return false;
}
static Theorem orient_walk(Symbol s, WalkMemo *memo);
static Theorem orient_uncached(Symbol s, WalkMemo *memo) {
  ThmBody h;
  if (!defined_head(s, &h))
    return proof_refl(s);
  if (h.f == equality_axioms.Eq && h.x > h.y)
    return eq_symmetric_values(h.x, h.y);
  if (!connective(h.f))
    return proof_refl(s);
  Theorem a = orient_walk(h.x, memo),
          b = h.x == h.y ? a : orient_walk(h.y, memo),
          t = proof_congruence(h.f, a, b);
  if (get_thm(t)->out != s)
    t = proof_trans(proof_equation(theory_node(s).definition), t);
  return t;
}
static Theorem orient_walk(Symbol s, WalkMemo *memo) {
  uint64_t found = walk_entry(memo, s)->value;
  if (found)
    return found;
  Theorem result = orient_uncached(s, memo);
  walk_entry(memo, s)->value = result;
  return result;
}
static Theorem orient(Symbol s) {
  WalkMemo memo = {0};
  Theorem result = orient_walk(s, &memo);
  free(memo.entries);
  return result;
}
static Theorem formula_equal(Symbol, Symbol);
static Theorem object_equal(Symbol a, Symbol b) {
  Theorem matched = fol_match(a, b);
  if (matched)
    return matched;
  ThmBody x, y;
  require(defined_head(a, &x) && defined_head(b, &y) && x.f == y.f,
          "matching object heads");
  if (x.f == quantifiers.Choice) {
    Symbol all = quant_all(eq_value(x.x, y.x)), w = fol_witness(all, false);
    Theorem left = fol_value(w, x.x), right = fol_value(w, y.x);
    Theorem same = formula_equal(get_thm(left)->f, get_thm(right)->f);
    Theorem truth = proof_equation(eq_introduce(same));
    Theorem evaluated = fol_evaluate(w, eq_value(x.x, y.x));
    truth =
        proof_trans(truth, fol_equal(get_thm(truth)->f, get_thm(evaluated)->f));
    truth =
        logic_close(fol_all_intro(all, logic_from_truth(boolean.True, truth)));
    Theorem result =
        bool_apply_implication(quant_choice_equal_body(x.x, y.x), truth);
    return eq_eliminate(proof_as_application(result, equality_axioms.Eq, a, b));
  }
  Theorem first = object_equal(x.x, y.x),
          second = x.x == x.y && y.x == y.y ? first : object_equal(x.y, y.y);
  return proof_congruence(x.f, first, second);
}
static Theorem equal(Symbol a, Symbol b) {
  if (a == b)
    return proof_refl(a);
  /* Treat shared first-order subterms as atoms before opening definitions.
   * In particular, continuation conversion must not walk an abbreviation's
   * potentially enormous object body merely to prove ~~P = P. */
  if (abbreviation_count || (use_split_model && split_count)) {
    ScratchMark mark = theory_scratch_mark();
    Symbol *as = NULL;
    size_t n = 0, capacity = 0;
    WalkMemo seen = {0};
    atoms(a, &as, &n, &capacity, &seen, true);
    atoms(b, &as, &n, &capacity, &seen, true);
    free(seen.entries);
    Theorem result = 0;
    /* A split elsewhere must not trigger failed Boolean proof searches on
     * unrelated first-order formulas awaiting context normalization. */
    BooleanStatus status =
        abbreviation_count || contains_split_atom(as, n)
            ? boolean_equal(a, b, n, as, BOOLEAN_DEFAULT_BUDGET, &result)
            : BOOLEAN_UNSUPPORTED;
    free(as);
    if (status == BOOLEAN_PROVED)
      return theory_scratch_return(mark, result);
    theory_scratch_reset(mark);
  }
  Theorem x = normalize(a), y = normalize(b);
  x = proof_trans(x, orient(get_thm(x)->f));
  y = proof_trans(y, orient(get_thm(y)->f));
  Symbol ax = get_thm(x)->f, by = get_thm(y)->f;
  ThmBody hx, hy;
  if (defined_head(ax, &hx) && defined_head(by, &hy) &&
      hx.f == equality_axioms.Eq && hy.f == hx.f &&
      (hx.x == hy.x || hx.y == hy.y || hx.x == hy.y || hx.y == hy.x)) {
    bool flip = (hx.x == hy.y || hx.y == hy.x) && hx.x != hy.x && hx.y != hy.y;
    Theorem middle =
        proof_congruence(hx.f, object_equal(hx.x, flip ? hy.y : hy.x),
                         object_equal(hx.y, flip ? hy.x : hy.y));
    if (flip)
      middle = proof_trans(middle, eq_symmetric_values(hy.y, hy.x));
    return proof_trans(proof_trans(x, middle), proof_symm(y));
  }
  Symbol *as = NULL;
  size_t n = 0, cap = 0;
  WalkMemo seen = {0};
  atoms(ax, &as, &n, &cap, &seen, false);
  atoms(by, &as, &n, &cap, &seen, false);
  free(seen.entries);
  Theorem middle = boolean_equation(ax, by, n, as);
  free(as);
  Theorem result = proof_trans(proof_trans(x, middle), proof_symm(y));
  return result;
}
/* Align closed formulas by proving equivalence at actual witnesses. Boolean
 * reassociation is then local to a quantifier-free evaluated body. */
static Theorem negative_universal(Symbol);
static Theorem formula_head(Symbol s) {
  Theorem result = proof_refl(s);
  for (unsigned i = 0; i < 64; ++i) {
    ThmBody h;
    Symbol value = get_thm(result)->f;
    if (defined_head(value,&h) && h.f==boolean.Impl && h.y==boolean.False) {
      result=proof_trans(result,equal(value,neg(h.x)));
      continue;
    }
    if (defined_head(value, &h) && h.f == boolean.Not) {
      ThmBody inner;
      if (defined_head(h.x, &inner) && inner.f == quantifiers.All) {
        Theorem dual = negative_universal(h.x);
        if (get_thm(dual)->out != value)
          dual = proof_trans(fol_equal(value, get_thm(dual)->out), dual);
        result = proof_trans(result, dual);
        continue;
      }
      if (defined_head(h.x, &inner) && inner.f == boolean.Not) {
        Theorem double_not = proof_equation_symm(
            proof_instantiate(boolean.involution, inner.x, Y));
        if (get_thm(double_not)->out != value)
          double_not = proof_trans(fol_equal(value, get_thm(double_not)->out),
                                   double_not);
        result = proof_trans(result, double_not);
        continue;
      }
    }
    if (!defined_head(value, &h) || connective(h.f) ||
        h.f == equality_axioms.Eq || h.f == quantifiers.All ||
        h.f == quantifiers.Exists || operator_decl(h.f) ||
        !theory_node(h.f).definition)
      return result;
    Theorem step = h.f == context.Comp  ? fol_compose(h.x, h.y)
                   : h.f == context.Let ? fol_value(h.x, h.y)
                                        : expand_operator(h.f, h.x, h.y);
    if (get_thm(step)->out != value)
      step = proof_trans(fol_equal(value, get_thm(step)->out), step);
    result = proof_trans(result, step);
  }
  require(false, "formula unfolding depth");
  return 0;
}
static bool quantified_walk(Symbol s, WalkMemo *memo);
static bool quantified_uncached(Symbol s, WalkMemo *memo) {
  ThmBody h;
  if (!defined_head(s, &h))
    return false;
  if (h.f == quantifiers.All || h.f == quantifiers.Exists ||
      h.f == quantifiers.AllImpl || h.f == quantifiers.ExistsAnd)
    return true;
  if (h.f == context.Comp)
    return quantified_walk(h.x, memo);
  return connective(h.f) && (quantified_walk(h.x, memo) ||
                             (h.x != h.y && quantified_walk(h.y, memo)));
}
static bool quantified_walk(Symbol s, WalkMemo *memo) {
  uint64_t found = walk_entry(memo, s)->value;
  if (found)
    return found == 2;
  bool result = quantified_uncached(s, memo);
  walk_entry(memo, s)->value = result ? 2 : 1;
  return result;
}
static bool quantified_part(Symbol s) {
  WalkMemo memo = {0};
  bool result = quantified_walk(s, &memo);
  free(memo.entries);
  return result;
}
static Theorem formula_equal(Symbol a, Symbol b) {
  if (a == b)
    return proof_refl(a);
  if (use_split_model && split_count) {
    Symbol *as=NULL;size_t n=0,cap=0;WalkMemo seen={0};Theorem result=0;
    atoms(a,&as,&n,&cap,&seen,true);atoms(b,&as,&n,&cap,&seen,true);
    BooleanStatus status =
        contains_split_atom(as, n)
            ? boolean_equal(a, b, n, as, BOOLEAN_DEFAULT_BUDGET, &result)
            : BOOLEAN_UNSUPPORTED;
    free(as);free(seen.entries);if(status==BOOLEAN_PROVED)return result;
  }
  if(model_substitution) {
    Theorem x=normalize(a),y=normalize(b);
    if(get_thm(x)->f!=a || get_thm(y)->f!=b)
      return proof_trans(x,proof_trans(formula_equal(get_thm(x)->f,get_thm(y)->f),proof_symm(y)));
  }
  Theorem matched = fol_match(a, b);
  if (matched)
    return matched;
  Theorem left = formula_head(a), right = formula_head(b);
  Symbol x = get_thm(left)->f, y = get_thm(right)->f;
  ThmBody hx, hy;
  Theorem middle;
  bool heads = defined_head(x, &hx) && defined_head(y, &hy);
  if (heads && hx.f == hy.f &&
      (hx.f == quantifiers.All || hx.f == quantifiers.Exists)) {
    bool exists = hx.f == quantifiers.Exists;
    Theorem directions[2];
    for (unsigned i = 0; i < 2; ++i) {
      Symbol source = i ? y : x, target = i ? x : y;
      Symbol w = fol_witness(exists ? source : target, exists);
      Theorem start = exists ? fol_exists_eliminate(logic_assume(source))
                             : fol_all_eliminate(logic_assume(source), w);
      Symbol evaluated = get_thm(fol_evaluate(w, fol_body(target, exists)))->f;
      start = logic_rewrite(start, formula_equal(get_thm(start)->y, evaluated));
      directions[i] = exists ? fol_exists_intro(target, w, start)
                             : fol_all_intro(target, start);
    }
    middle = bool_implies_antisymm(directions[0], directions[1]);
  } else if (heads && hx.f == boolean.Not && hy.f == boolean.Not) {
    middle = proof_diagonal_congruence(boolean.Not, formula_equal(hx.x, hy.x));
  } else if (heads && hx.f == hy.f && connective(hx.f) &&
             (quantified_part(x) || quantified_part(y))) {
    Theorem first = formula_equal(hx.x, hy.x),
            second = hx.x == hx.y && hy.x == hy.y ? first
                                                  : formula_equal(hx.y, hy.y);
    middle = proof_congruence(hx.f, first, second);
  } else
    middle = equal(x, y);
  return proof_trans(proof_trans(left, middle), proof_symm(right));
}
/* The signed backend keeps hypotheses as kernel equations M=filter(M,A).
 */
static bool negative_fact(Theorem t) {
  return get_thm(t)->f == signed_filter(true);
}
static void literal_parts(Symbol s, Symbol *atom, bool *negative) {
  ThmBody h;
  *negative = defined_head(s, &h) && h.f == boolean.Not;
  *atom = *negative ? h.x : s;
}
static Symbol fact_claim(Theorem t) {
  ThmBody h = *get_thm(t);
  return negative_fact(t) ? neg(h.y) : h.y;
}
static Theorem encode_meet(Theorem t) {
  Symbol atom;
  bool negative;
  literal_parts(get_thm(t)->y, &atom, &negative);
  return negative ? signed_negative_unit(t, proof_app(boolean.Not, atom, atom))
                  : t;
}
static Theorem positive_meet(Theorem t) {
  if (!negative_fact(t))
    return t;
  ThmBody h = *get_thm(t);
  Theorem unfold = proof_expand(signed_filter(true), h.x, h.y);
  Theorem r = proof_trans(proof_equation(t), unfold);
  return proof_as_application(r, boolean.And, h.x, unary(boolean.Not, h.y));
}
static Theorem expose_formula(Theorem t) {
  ThmBody h;
  Symbol claim = get_thm(t)->y;
  if (!defined_head(claim, &h) || !abbreviation_operator(h.f) ||
      operator_decl(h.f))
    return t;
  Theorem unfolded = formula_head(claim);
  if (negative_fact(t))
    unfolded = proof_diagonal_congruence(boolean.Not, unfolded);
  return encode_meet(meet_rewrite(positive_meet(t), unfolded));
}
static Theorem change(Theorem t, Symbol f) {
  Symbol atom;
  bool negative;
  literal_parts(f, &atom, &negative);
  if (negative == negative_fact(t))
    return proof_rewrite_arguments(t, proof_refl(get_thm(t)->x),
                                   formula_equal(get_thm(t)->y, atom));
  t = positive_meet(t);
  return encode_meet(meet_rewrite(t, formula_equal(get_thm(t)->y, f)));
}
typedef struct MaskFrame {
  Symbol value, parent;
  Theorem definition;
  struct MaskFrame *outer;
} MaskFrame;
static MaskFrame *masks;
static Theorem weaken_to(Theorem t, Symbol guard, MaskFrame *frame) {
  if (get_thm(t)->x == guard)
    return t;
  while (frame && frame->value != guard)
    frame = frame->outer;
  require(frame != NULL, "signed weakening scope");
  return signed_weaken(weaken_to(t, frame->parent, frame->outer),
                       frame->definition);
}
static Theorem weaken(Theorem t, Symbol guard) {
  return weaken_to(t, guard, masks);
}
static Theorem from_truth(Symbol guard, Theorem t) {
  return encode_meet(signed_truth(guard, t));
}
static Theorem zero_of(Theorem t) {
  t = change(t, boolean.False);
  return proof_symm(
      proof_trans(proof_equation(t), bool_and_false(get_thm(t)->x)));
}
static Theorem refute(Theorem a, Theorem b) {
  require(get_thm(a)->x==get_thm(b)->x,"contradiction guards");
  /* Negating True simplifies to False before signed encoding. */
  if(fact_claim(a)==boolean.False)return change(a,boolean.False);
  if(fact_claim(b)==boolean.False)return change(b,boolean.False);
  require(negative_fact(a) != negative_fact(b) &&
              get_thm(a)->x == get_thm(b)->x,
          "signed contradiction guards and signs");
  if (negative_fact(a)) {
    Theorem t = a;
    a = b;
    b = t;
  }
  b = proof_rewrite_arguments(b, proof_refl(get_thm(b)->x),
                              equal(get_thm(b)->y, get_thm(a)->y));
  return signed_exfalso(signed_refute(a, b), boolean.False, false);
}
/* Balanced signed clause shapes retain the original expression symbol.
 * Only their shape theorem uses Imp, reverse Imp or NAND at signed leaves. */
typedef struct ClauseTree {
  Symbol atom;
  bool negative;
  unsigned signs;
  Theorem shape;
  struct ClauseTree *left, *right;
} ClauseTree;
static ClauseTree *clause_tree(Symbol value, size_t count) {
  ClauseTree *t = allocate(1, sizeof(*t));
  literal_parts(value, &t->atom, &t->negative);
  ThmBody h;
  if (count > 1) {
    require(!t->negative && defined_head(value, &h) && h.f == boolean.Or,
            "balanced clause disjunction shape");
    size_t k = (count + 1) / 2;
    t->left = clause_tree(h.x, k);
    t->right = clause_tree(h.y, count - k);
    t->signs = t->left->negative + 2 * t->right->negative;
    Theorem shape =
        proof_as_application(proof_refl(value), boolean.Or, h.x, h.y);
    t->shape = signed_import(t->signs, shape, t->left->atom, t->right->atom);
  }
  return t;
}
static void clause_literals(ClauseTree *t, Symbol *out, size_t *index,
                            size_t capacity) {
  if (t->left) {
    clause_literals(t->left, out, index, capacity);
    clause_literals(t->right, out, index, capacity);
  } else {
    require(*index < capacity, "too many clause leaves");
    out[(*index)++] = t->negative ? neg(t->atom) : t->atom;
  }
}
static void free_tree(ClauseTree *t) {
  if (t) {
    free_tree(t->left);
    free_tree(t->right);
    free(t);
  }
}
static void split_clause(ClauseTree *t, Theorem parent, Theorem *out,
                         size_t *index, size_t capacity) {
  if (!t->left) {
    require(*index < capacity, "too many clause leaves");
    out[(*index)++] = parent;
    return;
  }
  Theorem children[2];
  signed_split(t->signs, t->shape, parent, NULL, children);
  split_clause(t->left, children[0], out, index, capacity);
  split_clause(t->right, children[1], out, index, capacity);
}
static Theorem refute_clause(ClauseTree *t, Theorem *facts, size_t *index,
                             size_t capacity) {
  if (!t->left) {
    require(*index < capacity, "too many clause leaves");
    return change(facts[(*index)++], t->negative ? t->atom : neg(t->atom));
  }
  Theorem a = refute_clause(t->left, facts, index, capacity),
          b = refute_clause(t->right, facts, index, capacity);
  return signed_join(t->signs, t->shape, a, b, NULL);
}
static Symbol disjunction(const Symbol *s, size_t n) {
  if (!n)
    return boolean.False;
  if (n == 1)
    return *s;
  size_t k = (n + 1) / 2;
  return term(boolean.Or, disjunction(s, k), disjunction(s + k, n - k));
}
static Symbol clause(IrNode *literals) {
  Symbol *s = allocate(literals->n, sizeof(*s));
  for (size_t i = 0; i < literals->n; ++i)
    s[i] = formula(literals->args[i]);
  Symbol out = disjunction(s, literals->n);
  free(s);
  return out;
}
static Binding *bind_variables(IrNode *list) {
  layout_slots = list->n;
  require(!strcmp(list->name, "[]"), "binder list expected");
  Symbol *s = allocate(list->n, sizeof(*s));
  selectors(X, s, list->n);
  Binding *bs = allocate(list->n, sizeof(*bs));
  for (size_t i = 0; i < list->n; ++i) {
    IrNode *b = list->args[i];
    require(ir_is(b, ":", 2) && ir_is(b->args[0], "$VAR", 1) &&
                ir_is(b->args[1], "$i", 0),
            "untyped clause binders required");
    for (Binding *p = bindings; p; p = p->next)
      require(p->name != b->args[0], "duplicate binder");
    bs[i] = (Binding){
        .name = b->args[0], .value = s[i], .object = true, .next = bindings};
    bindings = bs + i;
  }
  free(s);
  return bs;
}
/* Source clauses and Vampire's input copies may use different variable/literal
 * orders. Find a candidate map, then prove the entire instance equivalence. */
static bool unify(Symbol a, Symbol b, const Symbol *vars, Symbol *map, size_t n,
                  unsigned depth) {
  if (depth > 512)
    return false;
  for (size_t i = 0; i < n; ++i)
    if (a == vars[i]) {
      if (map[i] != UINT64_MAX)
        return map[i] == b;
      map[i] = b;
      return true;
    }
  if (a <= Y || a == boolean.True || a == boolean.False)
    return a == b;
  ThmBody x, y;
  if (!defined_head(a, &x) || !defined_head(b, &y) || x.f != y.f)
    return a == b;
  return unify(x.x, y.x, vars, map, n, depth + 1) &&
         unify(x.y, y.y, vars, map, n, depth + 1);
}
static void leaves(Symbol s, Symbol **a, size_t *n) {
  ThmBody h;
  if (defined_head(s, &h) && h.f == boolean.Or) {
    leaves(h.x, a, n);
    leaves(h.y, a, n);
    return;
  }
  *a = realloc(*a, (*n + 1) * sizeof(**a));
  require(*a != NULL, "clause literal allocation");
  (*a)[(*n)++] = s;
}
static bool align_literals(Symbol *source, size_t sn, Symbol *target, size_t tn,
                           size_t at, Symbol *vars, Symbol *map, size_t n,
                           unsigned char *used) {
  if (at == sn)
    return true;
  Symbol *saved = allocate(n, sizeof(*saved));
  memcpy(saved, map, n * sizeof(*map));
  for (size_t j = 0; j < tn; ++j)
    for (unsigned flip = 0; flip < 2; ++flip) {
      if (used[j])
        continue;
      memcpy(map, saved, n * sizeof(*map));
      Symbol t = target[j];
      if (flip) {
        ThmBody h;
        bool negative = defined_head(t, &h) && h.f == boolean.Not;
        if (negative)
          t = h.x;
        if (!defined_head(t, &h) || h.f != equality_axioms.Eq)
          continue;
        t = eq_value(h.y, h.x);
        if (negative)
          t = neg(t);
      }
      if (unify(source[at], t, vars, map, n, 0)) {
        used[j] = 1;
        if (align_literals(source, sn, target, tn, at + 1, vars, map, n,
                           used)) {
          free(saved);
          return true;
        }
        used[j] = 0;
      }
    }
  memcpy(map, saved, n * sizeof(*map));
  free(saved);
  return false;
}
static Theorem all_eliminate(Theorem known, Symbol witness) {
  known = positive_meet(known);
  Symbol q = get_thm(known)->y;
  for (unsigned i = 0; i < 64; ++i) {
    ThmBody h;
    require(defined_head(q, &h), "universal formula expected");
    if (h.f == quantifiers.All || h.f == quantifiers.AllImpl)
      break;
    require(i < 63, "universal unfolding depth");
    known = meet_rewrite(known, expand_operator(h.f, h.x, h.y));
    q = get_thm(known)->y;
  }
  return encode_meet(meet_all_eliminate(known, witness));
}
static Theorem all_apply(Theorem t, IrNode *annotation, IrNode *terms) {
  Symbol *args = allocate(terms->n, sizeof(*args));
  for (size_t i = 0; i < terms->n; ++i)
    args[i] = object(terms->args[i], false);
  if (!annotation || !ir_is(annotation, "!", 2)) {
    Theorem result = all_eliminate(t, tuple(args, terms->n));
    free(args);
    return result;
  }
  QuantBlock q = quant_block(annotation);
  require(terms->n <= q.count, "too many universal arguments");
  if (terms->n == q.count) {
    Theorem result = all_eliminate(t, tuple(args, terms->n));
    free(args);
    free(q.binders);
    return result;
  }
  Symbol residual = residual_formula(&q, args, terms->n),
         w = fol_witness(residual, false);
  Symbol *all = allocate(q.count, sizeof(*all));
  memcpy(all, args, terms->n * sizeof(*all));
  selectors(w, all + terms->n, q.count - terms->n);
  t = positive_meet(all_eliminate(t, tuple(all, q.count)));
  Symbol at = get_thm(fol_evaluate(w, fol_body(residual, false)))->f;
  t = meet_rewrite(t, formula_equal(get_thm(t)->y, at));
  t = meet_all_intro(residual, t);
  free(all);
  free(args);
  free(q.binders);
  return t;
}
/* not(all P) = exists(not P), directly from the quantifier definition. */
static Theorem negative_universal(Symbol all) {
  Symbol body = fol_body(all, false),
         exists = quant_exists(unary(boolean.Not, body));
  Theorem law =
      proof_trans(fol_equal(all, quant_all(body)), quant_all_definition(body));
  law = proof_diagonal_congruence(boolean.Not, law);
  return proof_trans(law, proof_equation_symm(proof_instantiate(
                              boolean.involution, exists, Y)));
}
static Theorem residual_witness(Theorem at_tuple, QuantBlock *q,
                                Symbol tuple_witness, Symbol residual) {
  Symbol *values = allocate(q->count, sizeof(*values));
  selectors(tuple_witness, values, q->count);
  if (q->count == 1) {
    free(values);
    return change(at_tuple, residual);
  }
  Symbol rest = tuple(values + 1, q->count - 1);
  free(values);
  Theorem bridge;
  if (q->exists)
    bridge = proof_refl(residual);
  else {
    ThmBody h;
    require(defined_head(residual, &h) && h.f == boolean.Not,
            "negative residual universal");
    bridge = negative_universal(h.x);
  }
  Symbol target = get_thm(bridge)->f, body = fol_body(target, true);
  Symbol at = get_thm(fol_evaluate(rest, body))->f;
  Theorem known = positive_meet(at_tuple);
  known = meet_rewrite(known, formula_equal(get_thm(known)->y, at));
  known = meet_exists_intro(target, rest, known);
  return encode_meet(meet_rewrite(known, proof_symm(bridge)));
}
static Theorem formula_input(IrNode *source, Symbol wanted, IrNode *variables) {
  require(source->n == 0, "input source name expected");
  char *k = key("tptp.proof.unguarded/formula.", source->name);
  Theorem t = positive_meet(lemma(k));
  free(k);
  if (variables && variables->n) {
    Symbol *a = allocate(variables->n, sizeof(*a));
    for (size_t i = 0; i < variables->n; ++i)
      a[i] = object(variables->args[i]->args[0], false);
    t = positive_meet(all_eliminate(t, tuple(a, variables->n)));
    free(a);
  }
  return encode_meet(meet_rewrite(t, formula_equal(get_thm(t)->y, wanted)));
}
static Theorem input_fact(IrNode *source, Symbol wanted, IrNode *variables) {
  require(source->n == 0, "input source name expected");
  char *k = key("tptp.proof.clause/", source->name);
  Theorem t;
  if (!theorem_metadata_theorem_id(&metadata, k, &t)) {
    free(k);
    return formula_input(source, wanted, variables);
  }
  free(k);
  k = key("tptp.clause_variables.", source->name);
  uint64_t n;
  require(theorem_metadata_property(&metadata, k, &n) &&
              n < SIZE_MAX / sizeof(Symbol),
          "input variable metadata");
  free(k);
  Symbol *vars = allocate(n, sizeof(*vars)), *map = allocate(n, sizeof(*map));
  selectors(X, vars, n);
  for (size_t i = 0; i < n; ++i)
    map[i] = UINT64_MAX;
  Symbol original = get_thm(t)->y;
  Theorem def = proof_equation(theory_node(original).definition);
  Symbol body = get_thm(def)->f;
  Symbol *a = NULL, *b = NULL;
  size_t an = 0, bn = 0;
  leaves(body, &a, &an);
  leaves(wanted, &b, &bn);
  unsigned char *used = allocate(bn, 1);
  require(an == bn && align_literals(a, an, b, bn, 0, vars, map, n, used),
          "input clause does not match its challenge source");
  for (size_t i = 0; i < n; ++i)
    if (map[i] == UINT64_MAX)
      map[i] = X;
  t = logic_rewrite(t, def);
  Theorem instance =
      proof_template_instantiate(proof_equation(t), tuple(map, n), Y);
  Symbol rhs = get_thm(instance)->f;
  ThmBody h = *get_thm(theory_node(rhs).definition);
  require(h.f == boolean.Impl && h.x == C,
          "input instantiation preserves model guard");
  t = proof_as_application(instance, boolean.Impl, C, h.y);
  t = encode_meet(meet_from_implication(t));
  t = change(t, wanted);
  free(vars);
  free(map);
  free(a);
  free(b);
  free(used);
  return t;
}
static Step *find_step(IrNode *n) {
  require(step_index[n->id] != SIZE_MAX, "unknown or forward step reference");
  Step *s = steps + step_index[n->id];
  require(s->fact, "expired step reference");
  return s;
}
static void release_step(Step *s) {
  if (s->fact)
    theory_release(s->fact);
  s->fact = 0;
  if (s->full_fact) theory_release(s->full_fact);
  s->full_fact = 0;
}
static void scan_dependencies(IrNode *n, size_t record, size_t *seen) {
  if (seen[n->id] == record)
    return;
  seen[n->id] = record;
  if (ir_is(n, "app", 3) && n->args[0]->n == 0 && n->args[0]->name[0] != '$') {
    size_t id = n->args[0]->id;
    Dependencies *d = dependencies + record;
    /* One entry per referenced theorem, even with different applications. */
    if (last_use[id] != record) {
      d->ids = realloc(d->ids, (d->count + 1) * sizeof(*d->ids));
      require(d->ids != NULL, "proof dependencies");
      d->ids[d->count++] = id;
      last_use[id] = record;
    }
  }
  for (size_t i = 0; i < n->n; ++i)
    scan_dependencies(n->args[i], record, seen);
}
static void prepare_dependencies(Ir *ir) {
  steps = allocate(ir->record_count, sizeof(*steps));
  dependencies = allocate(ir->record_count, sizeof(*dependencies));
  step_index = allocate(ir->count, sizeof(*step_index));
  last_use = allocate(ir->count, sizeof(*last_use));
  size_t *seen = allocate(ir->count, sizeof(*seen));
  for (size_t i = 0; i < ir->count; ++i)
    step_index[i] = SIZE_MAX;
  for (size_t i = 1; i + 1 < ir->record_count; ++i) {
    IrNode *n = ir->records[i];
    if (ir_is(n, "ir_step", 3) && ir_is(n->args[2], "proof", 1))
      scan_dependencies(n->args[2], i, seen);
  }
  free(seen);
}
static Theorem eval(IrNode *n, Symbol guard, unsigned depth);
static Theorem eval_expected(IrNode *, Symbol, unsigned, Symbol);
static Theorem rewritten(IrNode *n, Symbol guard, unsigned depth); /* below */
static Theorem instantiate_fact(Theorem fact, SplitGuard *g, Symbol arguments) {
  if (arguments == X) return fact;
  Theorem result;
  if (g) {
    Theorem fixed = split_guard_instance(g, arguments);
    result = proof_template_instantiate_facts(proof_equation(fact), arguments,
                                               Y, 1, &fixed);
  } else
    result = proof_template_instantiate(proof_equation(fact), arguments, Y);
  Symbol mask = g ? split_guard_value(g) : C;
  ThmBody h;
  require(defined_head(get_thm(result)->f, &h) && h.f == get_thm(fact)->f &&
              h.x == mask && get_thm(result)->out == mask,
          "signed clause instance guard");
  return proof_as_application(result, h.f, mask, h.y);
}
/* Rare first-class/partial clause use: discharge the complete dependency
 * conjunction once, and retain this view alongside the compact guarded fact. */
static Theorem full_clause(Step *s) {
  if (!s->guard) return s->fact;
  if (!s->full_fact) {
    ThmBody mask = *get_thm(split_guard_mask(s->guard));
    Theorem full = meet_curry(C, mask.y, positive_meet(s->fact));
    s->full_fact = theory_retain(change(full, s->full_value));
  }
  return s->full_fact;
}
static Theorem instantiate_at(Step *s, Symbol arguments, Symbol guard) {
  return weaken(instantiate_fact(full_clause(s), NULL, arguments), guard);
}
static Theorem instantiate_signed(Step *s, IrNode *args, Symbol guard) {
  require(!strcmp(args->name, "[]") && args->n == s->binders->n,
          "premise argument count");
  Symbol *a = allocate(args->n, sizeof(*a));
  for (size_t i = 0; i < args->n; ++i)
    a[i] = object(args->args[i], false);
  Theorem result = instantiate_at(s, tuple(a, args->n), guard);
  free(a);
  return result;
}
/* Expansion rules consume checked branch assumptions directly. An inferred
 * annotation is resolved from the expansion's operand, never trusted. */
static Theorem continuation(IrNode *n, Symbol guard, unsigned depth,
                            Theorem *args, const Symbol *types, size_t count,
                            IrNode *annotation) {
  if (!count)
    return change(eval(n, guard, depth + 1), boolean.False);
  require(ir_is(n, "lam", 3) && ir_is(n->args[0], "h", 1),
          "expansion continuation lambda");
  Theorem t = *args;
  if (!ir_is(n->args[1], "$inferred", 0)) {
    Symbol wanted=formula(n->args[1]);
    t=change(t,wanted);
  }
  Binding b = {.name = n->args[0],
               .annotation = ir_is(n->args[1], "$inferred", 0) && annotation
                                 ? annotation
                                 : n->args[1],
               .value = types ? *types : fact_claim(t),
               .proof = t,
               .next = bindings};
  bindings = &b;
  Theorem result = continuation(n->args[2], guard, depth + 1, args + 1,
                                types ? types + 1 : NULL, count - 1, NULL);
  bindings = b.next;
  return result;
}
static Theorem expansion(IrNode *proofs, Symbol guard, unsigned depth,
                         bool disj, bool paired, Symbol a, Symbol b, Symbol ta,
                         Symbol tb, Theorem premise) {
  require(proofs->n == (disj ? 3 : 2), "Boolean expansion argument count");
  Symbol combined = term(disj ? boolean.Or : boolean.And, a, b);
  premise = change(premise, combined);
  if (!disj) {
    Theorem args[] = {encode_meet(meet_chain(positive_meet(premise),
                                             meet_projection(a, b, false))),
                      encode_meet(meet_chain(positive_meet(premise),
                                             meet_projection(a, b, true)))};
    Symbol types[] = {ta, tb};
    return continuation(proofs->args[1], guard, depth, args, types, 2, NULL);
  }
  Symbol parts[] = {a, b}, types[] = {ta, tb};
  Theorem excluded[2];
  for (size_t i = 0; i < 2; ++i) {
    Symbol atom;
    bool negative;
    literal_parts(parts[i], &atom, &negative);
    Theorem mask = proof_app(signed_filter(negative), guard, atom);
    Symbol g = get_thm(mask)->out;
    MaskFrame frame = {g, guard, mask, masks};
    masks = &frame;
    Theorem args[2] = {signed_block(mask), 0};
    size_t count = 1;
    Symbol argument_types[2] = {types[i], 0};
    if (paired) {
      ThmBody h;
      require(!negative && defined_head(atom, &h) && h.f == boolean.And,
              "paired Boolean branch");
      Theorem parent = args[0];
      args[0] =
          encode_meet(meet_chain(parent, meet_projection(h.x, h.y, false)));
      args[1] =
          encode_meet(meet_chain(parent, meet_projection(h.x, h.y, true)));
      ThmBody type;
      require(defined_head(types[i], &type) && type.f == boolean.And,
              "branch conjunction type");
      argument_types[0] = type.x;
      argument_types[1] = type.y;
      count = 2;
    }
    Theorem zero = zero_of(continuation(proofs->args[i + 1], g, depth, args,
                                        argument_types, count, NULL));
    masks = frame.outer;
    zero = proof_as_application(proof_trans(zero, proof_equation(mask)),
                                signed_filter(negative), guard, atom);
    excluded[i] = signed_finish(guard, atom, !negative, zero);
  }
  Symbol aa, bb;
  bool an, bn;
  literal_parts(a, &aa, &an);
  literal_parts(b, &bb, &bn);
  unsigned signs = an + 2 * bn;
  Theorem shape = signed_import(signs, proof_app(boolean.Or, a, b), aa, bb);
  Theorem no = signed_join(signs, shape, excluded[0], excluded[1], NULL);
  return refute(premise, no);
}
static Symbol expansion_parts(Symbol op, bool negative, Symbol a, Symbol b,
                              Symbol *left, Symbol *right, bool *disj,
                              bool *paired, bool raw) {
  *paired = prover_library_matches(op, LIB_IFF);
  if (*paired) {
    *left = term(boolean.And, a,
                 negative ? (raw ? unary(boolean.Not, b) : neg(b)) : b);
    *right = term(boolean.And, (raw ? unary(boolean.Not, a) : neg(a)),
                  negative ? b : (raw ? unary(boolean.Not, b) : neg(b)));
    *disj = true;
  } else {
    if (op == boolean.Impl)
      a = (raw ? unary(boolean.Not, a) : neg(a));
    *disj = op != boolean.And;
    if (negative) {
      a = (raw ? unary(boolean.Not, a) : neg(a));
      b = (raw ? unary(boolean.Not, b) : neg(b));
      *disj = !*disj;
    }
    *left = a;
    *right = b;
  }
  return term(*disj ? boolean.Or : boolean.And, *left, *right);
}
static Theorem expansion_law(Symbol code, Symbol a, Symbol b, Symbol unused) {
  (void)unused;
  Symbol op = code / 2;
  bool negative = code % 2, disj, paired;
  Symbol left, right;
  Symbol input = term(op, a, b);
  if (negative)
    input = unary(boolean.Not, input);
  Symbol target = expansion_parts(op, negative, a, b, &left, &right, &disj,
                                  &paired, false),
         atoms[] = {a, b};
  return boolean_equation(input, target, 2, atoms);
}
/* A universal proof uses the actual counterexample, not a fresh opaque
 * individual. Adjacent object lambdas use one balanced tuple witness. */
static Theorem universal_lambda(IrNode *n, Symbol guard, unsigned depth,
                                 Symbol expected) {
  require(expected != UINT64_MAX, "object lambda needs a universal type");
  Theorem exposed=formula_head(expected);
  Symbol quantified=get_thm(exposed)->f;
  Symbol body = fol_body(quantified, false), w = fol_witness(quantified, false);
  size_t count = 0;
  IrNode *p = n;
  while (ir_is(p, "lam", 3) && ir_is(p->args[0], "$VAR", 1)) {
    require(ir_is(p->args[1], "$i", 0), "individual lambda sort");
    ++count;
    p = p->args[2];
  }
  require(count != 0, "individual lambda required");
  Binding *saved = bindings, *bs = allocate(count, sizeof(*bs));
  Symbol *values = allocate(count, sizeof(*values));
  selectors(w, values, count);
  for (size_t i = 0; i < count; ++i, n = n->args[2]) {
    for (size_t j = 0; j < i; ++j)
      require(bs[j].name != n->args[0], "duplicate individual lambda");
    bs[i] = (Binding){.name = n->args[0], .value = values[i],
                      .object = true, .depth = context_depth, .next = bindings};
    bindings = bs + i;
  }
  Symbol at = get_thm(fol_evaluate(w, body))->f;
  Theorem t = positive_meet(change(eval_expected(p, guard, depth + 1, at), at));
  t = meet_all_intro(quantified, t);
  t = meet_rewrite(t,proof_symm(exposed));
  bindings = saved;
  free(values);
  free(bs);
  return t;
}
static Decl *split_reference(IrNode *n) {
  if (!n || n->n || n->id >= input_ir->count || input_ir->nodes[n->id] != n)
    return NULL;
  size_t i = split_index[n->id];
  return i ? decls + i - 1 : NULL;
}
/* A split hypothesis has a clause-continuation type in Isinglass, but its
 * Micromath value remains the closed disjunction throughout SAT reasoning. */
static Theorem apply_component(Theorem t, Decl *d, IrNode *terms,
                                IrNode *proofs, Symbol guard, unsigned depth) {
  IrNode *c = d->component;
  if (use_split_model) {
    Theorem bridge=weaken(model_fact(d->component_bridge),guard);
    t=encode_meet(meet_eq_rewrite(positive_meet(t),bridge));
  }
  require(terms->n == c->args[0]->n, "component argument count");
  if (terms->n)
    t = all_apply(t, NULL, terms);
  if (!proofs->n)
    return t;
  require(proofs->n == c->args[1]->n, "component continuation argument count");
  ClauseTree *tree = clause_tree(fact_claim(t), c->args[1]->n);
  Theorem *args = allocate(proofs->n, sizeof(*args));
  for (size_t i = 0; i < proofs->n; ++i)
    args[i] = eval(proofs->args[i], guard, depth + 1);
  size_t count = 0;
  Theorem excluded = refute_clause(tree, args, &count, proofs->n);
  require(count == proofs->n, "component literal count");
  Theorem result = refute(t, excluded);
  free(args);
  free_tree(tree);
  return result;
}
/* First-order applications consume split assumptions as guard evidence,
 * rather than as leaves in the clause tree. The original proof supplies these
 * assumptions; none is asserted from Vampire's SAT branch assignment. */
static Theorem apply_guarded_clause(Step *s, IrNode *terms, IrNode *proofs,
                                     Symbol guard, unsigned depth) {
  require(terms->n == s->binders->n, "guarded clause object argument count");
  Symbol *values = allocate(terms->n, sizeof(*values));
  for (size_t i = 0; i < terms->n; ++i)
    values[i] = object(terms->args[i], false);
  Theorem known = instantiate_fact(s->fact, s->guard, tuple(values, terms->n));
  free(values);
  Theorem *plain = allocate(s->plain_count, sizeof(*plain));
  size_t count = split_guard_size(s->guard), at = 0;
  Theorem *members = allocate(count, sizeof(*members));
  IrNode *unit=NULL;
  for (size_t i = 0; i < proofs->n; ++i) {
    if(s->plain_count==1 && s->activation[i]==SIZE_MAX &&
       ir_is(proofs->args[i],"lam",3) && ir_is(proofs->args[i]->args[0],"h",1)) {
      unit=proofs->args[i]; ++at; continue;
    }
    Theorem t = eval(proofs->args[i], guard, depth + 1);
    if (s->activation[i] == SIZE_MAX) plain[at++] = t;
    else {
      size_t k = s->activation[i];
      members[k] = positive_meet(change(t, split_guard_literal(s->guard, k)));
    }
  }
  require(at == s->plain_count, "guarded clause proof argument count");
  Theorem branch_inclusion=branch_support?split_guard_inclusion(split_guards,active_split_guard,s->guard):0;
  if(branch_inclusion) {
    Theorem inclusion=meet_chain(branch_support,branch_inclusion);

    known=encode_meet(meet_chain(inclusion,positive_meet(known)));
    if(!unit)known=weaken(known,guard);
  } else if (active_split_guard == s->guard)
    known = weaken(known, guard);
  else {
    Theorem inclusion = active_split_guard
        ? split_guard_inclusion(split_guards, active_split_guard, s->guard) : 0;
    if (inclusion)
      inclusion = weaken(inclusion, guard);
    else {
      Theorem base = weaken(split_guard_base(base_guard), guard);
      inclusion = split_guard_conjoin(s->guard, base, members);
    }
    if (get_thm(known)->x != guard)
      known = encode_meet(meet_chain(inclusion, positive_meet(known)));
  }
  if(unit) {
    Symbol type=fact_claim(known);
    Theorem result=continuation(unit,guard,depth,&known,&type,1,NULL);
    free(plain);free(members);return result;
  }
  ClauseTree *tree = clause_tree(fact_claim(known), s->plain_count);
  size_t index = 0;
  Theorem excluded = refute_clause(tree, plain, &index, s->plain_count);
  require(index == s->plain_count, "guarded clause literal count");
  Theorem result = refute(known, excluded);
  free_tree(tree); free(plain); free(members);
  return result;
}
static Theorem eval_expected(IrNode *n, Symbol guard, unsigned depth,
                             Symbol expected) {
  require(depth < 512, "proof nesting limit");
  if (use_split_model && expected != UINT64_MAX) {
    for(size_t i=0;i<decl_count;++i)if(decls[i].component && expected==decls[i].op) {
      Theorem t=eval_expected(n,guard,depth+1,model_value(decls[i].component_value));
      if(fact_claim(t)==expected)return t;
      t=change(t,model_value(decls[i].component_value));
      Decl *d=decls+i;
      if(!d->component_reverse) {
        ThmBody ends=*get_thm(theory_node(get_thm(d->component_bridge)->y).definition);
        d->component_reverse=theory_retain(meet_rewrite(d->component_bridge,eq_symmetric_values(ends.x,ends.y)));
      }
      Theorem eq=weaken(model_fact(d->component_reverse),guard);
      return encode_meet(meet_eq_rewrite(positive_meet(t),eq));
    }
  }
  if (ir_is(n, "h", 1))
    return weaken(binding(n, false)->proof, guard);
  if (ir_is(n, "lam", 3)) {
    if (ir_is(n->args[0], "$VAR", 1))
      return universal_lambda(n, guard, depth, expected);
    require(ir_is(n->args[0], "h", 1),
            "unexpected object lambda inside clause proof");
    Symbol value, atom;
    if (ir_is(n->args[1], "$inferred", 0)) {
      ThmBody h;
      require(expected != UINT64_MAX && defined_head(expected, &h) &&
                  (h.f == boolean.Not || h.f == boolean.Impl),
              "inferred lambda needs an expected function type");
      value = h.x;
    } else
      value = formula_type(n->args[1]);
    Symbol type = value;
    value = canonical_type(value);
    bool negative;
    literal_parts(value, &atom, &negative);
    Theorem mask = proof_app(signed_filter(negative), guard, atom);
    Symbol g = get_thm(mask)->out;
    MaskFrame frame = {g, guard, mask, masks};
    masks = &frame;
    Binding b = {.name = n->args[0],
                 .annotation = n->args[1],
                 .value = type,
                 .proof = signed_block(mask),
                 .next = bindings};
    bindings = &b;
    Theorem body = eval(n->args[2], g, depth + 1);
    bindings = b.next;
    masks = frame.outer;
    if (fact_claim(body) != boolean.False) {
      body = positive_meet(body);
      Symbol assumption = negative ? unary(boolean.Not, atom) : atom;
      if (negative) {
        Theorem expand =
            proof_trans(proof_equation(mask),
                        proof_expand(signed_filter(true), guard, atom));
        Theorem right =
            proof_rewrite_arguments(body, expand, proof_refl(get_thm(body)->y));
        body = proof_as_application(
            proof_trans(proof_symm(expand), proof_equation(right)), boolean.And,
            term(boolean.And, guard, assumption), get_thm(body)->y);
      }
      return encode_meet(meet_curry(guard, assumption, body));
    }
    Theorem zero = zero_of(body);
    zero = proof_as_application(proof_trans(zero, proof_equation(mask)),
                                signed_filter(negative), guard, atom);
    return signed_finish(guard, atom, !negative, zero);
  }
  if (ir_is(n, "let", 4)) {
    require(ir_is(n->args[0], "h", 1), "proof let binding expected");
    Symbol value = formula(n->args[1]);
    Theorem t = eval_expected(n->args[2], guard, depth + 1, value);
    if (ir_is(n->args[1], "!", 2) || ir_is(n->args[1], "?", 2)) {
      t = positive_meet(t);
      t = meet_rewrite(t, formula_equal(get_thm(t)->y, value));
    } else
      t = change(t, value);
    Binding b = {.name = n->args[0],
                 .annotation = n->args[1],
                 .value = formula_type(n->args[1]),
                 .proof = t,
                 .next = bindings};
    bindings = &b;
    t = eval(n->args[3], guard, depth + 1);
    bindings = b.next;
    return t;
  }
  if (ir_is(n, "rewrite", 4))
    return rewritten(n, guard, depth + 1);
  require(ir_is(n, "app", 3), "unsupported proof node");
  IrNode *head = n->args[0], *terms = n->args[1], *proofs = n->args[2];
  require(!strcmp(terms->name, "[]") && !strcmp(proofs->name, "[]"),
          "application lists expected");
  if (ir_is(head, "$ex", 0) || ir_is(head, "$nall", 0)) {
    bool exists = ir_is(head, "$ex", 0);
    require(!terms->n && proofs->n == 2, "quantifier expansion signature");
    Theorem t = expose_formula(eval(proofs->args[0], guard, depth + 1));
    require(negative_fact(t) != exists, "quantifier expansion polarity");
    Symbol q = get_thm(t)->y, body = fol_body(q, exists),
           w = fol_witness(q, exists);
    Theorem law =
        exists ? quant_exists_witness(body) : quant_all_counterexample(body);
    law = proof_trans(
        fol_equal(q, exists ? quant_exists(body) : quant_all(body)), law);
    law = proof_trans(law, fol_evaluate(w, body));
    t = proof_rewrite_arguments(t, proof_refl(guard), law);
    t = exists ? encode_meet(t) : t;
    IrNode *syntax = NULL;
    if (ir_is(proofs->args[0], "h", 1))
      syntax = binding(proofs->args[0], false)->annotation;
    if (!exists && syntax && ir_is(syntax, "~", 1))
      syntax = syntax->args[0];
    QuantBlock block = {0};
    if (syntax && ir_is(syntax, exists ? "?" : "!", 2))
      block = quant_block(syntax);
    Symbol first = w, residual = fact_claim(t);
    if (block.count) {
      Symbol *values = allocate(block.count, sizeof(*values));
      selectors(w, values, block.count);
      first = values[0];
      free(values);
      residual = residual_formula(&block, &first, 1);
      if (!exists)
        residual = neg(residual);
      t = residual_witness(t, &block, w, residual);
    }
    IrNode *branch = proofs->args[1];
    require(ir_is(branch, "lam", 3) && ir_is(branch->args[0], "$VAR", 1) &&
                ir_is(branch->args[1], "$i", 0),
            "quantifier witness lambda");
    for (Binding *p = bindings; p; p = p->next)
      require(p->name != branch->args[0],
              "quantifier witness captures variable");
    Binding *saved = bindings;
    Binding prefix = {0};
    if (block.count) {
      prefix = (Binding){.name = block.binders[0]->args[0],
                         .value = first,
                         .object = true,
                         .next = bindings};
      bindings = &prefix;
    }
    Binding b = {.name = branch->args[0],
                 .value = first,
                 .object = true,
                 .next = bindings};
    bindings = &b;
    IrNode list = {.name = "[]",
                   .n = block.count ? block.count - 1 : 0,
                   .args = block.count ? block.binders + 1 : NULL};
    IrNode *quant_args[] = {&list, block.body};
    IrNode rest = {.name = exists ? "?" : "!", .n = 2, .args = quant_args};
    IrNode *type_ast = block.count > 1 ? &rest : block.body;
    IrNode *neg_args[] = {type_ast};
    IrNode negated = {.name = "~", .n = 1, .args = neg_args};
    if (type_ast && !exists)
      type_ast = &negated;
    Symbol type = type_ast ? formula_type(type_ast) : fact_claim(t);
    Theorem result =
        continuation(branch->args[2], guard, depth, &t, &type, 1, type_ast);
    bindings = saved;
    free(block.binders);
    return result;
  }

  if (ir_is(head, "$nex", 0)) {
    require(!terms->n && proofs->n == 1, "negated existential signature");
    Theorem t = expose_formula(eval(proofs->args[0], guard, depth + 1));
    require(negative_fact(t), "negated existential premise");
    Symbol q = get_thm(t)->y, body = fol_body(q, true),
           nb = unary(boolean.Not, body);
    Theorem double_not =
        proof_equation_symm(proof_instantiate(boolean.involution, body, Y));
    Theorem law = quant_all_definition(nb);
    law = proof_trans(
        law, proof_diagonal_congruence(
                 boolean.Not,
                 proof_diagonal_congruence(quantifiers.Exists, double_not)));
    t = positive_meet(t);
    Theorem bridge = fol_equal(get_thm(t)->y, get_thm(law)->f);
    return meet_rewrite(t, proof_trans(bridge, proof_symm(law)));
  }
  if (ir_is(head, "$dne", 0)) {
    require(terms->n == 1 && proofs->n == 1, "double negation signature");
    return change(eval(proofs->args[0], guard, depth + 1),
                  formula(terms->args[0]));
  }
  if (ir_is(head, "$imp", 0) || ir_is(head, "$or", 0) ||
      ir_is(head, "$and", 0) || ir_is(head, "$nand", 0) ||
      ir_is(head, "$nor", 0) || ir_is(head, "$nimp", 0) ||
      ir_is(head, "$iff", 0) || ir_is(head, "$niff", 0)) {
    require(!terms->n && proofs->n >= 2, "Boolean expansion signature");
    Theorem known = expose_formula(eval(proofs->args[0], guard, depth + 1));
    ThmBody h;
    bool negative = head->name[1] == 'n';
    require(negative_fact(known) == negative, "Boolean expansion polarity");
    require(defined_head(get_thm(known)->y, &h), "Boolean expansion operand");
    const char *kind = head->name + (negative ? 2 : 1);
    Symbol op = !strcmp(kind, "imp")   ? boolean.Impl
                : !strcmp(kind, "or")  ? boolean.Or
                : !strcmp(kind, "iff") ? prover_iff()
                                       : boolean.And;
    require(h.f == op, "Boolean expansion connective");
    Symbol a, b;
    bool disj, paired;
    expansion_parts(op, negative, h.x, h.y, &a, &b, &disj, &paired, false);
    Symbol ta, tb;
    ThmBody type = h;
    IrNode *premise = proofs->args[0];
    if (ir_is(premise, "h", 1)) {
      Symbol raw = binding(premise, false)->value;
      ThmBody outer;
      if (negative && defined_head(raw, &outer) && outer.f == boolean.Not)
        raw = outer.x;
      ThmBody typed;
      if (defined_head(raw, &typed) && typed.f == op)
        type = typed;
    }
    expansion_parts(op, negative, type.x, type.y, &ta, &tb, &disj, &paired,
                    true);
    ProofRecipe law = {.name = "FOF Boolean expansion",
                       .arity = 2,
                       .equation = true,
                       .parameter = 2 * op + negative,
                       .derive_for = expansion_law};
    Theorem equation = proof_recipe_apply(&law, h.x, h.y, Y);
    known = positive_meet(known);
    if (get_thm(known)->y != get_thm(equation)->out)
      known =
          meet_rewrite(known, equal(get_thm(known)->y, get_thm(equation)->out));
    known = meet_rewrite(known, equation);
    return expansion(proofs, guard, depth, disj, paired, a, b, ta, tb, known);
  }
  if (ir_is(head, "$refl", 0)) {
    require(terms->n == 2 && !proofs->n && ir_is(terms->args[0], "$i", 0),
            "reflexivity signature");
    return from_truth(
        guard, proof_equation(eq_reflexive(object(terms->args[1], true))));
  }
  if (ir_is(head, "$sym", 0)) {
    require(terms->n == 3 && proofs->n == 1 && ir_is(terms->args[0], "$i", 0),
            "symmetry signature");
    Symbol a = object(terms->args[1], true), b = object(terms->args[2], true);
    return meet_rewrite(
        change(eval(proofs->args[0], guard, depth + 1), eq_value(a, b)),
        eq_symmetric_values(a, b));
  }
  if (ir_is(head, "$trivial", 0)) {
    require(!terms->n && !proofs->n, "truth signature");
    return from_truth(guard, proof_refl(boolean.True));
  }
  if (ir_is(head, "h", 1)) {

    Binding *b = binding(head, false);
    Theorem t = expose_formula(weaken(b->proof, guard));
    Decl *split = split_reference(b->annotation);
    if (split && (terms->n || proofs->n))
      return apply_component(t, split, terms, proofs, guard, depth);
    if (terms->n)
      t = all_apply(t, b->annotation, terms);
    if (!proofs->n)
      return t;
    ThmBody type;
    bool negative_type = defined_head(b->value, &type) && type.f == boolean.Not;
    if (proofs->n == 1 && !terms->n && (negative_type || negative_fact(t))) {
      if (!negative_type)
        type.x = get_thm(t)->y;
      Symbol wanted = canonical_type(type.x);
      ThmBody inner;
      IrNode *argument = proofs->args[0];
      if (negative_type && defined_head(type.x, &inner) && inner.f == boolean.Not &&
          ir_is(argument, "lam", 3) && ir_is(argument->args[0], "h", 1)) {
        /* ~~A carries A already in signed form. Feed it directly to the
         * supplied A -> False continuation, without rebuilding ~~A. */
        Theorem a = change(t, canonical_type(inner.x));
        Symbol expected_type = inner.x;
        return continuation(argument, guard, depth, &a, &expected_type, 1, NULL);
      }
      Theorem arg = change(
          eval_expected(proofs->args[0], guard, depth + 1, type.x), wanted);
      return refute(change(t, neg(wanted)), arg);
    }
    for (size_t i = 0; i < proofs->n; ++i) {
      t = expose_formula(t);
      ThmBody h;
      require(!negative_fact(t) && defined_head(get_thm(t)->y, &h) &&
                  h.f == boolean.Impl,
              "too many proof arguments");
      Theorem arg = positive_meet(
          change(eval_expected(proofs->args[i], guard, depth + 1, h.x), h.x));
      t = encode_meet(meet_apply(t, arg));
    }
    return t;
  }
  require(head->n == 0, "step name expected");
  Step *s = find_step(head);
  if (s->formula) {
    Theorem t;
    if (s->binders && s->binders->n && !terms->n) {
      Symbol quantified =
          expected != UINT64_MAX ? expected : formula(s->formula);
      Symbol w = fol_witness(quantified, false),
             body = fol_body(quantified, false);
      t = positive_meet(instantiate_at(s, w, guard));
      Symbol at = get_thm(fol_evaluate(w, body))->f;
      t = meet_rewrite(t, formula_equal(get_thm(t)->y, at));
      t = meet_all_intro(quantified, t);
    } else if (s->binders)
      t = instantiate_signed(s, terms, guard);
    else {
      t = weaken(s->fact, guard);
      if (terms->n)
        t = all_apply(t, s->formula, terms);
    }
    for (size_t i = 0; i < proofs->n; ++i) {
      t = expose_formula(t);
      ThmBody h;
      require(!negative_fact(t) && defined_head(get_thm(t)->y, &h) &&
                  h.f == boolean.Impl,
              "formula proof application");
      Theorem a = positive_meet(
          change(eval_expected(proofs->args[i], guard, depth + 1, h.x), h.x));
      t = encode_meet(meet_apply(t, a));
    }
    return t;
  }
  if (s->binders->n && !terms->n && !proofs->n) {
    require(expected != UINT64_MAX,
            "universally closed clause needs an expected formula");
    Symbol w = fol_witness(expected, false), body = fol_body(expected, false);
    Theorem t = positive_meet(instantiate_at(s, w, guard));
    Symbol at = get_thm(fol_evaluate(w, body))->f;
    t = meet_rewrite(t, formula_equal(get_thm(t)->y, at));
    return meet_all_intro(expected, t);
  }
  require(proofs->n <= s->literals->n, "too many clause arguments");
  if (!s->guard && s->literals->n==1 && proofs->n==1 &&
      ir_is(proofs->args[0],"lam",3) && ir_is(proofs->args[0]->args[0],"h",1)) {
    require(terms->n==s->binders->n,"unit clause object arguments");
    Symbol *values=allocate(terms->n,sizeof(*values));
    for(size_t i=0;i<terms->n;++i) values[i]=object(terms->args[i],false);
    Theorem known=instantiate_fact(s->fact,NULL,tuple(values,terms->n));
    free(values);
    /* Feed a proved unit directly to its refutation continuation. Keeping
     * the stronger premise also lets a later rewrite use its actual scope. */
    Symbol type=fact_claim(known);
    return continuation(proofs->args[0],guard,depth,&known,&type,1,NULL);
  }
  if (s->guard && proofs->n == s->literals->n)
    return apply_guarded_clause(s, terms, proofs, guard, depth);
  Theorem known = instantiate_signed(s, terms, guard);
  if (!s->literals->n)
    return known;
  ClauseTree *tree = clause_tree(fact_claim(known), s->literals->n);
  if (proofs->n < s->literals->n) {
    Symbol *parts = allocate(s->literals->n, sizeof(*parts));
    size_t count = 0;
    clause_literals(tree, parts, &count, s->literals->n);
    require(count == s->literals->n, "clause literal count");
    Symbol cont = boolean.False;
    for (size_t i = count; i--;)
      cont = term(boolean.Impl, neg(parts[i]), cont);
    free(parts);
    free_tree(tree);
    Theorem t = change(known, cont);
    for (size_t i = 0; i < proofs->n; ++i) {
      ThmBody h;
      require(defined_head(get_thm(t)->y, &h) && h.f == boolean.Impl,
              "clause continuation");
      t = encode_meet(meet_apply(
          t, positive_meet(change(
                 eval_expected(proofs->args[i], guard, depth + 1, h.x), h.x))));
    }
    return t;
  }
  Theorem *args = allocate(proofs->n, sizeof(*args));
  for (size_t i = 0; i < proofs->n; ++i)
    args[i] = eval(proofs->args[i], guard, depth + 1);
  size_t count = 0;
  Theorem excluded = refute_clause(tree, args, &count, proofs->n);
  require(count == proofs->n, "clause argument count");
  Theorem result = refute(known, excluded);
  free(args);
  free_tree(tree);
  return result;
}
static Theorem eval(IrNode *n, Symbol guard, unsigned depth) {
  return eval_expected(n, guard, depth, UINT64_MAX);
}
/* Select one immutable model substitution on entering an AVATAR conflict.
 * The fresh extra slot remains free while its first-order proof is replayed.
 * No rewrite or ordinary clause application changes the interpretation. */
static Theorem branch_fact(Theorem t,Symbol data) {
  require(model_substitution && data==model_data,"active model fact substitution");
  return model_substitution_fact(model_substitution,t);
}
static bool conflict_boundary(IrNode *literals,Step *step) {
  if(model_data || !literals->n || !step->propositional)return false;
  Dependencies *d=dependencies+current_record;
  for(size_t i=0;i<d->count;++i) {
    size_t k=step_index[d->ids[i]];
    if(k!=SIZE_MAX && !steps[k].propositional)return true;
  }
  return false;
}
static bool enters_branch(IrNode *literals,Step *step) {
  return use_split_model && restrict_avatar && conflict_boundary(literals,step) &&
         (!automatic_avatar || avatar_schedule.records[current_record].guard);
}
static Theorem prove_avatar_branch(IrNode *p,IrNode *literals,Symbol value) {
  uint64_t start=record_proof_input_steps();
  Symbol *members=allocate(literals->n,sizeof(*members));
  for(size_t i=0;i<literals->n;++i)members[i]=neg(formula(literals->args[i]));
  SplitGuard *outer=split_guard_intern(split_guards,members,literals->n);
  ThmBody outer_mask=*get_thm(split_guard_mask(outer));
  Symbol restriction=outer_mask.y,original_C=C,base=get_thm(theory_node(C).definition)->x;
  Symbol extra=unary(boolean.P1,unary(boolean.P0,Y));
  Symbol data=model_update(term(boolean.And,restriction,extra),Y);
  SplitGuards *saved_guards=split_guards;
  SplitGuard *saved_base=base_guard,*saved_active=active_split_guard;
  ExtraModel *saved_model=extra_model;
  MaskFrame *saved_masks=masks;
  Binding *saved_bindings=bindings;
  model_data=data;
  model_substitution=model_substitution_begin(data);
  C=get_thm(model_substitution_term(model_substitution,original_C))->out;
  extra_model=extra_model_begin(C,data,expand_operator,fol_equal,operator_congruence);
  clear_normalization();
  split_guards=split_guards_with_base(saved_guards,C);
  base_guard=split_guard_intern(split_guards,NULL,0);
  active_split_guard=split_guard_intern(split_guards,members,literals->n);
  Theorem rm=extra_model_round(extra_model,restriction);
  Theorem included=logic_and_right(logic_assume(C));
  included=logic_rewrite(included,ite_round_boolean(boolean.And,restriction,extra));
  included=logic_rewrite(logic_and_left(included),proof_symm(rm));
  branch_support=theory_retain(meet_rewrite(split_guard_base(base_guard),proof_equation(meet_from_implication(included))));

  require(get_thm(branch_support)->y==split_guard_value(active_split_guard),"branch restriction evidence");
  Dependencies *deps = dependencies + current_record;
  /* Dependency IDs are unique. Temporarily replace only the facts consumed
   * by this conflict, rather than copying/scanning every preceding step. */
  typedef struct {
    size_t index;
    Step previous;
  } ImportedStep;
  ImportedStep *imported = allocate(deps->count, sizeof(*imported));
  size_t imported_count = 0;
  for(size_t j=0;j<deps->count;++j) {
    size_t i=step_index[deps->ids[j]];
    if (i == SIZE_MAX)
      continue;
    ImportedStep *saved = imported + imported_count++;
    *saved = (ImportedStep){i, steps[i]};
    Step *s = steps + i, *old = &saved->previous;
    require(old->fact!=0,"live branch dependency");
    s->full_fact = 0;
    if(old->guard && split_guard_size(old->guard))
      model_substitution_define(model_substitution,split_guard_mask(old->guard));
    s->fact=theory_retain(branch_fact(old->fact,data));
    if(old->guard) {
      size_t n=split_guard_size(old->guard);Symbol *a=allocate(n,sizeof(*a));
      for(size_t k=0;k<n;++k)a[k]=split_guard_literal(old->guard,k);
      s->guard=split_guard_intern(split_guards,a,n);free(a);
      s->full_value=get_thm(model_substitution_term(model_substitution,old->full_value))->out;
    }
    Symbol mask=s->guard?split_guard_value(s->guard):C;
    require(get_thm(s->fact)->x==mask,"imported fact has canonical model guard");
  }
  branch_entries++;branch_entry_steps+=record_proof_input_steps()-start;
  masks=NULL;
  Binding *local=allocate(literals->n,sizeof(*local));
  for(size_t i=0;i<literals->n;++i) {
    require(ir_is(p,"lam",3)&&ir_is(p->args[0],"h",1),"AVATAR branch literal lambda");
    size_t k=0;while(k<split_guard_size(active_split_guard)&&split_guard_literal(active_split_guard,k)!=members[i])++k;
    require(k<split_guard_size(active_split_guard),"AVATAR branch member");
    Theorem fact=meet_chain(branch_support,split_guard_member(active_split_guard,k));
    local[i]=(Binding){.name=p->args[0],.annotation=p->args[1],.value=formula_type(p->args[1]),
                       .proof=change(fact,formula(p->args[1])),.next=bindings};
    bindings=local+i;p=p->args[2];
  }
  Theorem contradiction=change(eval(p,C,0),boolean.False);
  start=record_proof_input_steps();
  /* This is the only exit: specialize the remaining free extra slot to true
   * after obtaining a contradiction, and recover a baseline SAT conflict. */
  Theorem result=proof_symm(proof_trans(proof_equation(contradiction),bool_and_false(C)));
  result=model_substitution_equation(model_baseline_substitution(),result);
  Theorem identity=proof_equation_symm(proof_instantiate(boolean.identity,restriction,Y));
  Theorem clean=ite_rewrite(identity,proof_refl(boolean.True),proof_refl(boolean.False));
  clean=proof_trans(clean,proof_symm(rm));
  clean=proof_congruence(boolean.And,proof_refl(base),clean);
  result=proof_trans(result,clean);
  result=proof_as_application(result,boolean.And,base,restriction);
  result=positive_meet(signed_finish(base,restriction,true,result));
  ThmBody original=*get_thm(theory_node(original_C).definition);
  result=meet_chain(meet_projection(original.x,original.y,false),result);
  branch_exit_steps+=record_proof_input_steps()-start;
  bindings=saved_bindings;free(local);free(members);
  for (size_t i = 0; i < imported_count; ++i) {
    Step *s = steps + imported[i].index;
    release_step(s);
    *s = imported[i].previous;
  }
  free(imported);
  theory_release(branch_support);branch_support=0;
  ExtraModelStats ms=extra_model_stats(extra_model);
  branch_model_stats.agreements+=ms.agreements;branch_model_stats.agreement_hits+=ms.agreement_hits;
  branch_model_stats.units+=ms.units;branch_model_stats.hits+=ms.hits;
  branch_model_stats.preparation+=ms.preparation;branch_model_stats.applications+=ms.applications;
  branch_model_stats.parameters+=ms.parameters;
  branch_model_stats.parameter_nodes+=ms.parameter_nodes;
  branch_model_stats.parameter_hits+=ms.parameter_hits;
  branch_model_stats.parameter_setup+=ms.parameter_setup;
  branch_model_stats.parameter_transport+=ms.parameter_transport;
  extra_model_end(extra_model);extra_model=saved_model;
  split_guards_end(split_guards);split_guards=saved_guards;
  base_guard=saved_base;active_split_guard=saved_active;
  ModelSubstitutionStats ss=model_substitution_stats(model_substitution);
  model_stats.terms+=ss.terms;model_stats.facts+=ss.facts;
  model_stats.hits+=ss.hits;model_stats.steps+=ss.steps;
  model_substitution_end(model_substitution);model_substitution=NULL;
  C=original_C;model_data=0;masks=saved_masks;
  clear_normalization();
  return change(result,value);
}

static Theorem prove_signed_clause_impl(IrNode *p, IrNode *literals, Symbol value,
                                    Step *step) {
  if(enters_branch(literals,step))return prove_avatar_branch(p,literals,value);
  SplitGuard *sg = step->guard;
  Symbol base = sg ? split_guard_value(sg) : C;
  size_t plain_count = sg ? step->plain_count : literals->n;
  if (!literals->n)
    return change(eval(p, base, 0), boolean.False);
  IrNode *body = p;
  for (size_t i = 0; i < literals->n; ++i) {
    if (!ir_is(body, "lam", 3)) {
      Theorem known = eval(p, base, 0);
      if (!sg) return change(known, value);
      known = positive_meet(change(known, step->full_value));
      Symbol *as = allocate(literals->n + 1, sizeof(*as));
      as[0] = C;
      for (size_t j = 0; j < literals->n; ++j) {
        bool negative;
        literal_parts(formula(literals->args[j]), as + j + 1, &negative);
      }
      Theorem reduced = boolean_equation(
          term(boolean.And, base, step->full_value), term(boolean.And, base, value),
          literals->n + 1, as);
      free(as);
      return encode_meet(proof_as_application(
          proof_trans(proof_equation(known), reduced), boolean.And, base, value));
    }
    body = body->args[2];
  }
  ClauseTree *tree = clause_tree(value, plain_count);
  Theorem mask = proof_app(signed_filter(!tree->negative), base, tree->atom);
  Symbol g = get_thm(mask)->out;
  MaskFrame frame = {g, base, mask, masks};
  masks = &frame;
  Theorem *arguments = allocate(plain_count, sizeof(*arguments));
  size_t count = 0, plain_at = 0;
  split_clause(tree, signed_block(mask), arguments, &count, plain_count);
  require(count == plain_count, "clause hypothesis count");
  Binding *saved = bindings, *local = allocate(literals->n, sizeof(*local));
  for (size_t i = 0; i < literals->n; ++i) {
    require(ir_is(p, "lam", 3) && ir_is(p->args[0], "h", 1),
            "clause literal lambda");
    Symbol annotation = formula(p->args[1]);
    Theorem argument = sg && step->activation[i] != SIZE_MAX
        ? weaken(split_guard_member(sg, step->activation[i]), g)
        : arguments[plain_at++];
    local[i] = (Binding){.name = p->args[0],
                         .annotation = p->args[1],
                         .value = formula_type(p->args[1]),
                         .proof = change(argument, annotation),
                         .next = bindings};
    bindings = local + i;
    p = p->args[2];
  }
  Theorem zero = zero_of(eval(p, g, 0));
  bindings = saved;
  masks = frame.outer;
  zero = proof_as_application(proof_trans(zero, proof_equation(mask)),
                              signed_filter(!tree->negative), base, tree->atom);
  Theorem result = signed_finish(base, tree->atom, tree->negative, zero);
  free(arguments);
  free(local);
  free_tree(tree);
  return result;
}
static Theorem prove_signed_clause(IrNode *p,IrNode *literals,Symbol value,Step *step) {
  bool boundary=conflict_boundary(literals,step),strong=enters_branch(literals,step);
  uint64_t start=record_proof_input_steps(),entry=branch_entry_steps,exit=branch_exit_steps;
  Theorem result=prove_signed_clause_impl(p,literals,value,step);
  if(show_costs && boundary) {
    AvatarConflict *plan=avatar_schedule.records+current_record;
    fprintf(stderr,"  AVATAR conflict %s: %s; %llu steps (entry %llu, discharge %llu); "
      "estimate %llu saved / %llu boundary, %llu rewrites / %llu transport nodes\n",
      current_step,strong?"guard":"clause",(unsigned long long)(record_proof_input_steps()-start),
      (unsigned long long)(branch_entry_steps-entry),(unsigned long long)(branch_exit_steps-exit),
      (unsigned long long)plan->saving,(unsigned long long)plan->boundary,
      (unsigned long long)plan->rewrites,(unsigned long long)plan->operations);
  }
  return result;
}
/* Congruence preparation already exposes definitions syntactically. Align
 * its result with a folded operator by opening that operator explicitly,
 * without changing the quantifier evaluator's normal form. */
static Theorem congruence_match(Symbol a, Symbol b) {
  Theorem same = fol_match(a, b);
  if (same)
    return same;
  ThmBody x, y;
  if (defined_head(a, &x) && defined_head(b, &y)) {
    if (x.f == y.f && x.f == equality_axioms.Eq)
      return proof_congruence(x.f, congruence_match(x.x, y.x),
                              congruence_match(x.y, y.y));
    for (size_t i = fold_count; i--;) {
      if (y.f == folds[i].operation) {
        Theorem expanded = expand_operator(y.f, y.x, y.y);
        return proof_trans(fol_equal(a, get_thm(expanded)->f),
                           proof_symm(expanded));
      }
      if (x.f == folds[i].operation) {
        Theorem expanded = expand_operator(x.f, x.x, x.y);
        return proof_trans(expanded, fol_equal(get_thm(expanded)->f, b));
      }
    }
  }
  return fol_equal(a, b);
}
static Theorem imp_trans(Theorem a, Theorem b) {
  if (get_thm(a)->y != get_thm(b)->x)
    a = logic_rewrite(a, congruence_match(get_thm(a)->y, get_thm(b)->x));
  return bool_implication_transitive(a, b);
}
/* Congruence in the object argument, with the interpretation fixed. Derived
 * syntactically once per defined operator, including let's arbitrary body. */
static Theorem operator_congruence(Symbol op, Symbol a, Symbol b, Symbol fixed);
static Theorem expression_congruence(Symbol s, Symbol a, Symbol b,
                                     Symbol fixed);
static Theorem node_congruence(ThmBody h, Symbol a, Symbol b, Symbol fixed) {
  Symbol e = eq_value(a, b);
  Theorem lx = proof_template_substitute(h.x, a, fixed),
          rx = proof_template_substitute(h.x, b, fixed);
  Theorem ly = h.x == h.y ? lx : proof_template_substitute(h.y, a, fixed),
          ry = h.x == h.y ? rx : proof_template_substitute(h.y, b, fixed);
  Symbol x = get_thm(lx)->out, xx = get_thm(rx)->out, y = get_thm(ly)->out,
         yy = get_thm(ry)->out;
  if (x == xx && y == yy)
    return logic_from_truth(e, proof_equation(eq_reflexive(term(h.f, x, y))));
  Theorem first = expression_congruence(h.x, a, b, fixed);
  if (h.f == context.Let) {
    require(y == yy, "function-body substitution is not object congruence");
    return imp_trans(first, eq_let_substitution(x, xx, y));
  }
  if (ctx_is_pointwise(h.f)) {
    Theorem second =
        h.x == h.y ? first : expression_congruence(h.y, a, b, fixed);
    return logic_eq_congruence(h.f, first, second);
  }
  require(y == yy, "unsupported varying interpretation argument");
  return imp_trans(first, operator_congruence(h.f, x, xx, y));
}
static Theorem expression_congruence(Symbol s, Symbol a, Symbol b,
                                     Symbol fixed) {
  Symbol left = get_thm(proof_template_substitute(s, a, fixed))->out,
         right = get_thm(proof_template_substitute(s, b, fixed))->out,
         e = eq_value(a, b);
  if (left == right)
    return logic_from_truth(e, proof_equation(eq_reflexive(left)));
  if (s == X)
    return logic_assume(e);
  if (ctx_is_pointwise(s))
    return logic_eq_congruence(
        s, logic_assume(e),
        logic_from_truth(e, proof_equation(eq_reflexive(fixed))));
  Theorem d = theory_node(s).definition;
  require(d != 0, "unsupported opaque varying expression");
  ThmBody h = *get_thm(d);
  if (h.f == X || h.f == Y)
    return expression_congruence(h.f == X ? h.x : h.y, a, b, fixed);
  Theorem t = node_congruence(h, a, b, fixed);
  ThmBody eq = *get_thm(theory_node(get_thm(t)->y).definition);
  Theorem l = congruence_match(eq.x, left), r = congruence_match(eq.y, right);
  return logic_rewrite(t, proof_congruence(equality_axioms.Eq, l, r));
}
static Theorem expand_operator(Symbol op, Symbol a, Symbol b) {
  if(!theory_node(op).definition)return proof_equation_symm(proof_app(op,a,b));
  ThmBody h = *get_thm(theory_node(op).definition);
  ModelSubstitution *sub=model_substitution && b==model_data?model_substitution:NULL;
  if(!sub && use_split_model && b==baseline_data())sub=model_baseline_substitution();
  Theorem x = sub?model_substitution_term_at(sub,h.x,a):proof_template_substitute(h.x, a, b),
          y = h.x == h.y ? x : (sub?model_substitution_term_at(sub,h.y,a):proof_template_substitute(h.y, a, b)),
          out = proof_app(h.f, get_thm(x)->out, get_thm(y)->out),
          t = theory_scratch_reserve(1);
  require(rule_substitute2(theory_node(op).definition, x, y, out, t),
          "operator expansion");
  return proof_equation_symm(t);
}
static Theorem operator_congruence_derive(Symbol op, Symbol a, Symbol b,
                                          Symbol fixed) {
  Decl *decl = operator_decl(op);
  /* A binder inside an abbreviation is not a pointwise operation on its
   * body. Use substitution through the folded operator, just as for a
   * Skolem function; the resulting first-argument law is cached once. */
  if ((decl && decl->skolem) || (abbreviation_operator(op) && quantified_part(op))) {
    Symbol data =
        term(boolean.Pair, ctx_lift(unary(boolean.P0, fixed)),
             ctx_comp(unary(boolean.P1, fixed), ctx_keep(context.Tail)));
    Symbol body = term(op, context.Bvar0, data);
    Theorem t = fol_object_congruence(logic_assume(eq_value(a, b)), body);
    ThmBody eq = *get_thm(theory_node(get_thm(t)->y).definition);
    Theorem left=0,right=0;
    {
      if(!extra_model)extra_model=extra_model_begin(C,model_data?model_data:Y,expand_operator,fol_equal,operator_congruence);
      Theorem x=extra_model_normal(extra_model,eq.x),y=extra_model_normal(extra_model,eq.y);
      ThmBody hx=*get_thm(theory_node(get_thm(x)->f).definition),hy=*get_thm(theory_node(get_thm(y)->f).definition);
      Theorem lx=canonical_model_at(get_thm(x)->f,hx,false,fixed),ry=canonical_model_at(get_thm(y)->f,hy,false,fixed);
      if(lx)left=proof_trans(x,proof_trans(lx,fol_equal(get_thm(lx)->f,term(op,a,fixed))));
      if(ry)right=proof_trans(y,proof_trans(ry,fol_equal(get_thm(ry)->f,term(op,b,fixed))));
    }
    if(!left)left=fol_equal(eq.x,term(op,a,fixed));
    if(!right)right=fol_equal(eq.y,term(op,b,fixed));
    return logic_rewrite(t, proof_congruence(equality_axioms.Eq, left, right));
  }

  Theorem d = theory_node(op).definition;
  require(d != 0, "defined first-argument congruence required");
  ThmBody h = *get_thm(d);
  Theorem t = (h.f == X || h.f == Y)
                  ? expression_congruence(h.f == X ? h.x : h.y, a, b, fixed)
                  : node_congruence(h, a, b, fixed);
  return logic_rewrite(
      t, proof_congruence(equality_axioms.Eq,
                          proof_symm(expand_operator(op, a, fixed)),
                          proof_symm(expand_operator(op, b, fixed))));
}
static Theorem operator_congruence(Symbol op, Symbol a, Symbol b,
                                   Symbol fixed) {
  ProofRecipe r = {.name = "TPTP first argument equality.v1",
                   .arity = 3,
                   .parameter = op,
                   .derive_for = operator_congruence_derive};
  return proof_recipe_apply(&r, a, b, fixed);
}
static Theorem operator_meet_derive(Symbol op, Symbol a, Symbol b,
                                    Symbol fixed) {
  return meet_from_implication(operator_congruence_derive(op, a, b, fixed));
}
static Theorem operator_meet_congruence(Symbol op, Symbol a, Symbol b,
                                        Symbol fixed) {
  ProofRecipe r = {.name = "TPTP first argument meet equality.v1",
                   .arity = 3,
                   .parameter = op,
                   .derive_for = operator_meet_derive};
  return proof_recipe_apply(&r, a, b, fixed);
}
static Theorem replay_congruence(Symbol op, Theorem a, Theorem b) {
  return meet_eq_congruence(op, a, b);
}
static Theorem unchanged(Symbol guard, Symbol value) {
  return from_truth(guard, proof_equation(eq_reflexive(value)));
}
/* Proof-local transport DAG. Equality statements, actual free-variable
 * bindings, and model/context identity form the key; theorem slot numbers
 * and temporary Binding addresses are deliberately not used. */
typedef struct MotiveMemo {
  IrNode *term,*variable;
  ThmBody equality;
  Symbol data,condition;
  unsigned depth,mode;
  size_t count;
  uint64_t hash;
  Symbol *values;
  Theorem proof;
  struct MotiveMemo *next;
} MotiveMemo;
static MotiveMemo **motive_table;
static size_t motive_capacity,motive_count;
static uint64_t motive_hits,motive_builds;
static uint64_t motive_hash(uint64_t h,uint64_t value) {
  return (h^value)*UINT64_C(1099511628211);
}
static void clear_motives(void) {
  for(size_t i=0;i<motive_capacity;++i)
    for(MotiveMemo *m=motive_table[i],*next;m;m=next) {
      next=m->next;theory_release(m->proof);free(m->values);free(m);
    }
  free(motive_table);motive_table=NULL;motive_capacity=motive_count=0;
}
static Theorem motive_uncached(IrNode *,IrNode *,Theorem,bool,bool);
static Theorem native_motive_uncached(IrNode *,IrNode *,Theorem,bool,bool);
static Theorem cached_motive(IrNode *n,IrNode *v,Theorem equality,bool proposition,
                            bool project,bool native) {
  if(n==v) {
    require(!proposition,"object motive variable used as proposition");
    return equality;
  }
  ThmBody h=*get_thm(equality);
  TermSupport support=term_support(layouts,n);
  Symbol *values=allocate(support.count*2,sizeof(*values));
  size_t count=0;bool dependent=false;
  unsigned mode=(unsigned)proposition|((unsigned)project<<1)|((unsigned)native<<2);
  uint64_t hash=motive_hash(motive_hash(n->id,v->id),mode);
  hash=motive_hash(motive_hash(hash,model_data),C);
  hash=motive_hash(hash,context_depth);
  hash=motive_hash(motive_hash(motive_hash(motive_hash(hash,h.out),h.f),h.x),h.y);
  for(size_t i=0;i<support.count;++i) {
    if(support.variables[i]==v){dependent=true;continue;}
    Binding *b=binding(support.variables[i],true);
    values[count++]=b->value;values[count++]=b->depth;
    hash=motive_hash(motive_hash(hash,b->value),b->depth);
  }
  if(motive_capacity)
    for(MotiveMemo *m=motive_table[hash&(motive_capacity-1)];m;m=m->next)
      if(m->hash==hash && m->term==n && m->variable==v && m->mode==mode &&
         m->data==model_data && m->condition==C && m->depth==context_depth &&
         !memcmp(&m->equality,&h,sizeof(h)) && m->count==count &&
         !memcmp(m->values,values,count*sizeof(*values))) {
        ++motive_hits;free(values);return m->proof;
      }
  Theorem result;
  if(!dependent) {
    Symbol value=proposition?formula(n):object(n,project);
    result=native?proof_refl(value):unchanged(h.x,value);
  } else result=native?native_motive_uncached(n,v,equality,proposition,project):
                       motive_uncached(n,v,equality,proposition,project);
  ThmBody result_body=*get_thm(result);
  if(native && result_body.out==result_body.f && result_body.x==X && result_body.y==Y) {
    /* In particular X/Y identities are borrowed from the enclosing scratch
     * cache. They are already cheap and must not acquire a shorter owner. */
    free(values);return result;
  }
  if(motive_count==motive_capacity) {
    size_t cap=motive_capacity?motive_capacity*2:128;
    require(cap>motive_capacity,"motive cache size");
    MotiveMemo **table=allocate(cap,sizeof(*table));
    for(size_t i=0;i<motive_capacity;++i)
      for(MotiveMemo *m=motive_table[i],*next;m;m=next) {
        next=m->next;size_t j=m->hash&(cap-1);m->next=table[j];table[j]=m;
      }
    free(motive_table);motive_table=table;motive_capacity=cap;
  }
  /* Some primitive results are borrowed permanent reservations, rather
   * than reference-owned cache entries. Give those an independent lifetime. */
  if(theory_is_reserved(result)) {
    ThmBody body=*get_thm(result);
    Theorem x=proof_refl(body.x),y=proof_refl(body.y),out=proof_refl(body.out);
    Theorem owned=theory_scratch_reserve(1);
    require(rule_substitute1(result,x,y,out,owned),"retain motive theorem");
    result=owned;
  }
  size_t slot=hash&(motive_capacity-1);
  MotiveMemo *m=allocate(1,sizeof(*m));
  *m=(MotiveMemo){n,v,h,model_data,C,context_depth,mode,count,hash,values,
                  theory_retain(result),motive_table[slot]};
  motive_table[slot]=m;++motive_count;++motive_builds;return m->proof;
}
static Theorem motive(IrNode *n,IrNode *v,Theorem e,bool proposition,bool project) {
  return cached_motive(n,v,e,proposition,project,false);
}
static Theorem native_motive(IrNode *n,IrNode *v,Theorem e,bool proposition,bool project) {
  return cached_motive(n,v,e,proposition,project,true);
}
static Theorem motive(IrNode *n, IrNode *v, Theorem equality, bool proposition,
                      bool project);
static Theorem motive_tuple(IrNode **nodes, size_t n, IrNode *v,
                            Theorem equality) {
  if (n == 1)
    return motive(*nodes, v, equality, false, false);
  size_t k = (n + 1) / 2;
  return replay_congruence(boolean.Pair, motive_tuple(nodes, k, v, equality),
                           motive_tuple(nodes + k, n - k, v, equality));
}
static Theorem pack_equalities(Theorem *values, size_t n, Symbol guard) {
  if (!n)
    return unchanged(guard, X);
  if (n == 1)
    return values[0];
  size_t k = (n + 1) / 2;
  return replay_congruence(boolean.Pair, pack_equalities(values, k, guard),
                           pack_equalities(values + k, n - k, guard));
}
/* Pointwise lifting, with the operands kept opaque. */
static Theorem lift_operation(Symbol op, Symbol a, Symbol b) {
  Theorem t = proof_expand(context.Lift, term(op,a,b), term(op,a,b));
  t = proof_trans(t, ctx_congruence(op,a,b,context.Tail));
  return proof_trans(t, proof_congruence(op,
      proof_symm(proof_expand(context.Lift,a,a)),
      proof_symm(proof_expand(context.Lift,b,b))));
}
static Theorem lift_equality_law(Symbol guard, Symbol a, Symbol b) {
  Theorem t = lift_operation(boolean.And,guard,eq_value(a,b));
  return proof_trans(t,proof_congruence(boolean.And,proof_refl(ctx_lift(guard)),
                                      lift_operation(equality_axioms.Eq,a,b)));
}
static Theorem lift_equality(Theorem equality) {
  ThmBody h=*get_thm(equality), e;
  require(h.out==h.x && h.f==boolean.And && defined_head(h.y,&e) &&
          e.f==equality_axioms.Eq,"guarded equality under binder");
  static const ProofRecipe law={.name="TPTP lift meet equality.v1",.arity=3,
                               .derive=lift_equality_law,.equation=true};
  Theorem t=proof_diagonal_congruence(context.Lift,proof_equation(equality));
  t=proof_trans(t,proof_recipe_apply(&law,h.x,e.x,e.y));
  return proof_as_application(t,boolean.And,ctx_lift(h.x),
                             eq_value(ctx_lift(e.x),ctx_lift(e.y)));
}
static Theorem quantified_equality_law(Symbol op,Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  BinderPropagation binder={op,op==quantifiers.All?quant_all_context(X,Y):
                                                 quant_exists_context(X,Y)};
  return meet_from_implication(binder_extensionality(binder,a,b));
}
/* lift(M)<=eq(P,Q) gives M<=all(eq(P,Q)), then quantified extensionality.
 * Evaluate only the outer And and rounding at the counterexample: P and Q
 * stay opaque, so the bridge has constant cost irrespective of body size. */
static Theorem close_motive_binder(Symbol op,Symbol guard,Theorem body) {
  ThmBody h=*get_thm(body),e;
  require(h.out==ctx_lift(guard) && h.f==boolean.And && h.x==h.out &&
          defined_head(h.y,&e) && e.f==equality_axioms.Eq,
          "quantified motive guard");
  Symbol all=quant_all(h.y),w=fol_witness(all,false);
  Theorem lifted=ctx_assign(w,h.x);
  Theorem t=proof_congruence(context.Let,proof_refl(w),proof_equation(body));
  t=proof_trans(proof_symm(lifted),t);
  t=proof_trans(t,ctx_let_congruence(boolean.And,w,h.x,h.y));
  Theorem proposition=proof_trans(logic_proposition(h.y),
                                  proof_symm(ite_round_definition(h.y)));
  Theorem rounded=proof_congruence(context.Let,proof_refl(w),proposition);
  rounded=proof_trans(rounded,ctx_let_congruence(conditional.RoundBool,w,h.y,h.y));
  rounded=proof_trans(rounded,ite_round_definition(ctx_let(w,h.y)));
  rounded=proof_trans(rounded,proof_symm(quant_all_counterexample(h.y)));
  t=proof_trans(t,proof_congruence(boolean.And,lifted,rounded));
  t=proof_as_application(t,boolean.And,guard,all);
  ProofRecipe law={.name="TPTP quantified meet equality.v1",.arity=2,
                  .parameter=op,.derive_for=quantified_equality_law};
  return meet_chain(t,proof_recipe_apply(&law,e.x,e.y,Y));
}
/* Only the changing hole is lifted under a native rewrite. The quantified
 * body is a kernel term, so quantifier congruence itself needs no context
 * propagation, extensionality, or introduction/elimination reasoning. */
static Theorem quantified_motive(IrNode *n,IrNode *v,Theorem equality,bool native) {
  QuantBlock q=quant_block(n);
  Binding *saved=bindings,*bs=allocate(q.count,sizeof(*bs));
  Symbol *values=allocate(q.count,sizeof(*values));
  selectors(context.Bvar0,values,q.count);
  Symbol guard=native?0:get_thm(equality)->x;
  Theorem inside=native?proof_diagonal_congruence(context.Lift,equality):
                         lift_equality(equality);
  ++context_depth;
  for(size_t i=0;i<q.count;++i) {
    IrNode *b=q.binders[i];
    require(ir_is(b,":",2) && ir_is(b->args[0],"$BOUND",1) &&
            ir_is(b->args[1],"$i",0),"individual rewrite quantifier binder");
    for(size_t j=0;j<i;++j)
      require(bs[j].name!=b->args[0],"duplicate rewrite quantifier binder");
    bs[i]=(Binding){.name=b->args[0],.value=values[i],.object=true,
                    .depth=context_depth,.next=bindings};
    bindings=bs+i;
  }
  Theorem body=native?native_motive(q.body,v,inside,true,false):
                       motive(q.body,v,inside,true,false);
  --context_depth;bindings=saved;
  free(values);free(bs);free(q.binders);
  Symbol op=q.exists?quantifiers.Exists:quantifiers.All;
  return native?proof_diagonal_congruence(op,body):close_motive_binder(op,guard,body);
}
static Theorem motive_uncached(IrNode *n, IrNode *v, Theorem equality, bool proposition,
                      bool project) {
  Symbol guard = get_thm(equality)->x;
  if (n == v) {
    require(!proposition, "object motive variable used as proposition");
    return equality;
  }
  if (ir_is(n, "$VAR", 1) || ir_is(n, "$inhabited", 1))
    return unchanged(guard, object(n, project));
  if (ir_is(n, "$true", 0) || ir_is(n, "$false", 0))
    return unchanged(guard, formula(n));
  if (ir_is(n, "~", 1)) {
    Theorem t = motive(n->args[0], v, equality, true, false);
    return replay_congruence(boolean.Not, t, t);
  }
  if (ir_is(n, "$=", 3))
    return replay_congruence(equality_axioms.Eq,
                             motive(n->args[1], v, equality, false, true),
                             motive(n->args[2], v, equality, false, true));
  if (ir_is(n,"!",2) || ir_is(n,"?",2))
    return quantified_motive(n,v,equality,false);
  Symbol op=formula_connective(n);
  if (op) {
    Theorem first=motive(n->args[0],v,equality,true,false);
    Theorem second=motive(n->args[1],v,equality,true,false);
    return replay_congruence(op,first,second);
  }
  Decl *d = declaration(n->name, n->n, proposition);
  if (!n->n)
    return unchanged(
        guard, d->abbreviation ? (proposition ? formula(n) : object(n, project))
                               : unary(d->op, model()));
  Theorem t;
  if (d->abbreviation) {
    Symbol *positions = allocate(d->slots, sizeof(*positions));
    Theorem *values = allocate(d->slots, sizeof(*values));
    selectors(X, positions, d->slots);
    for (size_t i = 0; i < d->slots; ++i) {
      values[i] = unchanged(guard, positions[i]);
      for (size_t j = 0; j < d->arity; ++j)
        if (positions[i] == d->layout[j]) {
          values[i] = motive(n->args[j], v, equality, false, false);
          break;
        }
    }
    t = pack_equalities(values, d->slots, guard);
    free(positions);
    free(values);
  } else
    t = motive_tuple(n->args, n->n, v, equality);
  ThmBody parts = *get_thm(theory_node(get_thm(t)->y).definition);
  return meet_chain(t, operator_meet_congruence(d->op, parts.x, parts.y, model()));
}
/* Ordinary kernel congruence in the persistent interpretation. */
static Theorem native_motive(IrNode *n, IrNode *v, Theorem equality, bool proposition,
                      bool project);
static Theorem native_motive_tuple(IrNode **nodes, size_t n, IrNode *v,
                            Theorem equality) {
  if (n == 1)
    return native_motive(*nodes, v, equality, false, false);
  size_t k = (n + 1) / 2;
  return proof_congruence(boolean.Pair, native_motive_tuple(nodes, k, v, equality),
                           native_motive_tuple(nodes + k, n - k, v, equality));
}
static Theorem native_pack_equalities(Theorem *values, size_t n, Symbol guard) {
  if (!n)
    return proof_refl( X);
  if (n == 1)
    return values[0];
  size_t k = (n + 1) / 2;
  return proof_congruence(boolean.Pair, native_pack_equalities(values, k, guard),
                           native_pack_equalities(values + k, n - k, guard));
}
static Theorem native_motive_uncached(IrNode *n, IrNode *v, Theorem equality, bool proposition,
                      bool project) {
  Symbol guard = C; /* Only passed to the tuple helper. */
  if (n == v) {
    require(!proposition, "object motive variable used as proposition");
    return equality;
  }
  if (ir_is(n, "$VAR", 1) || ir_is(n, "$inhabited", 1))
    return proof_refl( object(n, project));
  if (ir_is(n, "$true", 0) || ir_is(n, "$false", 0))
    return proof_refl( formula(n));
  if (ir_is(n, "~", 1)) {
    Theorem t = native_motive(n->args[0], v, equality, true, false);
    return proof_congruence(boolean.Not, t, t);
  }
  if (ir_is(n, "$=", 3))
    return proof_congruence(equality_axioms.Eq,
                             native_motive(n->args[1], v, equality, false, true),
                             native_motive(n->args[2], v, equality, false, true));
  if (ir_is(n,"!",2) || ir_is(n,"?",2))
    return quantified_motive(n,v,equality,true);
  Symbol op=formula_connective(n);
  if (op) {
    Theorem first=native_motive(n->args[0],v,equality,true,false);
    Theorem second=native_motive(n->args[1],v,equality,true,false);
    return proof_congruence(op,first,second);
  }
  Decl *d = declaration(n->name, n->n, proposition);
  if (!n->n)
    return proof_refl( d->abbreviation ? (proposition ? formula(n) : object(n, project))
                               : unary(d->op, model()));
  Theorem t;
  if (d->abbreviation) {
    Symbol *positions = allocate(d->slots, sizeof(*positions));
    Theorem *values = allocate(d->slots, sizeof(*values));
    selectors(X, positions, d->slots);
    for (size_t i = 0; i < d->slots; ++i) {
      values[i] = proof_refl( positions[i]);
      for (size_t j = 0; j < d->arity; ++j)
        if (positions[i] == d->layout[j]) {
          values[i] = native_motive(n->args[j], v, equality, false, false);
          break;
        }
    }
    t = native_pack_equalities(values, d->slots, guard);
    free(positions);
    free(values);
  } else
    t = native_motive_tuple(n->args, n->n, v, equality);
  return proof_congruence(d->op,t,proof_refl(model()));
}
/* Preserve the weakest known guard: weakening a model-global equality to
 * local hypotheses would hide the common-fallback shortcut. */
static Theorem unit_evidence(IrNode *n, Symbol guard, unsigned depth) {
  require(depth < 512, "unit equality evidence nesting limit");
  if(ir_is(n,"h",1)) return expose_formula(binding(n,false)->proof);
  if(ir_is(n,"app",3) && ir_is(n->args[0],"$sym",0)) {
    IrNode *ts=n->args[1],*ps=n->args[2];
    require(!strcmp(ts->name, "[]") && ts->n == 3 &&
                ir_is(ts->args[0], "$i", 0) && !strcmp(ps->name, "[]") &&
                ps->n == 1,
            "unit equality symmetry signature");
    Symbol a=object(ts->args[1],true),b=object(ts->args[2],true);
    Theorem t =
        change(unit_evidence(ps->args[0], guard, depth + 1), eq_value(a, b));
    return meet_rewrite(t,eq_symmetric_values(a,b));
  }
  return expose_formula(eval(n,guard,depth+1));
}
static Theorem rewritten(IrNode *n, Symbol guard, unsigned depth) {
  /* Both models share native unit rewriting; this never changes model data. */
  IrNode *b = n->args[0];
  require(ir_is(b, ":", 2) && ir_is(b->args[0], "$VAR", 1) &&
              ir_is(b->args[1], "$i", 0),
          "individual rewrite motive binder expected");
  for (Binding *p = bindings; p; p = p->next)
    require(p->name != b->args[0], "rewrite motive captures a variable");
  Theorem e = native_equalities
                  ? unit_evidence(n->args[2], guard, depth + 1)
                  : expose_formula(eval(n->args[2], guard, depth + 1)),
          m = eval(n->args[3], guard, depth + 1);
  ThmBody h;
  require(defined_head(get_thm(e)->y, &h) && h.f == equality_axioms.Eq,
          "rewrite needs equality evidence");
  if (native_equalities) {
    if(!extra_model)extra_model=extra_model_begin(C,model_data?model_data:Y,expand_operator,fol_equal,operator_congruence);
    Theorem exact=extra_model_exact(extra_model,e);
    if(exact) {
      Theorem transport=native_motive(n->args[1],b->args[0],exact,true,false);
      m=change(m,get_thm(transport)->out);
      ++native_rewrites;
      return encode_meet(meet_rewrite(positive_meet(m),transport));
    }
    e=weaken(e,guard);
  }
  Theorem transported = motive(n->args[1], b->args[0], e, true, false);
  ThmBody endpoints = *get_thm(theory_node(get_thm(transported)->y).definition);
  m = change(m, endpoints.x);
  return encode_meet(meet_eq_rewrite(positive_meet(m), transported));
}

static void signature(IrNode *n) {
  require(ir_is(n, "signature", 4) && n->args[0]->n == 0 &&
              !strcmp(n->args[1]->name, "[]") && !n->args[1]->n &&
              !strcmp(n->args[2]->name, "[]"),
          "untyped signature expected");
  bool pred = ir_is(n->args[3], "$o", 0);
  require(pred || ir_is(n->args[3], "$i", 0), "unsupported result sort");
  for (size_t i = 0; i < n->args[2]->n; ++i)
    require(ir_is(n->args[2]->args[i], "$i", 0), "unsupported argument sort");
  for (size_t i = 0; i < decl_count; ++i)
    require(strcmp(decls[i].name, n->args[0]->name) != 0,
            "duplicate signature symbol");
  char prefix[100];
  snprintf(prefix, sizeof(prefix), "tptp.projected.%s.%zu.",
           pred ? "predicate" : "function", n->args[2]->n);
  char *k = key(prefix, n->args[0]->name);
  Symbol op = 0;
  bool existing = theorem_metadata_symbol_id(&metadata, k, &op);
  free(k);
  decls = realloc(decls, (decl_count + 1) * sizeof(*decls));
  require(decls != NULL, "signature allocation");
  Decl *d = decls + decl_count++;
  *d = (Decl){.name = n->args[0]->name,
              .arity = n->args[2]->n,
              .predicate = pred,
              .op = op,
              .skolem = !existing};
  if (!existing) {
    return;
  }
  proof_recipes_add_constructor(op);
  if (d->arity) {
    snprintf(prefix, sizeof(prefix), "tptp.proof.projected_input/%s.%zu.",
             pred ? "predicate" : "function", d->arity);
    k = key(prefix, d->name);
    d->input = lemma(k);
    free(k);
  }
  if (!pred) {
    snprintf(prefix, sizeof(prefix),
             "tptp.proof.projected_output/function.%zu.", d->arity);
    k = key(prefix, d->name);
    d->output = lemma(k);
    free(k);
  }
}
static Theorem define_skolem(IrNode *j, IrNode *conclusion) {
  require(ir_is(j, "skolem_def", 3) && j->args[0]->n == 0 &&
              !strcmp(j->args[1]->name, "[]"),
          "Skolem parameter list required");
  Decl *d = NULL;
  for (size_t i = 0; i < decl_count; ++i)
    if (!strcmp(decls[i].name, j->args[0]->name))
      d = decls + i;
  require(d && d->skolem && !d->op && d->arity == j->args[1]->n &&
              !d->predicate,
          "fresh Skolem function required");
  IrNode *delta = j->args[2];
  bool negative = ir_is(delta, "~", 1);
  IrNode *quantified = negative ? delta->args[0] : delta;
  require(ir_is(quantified, negative ? "!" : "?", 2),
          "existential or negative-universal Skolem premise");
  QuantBlock block = quant_block(quantified);
  Binding *saved = bindings, *params = bind_variables(j->args[1]);
  Symbol q = formula(delta), base = formula(quantified),
         body = fol_body(base, !negative), w = fol_witness(base, !negative);
  Symbol *values = allocate(block.count, sizeof(*values));
  selectors(w, values, block.count);
  Symbol value = term(toU, values[0], Y);
  free(values);
  if (!d->arity)
    value = get_thm(proof_template_substitute(value, X, X))->out;
  d->op = definition_fresh(definitions, X, value, value);
  if(!d->arity)fol_prove_unary(d->op);
  if (use_split_model && model_boundary_prepared)
    extra_model_operator(extra_model,d->op,baseline_data(),d->arity==0);
  proof_recipes_add_constructor(d->op);
  fol_fold_model_begin(folds + fold_count++, d->op, d->arity != 0);
  Binding *bound = allocate(d->arity, sizeof(*bound));
  if (d->arity) {
    require(ir_is(conclusion, "!", 2) && conclusion->args[0]->n == d->arity,
            "Skolem universal parameters");
    Symbol *values = allocate(d->arity, sizeof(*values));
    selectors(X, values, d->arity);
    for (size_t i = 0; i < d->arity; ++i) {
      IrNode *b = conclusion->args[0]->args[i];
      require(ir_is(b, ":", 2) && ir_is(b->args[0], "$BOUND", 1) &&
                  ir_is(b->args[1], "$i", 0),
              "Skolem bound parameter sort");
      for (size_t j = 0; j < i; ++j)
        require(bound[j].name != b->args[0],
                "duplicate Skolem parameter binder");
      bound[i] = (Binding){.name = b->args[0],
                           .value = values[i],
                           .object = true,
                           .next = bindings};
      bindings = bound + i;
    }
    free(values);
    conclusion = conclusion->args[1];
  }
  Symbol wanted = formula(conclusion);
  ThmBody h;
  require(defined_head(wanted, &h) && h.f == boolean.Impl,
          "Skolem conclusion implication");
  Theorem bridge =
      negative ? quant_all_counterexample(body) : quant_exists_witness(body);
  bridge = proof_trans(bridge, fol_evaluate(w, body));
  if (negative)
    bridge = proof_diagonal_congruence(boolean.Not, bridge);
  bridge = proof_trans(formula_equal(q, get_thm(bridge)->out), bridge);
  Theorem known = proof_as_application(proof_symm(bool_and_idempotent(q)),
                                       boolean.And, q, q);
  known = encode_meet(meet_rewrite(known, bridge));
  known = residual_witness(known, &block, w, h.y);
  known = positive_meet(known);
  Theorem truth = bool_implies_intro(q, h.y, proof_symm(proof_equation(known)));
  truth =
      proof_rewrite_arguments(truth, formula_equal(q, h.x), proof_refl(h.y));
  Theorem result = from_truth(C, proof_equation(truth));
  free(block.binders);
  bindings = saved;
  free(params);
  free(bound);
  return result;
}
/* Definition parameters need not use their head order as the internal
 * variable layout. Reuse a previous body, including its dummy slots, when
 * syntactic matching identifies such a layout. */
static void define_abbreviation(IrNode *j) {
  require(ir_is(j, "definition", 3) && j->args[0]->n == 0 &&
              !strcmp(j->args[1]->name, "[]"),
          "definition parameter list");
  Decl *d = NULL;
  for (size_t i = 0; i < decl_count; ++i)
    if (!strcmp(decls[i].name, j->args[0]->name))
      d = decls + i;
  require(d && !d->op && !d->abbreviation && d->skolem &&
              d->arity == j->args[1]->n,
          "fresh defined symbol required");
  IrNode **ps = allocate(d->arity, sizeof(*ps));
  for (size_t i = 0; i < d->arity; ++i) {
    IrNode *b = j->args[1]->args[i];
    require(ir_is(b, ":", 2) && ir_is(b->args[0], "$VAR", 1) &&
                ir_is(b->args[1], "$i", 0),
            "definition individual parameter");
    ps[i] = b->args[0];
    for (size_t k = 0; k < i; ++k)
      require(ps[i] != ps[k], "duplicate definition parameter");
  }
  TermSupport support = term_support(layouts, j->args[2]);
  for (size_t i = 0; i < support.count; ++i) {
    bool found = false;
    for (size_t k = 0; k < d->arity; ++k)
      if (ps[k] == support.variables[i])
        found = true;
    require(found, "free variable in definition body");
  }
  unsigned mode = d->predicate ? 2 : 1;
  bool reused = term_layout_find(layouts, j->args[2], mode, ps, d->arity,
                                 &d->layout, &d->slots, &d->op, selectors);
  /* Named object applications already return projected objects; their
   * compilation is identical in either object mode. */
  if (!reused && !d->predicate && !ir_is(j->args[2], "$VAR", 1))
    reused = term_layout_find(layouts, j->args[2], 0, ps, d->arity, &d->layout,
                              &d->slots, &d->op, selectors);
  if (!reused) {
    d->layout = allocate(d->arity, sizeof(*d->layout));
    d->slots = support.count;
    Symbol *positions = allocate(d->slots, sizeof(*positions));
    selectors(X, positions, d->slots);
    size_t at = 0;
    for (size_t i = 0; i < d->arity; ++i) {
      bool used = false;
      for (size_t k = 0; k < support.count; ++k)
        if (ps[i] == support.variables[k])
          used = true;
      d->layout[i] = used ? positions[at++] : UINT64_MAX;
    }
    free(positions);
    Binding *saved = bindings, *bs = allocate(d->arity, sizeof(*bs));
    size_t old_slots = layout_slots;
    layout_slots = d->slots;
    for (size_t i = 0; i < d->arity; ++i) {
      bs[i] = (Binding){.name = ps[i],
                        .value = d->layout[i] == UINT64_MAX ? X : d->layout[i],
                        .object = true,
                        .next = bindings};
      bindings = bs + i;
    }
    d->op = compile(j->args[2], mode);
    bindings = saved;
    layout_slots = old_slots;
    free(bs);
  }
  d->abbreviation = true;
  d->skolem = false;
  ++abbreviation_count;
  bool folded = d->op <= Y || theory_node(d->op).constant;
  for (size_t i = 0; i < fold_count; ++i)
    if (folds[i].operation == d->op)
      folded = true;
  if (!folded)
    fol_fold_model_begin(folds + fold_count++, d->op, true);
  if (show_costs) {
    fprintf(stderr,
            "  definition %s: %s, %zu layout slots, %zu live parameters\n",
            d->name, reused ? "reused node" : "compiled body", d->slots,
            support.count);
  }
  free(ps);
}
static Symbol baseline_data(void) {
  return model_update(boolean.True,Y);
}
static void prepare_identity_gate(Theorem support,Symbol data) {
  Theorem app=proof_template_substitute(C,X,data);
  Theorem transport=fol_fold_context(C,X,data,context.Id);
  Theorem unfold=proof_symm(ctx_right_identity(term(C,X,data)));
  Theorem same=proof_trans(proof_equation(app),proof_trans(unfold,transport));
  ThmBody rhs=*get_thm(theory_node(get_thm(same)->f).definition);
  same=proof_trans(same,expand_operator(rhs.f,rhs.x,rhs.y));
  same=proof_trans(same,extra_model_normal(extra_model,get_thm(same)->f));
  support=logic_rewrite(support,same);
  extra_model_gate(extra_model,support);
}
static void prepare_context_gates(void) {
  Theorem base=logic_and_left(logic_assume(C));
  Theorem truth=logic_from_truth(C,proof_symm(ite_true(boolean.True,boolean.False)));
  prepare_identity_gate(logic_assume(C),Y);
  prepare_identity_gate(bool_implications_conjoin(base,truth),baseline_data());
}
static void prepare_model_boundary(void) {
  if(model_boundary_prepared)return;
  model_boundary_prepared=true;
  if(!extra_model)extra_model=extra_model_begin(C,model_data?model_data:Y,expand_operator,fol_equal,operator_congruence);
  ThmBody h=*get_thm(theory_node(C).definition);
  require(h.f==boolean.And,"parameterized model guard");
  Theorem base=logic_and_left(logic_assume(C));
  extra_model_gate(extra_model,base);
  extra_model_gate(extra_model,bool_implications_conjoin(base,logic_from_truth(C,proof_refl(boolean.True))));
  Theorem truth=logic_from_truth(C,proof_symm(ite_true(boolean.True,boolean.False)));
  Theorem baseline=bool_implications_conjoin(base,truth);
  extra_model_gate(extra_model,baseline);
  extra_model_context_gates(extra_model,prepare_context_gates);
  extra_model_canonical(extra_model, canonical_model_at);
  Symbol data=baseline_data();
  extra_model_operator(extra_model,toU,data,false);
  for(size_t i=0;i<decl_count;++i)if(decls[i].op && !decls[i].abbreviation)
    extra_model_operator(extra_model,decls[i].op,data,decls[i].arity==0);
}
/* Equality implies Boolean equivalence, without an iff congruence detour. */
static Theorem equality_iff(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Theorem forward=eq_implies(a,b);
  Theorem backward=bool_implication_transitive(eq_symmetry(a,b),eq_implies(b,a));
  Theorem both=bool_implications_conjoin(forward,backward);
  Symbol atoms[]={a,b};
  return logic_rewrite(both,boolean_equation(get_thm(both)->y,term(prover_iff(),a,b),2,atoms));
}
static Theorem split_definition_fact(Symbol value) {
  ThmBody h=*get_thm(theory_node(value).definition);
  require(h.f==prover_iff(),"split equivalence shape");
  prepare_model_boundary();
  Theorem eq=extra_model_compare(extra_model,h.x,h.y);
  static const ProofRecipe law={.name="TPTP equality implies iff.v1",.arity=2,.derive=equality_iff};
  return encode_meet(meet_from_implication(bool_implication_transitive(eq,proof_recipe_apply(&law,h.x,h.y,Y))));
}
/* Definitions only: no split assignment is asserted. Ground components
 * reuse their formula; non-ground components reuse its universal closure. */
static void define_split(IrNode *j) {
  if (!split_guards) {
    split_guards = split_guards_begin(C, lemma("tptp.proof.assumption_independent_X"));
    base_guard = split_guard_intern(split_guards, NULL, 0);
  }
  ++split_count;
  require(j->args[0]->n == 0 && ir_is(j->args[1], "clause", 2),
          "split name and component clause required");
  Decl *d = NULL;
  for (size_t i = 0; i < decl_count; ++i)
    if (!strcmp(decls[i].name, j->args[0]->name))
      d = decls + i;
  require(d && !d->op && !d->abbreviation && d->skolem && d->predicate &&
              !d->arity, "fresh nullary split predicate required");
  IrNode *c = j->args[1];
  require(!strcmp(c->args[1]->name, "[]"), "component literal list");
  Binding *saved = bindings, *bs = bind_variables(c->args[0]);
  if (c->args[0]->n) {
    ++context_depth;
    Symbol *values = allocate(c->args[0]->n, sizeof(*values));
    selectors(context.Bvar0, values, c->args[0]->n);
    for (size_t i = 0; i < c->args[0]->n; ++i) {
      bs[i].value = values[i];
      bs[i].depth = context_depth;
    }
    free(values);
  }
  Symbol value = clause(c->args[1]);
  if (c->args[0]->n) {
    --context_depth;
    value = quant_all(value);
  }
  bindings = saved;
  free(bs);
  layout_slots = 0;
  d->component_value=value;
  if (use_split_model) {
    prepare_model_boundary();
    Symbol baseline=get_thm(model_substitution_term(model_baseline_substitution(),value))->out;
    Theorem transport=extra_model_parameter(extra_model,value,baseline);
    require(transport!=0,"explicit parameter abstraction");
    d->component_bridge=theory_retain(meet_from_implication(transport));
    value=baseline;
  }
  d->op = value;
  d->abbreviation = true;
  d->skolem = false;
  d->component = c;
  walk_entry(&split_atoms, value)->value = 1;
  split_index[j->args[0]->id] = (size_t)(d - decls) + 1;
}
static Theorem abbreviation_fact(Symbol value, bool is_clause) {
  if (is_clause) {
    ThmBody h;
    require(defined_head(value, &h) && h.f == equality_axioms.Eq,
            "function definition must conclude an equality");
    Theorem e = object_equal(h.x, h.y);
    return from_truth(C, proof_equation(eq_introduce(e)));
  }
  /* A predicate definition is a tautology after checked unfolding. Quantifier
   * introduction is handled using its actual counterexample. */
  ThmBody h;
  if (defined_head(value, &h) && h.f == quantifiers.All) {
    Symbol w = fol_witness(value, false);
    Theorem evaluated = fol_evaluate(w, h.x);
    Theorem body = abbreviation_fact(get_thm(evaluated)->f, false);
    return meet_all_intro(value, positive_meet(body));
  }
  require(defined_head(value, &h) && h.f == prover_iff(),
          "predicate definition must conclude equivalence");
  Theorem same = formula_equal(h.x, h.y);
  Theorem congruence = proof_congruence(h.f, same, proof_refl(h.y));
  Symbol diagonal = get_thm(congruence)->f;
  Theorem truth = equal(boolean.True, diagonal);
  return from_truth(C, proof_trans(truth, proof_symm(congruence)));
}
/* Factoring is restricted to mixed clauses. An all-split clause is SAT
 * information, including a conflict closing a first-order branch. */
static Symbol clause_guard(Step *s, IrNode *literals, Symbol full) {
  size_t n = literals->n, split = 0, plain = 0;
  Symbol *activation = allocate(n, sizeof(*activation)),
         *ordinary = allocate(n, sizeof(*ordinary));
  s->activation = allocate(n, sizeof(*s->activation));
  for (size_t i = 0; i < n; ++i) {
    IrNode *l = literals->args[i];
    IrNode *atom = ir_is(l, "~", 1) ? l->args[0] : l;
    s->activation[i] = SIZE_MAX;
    if (split_reference(atom)) activation[split++] = neg(formula(l));
    else ordinary[plain++] = formula(l);
  }
  s->propositional = split == n;
  if (split && plain) {
    s->guard = split_guard_intern(split_guards, activation, split);
    s->plain_count = plain;
    s->full_value = full;
    for (size_t i = 0; i < n; ++i) {
      IrNode *l = literals->args[i], *atom = ir_is(l, "~", 1) ? l->args[0] : l;
      if (!split_reference(atom)) continue;
      Symbol value = neg(formula(l));
      size_t lo = 0, hi = split_guard_size(s->guard);
      while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (split_guard_literal(s->guard, mid) < value) lo = mid + 1;
        else hi = mid;
      }
      size_t k = lo;
      require(k < split_guard_size(s->guard) && split_guard_literal(s->guard, k) == value,
              "interned split dependency");
      s->activation[i] = k;
    }
    ++mixed_count;
    full = disjunction(ordinary, plain);
  } else { free(s->activation); s->activation = NULL; }
  free(activation); free(ordinary);
  return full;
}
static void prove_step(IrNode *n) {
  require(ir_is(n, "ir_step", 3) && n->args[0]->n == 0, "step record expected");
  current_step = n->args[0]->name;
  require(step_index[n->args[0]->id] == SIZE_MAX, "duplicate step name");
  uint64_t start = record_proof_input_steps();
  IrNode *c = n->args[1], *j = n->args[2];
  bool is_clause = ir_is(c, "clause", 2);
  require(is_clause || ir_is(c, "formula", 1),
          "clause or formula conclusion expected");
  if (is_clause)
    require(!strcmp(c->args[1]->name, "[]"), "clause literal list expected");
  ScratchMark mark = theory_scratch_mark();
  layout_slots = 0;
  bool abbreviation_definition = ir_is(j, "definition", 3);
  bool split_definition = ir_is(j, "split_def", 2);
  if (split_definition) {
    require(!is_clause, "split equivalence conclusion required");
    define_split(j);
  }
  if (abbreviation_definition)
    define_abbreviation(j);
  Binding *bs = is_clause ? bind_variables(c->args[0]) : NULL;
  Theorem t = 0;
  if (ir_is(j, "skolem_def", 3)) {
    require(!is_clause, "Skolem formula conclusion");
    t = define_skolem(j, c->args[0]);
  }
  Binding *definition_bound = NULL;
  IrNode *statement = is_clause ? NULL : c->args[0];
  if (abbreviation_definition && !is_clause && j->args[1]->n) {
    require(ir_is(statement, "!", 2) && statement->args[0]->n == j->args[1]->n,
            "predicate definition universal parameters");
    size_t count = j->args[1]->n;
    definition_bound = allocate(count, sizeof(*definition_bound));
    Symbol *values = allocate(count, sizeof(*values));
    selectors(X, values, count);
    layout_slots = count;
    for (size_t i = 0; i < count; ++i) {
      IrNode *b = statement->args[0]->args[i];
      require(ir_is(b, ":", 2) && ir_is(b->args[0], "$BOUND", 1) &&
                  ir_is(b->args[1], "$i", 0),
              "predicate definition bound parameter");
      for (size_t k = 0; k < i; ++k)
        require(definition_bound[k].name != b->args[0],
                "duplicate definition bound parameter");
      definition_bound[i] = (Binding){.name = b->args[0],
                                      .value = values[i],
                                      .object = true,
                                      .next = bindings};
      bindings = definition_bound + i;
    }
    free(values);
    statement = statement->args[1];
  }
  Symbol value = is_clause ? clause(c->args[1]) : formula(statement);
  Step pending = {0};
  if (is_clause && split_count) value = clause_guard(&pending, c->args[1], value);
  active_split_guard = pending.guard ? pending.guard : base_guard;
  MaskFrame split_frame = {0};
  if (pending.guard) {
    split_frame = (MaskFrame){split_guard_value(pending.guard), C,
                               split_guard_mask(pending.guard), masks};
    masks = &split_frame;
  }
  if (abbreviation_definition || split_definition) {
    t = split_definition && use_split_model
            ? split_definition_fact(value)
            : abbreviation_fact(value, is_clause);
  } else if (t) {
  } else if (ir_is(j, "input", 2))
    t = is_clause ? input_fact(j->args[1], value, c->args[0])
                  : formula_input(j->args[1], value, NULL);
  else if (ir_is(j, "negated_conjecture", 1)) {
    require(conjecture_record && conjecture_record->args[0] == j->args[0],
            "unmatched negated conjecture");
    IrNode *cj = conjecture_record->args[2];
    require(cj->args[1] == n->args[0], "conjecture negation reference");
    Symbol conjecture = formula(conjecture_record->args[1]->args[0]);
    t = formula_input(cj->args[0], neg(conjecture), NULL);
    t = change(t, value);
  } else {
    require(ir_is(j, "proof", 1), "unsupported or unresolved justification");
    IrNode *p = j->args[0];
    for (size_t i = 0; is_clause && i < c->args[0]->n; ++i) {
      IrNode *b = c->args[0]->args[i];
      require(ir_is(p, "lam", 3) && p->args[0] == b->args[0] &&
                  p->args[1] == b->args[1],
              "clause variable lambdas");
      p = p->args[2];
    }
    t = is_clause ? prove_signed_clause(p, c->args[1], value, &pending)
                  : change(eval_expected(p, C, 0, value), value);
  }
  t = theory_retain(t);
  if (pending.guard) masks = split_frame.outer;
  active_split_guard = NULL;
  bindings = NULL;
  free(bs);
  free(definition_bound);
  step_index[n->args[0]->id] = step_count;
  pending.name = n->args[0];
  pending.binders = is_clause ? c->args[0]
                     : (ir_is(j, "skolem_def", 3) || abbreviation_definition)
                         ? j->args[1] : NULL;
  pending.literals = is_clause ? c->args[1] : NULL;
  pending.formula = is_clause ? NULL : c->args[0];
  pending.fact = t;
  steps[step_count++] = pending;
  uint64_t cost = record_proof_input_steps() - start;
  if (split_definition) split_definition_steps += cost;
  else if (split_count && ir_is(j, "proof", 1)) {
    bool prop = pending.propositional;
    Dependencies *d = dependencies + current_record;
    for (size_t i = 0; i < d->count; ++i) {
      size_t k = step_index[d->ids[i]];
      if (k != SIZE_MAX && !steps[k].propositional) prop = false;
    }
    if (prop) { split_propositional_steps += cost; ++split_propositional_count; }
    else split_first_order_steps += cost;
  }
  if (show_costs)
    fprintf(stderr, "  %s: %" PRIu64 " kernel steps\n", current_step,
            record_proof_input_steps() - start);
  clear_normalization();
  clear_motives();
  theory_scratch_reset(mark);
  Dependencies *d = dependencies + current_record;
  for (size_t i = 0; i < d->count; ++i)
    if (last_use[d->ids[i]] == current_record) {
      size_t j = step_index[d->ids[i]];
      if (j != SIZE_MAX)
        release_step(steps + j);
    }
}
static Theorem finish(Step *s) {
  require(!s->formula && !s->binders->n && !s->literals->n,
          "final step must be the empty clause");
  Theorem t = meet_refute_false(s->fact);
  if(use_extra_model) {
    Symbol data=term(boolean.Pair,term(boolean.Pair,X,boolean.True),Y);
    t=proof_template_instantiate(t,X,data);
    Symbol original=id("tptp.refutation_guard");
    Theorem clean=proof_congruence(boolean.And,proof_refl(original),ite_true(boolean.True,boolean.False));
    clean=proof_trans(clean,proof_equation_symm(proof_instantiate(boolean.identity,original,Y)));
    t=proof_trans(t,proof_diagonal_congruence(boolean.Not,clean));
  } else t = proof_template_instantiate(t, X, term(boolean.Pair, X, Y));
  Theorem bridge = proof_symm(lemma("tptp.proof.negated_challenge"));
  t = proof_trans(t, proof_diagonal_congruence(boolean.Not, bridge));
  t = proof_trans(t, proof_equation_symm(proof_instantiate(
                         boolean.involution, metadata.roles.challenge, Y)));
  t = proof_as_application(t, metadata.roles.challenge, X, Y);
  Theorem dest = theory_scratch_reserve(1), x = proof_refl(X),
          y = proof_refl(Y), out = proof_refl(boolean.True);
  require(rule_substitute1(t, x, y, out, dest), "final challenge theorem");
  return dest;
}
static const char usage[] =
    "Usage: tptp/prove-ir CHALLENGE.umd PROOF.mir SOLUTION.ump [--costs] "
    "[--avatar=auto|clause|guard] "
    "[--extra-assumptions[=passive|baseline|restricted]] "
    "[--conditional-rewrites]\nDefault: --avatar=auto (one planned choice per conflict).";
int main(int argc, char **argv) {
  if (argc == 2 && (!strcmp(argv[1], "-h") || !strcmp(argv[1], "--help"))) {
    puts(usage);
    return 0;
  }
  if (argc < 4) {
    fprintf(stderr, "%s\n", usage);
    return 1;
  }
  for (int i = 4; i < argc; ++i) {
    if (!strcmp(argv[i], "--costs"))
      show_costs = true;
    else if (!strcmp(argv[i], "--conditional-rewrites"))
      native_equalities = false;
    else if (!strcmp(argv[i],"--avatar=auto")) {
      automatic_avatar=true;use_extra_model=use_split_model=false;restrict_avatar=true;
    } else if (!strcmp(argv[i],"--avatar=clause")) {
      automatic_avatar=false;use_extra_model=use_split_model=false;
    } else if (!strcmp(argv[i],"--avatar=guard")) {
      automatic_avatar=false;use_extra_model=use_split_model=restrict_avatar=true;
    } else if (!strcmp(argv[i], "--extra-assumptions") ||
             !strcmp(argv[i], "--extra-assumptions=restricted")) {
      automatic_avatar=false;use_extra_model = use_split_model = restrict_avatar = true;
    } else if (!strcmp(argv[i], "--extra-assumptions=baseline")) {
      automatic_avatar=false;use_extra_model = use_split_model = true;
      restrict_avatar = false;
    } else if (!strcmp(argv[i], "--extra-assumptions=passive")) {
      automatic_avatar=false;use_extra_model = true;
      use_split_model = restrict_avatar = false;
    } else {
      fprintf(stderr, "%s\n", usage);
      return 1;
    }
  }
  FILE *f = cli_fopen(argv[1], "rb");
  if (!f)
    return 1;
  require(prover_state_load(f, &metadata, AXIOMS_QUANTIFIERS) && !fclose(f),
          "load challenge");
  f = cli_fopen(argv[2], "rb");
  if (!f)
    return 1;
  Ir ir = ir_read(f, argv[2]);
  tptp_proof_forms(&ir);
  require(!fclose(f), "close IR");
  require(ir.record_count >= 3 && ir_is(ir.records[0], "micromath_ir", 1) &&
              ir_number(ir.records[0]->args[0]) == 1,
          "IR version 1 required");
  for (size_t i = 1; i + 1 < ir.record_count; ++i) {
    IrNode *r = ir.records[i];
    if (ir_is(r, "ir_step", 3) && ir_is(r->args[2], "conjecture", 3)) {
      require(!conjecture_record && i + 2 == ir.record_count &&
                  ir_is(r->args[1], "formula", 1),
              "single final conjecture wrapper required");
      conjecture_record = r;
    }
  }
  prepare_dependencies(&ir);
  avatar_schedule=avatar_plan(&ir);
  if(automatic_avatar) {
    if(!native_equalities) {
      avatar_schedule.selected=0;
      for(size_t i=0;i<avatar_schedule.count;++i)avatar_schedule.records[i].guard=false;
    }
    use_extra_model=use_split_model=avatar_schedule.selected!=0;
  }
  if(show_costs)fprintf(stderr,"AVATAR plan: %zu conflicts, %zu selected for stronger guards; "
    "%llu estimated shared setup steps%s\n",avatar_schedule.candidates,
    automatic_avatar?avatar_schedule.selected:(use_split_model && restrict_avatar?avatar_schedule.candidates:0),
    (unsigned long long)avatar_schedule.shared_setup,automatic_avatar?" (automatic)":" (forced)");
  input_ir = &ir;
  layouts = term_layout_begin(&ir);
  validated_objects = allocate(ir.count, sizeof(*validated_objects));
  split_index = allocate(ir.count, sizeof(*split_index));
  IrNode *ending = ir.records[ir.record_count - 1];
  require(ir_is(ending, "end", 1), "final marker required");
  last_use[ending->args[0]->id] = ir.record_count;
  FILE *out = cli_fopen(argv[3], "wb");
  if (!out)
    return 1;
  require(record_proof_begin(out), "start proof recording");
  axioms_prove_quantifier_metadata();
  proof_cache_begin(8192);
  proof_recipes_begin_standard(2048, true);
  TptpPreprocessStats stats = {.individual_costs = show_costs,
                               .extra_assumptions = use_extra_model};
  tptp_preprocess(&metadata, &stats);
  C = id("tptp.assumption");
  toU = id("tptp.toU");
  projection_idempotent=lemma("tptp.proof.toU_idempotent");
  proof_recipes_add_constructor(toU);
  definitions = prover_definitions_begin(&metadata);
  folds =
      allocate(metadata.symbol_id_count + ir.record_count + 4, sizeof(*folds));
  for (size_t i = 0; i < metadata.symbol_id_count; ++i) {
    const char *k = metadata.symbol_ids[i].key;
    Symbol op = metadata.symbol_ids[i].value;
    if (!strncmp(k, "tptp.projected.", 15)) {
      const char *arity = strchr(k + 15, '.');
      require(arity != NULL, "projected metadata key");
      fol_fold_model_begin(folds + fold_count++, op,
                           strtoull(arity + 1, NULL, 10) != 0);
    } else if (!strncmp(k, "tptp.function.", 14) ||
               !strncmp(k, "tptp.predicate.", 15) ||
               !strncmp(k, "tptp.formula.", 13) ||
               !strncmp(k, "tptp.typing.", 12) ||
               !strncmp(k, "tptp.distinct.", 14) || !strcmp(k, "tptp.inU") ||
               !strcmp(k, "tptp.refutation_guard") ||
               !strcmp(k, "tptp.conjecture") ||
               !strcmp(k, "tptp.domain_nonempty")) {
      unsigned mask = 2;
      if (!strncmp(k, "tptp.predicate.", 15))
        mask = strtoull(k + 15, NULL, 10) ? 2 : 0;
      if (!strncmp(k, "tptp.function.", 14))
        mask = strtoull(k + 14, NULL, 10) ? 2 : 0;
      fol_fold_binder_begin(folds + fold_count++, op, mask);
    }
  }
  fol_fold_model_begin(folds + fold_count++, toU, true);
  if(use_extra_model)fol_fold_model_begin(folds + fold_count++,C,true);
  uint64_t prep = record_proof_input_steps();
  proof_recipes_observe_builds(recipe_cost);
  if(use_extra_model) {
    model_update_init();
    fol_fold_model_begin(folds+fold_count++,model_update_operator(),true);
  }
  signed_begin();
  proof_recipes_add_constructor(signed_filter(true));
  for (size_t i = 1; i + 1 < ir.record_count; ++i) {
    current_record = i;
    IrNode *n = ir.records[i];
    if (ir_is(n, "signature", 4)) {
      require(!step_count, "signature after proof steps");
      signature(n);
    } else if (n == conjecture_record) {
      require(n->args[2]->args[2] == ending->args[0],
              "conjecture refutation reference");
    } else {
      prove_step(n);
      if (last_use[n->args[0]->id] <= i && i + 2 < ir.record_count)
        release_step(steps + step_count - 1);
    }
  }
  IrNode *last = ir.records[ir.record_count - 1];
  require(ir_is(last, "end", 1) && step_count &&
              last->args[0] == steps[step_count - 1].name,
          "final step marker");
  Theorem result = finish(steps + step_count - 1);
  (void)result;
  SplitGuardStats gs = {0};
  if (split_guards) {
    gs = split_guards_stats(split_guards);
    split_guards_end(split_guards);
  }
  ExtraModelStats extra_stats=branch_model_stats;
  if(extra_model) {ExtraModelStats ms=extra_model_stats(extra_model);extra_stats.agreements+=ms.agreements;extra_stats.agreement_hits+=ms.agreement_hits;extra_stats.units+=ms.units;extra_stats.hits+=ms.hits;extra_stats.preparation+=ms.preparation;extra_stats.applications+=ms.applications;
    extra_stats.parameters+=ms.parameters;
    extra_stats.parameter_nodes+=ms.parameter_nodes;
    extra_stats.parameter_hits+=ms.parameter_hits;
    extra_stats.parameter_setup+=ms.parameter_setup;
    extra_stats.parameter_transport+=ms.parameter_transport;
    extra_model_end(extra_model);}
  model_update_end();
  signed_end();
  while (fold_count)
    fol_fold_end(folds + --fold_count);
  free(folds);
  definitions_end(definitions);
  proof_recipes_observe_builds(NULL);
  proof_recipes_end();
  proof_cache_end();
  require(record_proof_end() && !fclose(out), "write certificate");
  fprintf(stderr, "Preparation: %" PRIu64 " kernel steps (%zu input clauses)\n",
          prep, stats.clauses);
  fprintf(stderr,
          "Replay: %" PRIu64
          " kernel steps (%zu Isinglass steps; includes %" PRIu64
          " new lemma steps)\n",
          record_proof_input_steps() - prep, step_count, recipe_steps);
  if (show_costs) {
    fprintf(stderr,"Rewrite transport: %llu cached nodes, %llu hits\n",
      (unsigned long long)motive_builds,(unsigned long long)motive_hits);
    if (model_stats.terms)
      fprintf(stderr,
              "Branch substitutions: %llu terms, %llu facts, %llu cache hits; "
              "%llu kernel steps (included in replay)\n",
              (unsigned long long)model_stats.terms,
              (unsigned long long)model_stats.facts,
              (unsigned long long)model_stats.hits,
              (unsigned long long)model_stats.steps);

    uint64_t problem_preparation =
        stats.symbols + stats.model + stats.formulas + stats.cnf;
    fprintf(stderr,
            "Preparation detail: library %" PRIu64 ", symbol lemmas %" PRIu64
            ", model %" PRIu64 ", formulas %" PRIu64 ", CNF %" PRIu64
            " steps\n",
            prep - problem_preparation, stats.symbols, stats.model,
            stats.formulas, stats.cnf);
    fprintf(stderr,
            "Replay detail: library lemmas %" PRIu64 ", symbol lemmas %" PRIu64
            ", other replay %" PRIu64 " steps\n",
            recipe_library_steps, recipe_steps - recipe_library_steps,
            record_proof_input_steps() - prep - recipe_steps);
    fprintf(stderr,
            "Problem work excluding library: %" PRIu64 " kernel steps\n",
            problem_preparation + record_proof_input_steps() - prep -
                recipe_library_steps);
  }
  if (split_count) {
    fprintf(stderr, "AVATAR: %zu component definitions (%" PRIu64
                    " steps), first-order/bridges %" PRIu64
                    " steps, propositional %" PRIu64 " steps (%zu records)\n",
            split_count, split_definition_steps, split_first_order_steps,
            split_propositional_steps, split_propositional_count);
    fprintf(stderr, "Split assumptions: %zu mixed clauses, %zu sets (%zu reused), "
                    "%zu subset bridges (%zu reused)\n", mixed_count,
            gs.sets, gs.intern_hits, gs.inclusions, gs.inclusion_hits);
  }
  if (native_equalities)
    fprintf(stderr,
            "Equality rewriting: %" PRIu64 " native rewrites; %" PRIu64
            " unit requests, %" PRIu64 " cache hits; %" PRIu64
            " fallback lemma steps, %" PRIu64 " unit discharge steps\n",
            native_rewrites, extra_stats.units, extra_stats.hits,
            extra_stats.preparation, extra_stats.applications);
  if(use_extra_model)fprintf(stderr,"Model agreement: %" PRIu64 " symbol lemmas, %" PRIu64 " cached applications\n",extra_stats.agreements,extra_stats.agreement_hits);
  if(use_extra_model)fprintf(stderr,"Parameter transport: %" PRIu64 " bodies, %" PRIu64 " cached nodes, %" PRIu64 " cache hits; representation %" PRIu64 " steps, bridges %" PRIu64 " steps\n",
      extra_stats.parameters,extra_stats.parameter_nodes,extra_stats.parameter_hits,
      extra_stats.parameter_setup,extra_stats.parameter_transport);
  if(use_extra_model)fprintf(stderr,"Model boundaries: %" PRIu64 " AVATAR entries (%" PRIu64 " steps), contradiction discharge %" PRIu64 " steps\n",branch_entries,branch_entry_steps,branch_exit_steps);
  fprintf(stderr, "Certificate: %" PRIu64 " kernel steps\n",
          record_proof_steps());
  for (size_t i = 0; i < step_count; ++i) {
    release_step(steps + i);
    free(steps[i].activation);
  }
  for (size_t i = 0; i < ir.record_count; ++i)
    free(dependencies[i].ids);
  free(dependencies);
  free(last_use);
  free(step_index);
  free(steps);
  TermLayoutStats layout_stats = term_layout_stats(layouts);
  if (show_costs)
    fprintf(stderr,
            "Term layouts: %" PRIu64 " support nodes, %" PRIu64
            " cache hits, %" PRIu64 " cache misses, %" PRIu64
            " match nodes, %" PRIu64 " reused definitions; aliases: %" PRIu64
            " calls, %" PRIu64 " hits, %" PRIu64 " identity, %" PRIu64
            " folded\n",
            layout_stats.support_nodes, layout_stats.cache_hits,
            layout_stats.cache_misses, layout_stats.match_nodes,
            layout_stats.reused, alias_calls, alias_hits, alias_identity,
            alias_folded);
  term_layout_end(layouts);
  free(validated_objects);
  free(split_atoms.entries);
  free(split_index);
  for (size_t i = 0; i < alias_capacity; ++i)
    for (AliasInstance *e = alias_table[i], *next; e; e = next) {
      next = e->next;
      free(e->values);
      free(e);
    }
  free(alias_table);
  for (size_t i = 0; i < decl_count; ++i) {
    if(decls[i].component_bridge)theory_release(decls[i].component_bridge);
    if(decls[i].component_reverse)theory_release(decls[i].component_reverse);
    free(decls[i].layout);
  }
  free(decls);
  clear_normalization();
  free(normal_cache);
  free(normal_touched);
  avatar_plan_free(&avatar_schedule);
  ir_free(&ir);
  free_theorem_metadata(&metadata);
  return 0;
}
