#include "replay-internal.h"

static size_t replay_decl_symbol_hash(Symbol s);
static void replay_validate_object(Replay *replay, IrNode *n);
static size_t replay_binding_hash(IrNode *name);
static Symbol replay_lift(Symbol s, unsigned count);
static Symbol replay_lift_variable(Replay *replay, Symbol s, unsigned depth);
static uint64_t replay_alias_hash(Replay *replay, Decl *d, Symbol data, const Symbol *values);
static Symbol replay_abbreviation(Replay *replay, Decl *d, const Symbol *values);
static Symbol replay_quantified_formula(Replay *replay, IrNode *n);
static Symbol replay_formula_uncached(Replay *replay, IrNode *n);
static Symbol replay_object_uncached(Replay *replay, IrNode *n, bool project);
static size_t replay_decl_symbol_hash(Symbol s) {
  uint64_t h=s;
  h=(h^(h>>30))*UINT64_C(0xbf58476d1ce4e5b9);
  h=(h^(h>>27))*UINT64_C(0x94d049bb133111eb);
  return (size_t)(h^(h>>31));
}
DeclSymbol *replay_decl_symbol(Replay *replay, Symbol s) {
  if(!replay->decl_symbol_capacity)return NULL;
  size_t at=replay_decl_symbol_hash(s)&(replay->decl_symbol_capacity-1);
  while(replay->decl_symbols[at].used) {
    if(replay->decl_symbols[at].symbol==s)return replay->decl_symbols+at;
    at=(at+1)&(replay->decl_symbol_capacity-1);
  }
  return NULL;
}
void replay_index_decl(Replay *replay, Decl *d) {
  if(!d->op && !d->abbreviation)return; /* Unresolved forward declaration. */
  if(!replay->decl_symbol_capacity || replay->decl_symbol_count>=replay->decl_symbol_capacity/2) {
    size_t old_capacity=replay->decl_symbol_capacity;
    DeclSymbol *old=replay->decl_symbols;
    replay_require(replay, old_capacity<=SIZE_MAX/2,"declaration index size");
    replay->decl_symbol_capacity=old_capacity?2*old_capacity:64;
    replay->decl_symbols=replay_allocate(replay, replay->decl_symbol_capacity,sizeof(*replay->decl_symbols));
    for(size_t i=0;i<old_capacity;++i)if(old[i].used) {
      size_t at=replay_decl_symbol_hash(old[i].symbol)&(replay->decl_symbol_capacity-1);
      while(replay->decl_symbols[at].used)at=(at+1)&(replay->decl_symbol_capacity-1);
      replay->decl_symbols[at]=old[i];
    }
    free(old);
  }
  size_t at=replay_decl_symbol_hash(d->op)&(replay->decl_symbol_capacity-1);
  while(replay->decl_symbols[at].used && replay->decl_symbols[at].symbol!=d->op)
    at=(at+1)&(replay->decl_symbol_capacity-1);
  DeclSymbol *entry=replay->decl_symbols+at;
  if(!entry->used) {
    entry->used=true;entry->symbol=d->op;++replay->decl_symbol_count;
  }
  size_t index=(size_t)(d-replay->decls)+1;
  size_t *category=d->abbreviation?&entry->abbreviation:&entry->ordinary;
  if(!*category || index<*category)*category=index;
  if(d->component && (!entry->component || index<entry->component))
    entry->component=index;
}
Symbol replay_id(Replay *replay, const char *key) {
  Symbol s;
  replay_require(replay, theorem_metadata_symbol_id(&replay->metadata, key, &s), key);
  return s;
}
Theorem replay_lemma(Replay *replay, const char *key) {
  Theorem t;
  replay_require(replay, theorem_metadata_theorem_id(&replay->metadata, key, &t), key);
  return t;
}
char *replay_key(Replay *replay, const char *prefix, const char *name) {
  size_t n = strlen(name), p = strlen(prefix);
  replay_require(replay, n <= (SIZE_MAX - p - 1) / 2, "name length");
  char *r = replay_allocate(replay, p + 2 * n + 1, 1);
  memcpy(r, prefix, p);
  for (size_t i = 0; i < n; ++i)
    sprintf(r + p + 2 * i, "%02x", (unsigned char)name[i]);
  return r;
}
Symbol replay_tuple(const Symbol *s, size_t n) {
  if (!n)
    return X;
  if (n == 1)
    return s[0];
  size_t k = (n + 1) / 2;
  return term(boolean.Pair, replay_tuple(s, k), replay_tuple(s + k, n - k));
}
void replay_selectors(Symbol root, Symbol *out, size_t n) {
  if (!n)
    return;
  if (n == 1) {
    *out = root;
    return;
  }
  size_t k = (n + 1) / 2;
  replay_selectors(unary(boolean.P0, root), out, k);
  replay_selectors(unary(boolean.P1, root), out + k, n - k);
}
Symbol replay_neg(Symbol a) {
  if (a == boolean.True)
    return boolean.False;
  if (a == boolean.False)
    return boolean.True;
  Theorem t = theory_node(a).definition;
  if (t && get_thm(t)->f == boolean.Not)
    return get_thm(t)->x;
  return unary(boolean.Not, a);
}
Decl *replay_declaration(Replay *replay, const char *n, size_t arity, bool predicate) {
  for (size_t i = 0; i < replay->decl_count; ++i)
    if (!strcmp(n, replay->decls[i].name)) {
      replay_require(replay, replay->decls[i].arity == arity && replay->decls[i].predicate == predicate,
              "symbol arity/sort mismatch");
      replay_require(replay, replay->decls[i].op != 0 || replay->decls[i].abbreviation,
              "undefined or forward symbol");
      return replay->decls + i;
    }
  replay_require(replay, false, "undeclared source symbol");
  return NULL;
}
/* An unused argument still has to be a well-formed object, but need not
 * allocate a Micromath term. Free-variable scope is checked by compile()'s
 * support key; this cache checks only the stable symbol/sort structure. */
static void replay_validate_object(Replay *replay, IrNode *n) {
  if (replay->validated_objects[n->id])
    return;
  if (ir_is(n, "$VAR", 1) || ir_is(n, "$BOUND", 1)) {
  } else if (ir_is(n, "$inhabited", 1)) {
    replay_require(replay, ir_is(n->args[0], "$i", 0), "only individual inhabitant supported");
  } else {
    (void)replay_declaration(replay, n->name, n->n, false);
    for (size_t i = 0; i < n->n; ++i)
      replay_validate_object(replay, n->args[i]);
  }
  replay->validated_objects[n->id] = true;
}
static size_t replay_binding_hash(IrNode *name) {
  uint64_t h=(uintptr_t)name;
  h=(h^(h>>30))*UINT64_C(0xbf58476d1ce4e5b9);
  h=(h^(h>>27))*UINT64_C(0x94d049bb133111eb);
  return (size_t)(h^(h>>31));
}
BindingEntry *replay_binding_entry(Replay *replay, IrNode *name,bool insert) {
  if(insert && (!replay->binding_capacity || replay->binding_count>=replay->binding_capacity/2)) {
    size_t next=replay->binding_capacity?replay->binding_capacity*2:64;
    replay_require(replay, next>replay->binding_capacity && next<=SIZE_MAX/sizeof(*replay->binding_table),"binding index capacity");
    BindingEntry *table=replay_allocate(replay, next,sizeof(*table));
    for(size_t i=0;i<replay->binding_capacity;++i)if(replay->binding_table[i].name) {
      BindingEntry e=replay->binding_table[i];size_t at=replay_binding_hash(e.name)&(next-1);
      while(table[at].name)at=(at+1)&(next-1);
      table[at]=e;
    }
    free(replay->binding_table);replay->binding_table=table;replay->binding_capacity=next;
  }
  if(!replay->binding_capacity)return NULL;
  size_t at=replay_binding_hash(name)&(replay->binding_capacity-1);
  while(replay->binding_table[at].name && replay->binding_table[at].name!=name)at=(at+1)&(replay->binding_capacity-1);
  if(!replay->binding_table[at].name) {
    if(!insert)return NULL;
    replay->binding_table[at].name=name;++replay->binding_count;
  }
  return replay->binding_table+at;
}
void replay_binding_push(Replay *replay, Binding *b) {
  BindingEntry *entry=replay_binding_entry(replay, b->name,true);
  b->shadow=entry->value;b->next=replay->bindings;entry->value=b;replay->bindings=b;
}
void replay_binding_restore(Replay *replay, Binding *saved) {
  while(replay->bindings!=saved) {
    replay_require(replay, replay->bindings!=NULL,"nested binding scope");
    BindingEntry *entry=replay_binding_entry(replay, replay->bindings->name,false);
    replay_require(replay, entry && entry->value==replay->bindings,"live binding index");
    entry->value=replay->bindings->shadow;replay->bindings=replay->bindings->next;
  }
}
Binding *replay_binding(Replay *replay, IrNode *n, bool object) {
  BindingEntry *entry=replay_binding_entry(replay, n,false);
  replay_require(replay, entry && entry->value,"unbound variable or hypothesis");
  replay_require(replay, entry->value->object==object,"object/proof binding mismatch");
  return entry->value;
}
bool replay_defined_head(Replay *replay, Symbol s, ThmBody *h) {
  DeclSymbol *entry=replay_decl_symbol(replay, s);
  if(entry && entry->ordinary) {
    *h = (ThmBody){s, s, X, replay->decls[entry->ordinary-1].arity ? Y : X};
    return true;
  }
  if (s == replay->toU) {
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
    return replay_defined_head(replay, h->f == X ? h->x : h->y, h);
  return true;
}
static Symbol replay_lift(Symbol s, unsigned count) {
  while (count--)
    s = ctx_lift(s);
  return s;
}
/* Keep tuple selectors outside lifts, matching the challenge encoder. */
static Symbol replay_lift_variable(Replay *replay, Symbol s, unsigned depth) {
  ThmBody h;
  if (s != context.Bvar0 && replay_defined_head(replay, s, &h) &&
      (h.f == boolean.P0 || h.f == boolean.P1))
    return unary(h.f, replay_lift_variable(replay, h.x, depth));
  return replay_lift(s, depth);
}
Symbol replay_model(Replay *replay) {
  Symbol data=replay->model_data?replay->model_data:Y;
  if (!replay->context_depth)
    return data;
  Symbol tail = context.Id;
  for (unsigned i = 0; i < replay->context_depth; ++i)
    tail = tail == context.Id ? context.Tail : ctx_comp(context.Tail, tail);
  return term(boolean.Pair, replay_lift(unary(boolean.P0,data), replay->context_depth),
              ctx_comp(unary(boolean.P1,data),ctx_keep(tail)));
}
/* Cache compilation by the free variables of the IR DAG node, rather than
 * the complete scope. Synthetic scoped annotations are deliberately bypassed.
 */
Symbol replay_compile(Replay *replay, IrNode *n, unsigned mode) {
  if (!replay->layouts || n->id >= replay->input_ir->count || replay->input_ir->nodes[n->id] != n)
    return mode == 2 ? replay_formula_uncached(replay, n) : replay_object_uncached(replay, n, mode == 1);
  TermSupport support = term_support(replay->layouts, n);
  Symbol *values = replay_allocate(replay, support.count, sizeof(*values));
  for (size_t i = 0; i < support.count; ++i) {
    Binding *b = replay_binding(replay, support.variables[i], true);
    replay_require(replay, replay->context_depth >= b->depth, "cached object context scope");
    values[i] = replay_lift_variable(replay, b->value, replay->context_depth - b->depth);
  }
  if(replay->model_substitution) {
    /* Compile one formal template, then apply exactly the same substitution
     * as imported facts. Actual object arguments are plugged atomically. */
    Symbol arguments=replay_tuple(values,support.count);
    Symbol *formal=replay_allocate(replay, support.count,sizeof(*formal));
    replay_selectors(X,formal,support.count);
    Binding *saved=replay->bindings,*generic=replay_allocate(replay, support.count,sizeof(*generic));
    for(size_t i=0;i<support.count;++i) {
      generic[i]=(Binding){.name=support.variables[i],.value=formal[i],
                          .object=true,.depth=replay->context_depth,.next=replay->bindings};
      replay_binding_push(replay, generic+i);
    }
    Symbol saved_data=replay->model_data;ModelSubstitution *sub=replay->model_substitution;
    replay->model_data=0;replay->model_substitution=NULL;
    Symbol raw=replay_compile(replay, n,mode);
    replay->model_data=saved_data;replay->model_substitution=sub;replay_binding_restore(replay, saved);
    Symbol result=get_thm(model_substitution_term_at(sub,raw,arguments))->out;
    free(generic);free(formal);free(values);return result;
  }
  Symbol result, data = replay_model(replay);
  if (!term_layout_lookup(replay->layouts, n, mode, replay->context_depth, data, values,
                          &result)) {
    result = mode == 2 ? replay_formula_uncached(replay, n) : replay_object_uncached(replay, n, mode == 1);
    term_layout_record(replay->layouts, n, mode, replay->context_depth, data, values,
                       replay->layout_slots, result);
  }
  free(values);
  return result;
}
Symbol replay_formula(Replay *replay, IrNode *n) { return replay_compile(replay, n, 2); }
Symbol replay_object(Replay *replay, IrNode *n, bool project) {
  return replay_compile(replay, n, project ? 1 : 0);
}
static uint64_t replay_alias_hash(Replay *replay, Decl *d, Symbol data, const Symbol *values) {
  uint64_t h = (uint64_t)(d - replay->decls) * UINT64_C(0x9e3779b97f4a7c15) ^ data;
  for (size_t i = 0; i < d->arity; ++i)
    if (d->layout[i] != UINT64_MAX)
      h = (h ^ values[i]) * UINT64_C(1099511628211);
  return h;
}
static Symbol replay_abbreviation(Replay *replay, Decl *d, const Symbol *values) {
  ++replay->alias_calls;
  Symbol data = replay_model(replay);
  if (!replay->alias_capacity || replay->alias_count >= replay->alias_capacity) {
    size_t old = replay->alias_capacity;
    AliasInstance **previous = replay->alias_table;
    replay->alias_capacity = old ? old * 2 : 128;
    replay->alias_table = replay_allocate(replay, replay->alias_capacity, sizeof(*replay->alias_table));
    for (size_t i = 0; i < old; ++i)
      for (AliasInstance *e = previous[i], *next; e; e = next) {
        next = e->next;
        size_t k =
            replay_alias_hash(replay, e->decl, e->model, e->values) & (replay->alias_capacity - 1);
        e->next = replay->alias_table[k];
        replay->alias_table[k] = e;
      }
    free(previous);
  }
  size_t k = replay_alias_hash(replay, d, data, values) & (replay->alias_capacity - 1);
  for (AliasInstance *e = replay->alias_table[k]; e; e = e->next) {
    if (e->decl != d || e->model != data)
      continue;
    bool same = true;
    for (size_t i = 0; i < d->arity; ++i)
      if (d->layout[i] != UINT64_MAX && e->values[i] != values[i])
        same = false;
    if (same) {
      ++replay->alias_hits;
      return e->result;
    }
  }
  size_t live_slots=0;
  for(size_t i=0;i<d->arity;++i)live_slots+=d->layout[i]!=UINT64_MAX;
  bool identity = data == Y && (live_slots || !d->slots);
  for (size_t i = 0; i < d->arity; ++i)
    if (d->layout[i] != UINT64_MAX && d->layout[i] != values[i])
      identity = false;
  Symbol argument = X, result;
  if (identity) {
    result = d->op;
    ++replay->alias_identity;
  } else {
    Symbol *slots = replay_allocate(replay, d->slots, sizeof(*slots));
    replay_selectors(X, slots, d->slots);
    for (size_t i = 0; i < d->slots; ++i) {
      Symbol position = slots[i];
      /* Reused layouts can contain dead slots. Do not leave free object
       * selectors in a closed application (notably an AVATAR component). */
      slots[i] = boolean.False;
      for (size_t j = 0; j < d->arity; ++j)
        if (position == d->layout[j]) {
          slots[i] = values[j];
          break;
        }
    }
    argument = d->slots ? replay_tuple(slots, d->slots) : boolean.False;
    free(slots);
    result = term(d->op, argument, data);
    ++replay->alias_folded;
  }
  AliasInstance *e = replay_allocate(replay, 1, sizeof(*e));
  *e = (AliasInstance){.decl = d,
                       .model = data,
                       .argument = argument,
                       .result = result,
                       .next = replay->alias_table[k]};
  e->values = replay_allocate(replay, d->arity, sizeof(*e->values));
  if (d->arity)
    memcpy(e->values, values, d->arity * sizeof(*values));
  replay->alias_table[k] = e;
  ++replay->alias_count;
  return result;
}

/* Adjacent equal quantifiers share one balanced tuple binder. */
static Symbol replay_quantified_formula(Replay *replay, IrNode *n) {
  const char *kind = n->name;
  IrNode *body = n;
  size_t count = 0;
  while (ir_is(body, kind, 2)) {
    replay_require(replay, !strcmp(body->args[0]->name, "[]") && body->args[0]->n,
            "nonempty quantifier binders");
    count += body->args[0]->n;
    body = body->args[1];
  }
  Binding *saved = replay->bindings, *bs = replay_allocate(replay, count, sizeof(*bs));
  Symbol *values = replay_allocate(replay, count, sizeof(*values));
  replay_selectors(context.Bvar0, values, count);
  ++replay->context_depth;
  size_t at = 0;
  for (IrNode *q = n; q != body; q = q->args[1])
    for (size_t i = 0; i < q->args[0]->n; ++i) {
      IrNode *b = q->args[0]->args[i];
      replay_require(replay, ir_is(b, ":", 2) && ir_is(b->args[0], "$BOUND", 1) &&
                  ir_is(b->args[1], "$i", 0),
              "individual quantifier binder");
      for (size_t j = 0; j < at; ++j)
        replay_require(replay, bs[j].name != b->args[0], "duplicate quantifier binder");
      bs[at] = (Binding){.name = b->args[0],
                         .value = values[at],
                         .object = true,
                         .depth = replay->context_depth,
                         .next = replay->bindings};
      replay_binding_push(replay, bs + at++);
    }
  Symbol result = replay_formula(replay, body);
  --replay->context_depth;
  replay_binding_restore(replay, saved);
  free(values);
  free(bs);
  return !strcmp(kind, "!") ? quant_all(result) : quant_exists(result);
}
QuantBlock replay_quant_block(Replay *replay, IrNode *n) {
  replay_require(replay, ir_is(n, "!", 2) || ir_is(n, "?", 2), "quantifier syntax required");
  QuantBlock q = {.exists = ir_is(n, "?", 2)};
  const char *kind = n->name;
  while (ir_is(n, kind, 2)) {
    IrNode *bs = n->args[0];
    replay_require(replay, !strcmp(bs->name, "[]") && bs->n, "nonempty quantifier block");
    q.binders = realloc(q.binders, (q.count + bs->n) * sizeof(*q.binders));
    replay_require(replay, q.binders != NULL, "quantifier block allocation");
    for (size_t i = 0; i < bs->n; ++i)
      q.binders[q.count++] = bs->args[i];
    n = n->args[1];
  }
  q.body = n;
  return q;
}
/* Prefix values live outside the remaining packed binder. */
Symbol replay_residual_formula(Replay *replay, QuantBlock *q, const Symbol *prefix,
                               size_t used) {
  replay_require(replay, used <= q->count, "quantifier prefix size");
  size_t rest = q->count - used;
  unsigned depth = replay->context_depth;
  Binding *saved = replay->bindings, *bs = replay_allocate(replay, q->count, sizeof(*bs));
  Symbol *values = replay_allocate(replay, rest, sizeof(*values));
  replay_selectors(context.Bvar0, values, rest);
  if (rest)
    ++replay->context_depth;
  for (size_t i = 0; i < q->count; ++i) {
    IrNode *b = q->binders[i];
    replay_require(replay, ir_is(b, ":", 2) && ir_is(b->args[0], "$BOUND", 1) &&
                ir_is(b->args[1], "$i", 0),
            "individual quantified parameter");
    bs[i] = (Binding){.name = b->args[0],
                      .value = i < used ? prefix[i] : values[i - used],
                      .object = true,
                      .depth = i < used ? depth : replay->context_depth,
                      .next = replay->bindings};
    replay_binding_push(replay, bs + i);
  }
  Symbol result = replay_formula(replay, q->body);
  replay_binding_restore(replay, saved);
  replay->context_depth = depth;
  free(bs);
  free(values);
  return rest ? (q->exists ? quant_exists(result) : quant_all(result)) : result;
}
Symbol replay_formula_connective(IrNode *n) {
  if (ir_is(n, "|", 2)) return boolean.Or;
  if (ir_is(n, "&", 2)) return boolean.And;
  if (ir_is(n, "=>", 2)) return boolean.Impl;
  if (ir_is(n, "<=>", 2)) return prover_iff();
  return 0;
}
static Symbol replay_formula_uncached(Replay *replay, IrNode *n) {
  if (ir_is(n, "!", 2) || ir_is(n, "?", 2))
    return replay_quantified_formula(replay, n);
  if (ir_is(n, "$true", 0))
    return boolean.True;
  if (ir_is(n, "$false", 0))
    return boolean.False;
  if (ir_is(n, "~", 1))
    return replay_neg(replay_formula(replay, n->args[0]));
  if (ir_is(n, "$=", 3)) {
    replay_require(replay, ir_is(n->args[0], "$i", 0),
            "only individual equality is supported");
    return eq_value(replay_object(replay, n->args[1], true), replay_object(replay, n->args[2], true));
  }
  Symbol op = replay_formula_connective(n);
  if (op)
    return term(op, replay_formula(replay, n->args[0]), replay_formula(replay, n->args[1]));
  Decl *d = replay_declaration(replay, n->name, n->n, true);
  if (replay->use_split_model && d->component) {
    if(!replay->context_depth)return d->op;
    Symbol saved=replay->model_data;replay->model_data=0;
    Symbol result=replay_abbreviation(replay, d,NULL);replay->model_data=saved;return result;
  }
  Symbol *a = replay_allocate(replay, n->n, sizeof(*a));
  for (size_t i = 0; i < n->n; ++i) {
    if (d->abbreviation && d->layout[i] == UINT64_MAX) {
      replay_validate_object(replay, n->args[i]);
      a[i] = X;
    } else
      a[i] = replay_object(replay, n->args[i], false);
  }
  Symbol out = d->abbreviation ? replay_abbreviation(replay, d, a)
               : n->n          ? term(d->op, replay_tuple(a, n->n), replay_model(replay))
                               : unary(d->op, replay_model(replay));
  free(a);
  return out;
}
static Symbol replay_object_uncached(Replay *replay, IrNode *n, bool project) {
  if (ir_is(n, "$VAR", 1) || ir_is(n, "$BOUND", 1)) {
    Binding *b = replay_binding(replay, n, true);
    replay_require(replay, replay->context_depth >= b->depth, "object context scope");
    Symbol value = replay_lift_variable(replay, b->value, replay->context_depth - b->depth);
    return project ? term(replay->toU, value, replay_model(replay)) : value;
  }
  if (ir_is(n, "$inhabited", 1)) {
    replay_require(replay, ir_is(n->args[0], "$i", 0), "only individual inhabitant supported");
    return term(replay->toU, boolean.False, replay_model(replay));
  }
  Decl *d = replay_declaration(replay, n->name, n->n, false);
  Symbol *a = replay_allocate(replay, n->n, sizeof(*a));
  for (size_t i = 0; i < n->n; ++i) {
    if (d->abbreviation && d->layout[i] == UINT64_MAX) {
      replay_validate_object(replay, n->args[i]);
      a[i] = X;
    } else
      a[i] = replay_object(replay, n->args[i], false);
  }
  Symbol out = d->abbreviation ? replay_abbreviation(replay, d, a)
               : n->n          ? term(d->op, replay_tuple(a, n->n), replay_model(replay))
                               : unary(d->op, replay_model(replay));
  free(a);
  return out;
}
