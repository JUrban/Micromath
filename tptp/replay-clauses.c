#include "replay-internal.h"

static MaskFrame *replay_mask_find(Replay *replay, Symbol guard);
static Theorem replay_mask_jump(Replay *replay, MaskFrame *frame,size_t k);
static Theorem replay_mask_inclusion(Replay *replay, MaskFrame *frame,Symbol source);
static Theorem replay_weaken_body(Replay *replay, Theorem t, Symbol guard);
static bool replay_unify(Replay *replay, Symbol a, Symbol b, const Symbol *vars, Symbol *map, size_t n,
                  unsigned depth);
static void replay_leaves(Replay *replay, Symbol s, Symbol **a, size_t *n);
static bool replay_align_literals(Replay *replay, Symbol *source, size_t sn, Symbol *target, size_t tn,
                           size_t at, Symbol *vars, Symbol *map, size_t n,
                           unsigned char *used);
static Theorem replay_all_eliminate(Replay *replay, Theorem known, Symbol witness);
static void replay_scan_dependencies(Replay *replay, IrNode *n, size_t record, size_t *seen);
static MaskFrame *replay_mask_find(Replay *replay, Symbol guard) {
  return (MaskFrame *)(uintptr_t)replay_walk_entry(replay, &replay->mask_frames,guard)->value;
}
void replay_mask_push(Replay *replay, MaskFrame *frame) {
  MaskFrame *parent=replay_mask_find(replay, frame->parent);
  frame->level=parent?parent->level+1:1;
  for(size_t n=frame->level;n;n>>=1)++frame->jump_count;
  frame->jumps=replay_allocate(replay, frame->jump_count,sizeof(*frame->jumps));
  frame->jumps[0].after=parent;
  for(size_t k=1;k<frame->jump_count;++k)
    frame->jumps[k].after=frame->jumps[k-1].after->jumps[k-1].after;
  frame->previous=replay_mask_find(replay, frame->value);
  replay_walk_entry(replay, &replay->mask_frames,frame->value)->value=(uintptr_t)frame;
  replay->masks=frame;
}
void replay_mask_pop(Replay *replay, MaskFrame *frame) {
  replay_require(replay, replay->masks==frame,"assumption scope stack");
  replay_walk_entry(replay, &replay->mask_frames,frame->value)->value=(uintptr_t)frame->previous;
  for(size_t k=0;k<frame->jump_count;++k)theory_release(frame->jumps[k].proof);
  for(size_t k=0;k<frame->inclusions.capacity;++k)
    if(frame->inclusions.entries[k].value)theory_release(frame->inclusions.entries[k].value);
  free(frame->jumps);free(frame->inclusions.entries);replay->masks=frame->outer;
  if(!replay->masks){free(replay->mask_frames.entries);replay->mask_frames=(WalkMemo){0};}
}
/* Lazily prove jumps of 1, 2, 4, ... assumption frames. The certificates
 * depend only on the guards, so all hypotheses carried into this scope can
 * use them. Building jumps is O(depth log depth), and an inclusion needs at
 * most log depth compositions, regardless of the size of the fact. */
static Theorem replay_mask_jump(Replay *replay, MaskFrame *frame,size_t k) {
  if(!frame->jumps[k].proof) {
    Theorem proof;
    if(!k)proof=signed_parent(frame->definition);
    else {
      Theorem first=replay_mask_jump(replay, frame,k-1),second=replay_mask_jump(replay, frame->jumps[k-1].after,k-1);
      proof=signed_chain(first,second);
    }
    frame->jumps[k].proof=theory_retain(proof);
    ++replay->mask_jump_proofs;
  }
  return frame->jumps[k].proof;
}
static Theorem replay_mask_inclusion(Replay *replay, MaskFrame *frame,Symbol source) {
  Theorem found=replay_walk_entry(replay, &frame->inclusions,source)->value;
  if(found){++replay->mask_inclusion_hits;return found;}
  MaskFrame *target=replay_mask_find(replay, source),*at=frame;
  size_t level=target?target->level:0;
  replay_require(replay, level<frame->level,"ancestor assumption scope");
  size_t distance=frame->level-level;Theorem proof=0;
  for(size_t k=frame->jump_count;k--;)if((distance>>k)&1) {
    Theorem part=replay_mask_jump(replay, at,k);
    proof=proof?signed_chain(proof,part):part;
    at=at->jumps[k].after;
  }
  replay_require(replay, get_thm(proof)->y==source,"ancestor assumption endpoint");
  replay_walk_entry(replay, &frame->inclusions,source)->value=theory_retain(proof);++replay->mask_inclusion_proofs;return proof;
}
Theorem replay_weaken(Replay *replay, Theorem t, Symbol guard) {
  proof_profile_enter("weaken");
  Theorem result=replay_weaken_body(replay, t,guard);
  proof_profile_leave();
  return result;
}
static Theorem replay_weaken_body(Replay *replay, Theorem t, Symbol guard) {
  Symbol source=get_thm(t)->x;
  if(source==guard)return t;
  MaskFrame *frame=replay_mask_find(replay, guard);replay_require(replay, frame!=NULL,"signed weakening scope");
  if(frame->parent==source)return signed_weaken(t,frame->definition);
  MaskFrame *target=replay_mask_find(replay, source);
  size_t distance=frame->level-(target?target->level:0);
  /* At most seven direct applications are cheaper than preparing a jump
   * family for a short-lived shallow scope. This is a cost choice, not a
   * depth limit: larger distances always use logarithmic composition. */
  if(distance<8) {
    Theorem parent=replay_weaken(replay, t,frame->parent);
    return signed_weaken(parent,frame->definition);
  }
  return signed_chain(replay_mask_inclusion(replay, frame,source),t);
}
Theorem replay_from_truth(Replay *replay, Symbol guard, Theorem t) {
  return replay_encode_meet(replay, signed_truth(guard, t));
}
Theorem replay_zero_of(Replay *replay, Theorem t) {
  t = replay_change(replay, t, boolean.False);
  return proof_symm(
      proof_trans(proof_equation(t), bool_and_false(get_thm(t)->x)));
}
Theorem replay_refute(Replay *replay, Theorem a, Theorem b) {
  replay_require(replay, get_thm(a)->x==get_thm(b)->x,"contradiction guards");
  /* Negating True simplifies to False before signed encoding. */
  if(replay_fact_claim(a)==boolean.False)return replay_change(replay, a,boolean.False);
  if(replay_fact_claim(b)==boolean.False)return replay_change(replay, b,boolean.False);
  replay_require(replay, replay_negative_fact(a) != replay_negative_fact(b) &&
              get_thm(a)->x == get_thm(b)->x,
          "signed contradiction guards and signs");
  if (replay_negative_fact(a)) {
    Theorem t = a;
    a = b;
    b = t;
  }
  b = proof_rewrite_arguments(b, proof_refl(get_thm(b)->x),
                              replay_equal(replay, get_thm(b)->y, get_thm(a)->y));
  return signed_exfalso(signed_refute(a, b), boolean.False, false);
}
ClauseTree *replay_keep_tree(Replay *replay, ClauseTree *t) {
  replay_require(replay, t->references < SIZE_MAX, "clause tree reference overflow");
  ++t->references;
  return t;
}
ClauseTree *replay_clause_tree(Replay *replay, Symbol value, size_t count) {
  ClauseTree *t = replay_allocate(replay, 1, sizeof(*t));
  t->count=count; t->references=1;
  replay_literal_parts(replay, value, &t->atom, &t->negative);
  ThmBody h;
  if (count > 1) {
    replay_require(replay, !t->negative && replay_defined_head(replay, value, &h) && h.f == boolean.Or,
            "balanced clause disjunction shape");
    size_t k = (count + 1) / 2;
    t->left = replay_clause_tree(replay, h.x, k);
    t->right = replay_clause_tree(replay, h.y, count - k);
    t->signs = t->left->negative + 2 * t->right->negative;
    Theorem shape =
        proof_as_application(proof_refl(value), boolean.Or, h.x, h.y);
    t->shape = theory_retain(signed_import(t->signs, shape, t->left->atom, t->right->atom));
  }
  return t;
}
void replay_clause_literals(Replay *replay, ClauseTree *t, Symbol *out, size_t *index,
                            size_t capacity) {
  if (t->left) {
    replay_clause_literals(replay, t->left, out, index, capacity);
    replay_clause_literals(replay, t->right, out, index, capacity);
  } else {
    replay_require(replay, *index < capacity, "too many clause leaves");
    out[(*index)++] = t->negative ? replay_neg(t->atom) : t->atom;
  }
}
void replay_free_tree(ClauseTree *t) {
  if (t && !--t->references) {
    replay_free_tree(t->left);
    replay_free_tree(t->right);
    if(t->shape)theory_release(t->shape);
    signed_packing_release(&t->packing);
    free(t);
  }
}
void replay_split_clause(Replay *replay, ClauseTree *t, Theorem parent, Theorem *out,
                         size_t *index, size_t capacity) {
  if (!t->left) {
    replay_require(replay, *index < capacity, "too many clause leaves");
    out[(*index)++] = parent;
    return;
  }
  Theorem children[2];
  signed_split(t->signs, t->shape, parent, &t->packing, children);
  replay_split_clause(replay, t->left, children[0], out, index, capacity);
  replay_split_clause(replay, t->right, children[1], out, index, capacity);
}
Theorem replay_refute_clause(Replay *replay, ClauseTree *t, Theorem *facts, size_t *index,
                             size_t capacity) {
  if (!t->left) {
    replay_require(replay, *index < capacity, "too many clause leaves");
    /* Packing uses the tree's exact polarity, even when its atom is itself
     * a negation. change() canonicalizes that polarity and is unsuitable. */
    Theorem fact=replay_positive_meet(facts[(*index)++]);
    Symbol wanted=t->negative?t->atom:unary(boolean.Not,t->atom);
    fact=meet_rewrite(fact,replay_formula_equal(replay, get_thm(fact)->y,wanted));
    return t->negative?fact:signed_negative_unit(fact,proof_app(boolean.Not,t->atom,t->atom));
  }
  Theorem a = replay_refute_clause(replay, t->left, facts, index, capacity),
          b = replay_refute_clause(replay, t->right, facts, index, capacity);
  return signed_join(t->signs, t->shape, a, b, &t->packing);
}
Symbol replay_disjunction(const Symbol *s, size_t n) {
  if (!n)
    return boolean.False;
  if (n == 1)
    return *s;
  size_t k = (n + 1) / 2;
  return term(boolean.Or, replay_disjunction(s, k), replay_disjunction(s + k, n - k));
}
Symbol replay_clause(Replay *replay, IrNode *literals) {
  Symbol *s = replay_allocate(replay, literals->n, sizeof(*s));
  for (size_t i = 0; i < literals->n; ++i)
    s[i] = replay_formula(replay, literals->args[i]);
  Symbol out = replay_disjunction(s, literals->n);
  free(s);
  return out;
}
Binding *replay_bind_variables(Replay *replay, IrNode *list) {
  replay->layout_slots = list->n;
  replay_require(replay, !strcmp(list->name, "[]"), "binder list expected");
  Symbol *s = replay_allocate(replay, list->n, sizeof(*s));
  replay_selectors(X, s, list->n);
  Binding *bs = replay_allocate(replay, list->n, sizeof(*bs));
  for (size_t i = 0; i < list->n; ++i) {
    IrNode *b = list->args[i];
    replay_require(replay, ir_is(b, ":", 2) && ir_is(b->args[0], "$VAR", 1) &&
                ir_is(b->args[1], "$i", 0),
            "untyped clause binders required");
    for (Binding *p = replay->bindings; p; p = p->next)
      replay_require(replay, p->name != b->args[0], "duplicate binder");
    bs[i] = (Binding){
        .name = b->args[0], .value = s[i], .object = true, .next = replay->bindings};
    replay_binding_push(replay, bs + i);
  }
  free(s);
  return bs;
}
/* Source clauses and Vampire's input copies may use different variable/literal
 * orders. Find a candidate map, then prove the entire instance equivalence. */
static bool replay_unify(Replay *replay, Symbol a, Symbol b, const Symbol *vars, Symbol *map, size_t n,
                  unsigned depth) {
  if (depth > replay->proof_depth_limit)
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
  if (!replay_defined_head(replay, a, &x) || !replay_defined_head(replay, b, &y) || x.f != y.f)
    return a == b;
  return replay_unify(replay, x.x, y.x, vars, map, n, depth + 1) &&
         replay_unify(replay, x.y, y.y, vars, map, n, depth + 1);
}
static void replay_leaves(Replay *replay, Symbol s, Symbol **a, size_t *n) {
  ThmBody h;
  if (replay_defined_head(replay, s, &h) && h.f == boolean.Or) {
    replay_leaves(replay, h.x, a, n);
    replay_leaves(replay, h.y, a, n);
    return;
  }
  *a = realloc(*a, (*n + 1) * sizeof(**a));
  replay_require(replay, *a != NULL, "clause literal allocation");
  (*a)[(*n)++] = s;
}
static bool replay_align_literals(Replay *replay, Symbol *source, size_t sn, Symbol *target, size_t tn,
                           size_t at, Symbol *vars, Symbol *map, size_t n,
                           unsigned char *used) {
  if (at == sn)
    return true;
  Symbol *saved = replay_allocate(replay, n, sizeof(*saved));
  memcpy(saved, map, n * sizeof(*map));
  for (size_t j = 0; j < tn; ++j)
    for (unsigned flip = 0; flip < 2; ++flip) {
      if (used[j])
        continue;
      memcpy(map, saved, n * sizeof(*map));
      Symbol t = target[j];
      if (flip) {
        ThmBody h;
        bool negative = replay_defined_head(replay, t, &h) && h.f == boolean.Not;
        if (negative)
          t = h.x;
        if (!replay_defined_head(replay, t, &h) || h.f != equality_axioms.Eq)
          continue;
        t = eq_value(h.y, h.x);
        if (negative)
          t = replay_neg(t);
      }
      if (replay_unify(replay, source[at], t, vars, map, n, 0)) {
        used[j] = 1;
        if (replay_align_literals(replay, source, sn, target, tn, at + 1, vars, map, n,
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
static Theorem replay_all_eliminate(Replay *replay, Theorem known, Symbol witness) {
  known = replay_positive_meet(known);
  Symbol q = get_thm(known)->y;
  for (unsigned i = 0; i < 64; ++i) {
    ThmBody h;
    replay_require(replay, replay_defined_head(replay, q, &h), "universal formula expected");
    if (h.f == quantifiers.All || h.f == quantifiers.AllImpl)
      break;
    replay_require(replay, i < 63, "universal unfolding depth");
    known = meet_rewrite(known, replay_expand_operator(replay, h.f, h.x, h.y));
    q = get_thm(known)->y;
  }
  return replay_encode_meet(replay, meet_all_eliminate(known, witness));
}
Theorem replay_all_apply(Replay *replay, Theorem t, IrNode *annotation, IrNode *terms) {
  Symbol *args = replay_allocate(replay, terms->n, sizeof(*args));
  for (size_t i = 0; i < terms->n; ++i)
    args[i] = replay_object(replay, terms->args[i], false);
  if (!annotation || !ir_is(annotation, "!", 2)) {
    Theorem result = replay_all_eliminate(replay, t, replay_tuple(args, terms->n));
    free(args);
    return result;
  }
  QuantBlock q = replay_quant_block(replay, annotation);
  replay_require(replay, terms->n <= q.count, "too many universal arguments");
  if (terms->n == q.count) {
    Theorem result = replay_all_eliminate(replay, t, replay_tuple(args, terms->n));
    free(args);
    free(q.binders);
    return result;
  }
  Symbol residual = replay_residual_formula(replay, &q, args, terms->n),
         w = fol_witness(residual, false);
  Symbol *all = replay_allocate(replay, q.count, sizeof(*all));
  memcpy(all, args, terms->n * sizeof(*all));
  replay_selectors(w, all + terms->n, q.count - terms->n);
  t = replay_positive_meet(replay_all_eliminate(replay, t, replay_tuple(all, q.count)));
  Symbol at = get_thm(fol_evaluate(w, fol_body(residual, false)))->f;
  t = meet_rewrite(t, replay_formula_equal(replay, get_thm(t)->y, at));
  t = meet_all_intro(residual, t);
  free(all);
  free(args);
  free(q.binders);
  return t;
}
/* not(all P) = exists(not P), directly from the quantifier definition. */
Theorem replay_negative_universal(Symbol all) {
  Symbol body = fol_body(all, false),
         exists = quant_exists(unary(boolean.Not, body));
  Theorem law =
      proof_trans(fol_equal(all, quant_all(body)), quant_all_definition(body));
  law = proof_diagonal_congruence(boolean.Not, law);
  return proof_trans(law, proof_equation_symm(proof_instantiate(
                              boolean.involution, exists, Y)));
}
Theorem replay_residual_witness(Replay *replay, Theorem at_tuple, QuantBlock *q,
                                Symbol tuple_witness, Symbol residual) {
  Symbol *values = replay_allocate(replay, q->count, sizeof(*values));
  replay_selectors(tuple_witness, values, q->count);
  if (q->count == 1) {
    free(values);
    return replay_change(replay, at_tuple, residual);
  }
  Symbol rest = replay_tuple(values + 1, q->count - 1);
  free(values);
  Theorem bridge;
  if (q->exists)
    bridge = proof_refl(residual);
  else {
    ThmBody h;
    replay_require(replay, replay_defined_head(replay, residual, &h) && h.f == boolean.Not,
            "negative residual universal");
    bridge = replay_negative_universal(h.x);
  }
  Symbol target = get_thm(bridge)->f, body = fol_body(target, true);
  Symbol at = get_thm(fol_evaluate(rest, body))->f;
  Theorem known = replay_positive_meet(at_tuple);
  known = meet_rewrite(known, replay_formula_equal(replay, get_thm(known)->y, at));
  known = meet_exists_intro(target, rest, known);
  return replay_encode_meet(replay, meet_rewrite(known, proof_symm(bridge)));
}
Theorem replay_formula_input(Replay *replay, IrNode *source, Symbol wanted, IrNode *variables) {
  replay_require(replay, source->n == 0, "input source name expected");
  char *k = replay_key(replay, "tptp.proof.unguarded/formula.", source->name);
  size_t length=strlen(k);
  char *candidate=replay_allocate(replay, length+32,1);
  snprintf(candidate,length+32,"%s/1",k);
  Theorem unused;
  bool duplicates=theorem_metadata_theorem_id(&replay->metadata,candidate,&unused);
  for(size_t occurrence=0;;++occurrence) {
    if(occurrence)snprintf(candidate,length+32,"%s/%zu",k,occurrence);
    else memcpy(candidate,k,length+1);
    Theorem t;
    if(!theorem_metadata_theorem_id(&replay->metadata,candidate,&t))break;
    t=replay_positive_meet(t);
    if (variables && variables->n) {
      if(duplicates) {
        Theorem exposed=replay_formula_head(replay, get_thm(t)->y);ThmBody h;
        if(!replay_defined_head(replay, get_thm(exposed)->f,&h) ||
           (h.f!=quantifiers.All && h.f!=quantifiers.AllImpl))continue;
      }
      Symbol *a = replay_allocate(replay, variables->n, sizeof(*a));
      for (size_t i = 0; i < variables->n; ++i)
        a[i] = replay_object(replay, variables->args[i]->args[0], false);
      t = replay_positive_meet(replay_all_eliminate(replay, t, replay_tuple(a, variables->n)));
      free(a);
    }
    unsigned budget=replay->match_budget;
    Theorem same=duplicates?replay_formula_definition_equal(replay, get_thm(t)->y,wanted,&budget):
                            replay_formula_equal(replay, get_thm(t)->y,wanted);
    if(same) {
      free(candidate);free(k);
      return replay_encode_meet(replay, meet_rewrite(t,same));
    }
  }
  free(candidate);free(k);
  replay_require(replay, false,"no matching input formula for repeated source label");
  return 0;
}
Theorem replay_input_fact(Replay *replay, IrNode *source, Symbol wanted, IrNode *variables) {
  replay_require(replay, source->n == 0, "input source name expected");
  char *base=replay_key(replay, "tptp.formula.",source->name);
  size_t length=strlen(base);
  base=realloc(base,length+3);replay_require(replay, base!=NULL,"input label occurrence key");
  memcpy(base+length,"/1",3);
  Symbol duplicate;bool repeated=theorem_metadata_symbol_id(&replay->metadata,base,&duplicate);
  free(base);
  if(repeated)return replay_formula_input(replay, source,wanted,variables);
  char *k = replay_key(replay, "tptp.proof.clause/", source->name);
  Theorem t;
  if (!theorem_metadata_theorem_id(&replay->metadata, k, &t)) {
    free(k);
    return replay_formula_input(replay, source, wanted, variables);
  }
  free(k);
  k = replay_key(replay, "tptp.clause_variables.", source->name);
  uint64_t n;
  replay_require(replay, theorem_metadata_property(&replay->metadata, k, &n) &&
              n < SIZE_MAX / sizeof(Symbol),
          "input variable metadata");
  free(k);
  Symbol *vars = replay_allocate(replay, n, sizeof(*vars)), *map = replay_allocate(replay, n, sizeof(*map));
  replay_selectors(X, vars, n);
  for (size_t i = 0; i < n; ++i)
    map[i] = UINT64_MAX;
  Symbol original = get_thm(t)->y;
  Theorem def = proof_equation(theory_node(original).definition);
  Symbol body = get_thm(def)->f;
  Symbol *a = NULL, *b = NULL;
  size_t an = 0, bn = 0;
  replay_leaves(replay, body, &a, &an);
  replay_leaves(replay, wanted, &b, &bn);
  unsigned char *used = replay_allocate(replay, bn, 1);
  replay_require(replay, an == bn && replay_align_literals(replay, a, an, b, bn, 0, vars, map, n, used),
          "input clause does not match its challenge source");
  for (size_t i = 0; i < n; ++i)
    if (map[i] == UINT64_MAX)
      map[i] = X;
  t = logic_rewrite(t, def);
  Theorem instance =
      proof_template_instantiate(proof_equation(t), replay_tuple(map, n), Y);
  Symbol rhs = get_thm(instance)->f;
  ThmBody h = *get_thm(theory_node(rhs).definition);
  replay_require(replay, h.f == boolean.Impl && h.x == replay->C,
          "input instantiation preserves model guard");
  t = proof_as_application(instance, boolean.Impl, replay->C, h.y);
  t = replay_encode_meet(replay, meet_from_implication(t));
  t = replay_change(replay, t, wanted);
  free(vars);
  free(map);
  free(a);
  free(b);
  free(used);
  return t;
}
Step *replay_find_step(Replay *replay, IrNode *n) {
  replay_require(replay, replay->step_index[n->id] != SIZE_MAX, "unknown or forward step reference");
  Step *s = replay->steps + replay->step_index[n->id];
  replay_require(replay, s->fact, "expired step reference");
  return s;
}
void replay_release_unit_prefix(UnitPrefix *p) {
  if(!p)return;
  replay_release_unit_prefix(p->tail);
  if(p->rule)theory_release(p->rule);
  free(p);
}
void replay_release_step(Step *s) {
  if (s->fact)
    theory_release(s->fact);
  s->fact = 0;
  if (s->full_fact) theory_release(s->full_fact);
  s->full_fact = 0;
  replay_free_tree(s->tree); s->tree=NULL;
  for(size_t i=0;i<2;++i) {
    proof_fixed_y_end(s->unit_instance[i]);s->unit_instance[i]=NULL;
    proof_fixed_y_end(s->clause_instance[i]);s->clause_instance[i]=NULL;
    if(s->unit_rule[i])theory_release(s->unit_rule[i]);
    s->unit_rule[i]=0;
    replay_release_unit_prefix(s->unit_prefix[i]);s->unit_prefix[i]=NULL;
  }
}
static void replay_scan_dependencies(Replay *replay, IrNode *n, size_t record, size_t *seen) {
  if (seen[n->id] == record)
    return;
  seen[n->id] = record;
  if (ir_is(n, "app", 3) && n->args[0]->n == 0 && n->args[0]->name[0] != '$') {
    size_t id = n->args[0]->id;
    Dependencies *d = replay->dependencies + record;
    /* One entry per referenced theorem, even with different applications. */
    if (replay->last_use[id] != record) {
      d->ids = realloc(d->ids, (d->count + 1) * sizeof(*d->ids));
      replay_require(replay, d->ids != NULL, "proof dependencies");
      d->ids[d->count++] = id;
      ++replay->dependency_uses[id];
      replay->last_use[id] = record;
    }
  }
  for (size_t i = 0; i < n->n; ++i)
    replay_scan_dependencies(replay, n->args[i], record, seen);
}
void replay_prepare_dependencies(Replay *replay, Ir *ir) {
  replay->steps = replay_allocate(replay, ir->record_count, sizeof(*replay->steps));
  replay->dependencies = replay_allocate(replay, ir->record_count, sizeof(*replay->dependencies));
  replay->step_index = replay_allocate(replay, ir->count, sizeof(*replay->step_index));
  replay->last_use = replay_allocate(replay, ir->count, sizeof(*replay->last_use));
  replay->dependency_uses = replay_allocate(replay, ir->count, sizeof(*replay->dependency_uses));
  size_t *seen = replay_allocate(replay, ir->count, sizeof(*seen));
  for (size_t i = 0; i < ir->count; ++i)
    replay->step_index[i] = SIZE_MAX;
  for (size_t i = 1; i + 1 < ir->record_count; ++i) {
    IrNode *n = ir->records[i];
    if (ir_is(n, "ir_step", 3) && ir_is(n->args[2], "proof", 1))
      replay_scan_dependencies(replay, n->args[2], i, seen);
  }
  free(seen);
}
