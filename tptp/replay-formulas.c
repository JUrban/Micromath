#include "replay-internal.h"
enum { FORMULA_HEAD_LIMIT = 64 };

static Theorem replay_model_identity(Symbol op,Symbol a,Symbol data,Symbol unused);
static Theorem replay_model_equation(Replay *replay, Theorem t);
static Theorem replay_normalize_uncached(Replay *replay, Symbol s);
static Theorem replay_normalize_body(Replay *replay, Symbol s);
static size_t replay_walk_hash(Symbol s);
static void replay_atoms(Replay *replay, Symbol s, Symbol **out, size_t *n, size_t *cap,
                  WalkMemo *seen, bool opaque);
static bool replay_contains_split_atom(Replay *replay, const Symbol *atoms, size_t count);
static Theorem replay_orient_uncached(Replay *replay, Symbol s, WalkMemo *memo);
static Theorem replay_orient_walk(Replay *replay, Symbol s, WalkMemo *memo);
static Theorem replay_orient(Replay *replay, Symbol s);
static Theorem replay_formula_false_implication_law(Symbol a,Symbol unused,Symbol unused2);
static Theorem replay_formula_false_implication(Symbol a);
static Theorem replay_formula_boolean_shallow(Replay *replay, Symbol s);
static Theorem replay_equal_body(Replay *replay, Symbol a, Symbol b);
static Theorem replay_formula_unfold_head(Replay *replay, Symbol value);
static Theorem replay_formula_expose(Replay *replay, Symbol s);
static bool replay_quantified_uncached(Replay *replay, Symbol s, WalkMemo *memo);
static bool replay_quantified_walk(Replay *replay, Symbol s, WalkMemo *memo);
static Theorem replay_formula_associate(Replay *replay, Symbol s, Symbol op);
static Theorem replay_formula_associate_body(Replay *replay, Symbol s, Symbol op);
static Theorem replay_formula_boolean_head_walk(Replay *replay, Symbol s,WalkMemo *memo);
static Theorem replay_formula_boolean_head(Replay *replay, Symbol s);
static Theorem replay_formula_replace_atoms(Replay *replay, Symbol s, WalkMemo *replacements);
static Theorem replay_formula_boolean_equal(Replay *replay, Symbol a, Symbol b);
static Theorem replay_formula_equal_body(Replay *replay, Symbol a, Symbol b);
static Theorem replay_formula_equal_uncached(Replay *replay, Symbol a,Symbol b);
static Theorem replay_change_body(Replay *replay, Theorem t, Symbol f);
/* Proof terms distinguish ~ ~ A as a function type, even though the
 * signed kernel judgement immediately simplifies its Boolean value. */
Symbol replay_formula_type(Replay *replay, IrNode *n) {
  if (ir_is(n, "~", 1))
    return unary(boolean.Not, replay_formula_type(replay, n->args[0]));
  if (ir_is(n, "=>", 2))
    return term(boolean.Impl, replay_formula_type(replay, n->args[0]),
                replay_formula_type(replay, n->args[1]));
  return replay_formula(replay, n);
}
Symbol replay_canonical_type(Replay *replay, Symbol type) {
  ThmBody h;
  if (replay_defined_head(replay, type, &h) && h.f == boolean.Not)
    return replay_neg(replay_canonical_type(replay, h.x));
  return type;
}
bool replay_connective(Symbol op) {
  return op == boolean.Not || op == boolean.Or || op == boolean.And ||
         op == boolean.Impl || prover_library_matches(op, LIB_IFF);
}
void replay_clear_normalization(Replay *replay) {
  while (replay->normal_count) {
    Symbol s = replay->normal_touched[--replay->normal_count];
    theory_release(replay->normal_cache[s]);
    replay->normal_cache[s] = 0;
  }
}
Decl *replay_operator_decl(Replay *replay, Symbol op) {
  DeclSymbol *entry=replay_decl_symbol(replay, op);
  return entry && entry->ordinary?replay->decls+entry->ordinary-1:NULL;
}
bool replay_abbreviation_operator(Replay *replay, Symbol op) {
  DeclSymbol *entry=replay_decl_symbol(replay, op);
  return entry && entry->abbreviation;
}
/* Folded context transport at ctxId is an identity for BOTH model shapes.
 * Use this cached equation rather than asking general binder equality to
 * unfold a projected operator and rediscover the same fact at every call. */
static Theorem replay_model_identity(Symbol op,Symbol a,Symbol data,Symbol unused) {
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
Theorem replay_canonical_model_at(Replay *replay, Symbol value,ThmBody h,bool unary_op,Symbol desired) {
  Symbol actual=unary_op?h.x:h.y;
  if(!replay->extra_model)replay->extra_model=extra_model_begin(replay->C,desired,replay_callback_expand_operator,fol_equal,replay_callback_operator_congruence);
  Symbol rebased=term(boolean.Pair,ctx_comp(unary(boolean.P0,desired),context.Id),
                       ctx_comp(unary(boolean.P1,desired),ctx_keep(context.Id)));
  /* Compare the demanded context first. Eager normalization can traverse a
   * large witness that is shared by both sides or discarded by a projection.
   * Updated AVATAR models first need their explicit projection reductions;
   * the generic model transport law does not apply to the update itself. */
  Theorem same=desired==Y?fol_match(actual,rebased):0;
  if(!same) {
    Theorem a=extra_model_normal(replay->extra_model,actual),b=extra_model_normal(replay->extra_model,rebased);
    same=fol_match(get_thm(a)->f,get_thm(b)->f);
    if(!same)return 0;
    same=proof_trans(a,proof_trans(same,proof_symm(b)));
  }
  Theorem t=proof_congruence(h.f,unary_op?same:proof_refl(h.x),same);
  t=proof_trans(proof_equation(theory_node(value).definition),t);
  ProofRecipe r={.name="TPTP model identity context.v1",.arity=2,.parameter=h.f,.derive_for=replay_model_identity,.equation=true};
  Theorem identity=proof_recipe_apply(&r,h.x,desired,Y);
  t=proof_trans(t,fol_equal(get_thm(t)->f,get_thm(identity)->f));
  return proof_trans(t,proof_symm(identity));
}
/* Symbol laws retain their original-Y templates. Specialize only the laws
 * actually used in this branch; the model cache owns their checked instances. */
static Theorem replay_model_equation(Replay *replay, Theorem t) {
  return replay->model_substitution?model_substitution_equation(replay->model_substitution,t):t;
}
Symbol replay_model_value(Replay *replay, Symbol s) {
  return replay->model_substitution?get_thm(model_substitution_term(replay->model_substitution,s))->out:s;
}
Theorem replay_model_fact(Replay *replay, Theorem t) {
  return replay->model_substitution?model_substitution_fact(replay->model_substitution,t):t;
}
static Theorem replay_normalize_uncached(Replay *replay, Symbol s) {
  if (replay->use_split_model) {
    DeclSymbol *entry=replay_decl_symbol(replay, s);
    if(entry && entry->component)return proof_refl(s);
  }
  ThmBody h;
  if (!replay_defined_head(replay, s, &h))
    return proof_refl(s);
  if (h.f == signed_filter(true)) {
    Theorem expanded = proof_expand(h.f, h.x, h.y);
    return proof_trans(expanded, replay_normalize(replay, get_thm(expanded)->f));
  }
  Decl *d = replay_operator_decl(replay, h.f);
  if (!d && replay_abbreviation_operator(replay, h.f)) {
    Theorem expanded =
        proof_equation_symm(proof_template_substitute(h.f, h.x, h.y));
    if (get_thm(expanded)->out != s)
      expanded = proof_trans(fol_equal(s, get_thm(expanded)->out), expanded);
    if (get_thm(expanded)->f != s)
      return proof_trans(expanded, replay_normalize(replay, get_thm(expanded)->f));
  }
  if (!d && h.f != replay->toU && h.f != equality_axioms.Eq && !replay_connective(h.f) &&
      h.f != boolean.Pair && h.f != boolean.P0 && h.f != boolean.P1)
    return proof_refl(s);
  if ((d && !d->arity && h.x != (replay->model_data ? replay->model_data : Y)) ||
      ((d || h.f == replay->toU) && (!d || d->arity) &&
       h.y != (replay->model_data ? replay->model_data : Y))) {
    Theorem canonical=replay_canonical_model_at(replay, s,h,d&&!d->arity,replay->model_data?replay->model_data:Y);
    return canonical?proof_trans(canonical,replay_normalize(replay, get_thm(canonical)->f)):proof_refl(s);
  }
  if (d && d->skolem) {
    Theorem expanded = replay_expand_operator(replay, h.f, h.x, h.y);
    ThmBody body;
    if (replay_defined_head(replay, get_thm(expanded)->f, &body) && body.f == context.Let)
      expanded = proof_trans(expanded, fol_value(body.x, body.y));
    return proof_trans(expanded, replay_normalize(replay, get_thm(expanded)->f));
  }
  Theorem a = replay_normalize(replay, h.x), b = h.x == h.y ? a : replay_normalize(replay, h.y);
  Theorem t = proof_congruence(h.f, a, b);
  Symbol value = get_thm(t)->f;
  if (get_thm(t)->out != s)
    t = proof_trans(fol_equal(s, get_thm(t)->out), t);
  if (h.f == replay->toU && get_thm(b)->f == (replay->model_data?replay->model_data:Y)) {
    ThmBody inner;
    Symbol v = get_thm(a)->f;
    if (replay_defined_head(replay, v, &inner)) {
      Decl *target = replay_operator_decl(replay, inner.f);
      Theorem law = 0;
      if (inner.f == replay->toU && inner.y == (replay->model_data?replay->model_data:Y))
        law = proof_template_instantiate(replay_model_equation(replay, replay->projection_idempotent),
                                         inner.x, Y);
      else if (target && !target->predicate && inner.y == (replay->model_data?replay->model_data:Y))
        law = proof_template_instantiate(replay_model_equation(replay, target->output),
                                         target->arity ? inner.x : X, Y);
      if (law) {
        if (get_thm(law)->out != value)
          law = proof_trans(fol_equal(value, get_thm(law)->out), law);
        return proof_trans(t, law);
      }
    }
  }
  if (d && d->arity && get_thm(b)->f == (replay->model_data?replay->model_data:Y)) {
    Theorem law = proof_template_instantiate(replay_model_equation(replay, d->input), get_thm(a)->f, Y);
    if (get_thm(law)->f != value)
      law = proof_trans(law, fol_equal(get_thm(law)->f, value));
    t = proof_trans(t, proof_symm(law));
    ThmBody projected;
    replay_require(replay, replay_defined_head(replay, get_thm(t)->f, &projected) && projected.f == d->op,
            "input retraction shape");
    return proof_trans(
        t, proof_congruence(d->op, replay_normalize(replay, projected.x), proof_refl(replay->model_data?replay->model_data:Y)));
  }
  return t;
}
Theorem replay_normalize(Replay *replay, Symbol s) {
  proof_profile_enter("normalize");
  Theorem result=replay_normalize_body(replay, s);
  proof_profile_leave();
  return result;
}
static Theorem replay_normalize_body(Replay *replay, Symbol s) {
  if (s < replay->normal_capacity && replay->normal_cache[s])
    return replay->normal_cache[s];
  Theorem result = replay_normalize_uncached(replay, s);
  if (s >= replay->normal_capacity) {
    size_t old = replay->normal_capacity, n = old ? old : 1024;
    while (n <= s) {
      replay_require(replay, n <= SIZE_MAX / 2, "normalization cache size");
      n *= 2;
    }
    replay->normal_cache = realloc(replay->normal_cache, n * sizeof(*replay->normal_cache));
    replay_require(replay, replay->normal_cache != NULL, "normalization cache");
    memset(replay->normal_cache + old, 0, (n - old) * sizeof(*replay->normal_cache));
    replay->normal_capacity = n;
  }
  if (replay->normal_count == replay->normal_touched_capacity) {
    replay->normal_touched_capacity =
        replay->normal_touched_capacity ? 2 * replay->normal_touched_capacity : 128;
    replay->normal_touched = realloc(replay->normal_touched,
                             replay->normal_touched_capacity * sizeof(*replay->normal_touched));
    replay_require(replay, replay->normal_touched != NULL, "normalization scope");
  }
  replay->normal_touched[replay->normal_count++] = s;
  /* Comparisons may run inside a shorter scratch scope. Own a copy, since
   * result can also be a borrowed library law whose owner does not refcount. */
  Theorem copy=theory_scratch_reserve(1);
  replay_require(replay, rule_substitute1(result,proof_refl(X),proof_refl(Y),
                          proof_refl(get_thm(result)->out),copy),"normalization cache copy");
  replay->normal_cache[s] = theory_retain(copy);
  return copy;
}
static size_t replay_walk_hash(Symbol s) {
  s ^= s >> 30;
  s *= UINT64_C(0xbf58476d1ce4e5b9);
  s ^= s >> 27;
  return (size_t)s;
}
WalkEntry *replay_walk_entry(Replay *replay, WalkMemo *m, Symbol s) {
  if (!m->capacity || m->count * 2 >= m->capacity) {
    size_t size = m->capacity ? m->capacity * 2 : 32;
    WalkEntry *entries = replay_allocate(replay, size, sizeof(*entries));
    for (size_t i = 0; i < m->capacity; ++i)
      if (m->entries[i].key) {
        WalkEntry e = m->entries[i];
        size_t k = replay_walk_hash(e.key - 1) & (size - 1);
        while (entries[k].key)
          k = (k + 1) & (size - 1);
        entries[k] = e;
      }
    free(m->entries);
    m->entries = entries;
    m->capacity = size;
  }
  size_t k = replay_walk_hash(s) & (m->capacity - 1);
  while (m->entries[k].key && m->entries[k].key != s + 1)
    k = (k + 1) & (m->capacity - 1);
  if (!m->entries[k].key) {
    m->entries[k].key = s + 1;
    ++m->count;
  }
  return m->entries + k;
}
static void replay_atoms(Replay *replay, Symbol s, Symbol **out, size_t *n, size_t *cap,
                  WalkMemo *seen, bool opaque) {
  WalkEntry *entry = replay_walk_entry(replay, seen, s);
  if (entry->value)
    return;
  entry->value = 1;
  if (s == boolean.True || s == boolean.False)
    return;
  ThmBody h;
  if ((!opaque || !replay_abbreviation_operator(replay, s)) && replay_defined_head(replay, s, &h) &&
      replay_connective(h.f)) {
    replay_atoms(replay, h.x, out, n, cap, seen, opaque);
    if (h.x != h.y)
      replay_atoms(replay, h.y, out, n, cap, seen, opaque);
    return;
  }
  if (*n == *cap) {
    *cap = *cap ? 2 * *cap : 16;
    *out = realloc(*out, *cap * sizeof(**out));
    replay_require(replay, *out != NULL, "atom allocation");
  }
  (*out)[(*n)++] = s;
}
static bool replay_contains_split_atom(Replay *replay, const Symbol *atoms, size_t count) {
  if (!replay->split_atoms.capacity)
    return false;
  for (size_t i = 0; i < count; ++i) {
    size_t k = replay_walk_hash(atoms[i]) & (replay->split_atoms.capacity - 1);
    while (replay->split_atoms.entries[k].key) {
      if (replay->split_atoms.entries[k].key == atoms[i] + 1)
        return true;
      k = (k + 1) & (replay->split_atoms.capacity - 1);
    }
  }
  return false;
}
static Theorem replay_orient_uncached(Replay *replay, Symbol s, WalkMemo *memo) {
  ThmBody h;
  if (!replay_defined_head(replay, s, &h))
    return proof_refl(s);
  if (h.f == equality_axioms.Eq && h.x > h.y)
    return eq_symmetric_values(h.x, h.y);
  if (!replay_connective(h.f))
    return proof_refl(s);
  Theorem a = replay_orient_walk(replay, h.x, memo),
          b = h.x == h.y ? a : replay_orient_walk(replay, h.y, memo),
          t = proof_congruence(h.f, a, b);
  if (get_thm(t)->out != s)
    t = proof_trans(proof_equation(theory_node(s).definition), t);
  return t;
}
static Theorem replay_orient_walk(Replay *replay, Symbol s, WalkMemo *memo) {
  uint64_t found = replay_walk_entry(replay, memo, s)->value;
  if (found)
    return found;
  Theorem result = replay_orient_uncached(replay, s, memo);
  replay_walk_entry(replay, memo, s)->value = result;
  return result;
}
static Theorem replay_orient(Replay *replay, Symbol s) {
  WalkMemo memo = {0};
  Theorem result = replay_orient_walk(replay, s, &memo);
  free(memo.entries);
  return result;
}
Theorem replay_object_compare(Replay *replay, Symbol a, Symbol b, bool optional) {
  Theorem matched = fol_match(a, b);
  if (matched)
    return matched;
  Theorem normalized_a = replay_normalize(replay, a), normalized_b = replay_normalize(replay, b);
  if (get_thm(normalized_a)->f != a || get_thm(normalized_b)->f != b) {
    Theorem same=replay_object_compare(replay, get_thm(normalized_a)->f,get_thm(normalized_b)->f,optional);
    return same?proof_trans(normalized_a,proof_trans(same,proof_symm(normalized_b))):0;
  }
  ThmBody x, y;
  if(!(replay_defined_head(replay, a, &x) && replay_defined_head(replay, b, &y) && x.f == y.f)) {
    replay_require(replay, optional,"matching object heads");return 0;
  }
  if (x.f == quantifiers.Choice) {
    Symbol all = quant_all(eq_value(x.x, y.x)), w = fol_witness(all, false);
    Theorem left = fol_value(w, x.x), right = fol_value(w, y.x);
    unsigned budget=replay->match_budget;
    Theorem same = optional?replay_formula_definition_equal(replay, get_thm(left)->f,get_thm(right)->f,&budget):
                           replay_formula_equal(replay, get_thm(left)->f, get_thm(right)->f);
    if(!same)return 0;
    Theorem truth = proof_equation(eq_introduce(same));
    /* Reuse the two value evaluations in the universal equality proof. */
    truth=proof_trans(truth,proof_symm(proof_congruence(equality_axioms.Eq,left,right)));
    truth=proof_trans(truth,proof_symm(quant_evaluate_object_equality(w,x.x,y.x)));
    truth=proof_trans(truth,proof_symm(quant_all_counterexample(eq_value(x.x,y.x))));
    Theorem result =
        bool_apply_implication(quant_choice_equal_body(x.x, y.x), truth);
    return eq_eliminate(proof_as_application(result, equality_axioms.Eq, a, b));
  }
  Theorem first = replay_object_compare(replay, x.x, y.x, optional);
  if(!first)return 0;
  Theorem second = x.x == x.y && y.x == y.y ? first : replay_object_compare(replay, x.y, y.y, optional);
  if(!second)return 0;
  return proof_congruence(x.f, first, second);
}
Theorem replay_object_equal(Replay *replay, Symbol a,Symbol b) { return replay_object_compare(replay, a,b,false); }
/* A continuation's P -> false is just !P. Instantiate this fixed law
 * without enumerating the atoms inside a potentially large P. Keep a formal
 * template even when the bounded recipe table has filled. */
static Theorem replay_formula_false_implication_law(Symbol a,Symbol unused,Symbol unused2) {
  (void)unused;(void)unused2;
  return proof_trans(proof_expand(boolean.Impl,a,boolean.False),bool_or_false(replay_neg(a)));
}
static Theorem replay_formula_false_implication(Symbol a) {
  static const ProofRecipe law={.name="TPTP implication to false.v1",.arity=1,
    .equation=true,.derive=replay_formula_false_implication_law};
  (void)proof_recipe_library_template(&law);
  return proof_recipe_apply(&law,a,Y,Y);
}
/* Remove only wrappers at the current head. Predicate definitions and
 * quantified bodies stay opaque; unchanged heads emit no proof steps. */
static Theorem replay_formula_boolean_shallow(Replay *replay, Symbol s) {
  Theorem result=0;
  for(unsigned depth=0;depth<replay->proof_depth_limit;++depth) {
    Symbol value=result?get_thm(result)->f:s;ThmBody h,inner;Theorem law=0;
    if(!replay_defined_head(replay, value,&h))break;
    if(h.f==boolean.Impl && h.y==boolean.False)law=replay_formula_false_implication(h.x);
    else if(h.f==boolean.Not && replay_defined_head(replay, h.x,&inner) && inner.f==boolean.Not)
      law=proof_equation_symm(proof_instantiate(boolean.involution,inner.x,Y));
    else if(h.f==boolean.Or && h.y==boolean.False)law=bool_or_false(h.x);
    if(!law)break;
    if(get_thm(law)->out!=value)
      law=proof_trans(fol_equal(value,get_thm(law)->out),law);
    result=result?proof_trans(result,law):law;
  }
  return result;
}
/* Boolean structure can agree before the object arguments of its atoms
 * do. Align those arguments directly, instead of treating each representation
 * as an independent propositional variable. Do not invoke the recursive
 * quantified-formula comparator here: a failed optional comparison must stay
 * bounded and leave the supplied IR derivation available as a fallback. */
Theorem replay_formula_boolean_atom_equal(Replay *replay, Symbol a,Symbol b,void *data) {
  unsigned *budget=data;
  if(!*budget)return 0;
  --*budget;
  Theorem left=replay_formula_boolean_shallow(replay, a),right=replay_formula_boolean_shallow(replay, b);
  if(left || right) {
    if(!left)left=proof_refl(a);
    if(!right)right=proof_refl(b);
    Symbol ax=get_thm(left)->f,by=get_thm(right)->f;
    Theorem same=boolean_associative_equal_with(ax,by,*budget,replay_callback_formula_boolean_atom_equal,budget);
    return same?proof_trans(left,proof_trans(same,proof_symm(right))):0;
  }
  ThmBody x,y;
  if(replay_defined_head(replay, a,&x) && replay_defined_head(replay, b,&y) && x.f==y.f &&
     (x.f==equality_axioms.Eq || replay_operator_decl(replay, x.f))) {
    ScratchMark mark=theory_scratch_mark();
    Theorem first=replay_object_compare(replay, x.x,y.x,true);
    Theorem second=first?(x.x==x.y && y.x==y.y?first:replay_object_compare(replay, x.y,y.y,true)):0;
    if(second)return theory_scratch_return(mark,proof_congruence(x.f,first,second));
    theory_scratch_reset(mark);
  }
  FolMatchOptions options={.work_limit=16384};
  return fol_match_with(a,b,&options);
}
Theorem replay_equal(Replay *replay, Symbol a, Symbol b) {
  proof_profile_enter("equal");
  Theorem result=replay_equal_body(replay, a,b);
  proof_profile_leave();
  return result;
}
static Theorem replay_equal_body(Replay *replay, Symbol a, Symbol b) {
  if (a == b)
    return proof_refl(a);
  Theorem left=replay_formula_boolean_shallow(replay, a),right=replay_formula_boolean_shallow(replay, b);
  if(left || right) {
    if(!left)left=proof_refl(a);
    if(!right)right=proof_refl(b);
    return proof_trans(left,proof_trans(replay_equal(replay, get_thm(left)->f,get_thm(right)->f),proof_symm(right)));
  }
  Theorem permutation=tptp_formula_permutation(a,b,replay_callback_defined_head,BOOLEAN_DEFAULT_BUDGET,replay->proof_depth_limit);
  if(permutation)return permutation;
  /* Treat shared first-order subterms as atoms before opening definitions.
   * In particular, continuation conversion must not walk an abbreviation's
   * potentially enormous object body merely to prove ~~P = P. */
  if (replay->abbreviation_count || (replay->use_split_model && replay->split_count)) {
    ScratchMark mark = theory_scratch_mark();
    Symbol *as = NULL;
    size_t n = 0, capacity = 0;
    WalkMemo seen = {0};
    replay_atoms(replay, a, &as, &n, &capacity, &seen, true);
    replay_atoms(replay, b, &as, &n, &capacity, &seen, true);
    free(seen.entries);
    Theorem result = 0;
    /* A split elsewhere must not trigger failed Boolean proof searches on
     * unrelated first-order formulas awaiting context normalization. */
    BooleanStatus status =
        replay->abbreviation_count || replay_contains_split_atom(replay, as, n)
            ? boolean_equal(a, b, n, as, BOOLEAN_DEFAULT_BUDGET, &result)
            : BOOLEAN_UNSUPPORTED;
    free(as);
    if (status == BOOLEAN_PROVED)
      return theory_scratch_return(mark, result);
    theory_scratch_reset(mark);
  }
  Theorem x = replay_normalize(replay, a), y = replay_normalize(replay, b);
  x = proof_trans(x, replay_orient(replay, get_thm(x)->f));
  y = proof_trans(y, replay_orient(replay, get_thm(y)->f));
  Symbol ax = get_thm(x)->f, by = get_thm(y)->f;
  ThmBody hx, hy;
  if (replay_defined_head(replay, ax, &hx) && replay_defined_head(replay, by, &hy) &&
      hx.f == equality_axioms.Eq && hy.f == hx.f &&
      (hx.x == hy.x || hx.y == hy.y || hx.x == hy.y || hx.y == hy.x)) {
    bool flip = (hx.x == hy.y || hx.y == hy.x) && hx.x != hy.x && hx.y != hy.y;
    Theorem middle =
        proof_congruence(hx.f, replay_object_equal(replay, hx.x, flip ? hy.y : hy.x),
                         replay_object_equal(replay, hx.y, flip ? hy.x : hy.y));
    if (flip)
      middle = proof_trans(middle, eq_symmetric_values(hy.y, hy.x));
    return proof_trans(proof_trans(x, middle), proof_symm(y));
  }
  if(replay_defined_head(replay, ax,&hx) && replay_defined_head(replay, by,&hy) &&
     hx.f==equality_axioms.Eq && hy.f==hx.f) {
    /* Sorting by symbol number can orient extensionally equal objects in
     * opposite orders. Try both alignments, with checked, fallible matches. */
    for(unsigned flip=0;flip<2;++flip) {
      ScratchMark mark=theory_scratch_mark();
      Theorem first=replay_object_compare(replay, hx.x,flip?hy.y:hy.x,true);
      Theorem second=first?replay_object_compare(replay, hx.y,flip?hy.x:hy.y,true):0;
      if(second) {
        Theorem middle=proof_congruence(hx.f,first,second);
        if(flip)middle=proof_trans(middle,eq_symmetric_values(hy.y,hy.x));
        return theory_scratch_return(mark,proof_trans(x,proof_trans(middle,proof_symm(y))));
      }
      theory_scratch_reset(mark);
    }
  }
  Theorem structural=boolean_associative_equal(ax,by,BOOLEAN_DEFAULT_BUDGET);
  if(!structural)structural=tptp_clause_equivalence(ax,by,replay_callback_defined_head,BOOLEAN_DEFAULT_BUDGET,replay->proof_depth_limit);
  if(!structural && replay_defined_head(replay, ax,&hx) && replay_defined_head(replay, by,&hy) &&
     replay_connective(hx.f) && replay_connective(hy.f)) {
    Theorem left=replay_formula_boolean_head(replay, ax),right=replay_formula_boolean_head(replay, by);
    left=proof_trans(left,replay_normalize(replay, get_thm(left)->f));
    right=proof_trans(right,replay_normalize(replay, get_thm(right)->f));
    Theorem same=boolean_associative_equal(get_thm(left)->f,get_thm(right)->f,replay->boolean_budget);
    if(same)structural=proof_trans(left,proof_trans(same,proof_symm(right)));
  }
  if(structural)return proof_trans(x,proof_trans(structural,proof_symm(y)));
  unsigned align_budget=BOOLEAN_DEFAULT_BUDGET;
  Theorem aligned=boolean_associative_equal_with(ax,by,align_budget,replay_callback_formula_boolean_atom_equal,&align_budget);
  if(aligned)return proof_trans(x,proof_trans(aligned,proof_symm(y)));
  Symbol *as = NULL;
  size_t n = 0, cap = 0;
  WalkMemo seen = {0};
  replay_atoms(replay, ax, &as, &n, &cap, &seen, false);
  replay_atoms(replay, by, &as, &n, &cap, &seen, false);
  free(seen.entries);
  Theorem middle = 0;
  BooleanStatus status = boolean_equal(ax, by, n, as, replay->boolean_budget, &middle);
  free(as);
  if (status == BOOLEAN_BUDGET_EXCEEDED)
    fprintf(stderr, "Isinglass step %s: Boolean search exhausted budget %zu; "
                    "trying structural alignment (increase --boolean-budget)\n",
            replay->current_step, replay->boolean_budget);
  if (status != BOOLEAN_PROVED && replay_defined_head(replay, ax, &hx) &&
      replay_defined_head(replay, by, &hy) && hx.f == hy.f &&
      (replay_connective(hx.f) || replay_operator_decl(replay, hx.f))) {
    /* Skolem witnesses can have extensionally equal choice bodies without
     * being identical Boolean atoms. Prove their argument equalities before
     * treating the resulting predicate applications as propositional atoms. */
    bool logical = replay_connective(hx.f);
    Theorem first = logical ? replay_formula_equal(replay, hx.x, hy.x) : replay_object_equal(replay, hx.x, hy.x);
    Theorem second = hx.x == hx.y && hy.x == hy.y ? first :
        logical ? replay_formula_equal(replay, hx.y, hy.y) : replay_object_equal(replay, hx.y, hy.y);
    middle = proof_congruence(hx.f, first, second);
  }
  if (!middle && replay_defined_head(replay, ax, &hx) && replay_defined_head(replay, by, &hy) &&
      (replay_connective(hx.f) || replay_connective(hy.f)))
    middle = replay_formula_boolean_equal(replay, ax, by);
  replay_require(replay, middle != 0, status == BOOLEAN_BUDGET_EXCEEDED
                          ? "Boolean equality budget exceeded"
                          : "abstract Boolean expressions are not equal");
  Theorem result = proof_trans(proof_trans(x, middle), proof_symm(y));
  return result;
}
/* Expose one definition/context layer, preserving logical and declared
 * operator heads. Zero means the head is already exposed, not proof failure.
 * Keep this separate from negation/quantifier conversion: Boolean skeleton
 * matching must not dualize a quantified atom just because it is negated. */
static Theorem replay_formula_unfold_head(Replay *replay, Symbol value) {
  ThmBody h;
  if (!replay_defined_head(replay, value, &h) || replay_connective(h.f) ||
      h.f == equality_axioms.Eq || h.f == quantifiers.All ||
      h.f == quantifiers.Exists || replay_operator_decl(replay, h.f) ||
      !theory_node(h.f).definition)
    return 0;
  Theorem step = h.f == context.Comp ? fol_compose(h.x, h.y)
                 : h.f == context.Let ? fol_value(h.x, h.y)
                                      : replay_expand_operator(replay, h.f, h.x, h.y);
  if (get_thm(step)->out != value)
    step = proof_trans(fol_equal(value, get_thm(step)->out), step);
  return step;
}
static Theorem replay_formula_expose(Replay *replay, Symbol s) {
  Theorem result = proof_refl(s);
  for (unsigned i = 0; i < FORMULA_HEAD_LIMIT; ++i) {
    Theorem step = replay_formula_unfold_head(replay, get_thm(result)->f);
    if (!step)
      return result;
    result = proof_trans(result, step);
  }
  replay_require(replay, false, "formula unfolding depth");
  return 0;
}
Theorem replay_formula_head(Replay *replay, Symbol s) {
  Theorem result = proof_refl(s);
  for (unsigned i = 0; i < FORMULA_HEAD_LIMIT; ++i) {
    ThmBody h;
    Symbol value = get_thm(result)->f;
    if (replay_defined_head(replay, value,&h) && h.f==boolean.Impl && h.y==boolean.False) {
      Theorem law=replay_formula_false_implication(h.x);
      result=proof_trans(result,law);
      continue;
    }
    if (replay_defined_head(replay, value, &h) && h.f == boolean.Not) {
      /* Source formulas and Skolem bodies can hide the quantifier behind a
       * named definition or context application. Expose that head before
       * deciding whether this is a negative universal or double negation. */
      Theorem exposed = replay_formula_expose(replay, h.x);
      if (get_thm(exposed)->f != h.x) {
        result = proof_trans(result, proof_diagonal_congruence(boolean.Not, exposed));
        continue;
      }
      ThmBody inner;
      if (replay_defined_head(replay, h.x, &inner) && inner.f == quantifiers.All) {
        Theorem dual = replay_negative_universal(h.x);
        if (get_thm(dual)->out != value)
          dual = proof_trans(fol_equal(value, get_thm(dual)->out), dual);
        result = proof_trans(result, dual);
        continue;
      }
      if (replay_defined_head(replay, h.x, &inner) && inner.f == boolean.Not) {
        Theorem double_not = proof_equation_symm(
            proof_instantiate(boolean.involution, inner.x, Y));
        if (get_thm(double_not)->out != value)
          double_not = proof_trans(fol_equal(value, get_thm(double_not)->out),
                                   double_not);
        result = proof_trans(result, double_not);
        continue;
      }
    }
    Theorem step = replay_formula_unfold_head(replay, value);
    if (!step)
      return result;
    result = proof_trans(result, step);
  }
  replay_require(replay, false, "formula unfolding depth");
  return 0;
}
static bool replay_quantified_uncached(Replay *replay, Symbol s, WalkMemo *memo) {
  ThmBody h;
  if (!replay_defined_head(replay, s, &h))
    return false;
  if (h.f == quantifiers.All || h.f == quantifiers.Exists ||
      h.f == quantifiers.AllImpl || h.f == quantifiers.ExistsAnd)
    return true;
  if (h.f == context.Comp)
    return replay_quantified_walk(replay, h.x, memo);
  return replay_connective(h.f) && (replay_quantified_walk(replay, h.x, memo) ||
                             (h.x != h.y && replay_quantified_walk(replay, h.y, memo)));
}
static bool replay_quantified_walk(Replay *replay, Symbol s, WalkMemo *memo) {
  uint64_t found = replay_walk_entry(replay, memo, s)->value;
  if (found)
    return found == 2;
  bool result = replay_quantified_uncached(replay, s, memo);
  replay_walk_entry(replay, memo, s)->value = result ? 2 : 1;
  return result;
}
bool replay_quantified_part(Replay *replay, Symbol s) {
  WalkMemo memo = {0};
  bool result = replay_quantified_walk(replay, s, &memo);
  free(memo.entries);
  return result;
}
static Theorem replay_formula_associate(Replay *replay, Symbol s, Symbol op) {
  proof_profile_enter("formula_associate");
  Theorem result=replay_formula_associate_body(replay, s,op);
  proof_profile_leave();
  return result;
}
static Theorem replay_formula_associate_body(Replay *replay, Symbol s, Symbol op) {
  Theorem result = replay_formula_head(replay, s);
  ThmBody h;
  if (!replay_defined_head(replay, get_thm(result)->f, &h) || h.f != op)
    return result;
  Theorem a = replay_formula_associate(replay, h.x, op), b = replay_formula_associate(replay, h.y, op);
  result = proof_trans(result, proof_congruence(op, a, b));
  ThmBody first;
  if (replay_defined_head(replay, get_thm(a)->f, &first) && first.f == op) {
    Symbol atoms[] = {first.x, first.y, get_thm(b)->f};
    Symbol tail = term(op, atoms[1], atoms[2]);
    Symbol target = term(op, atoms[0], tail);
    result = proof_trans(result, boolean_equation(get_thm(result)->f, target, 3, atoms));
    result = proof_trans(result, proof_congruence(op, proof_refl(atoms[0]),
                                                 replay_formula_associate(replay, tail, op)));
  }
  return result;
}
static Theorem replay_formula_boolean_head_walk(Replay *replay, Symbol s,WalkMemo *memo) {
  uint64_t found=replay_walk_entry(replay, memo,s)->value;
  if(found)return found;
  /* Keep negation in the Boolean skeleton. Dualizing ~All here would make
   * A=>B and ~A|B expose different atom vocabularies when A is quantified. */
  Theorem result = replay_formula_expose(replay, s);
  ThmBody h;
  if(replay_defined_head(replay, get_thm(result)->f,&h) && h.f==quantifiers.Exists) {
    /* Use one atom vocabulary for exists(P) and not(all(not(P))).
     * Retaining their different binder kinds would pair unequal atoms. */
    Symbol all=quant_all(unary(boolean.Not,h.x));
    Theorem dual=replay_negative_universal(all);
    Theorem double_not=proof_equation_symm(proof_instantiate(boolean.involution,h.x,Y));
    dual=proof_trans(dual,proof_diagonal_congruence(quantifiers.Exists,double_not));
    result=proof_trans(result,proof_symm(dual));
  }
  if (replay_defined_head(replay, get_thm(result)->f, &h) && replay_connective(h.f)) {
    Theorem a = replay_formula_boolean_head_walk(replay, h.x,memo);
    Theorem b = h.x == h.y ? a : replay_formula_boolean_head_walk(replay, h.y,memo);
    result = proof_trans(result, proof_congruence(h.f, a, b));
  }
  replay_walk_entry(replay, memo,s)->value=result;return result;
}
static Theorem replay_formula_boolean_head(Replay *replay, Symbol s) {
  WalkMemo memo={0};Theorem result=replay_formula_boolean_head_walk(replay, s,&memo);
  free(memo.entries);return result;
}
static Theorem replay_formula_replace_atoms(Replay *replay, Symbol s, WalkMemo *replacements) {
  WalkEntry *entry = replay_walk_entry(replay, replacements, s);
  if (entry->value) return entry->value;
  ThmBody h;
  if (!replay_defined_head(replay, s, &h) || !replay_connective(h.f)) return proof_refl(s);
  Theorem a = replay_formula_replace_atoms(replay, h.x, replacements);
  Theorem b = h.x == h.y ? a : replay_formula_replace_atoms(replay, h.y, replacements);
  Theorem result = proof_congruence(h.f, a, b);
  replay_walk_entry(replay, replacements, s)->value = result;
  return result;
}
/* Boolean preprocessing may expand XOR/iff around quantified atoms. Match
 * the distinct atoms in their preserved source order, prove each match, then
 * prove the Boolean equivalence. No association or connective shape is trusted. */
static Theorem replay_formula_boolean_equal(Replay *replay, Symbol a, Symbol b) {
  Theorem left = replay_formula_boolean_head(replay, a), right = replay_formula_boolean_head(replay, b);
  Symbol x = get_thm(left)->f, y = get_thm(right)->f;
  Symbol *as = NULL, *bs = NULL;
  size_t an = 0, bn = 0, ac = 0, bc = 0;
  WalkMemo am = {0}, bm = {0}, replacements = {0};
  replay_atoms(replay, x, &as, &an, &ac, &am, false);
  replay_atoms(replay, y, &bs, &bn, &bc, &bm, false);
  Symbol *combined = replay_allocate(replay, an + bn, sizeof(*combined));
  memcpy(combined, as, an * sizeof(*combined));
  memcpy(combined + an, bs, bn * sizeof(*combined));
  Theorem direct = 0;
  BooleanStatus status = boolean_equal(x, y, an + bn, combined, replay->boolean_budget, &direct);
  free(combined);
  if (status == BOOLEAN_PROVED) {
    free(as); free(bs); free(am.entries); free(bm.entries);
    return proof_trans(left, proof_trans(direct, proof_symm(right)));
  }
  if (an != bn) {
    free(as); free(bs); free(am.entries); free(bm.entries);
    return 0;
  }
  for (size_t i = 0; i < an; ++i)
    replay_walk_entry(replay, &replacements, as[i])->value = replay_formula_equal(replay, as[i], bs[i]);
  Theorem aligned = replay_formula_replace_atoms(replay, x, &replacements);
  Theorem middle = boolean_equation(get_thm(aligned)->f, y, bn, bs);
  free(as); free(bs); free(am.entries); free(bm.entries); free(replacements.entries);
  return proof_trans(left, proof_trans(aligned, proof_trans(middle, proof_symm(right))));
}
Theorem replay_formula_equal_callback(Replay *replay, Symbol a,Symbol b,void *unused) {
  (void)unused;return replay_formula_equal(replay, a,b);
}
/* Expose one associative region without choosing a spine. Shared subtrees
 * are visited once; quantified bodies remain opaque until leaf comparison. */
Theorem replay_formula_region(Replay *replay, Symbol s,Symbol op,WalkMemo *memo) {
  uint64_t found=replay_walk_entry(replay, memo,s)->value;
  if(found)return found;
  Theorem result=replay_formula_head(replay, s);ThmBody h;
  if(replay_defined_head(replay, get_thm(result)->f,&h) && h.f==op) {
    Theorem a=replay_formula_region(replay, h.x,op,memo),b=replay_formula_region(replay, h.y,op,memo);
    result=proof_trans(result,proof_congruence(op,a,b));
  }
  replay_walk_entry(replay, memo,s)->value=result;
  return result;
}
Theorem replay_formula_equal(Replay *replay, Symbol a, Symbol b) {
  proof_profile_enter("formula_equal");
  Theorem result=replay_formula_equal_body(replay, a,b);
  proof_profile_leave();
  return result;
}
static Theorem replay_formula_equal_body(Replay *replay, Symbol a, Symbol b) {
  if(a==b)return proof_refl(a);
  ProofCacheKey key={PROOF_CACHE_EQUAL,a,b,0};
  uint64_t start=proof_cache_stats().requests;
  Theorem result=proof_cache_get(key);
  if(result)return result;
  result=replay_formula_equal_uncached(replay, a,b);
  proof_cache_put(key,result,start);
  return result;
}
static Theorem replay_formula_equal_uncached(Replay *replay, Symbol a,Symbol b) {
  if (a == b)
    return proof_refl(a);
  if (replay->use_split_model && replay->split_count) {
    Symbol *as=NULL;size_t n=0,cap=0;WalkMemo seen={0};Theorem result=0;
    replay_atoms(replay, a,&as,&n,&cap,&seen,true);replay_atoms(replay, b,&as,&n,&cap,&seen,true);
    BooleanStatus status =
        replay_contains_split_atom(replay, as, n)
            ? boolean_equal(a, b, n, as, BOOLEAN_DEFAULT_BUDGET, &result)
            : BOOLEAN_UNSUPPORTED;
    free(as);free(seen.entries);if(status==BOOLEAN_PROVED)return result;
  }
  if(replay->model_substitution) {
    Theorem x=replay_normalize(replay, a),y=replay_normalize(replay, b);
    if(get_thm(x)->f!=a || get_thm(y)->f!=b)
      return proof_trans(x,proof_trans(replay_formula_equal(replay, get_thm(x)->f,get_thm(y)->f),proof_symm(y)));
  }
  /* Expose structure before searching. Probing a quantified connective tail
   * here would repeat the same failed search at every recursive suffix. */
  Theorem left = replay_formula_head(replay, a), right = replay_formula_head(replay, b);
  Symbol x = get_thm(left)->f, y = get_thm(right)->f;
  ThmBody hx, hy;
  Theorem middle;
  bool heads = replay_defined_head(replay, x, &hx) && replay_defined_head(replay, y, &hy);
  if (heads && hx.f == hy.f && (hx.f == boolean.And || hx.f == boolean.Or) &&
      (replay_quantified_part(replay, x) || replay_quantified_part(replay, y))) {
    WalkMemo region={0};
    Theorem first=replay_formula_region(replay, x,hx.f,&region),second=replay_formula_region(replay, y,hy.f,&region);
    free(region.entries);
    middle=boolean_associative_equal_with(get_thm(first)->f,get_thm(second)->f,
                                         BOOLEAN_DEFAULT_BUDGET,replay_callback_formula_equal_callback,NULL);
    if(middle)
      return proof_trans(left,proof_trans(first,proof_trans(middle,
             proof_trans(proof_symm(second),proof_symm(right)))));
    left = proof_trans(left, replay_formula_associate(replay, x, hx.f));
    right = proof_trans(right, replay_formula_associate(replay, y, hy.f));
    x = get_thm(left)->f; y = get_thm(right)->f;
    heads = replay_defined_head(replay, x, &hx) && replay_defined_head(replay, y, &hy);
  }
  if (heads && hx.f == hy.f &&
      (hx.f == quantifiers.All || hx.f == quantifiers.Exists)) {
    middle = fol_equal_quantified(x,y,replay_callback_formula_equal_callback,NULL);
  } else if (heads && hx.f == boolean.Not && hy.f == boolean.Not) {
    middle = proof_diagonal_congruence(boolean.Not, replay_formula_equal(replay, hx.x, hy.x));
  } else if (heads && hx.f == hy.f && replay_connective(hx.f) &&
             (replay_quantified_part(replay, x) || replay_quantified_part(replay, y))) {
    Theorem first = replay_formula_equal(replay, hx.x, hy.x),
            second = hx.x == hx.y && hy.x == hy.y ? first
                                                  : replay_formula_equal(replay, hx.y, hy.y);
    middle = proof_congruence(hx.f, first, second);
  } else {
    /* Structural quantified alignment is cheaper than a speculative search
     * through arbitrary environments. Retain the larger budget for remaining
     * comparisons after the inexpensive association check. */
    middle=boolean_associative_equal(x,y,BOOLEAN_DEFAULT_BUDGET);
    if(!middle) {
      FolMatchOptions options={.work_limit=replay->match_budget};
      middle=fol_match_with(x,y,&options);
      if(!middle)middle=replay_equal(replay, x,y);
    }
  }
  return proof_trans(proof_trans(left, middle), proof_symm(right));
}
/* The signed backend keeps hypotheses as kernel equations M=filter(M,A).
 */
bool replay_negative_fact(Theorem t) {
  return get_thm(t)->f == signed_filter(true);
}
void replay_literal_parts(Replay *replay, Symbol s, Symbol *atom, bool *negative) {
  ThmBody h;
  *negative = replay_defined_head(replay, s, &h) && h.f == boolean.Not;
  *atom = *negative ? h.x : s;
}
Symbol replay_fact_claim(Theorem t) {
  ThmBody h = *get_thm(t);
  return replay_negative_fact(t) ? replay_neg(h.y) : h.y;
}
Theorem replay_encode_meet(Replay *replay, Theorem t) {
  Symbol atom;
  bool negative;
  replay_literal_parts(replay, get_thm(t)->y, &atom, &negative);
  return negative ? signed_negative_unit(t, proof_app(boolean.Not, atom, atom))
                  : t;
}
Theorem replay_positive_meet(Theorem t) {
  if (!replay_negative_fact(t))
    return t;
  ThmBody h = *get_thm(t);
  Theorem unfold = proof_expand(signed_filter(true), h.x, h.y);
  Theorem r = proof_trans(proof_equation(t), unfold);
  return proof_as_application(r, boolean.And, h.x, unary(boolean.Not, h.y));
}
/* Eliminate a prepared assumption mask with a checked signed fact. The
 * identity substitution touches only the mask's definition, never its model
 * or literal bodies (which can contain an entire AVATAR conflict). */
Theorem replay_consume_assumption(Replay *replay, Theorem law,Theorem fact) {
  ThmBody l=*get_thm(law),f=*get_thm(fact);
  replay_require(replay, l.out==l.x,"assumption rule guard");
  Theorem definition=theory_node(l.x).definition;
  replay_require(replay, definition!=0,"assumption mask definition");
  Theorem eq=theory_scratch_reserve(1),result=theory_scratch_reserve(1);
  replay_require(replay, rule_substitute2(definition,proof_refl(f.x),proof_refl(f.y),fact,eq),
          "assumption matches prepared mask");
  replay_require(replay, rule_substitute1(law,eq,proof_refl(l.y),eq,result),"consume prepared assumption");
  return result;
}
Theorem replay_expose_formula(Replay *replay, Theorem t) {
  ThmBody h;
  Symbol claim = get_thm(t)->y;
  if (!replay_defined_head(replay, claim, &h) || !replay_abbreviation_operator(replay, h.f) ||
      replay_operator_decl(replay, h.f))
    return t;
  Theorem unfolded = replay_formula_head(replay, claim);
  if (replay_negative_fact(t))
    unfolded = proof_diagonal_congruence(boolean.Not, unfolded);
  return replay_encode_meet(replay, meet_rewrite(replay_positive_meet(t), unfolded));
}
Theorem replay_change(Replay *replay, Theorem t, Symbol f) {
  proof_profile_enter("change");
  Theorem result=replay_change_body(replay, t,f);
  proof_profile_leave();
  return result;
}
static Theorem replay_change_body(Replay *replay, Theorem t, Symbol f) {
  Symbol atom;
  bool negative;
  replay_literal_parts(replay, f, &atom, &negative);
  if (negative == replay_negative_fact(t))
    return proof_rewrite_arguments(t, proof_refl(get_thm(t)->x),
                                   replay_formula_equal(replay, get_thm(t)->y, atom));
  t = replay_positive_meet(t);
  return replay_encode_meet(replay, meet_rewrite(t, replay_formula_equal(replay, get_thm(t)->y, f)));
}
