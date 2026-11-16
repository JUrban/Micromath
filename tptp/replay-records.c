#include "replay-internal.h"
typedef struct { IrNode *source;unsigned action; } ExistsPath;

static Theorem replay_define_skolem(Replay *replay, IrNode *j, IrNode *conclusion);
static void replay_define_abbreviation(Replay *replay, IrNode *j);
static void replay_prepare_model_boundary(Replay *replay);
static Theorem replay_equality_iff(Symbol a,Symbol b,Symbol unused);
static Theorem replay_split_definition_fact(Replay *replay, Symbol value);
static void replay_define_split(Replay *replay, IrNode *j);
static Theorem replay_abbreviation_fact(Replay *replay, Symbol value, bool is_clause);
static Symbol replay_clause_guard(Replay *replay, Step *s, IrNode *literals, Symbol full);
static Theorem replay_formula_definition_compare(Replay *replay, Symbol a,Symbol b,void *data,bool heads_only);
static bool replay_exists_path(Replay *replay, IrNode *source,QuantBlock *target,size_t at,ExistsPath *path,
                        size_t depth,size_t *length,size_t *budget);
static Theorem replay_existential_consequence(Replay *replay, Theorem known,IrNode *source,IrNode *target,Symbol value);
static Theorem replay_formula_consequence(Replay *replay, Symbol value,IrNode *syntax);

void replay_signature(Replay *replay, IrNode *n) {
  replay_require(replay, ir_is(n, "signature", 4) && n->args[0]->n == 0 &&
              !strcmp(n->args[1]->name, "[]") && !n->args[1]->n &&
              !strcmp(n->args[2]->name, "[]"),
          "untyped signature expected");
  bool pred = ir_is(n->args[3], "$o", 0);
  replay_require(replay, pred || ir_is(n->args[3], "$i", 0), "unsupported result sort");
  for (size_t i = 0; i < n->args[2]->n; ++i)
    replay_require(replay, ir_is(n->args[2]->args[i], "$i", 0), "unsupported argument sort");
  for (size_t i = 0; i < replay->decl_count; ++i)
    replay_require(replay, strcmp(replay->decls[i].name, n->args[0]->name) != 0,
            "duplicate signature symbol");
  char prefix[100];
  const char *family=pred?"predicate":"function";
  snprintf(prefix, sizeof(prefix), "tptp.projected.%s.%zu.",
           family, n->args[2]->n);
  char *k = replay_key(replay, prefix, n->args[0]->name);
  Symbol op = 0;
  bool existing = theorem_metadata_symbol_id(&replay->metadata, k, &op);
  free(k);
  if(!existing && !pred && !n->args[2]->n) {
    k=replay_key(replay, "tptp.projected.object.0.",n->args[0]->name);
    existing=theorem_metadata_symbol_id(&replay->metadata,k,&op);free(k);
    if(existing)family="object";
  }
  replay->decls = realloc(replay->decls, (replay->decl_count + 1) * sizeof(*replay->decls));
  replay_require(replay, replay->decls != NULL, "signature allocation");
  Decl *d = replay->decls + replay->decl_count++;
  *d = (Decl){.name = n->args[0]->name,
              .arity = n->args[2]->n,
              .predicate = pred,
              .op = op,
              .skolem = !existing};
  if (!existing) {
    /* Isinglass can mention fresh symbols in tautological or unused proof
     * branches without ever defining them. Choose an interpretation; do not
     * invent a witness law or bypass a later definition's freshness check. */
    if(!replay->introduced_symbols[n->args[0]->id]) {
      d->op=pred?boolean.False:term(replay->toU,boolean.False,Y);
      d->abbreviation=true;d->skolem=false;
      replay_index_decl(replay, d);
      d->layout=replay_allocate(replay, d->arity,sizeof(*d->layout));
      for(size_t i=0;i<d->arity;++i)d->layout[i]=UINT64_MAX;
      ++replay->abbreviation_count;
      if(!theory_node(d->op).constant)
        fol_fold_model_begin(replay->folds+replay->fold_count++,d->op,true);
    }
    return;
  }
  replay_index_decl(replay, d);
  proof_recipes_add_constructor(op);
  if (d->arity) {
    snprintf(prefix, sizeof(prefix), "tptp.proof.projected_input/%s.%zu.",
             pred ? "predicate" : "function", d->arity);
    k = replay_key(replay, prefix, d->name);
    d->input = replay_lemma(replay, k);
    free(k);
  }
  if (!pred) {
    snprintf(prefix, sizeof(prefix),
             "tptp.proof.projected_output/%s.%zu.", family,d->arity);
    k = replay_key(replay, prefix, d->name);
    d->output = replay_lemma(replay, k);
    free(k);
  }
}
void replay_clear_skolem_tuple(Replay *replay) {
  if(replay->skolem_tuple.body)theory_release(replay->skolem_tuple.body);
  free(replay->skolem_tuple.values);memset(&replay->skolem_tuple,0,sizeof(replay->skolem_tuple));
}
static Theorem replay_define_skolem(Replay *replay, IrNode *j, IrNode *conclusion) {
  replay_require(replay, ir_is(j, "skolem_def", 3) && j->args[0]->n == 0 &&
              !strcmp(j->args[1]->name, "[]"),
          "Skolem parameter list required");
  Decl *d = NULL;
  for (size_t i = 0; i < replay->decl_count; ++i)
    if (!strcmp(replay->decls[i].name, j->args[0]->name))
      d = replay->decls + i;
  replay_require(replay, d && d->skolem && !d->op && d->arity == j->args[1]->n &&
              !d->predicate,
          "fresh Skolem function required");
  IrNode *delta = j->args[2];
  bool negative = ir_is(delta, "~", 1);
  IrNode *quantified = negative ? delta->args[0] : delta;
  replay_require(replay, ir_is(quantified, negative ? "!" : "?", 2),
          "existential or negative-universal Skolem premise");
  QuantBlock block = replay_quant_block(replay, quantified);
  Binding *saved = replay->bindings, *params = replay_bind_variables(replay, j->args[1]);
  Symbol q = replay_formula(replay, delta), base = replay_formula(replay, quantified),
         body = fol_body(base, !negative), w = fol_witness(base, !negative);
  bool shared=!negative && !d->arity && replay->skolem_tuple.body &&
    replay->skolem_tuple.residual==q && replay->skolem_tuple.count-replay->skolem_tuple.used==block.count;
  if(shared)++replay->skolem_tuple_reuses;
  if(!shared) {
    replay_clear_skolem_tuple(replay);
    if(!negative && !d->arity && block.count>1 && replay->step_count) {
      Step *prior=replay->steps+replay->step_count-1;
      if(prior->formula && !prior->guard && prior->fact && get_thm(prior->fact)->x==replay->C && replay_fact_claim(prior->fact)==q) {
        Theorem law=proof_trans(quant_exists_witness(body),fol_evaluate(w,body));
        replay->skolem_tuple.body=theory_retain(meet_rewrite(replay_positive_meet(prior->fact),law));
        replay->skolem_tuple.values=replay_allocate(replay, block.count,sizeof(*replay->skolem_tuple.values));
        replay_selectors(w,replay->skolem_tuple.values,block.count);replay->skolem_tuple.count=block.count;
        shared=true;++replay->skolem_tuple_starts;
      }
    }
  }
  Symbol value;
  if(shared)value=replay->skolem_tuple.values[replay->skolem_tuple.used];
  else {
    Symbol *values = replay_allocate(replay, block.count, sizeof(*values));
    replay_selectors(w, values, block.count);value=values[0];free(values);
  }
  value=term(replay->toU,value,Y);
  if (!d->arity)
    value = get_thm(proof_template_substitute(value, X, X))->out;
  d->op = definition_fresh(replay->definitions, X, value, value);
  replay_index_decl(replay, d);
  if(!d->arity)fol_prove_unary(d->op);
  if (replay->use_split_model && replay->model_boundary_prepared)
    extra_model_operator(replay->extra_model,d->op,replay_baseline_data(),d->arity==0);
  proof_recipes_add_constructor(d->op);
  fol_fold_model_begin(replay->folds + replay->fold_count++, d->op, d->arity != 0);
  Binding *bound = replay_allocate(replay, d->arity, sizeof(*bound));
  if (d->arity) {
    replay_require(replay, ir_is(conclusion, "!", 2) && conclusion->args[0]->n == d->arity,
            "Skolem universal parameters");
    Symbol *values = replay_allocate(replay, d->arity, sizeof(*values));
    replay_selectors(X, values, d->arity);
    for (size_t i = 0; i < d->arity; ++i) {
      IrNode *b = conclusion->args[0]->args[i];
      replay_require(replay, ir_is(b, ":", 2) && ir_is(b->args[0], "$BOUND", 1) &&
                  ir_is(b->args[1], "$i", 0),
              "Skolem bound parameter sort");
      for (size_t j = 0; j < i; ++j)
        replay_require(replay, bound[j].name != b->args[0],
                "duplicate Skolem parameter binder");
      bound[i] = (Binding){.name = b->args[0],
                           .value = values[i],
                           .object = true,
                           .next = replay->bindings};
      replay_binding_push(replay, bound + i);
    }
    free(values);
    conclusion = conclusion->args[1];
  }
  Symbol wanted = replay_formula(replay, conclusion);
  ThmBody h;
  replay_require(replay, replay_defined_head(replay, wanted, &h) && h.f == boolean.Impl,
          "Skolem conclusion implication");
  if(shared) {
    if(q!=h.x)(void)replay_formula_equal(replay, q,h.x);
    ++replay->skolem_tuple.used;
    size_t remaining=replay->skolem_tuple.count-replay->skolem_tuple.used;
    Theorem known=replay->skolem_tuple.body;
    if(remaining) {
      Symbol witness=replay_tuple(replay->skolem_tuple.values+replay->skolem_tuple.used,remaining);
      Symbol at=get_thm(fol_evaluate(witness,fol_body(h.y,true)))->f;
      known=meet_rewrite(known,replay_formula_equal(replay, get_thm(known)->y,at));
      known=theory_retain(known);theory_release(replay->skolem_tuple.body);replay->skolem_tuple.body=known;
      known=meet_exists_intro(h.y,witness,known);
    }
    else known=meet_rewrite(known,replay_formula_equal(replay, get_thm(known)->y,h.y));
    Theorem result=meet_curry(replay->C,h.x,meet_chain(meet_projection(replay->C,h.x,false),known));
    replay->skolem_tuple.residual=h.y;
    if(!remaining)replay_clear_skolem_tuple(replay);
    free(block.binders);replay_binding_restore(replay, saved);free(params);free(bound);
    return replay_encode_meet(replay, result);
  }
  Theorem bridge =
      negative ? quant_all_counterexample(body) : quant_exists_witness(body);
  bridge = proof_trans(bridge, fol_evaluate(w, body));
  if (negative)
    bridge = proof_diagonal_congruence(boolean.Not, bridge);
  bridge = proof_trans(replay_formula_equal(replay, q, get_thm(bridge)->out), bridge);
  Theorem known = proof_as_application(proof_symm(bool_and_idempotent(q)),
                                       boolean.And, q, q);
  known = replay_encode_meet(replay, meet_rewrite(known, bridge));
  known = replay_residual_witness(replay, known, &block, w, h.y);
  known = replay_positive_meet(known);
  Theorem truth = bool_implies_intro(q, h.y, proof_symm(proof_equation(known)));
  truth =
      proof_rewrite_arguments(truth, replay_formula_equal(replay, q, h.x), proof_refl(h.y));
  Theorem result = replay_from_truth(replay, replay->C, proof_equation(truth));
  free(block.binders);
  replay_binding_restore(replay, saved);
  free(params);
  free(bound);
  return result;
}
/* Definition parameters need not use their head order as the internal
 * variable layout. Reuse a previous body, including its dummy slots, when
 * syntactic matching identifies such a layout. */
static void replay_define_abbreviation(Replay *replay, IrNode *j) {
  replay_require(replay, ir_is(j, "definition", 3) && j->args[0]->n == 0 &&
              !strcmp(j->args[1]->name, "[]"),
          "definition parameter list");
  Decl *d = NULL;
  for (size_t i = 0; i < replay->decl_count; ++i)
    if (!strcmp(replay->decls[i].name, j->args[0]->name))
      d = replay->decls + i;
  replay_require(replay, d && !d->op && !d->abbreviation && d->skolem &&
              d->arity == j->args[1]->n,
          "fresh defined symbol required");
  IrNode **ps = replay_allocate(replay, d->arity, sizeof(*ps));
  for (size_t i = 0; i < d->arity; ++i) {
    IrNode *b = j->args[1]->args[i];
    replay_require(replay, ir_is(b, ":", 2) && ir_is(b->args[0], "$VAR", 1) &&
                ir_is(b->args[1], "$i", 0),
            "definition individual parameter");
    ps[i] = b->args[0];
    for (size_t k = 0; k < i; ++k)
      replay_require(replay, ps[i] != ps[k], "duplicate definition parameter");
  }
  TermSupport support = term_support(replay->layouts, j->args[2]);
  for (size_t i = 0; i < support.count; ++i) {
    bool found = false;
    for (size_t k = 0; k < d->arity; ++k)
      if (ps[k] == support.variables[i])
        found = true;
    replay_require(replay, found, "free variable in definition body");
  }
  unsigned mode = d->predicate ? 2 : 1;
  bool reused = term_layout_find(replay->layouts, j->args[2], mode, ps, d->arity,
                                 &d->layout, &d->slots, &d->op, replay_selectors);
  /* Named object applications already return projected objects; their
   * compilation is identical in either object mode. */
  if (!reused && !d->predicate && !ir_is(j->args[2], "$VAR", 1))
    reused = term_layout_find(replay->layouts, j->args[2], 0, ps, d->arity, &d->layout,
                              &d->slots, &d->op, replay_selectors);
  if (!reused) {
    d->layout = replay_allocate(replay, d->arity, sizeof(*d->layout));
    d->slots = support.count;
    Symbol *positions = replay_allocate(replay, d->slots, sizeof(*positions));
    replay_selectors(X, positions, d->slots);
    size_t at = 0;
    for (size_t i = 0; i < d->arity; ++i) {
      bool used = false;
      for (size_t k = 0; k < support.count; ++k)
        if (ps[i] == support.variables[k])
          used = true;
      d->layout[i] = used ? positions[at++] : UINT64_MAX;
    }
    free(positions);
    Binding *saved = replay->bindings, *bs = replay_allocate(replay, d->arity, sizeof(*bs));
    size_t old_slots = replay->layout_slots;
    replay->layout_slots = d->slots;
    for (size_t i = 0; i < d->arity; ++i) {
      bs[i] = (Binding){.name = ps[i],
                        .value = d->layout[i] == UINT64_MAX ? X : d->layout[i],
                        .object = true,
                        .next = replay->bindings};
      replay_binding_push(replay, bs + i);
    }
    d->op = replay_compile(replay, j->args[2], mode);
    replay_binding_restore(replay, saved);
    replay->layout_slots = old_slots;
    free(bs);
  }
  d->abbreviation = true;
  d->skolem = false;
  replay_index_decl(replay, d);
  ++replay->abbreviation_count;
  bool folded = d->op <= Y || theory_node(d->op).constant;
  for (size_t i = 0; i < replay->fold_count; ++i)
    if (replay->folds[i].operation == d->op)
      folded = true;
  if (!folded)
    fol_fold_model_begin(replay->folds + replay->fold_count++, d->op, true);
  if (replay->show_costs) {
    fprintf(stderr,
            "  definition %s: %s, %zu layout slots, %zu live parameters\n",
            d->name, reused ? "reused node" : "compiled body", d->slots,
            support.count);
  }
  free(ps);
}
Symbol replay_baseline_data(void) {
  return model_update(boolean.True,Y);
}
static void replay_prepare_model_boundary(Replay *replay) {
  if(replay->model_boundary_prepared)return;
  replay->model_boundary_prepared=true;
  if(!replay->extra_model)replay->extra_model=extra_model_begin(replay->C,replay->model_data?replay->model_data:Y,replay_callback_expand_operator,fol_equal,replay_callback_operator_congruence);
  ThmBody h=*get_thm(theory_node(replay->C).definition);
  replay_require(replay, h.f==boolean.And,"parameterized model guard");
  Theorem base=logic_and_left(logic_assume(replay->C));
  extra_model_gate(replay->extra_model,base);
  extra_model_gate(replay->extra_model,bool_implications_conjoin(base,logic_from_truth(replay->C,proof_refl(boolean.True))));
  Theorem truth=logic_from_truth(replay->C,proof_symm(ite_true(boolean.True,boolean.False)));
  Theorem baseline=bool_implications_conjoin(base,truth);
  extra_model_gate(replay->extra_model,baseline);
  extra_model_canonical(replay->extra_model, replay_callback_canonical_model_at);
  Symbol data=replay_baseline_data();
  extra_model_operator(replay->extra_model,replay->toU,data,false);
  for(size_t i=0;i<replay->decl_count;++i)if(replay->decls[i].op && !replay->decls[i].abbreviation)
    extra_model_operator(replay->extra_model,replay->decls[i].op,data,replay->decls[i].arity==0);
}
/* Equality implies Boolean equivalence, without an iff congruence detour. */
static Theorem replay_equality_iff(Symbol a,Symbol b,Symbol unused) {
  (void)unused;
  Theorem forward=eq_implies(a,b);
  Theorem backward=bool_implication_transitive(eq_symmetry(a,b),eq_implies(b,a));
  Theorem both=bool_implications_conjoin(forward,backward);
  Symbol atoms[]={a,b};
  return logic_rewrite(both,boolean_equation(get_thm(both)->y,term(prover_iff(),a,b),2,atoms));
}
static Theorem replay_split_definition_fact(Replay *replay, Symbol value) {
  ThmBody h=*get_thm(theory_node(value).definition);
  replay_require(replay, h.f==prover_iff(),"split equivalence shape");
  replay_prepare_model_boundary(replay);
  Theorem eq=extra_model_compare(replay->extra_model,h.x,h.y);
  static const ProofRecipe law={.name="TPTP equality implies iff.v1",.arity=2,.derive=replay_equality_iff};
  return replay_encode_meet(replay, meet_from_implication(bool_implication_transitive(eq,proof_recipe_apply(&law,h.x,h.y,Y))));
}
/* Definitions only: no split assignment is asserted. Ground components
 * reuse their formula; non-ground components reuse its universal closure. */
static void replay_define_split(Replay *replay, IrNode *j) {
  if (!replay->split_guards) {
    replay->split_guards = split_guards_begin(replay->C, replay_lemma(replay, "tptp.proof.assumption_independent_X"));
    replay->base_guard = split_guard_intern(replay->split_guards, NULL, 0);
  }
  ++replay->split_count;
  replay_require(replay, j->args[0]->n == 0 && ir_is(j->args[1], "clause", 2),
          "split name and component clause required");
  Decl *d = NULL;
  for (size_t i = 0; i < replay->decl_count; ++i)
    if (!strcmp(replay->decls[i].name, j->args[0]->name))
      d = replay->decls + i;
  replay_require(replay, d && !d->op && !d->abbreviation && d->skolem && d->predicate &&
              !d->arity, "fresh nullary split predicate required");
  IrNode *c = j->args[1];
  replay_require(replay, !strcmp(c->args[1]->name, "[]"), "component literal list");
  Binding *saved = replay->bindings, *bs = replay_bind_variables(replay, c->args[0]);
  if (c->args[0]->n) {
    ++replay->context_depth;
    Symbol *values = replay_allocate(replay, c->args[0]->n, sizeof(*values));
    replay_selectors(context.Bvar0, values, c->args[0]->n);
    for (size_t i = 0; i < c->args[0]->n; ++i) {
      bs[i].value = values[i];
      bs[i].depth = replay->context_depth;
    }
    free(values);
  }
  Symbol value = replay_clause(replay, c->args[1]);
  if (c->args[0]->n) {
    --replay->context_depth;
    value = quant_all(value);
  }
  replay_binding_restore(replay, saved);
  free(bs);
  replay->layout_slots = 0;
  d->component_value=value;
  if (replay->use_split_model) {
    replay_prepare_model_boundary(replay);
    Symbol baseline=get_thm(model_substitution_term(model_baseline_substitution(),value))->out;
    /* The interpretation no longer tests C or the extra assumption slot.
     * Compare its two instances directly; no parameterized guard body is
     * needed just to transport a split component. */
    Theorem transport=extra_model_compare(replay->extra_model,baseline,value);
    d->component_bridge=theory_retain(meet_from_implication(transport));

    value=baseline;
  }
  d->op = value;
  d->abbreviation = true;
  d->skolem = false;
  d->component = c;
  replay_index_decl(replay, d);
  replay_walk_entry(replay, &replay->split_atoms, value)->value = 1;
  replay->split_index[j->args[0]->id] = (size_t)(d - replay->decls) + 1;
}
static Theorem replay_abbreviation_fact(Replay *replay, Symbol value, bool is_clause) {
  if (is_clause) {
    ThmBody h;
    replay_require(replay, replay_defined_head(replay, value, &h) && h.f == equality_axioms.Eq,
            "function definition must conclude an equality");
    Theorem e = replay_object_equal(replay, h.x, h.y);
    return replay_from_truth(replay, replay->C, proof_equation(eq_introduce(e)));
  }
  /* A predicate definition is a tautology after checked unfolding. Quantifier
   * introduction is handled using its actual counterexample. */
  ThmBody h;
  if (replay_defined_head(replay, value, &h) && h.f == quantifiers.All) {
    Symbol w = fol_witness(value, false);
    Theorem evaluated = fol_evaluate(w, h.x);
    Theorem body = replay_abbreviation_fact(replay, get_thm(evaluated)->f, false);
    return meet_all_intro(value, replay_positive_meet(body));
  }
  replay_require(replay, replay_defined_head(replay, value, &h) && h.f == prover_iff(),
          "predicate definition must conclude equivalence");
  Theorem same = replay_formula_equal(replay, h.x, h.y);
  Theorem congruence = proof_congruence(h.f, same, proof_refl(h.y));
  Symbol diagonal = get_thm(congruence)->f;
  Theorem truth = replay_equal(replay, boolean.True, diagonal);
  return replay_from_truth(replay, replay->C, proof_trans(truth, proof_symm(congruence)));
}
/* Factoring is restricted to mixed clauses. An all-split clause is SAT
 * information, including a conflict closing a first-order branch. */
static Symbol replay_clause_guard(Replay *replay, Step *s, IrNode *literals, Symbol full) {
  size_t n = literals->n, split = 0, plain = 0;
  Symbol *activation = replay_allocate(replay, n, sizeof(*activation)),
         *ordinary = replay_allocate(replay, n, sizeof(*ordinary));
  s->activation = replay_allocate(replay, n, sizeof(*s->activation));
  for (size_t i = 0; i < n; ++i) {
    IrNode *l = literals->args[i];
    IrNode *atom = ir_is(l, "~", 1) ? l->args[0] : l;
    s->activation[i] = SIZE_MAX;
    if (replay_split_reference(replay, atom)) activation[split++] = replay_neg(replay_formula(replay, l));
    else ordinary[plain++] = replay_formula(replay, l);
  }
  s->propositional = split == n;
  if (split && plain) {
    s->guard = split_guard_intern(replay->split_guards, activation, split);
    s->plain_count = plain;
    s->full_value = full;
    for (size_t i = 0; i < n; ++i) {
      IrNode *l = literals->args[i], *atom = ir_is(l, "~", 1) ? l->args[0] : l;
      if (!replay_split_reference(replay, atom)) continue;
      Symbol value = replay_neg(replay_formula(replay, l));
      size_t lo = 0, hi = split_guard_size(s->guard);
      while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (split_guard_literal(s->guard, mid) < value) lo = mid + 1;
        else hi = mid;
      }
      size_t k = lo;
      replay_require(replay, k < split_guard_size(s->guard) && split_guard_literal(s->guard, k) == value,
              "interned split dependency");
      s->activation[i] = k;
    }
    ++replay->mixed_count;
    full = replay_disjunction(ordinary, plain);
  } else { free(s->activation); s->activation = NULL; }
  free(activation); free(ordinary);
  return full;
}
static Theorem replay_formula_definition_compare(Replay *replay, Symbol a,Symbol b,void *data,bool heads_only) {
  unsigned *budget=data;if(!*budget)return 0;--*budget;
  ScratchMark mark=theory_scratch_mark();
  if(a==b)return proof_refl(a);
  /* Compare the exposed heads before transporting their bodies. Eagerly
   * normalizing a nested formula here revisits every quantified suffix at
   * each recursive comparison, expanding aliases and context substitutions
   * that may already agree. Object leaves still use object_compare's checked
   * normalization; quantified bodies use their extensional equality law. */
  Theorem (*compare)(Symbol,Symbol,void *)=heads_only?
      replay_callback_formula_definition_equal_heads:replay_callback_formula_definition_equal;
  Theorem left=heads_only?proof_refl(a):replay_normalize(replay, a);
  Theorem right=heads_only?proof_refl(b):replay_normalize(replay, b),middle=0;
  left=proof_trans(left,replay_formula_head(replay, get_thm(left)->f));
  right=proof_trans(right,replay_formula_head(replay, get_thm(right)->f));
  Symbol x=get_thm(left)->f,y=get_thm(right)->f;ThmBody hx,hy;
  bool heads=replay_defined_head(replay, x,&hx) && replay_defined_head(replay, y,&hy);
  if(x==y)middle=proof_refl(x);
  else if(heads && hx.f==equality_axioms.Eq && hy.f==hx.f) {
    for(unsigned flip=0;!middle && flip<2;++flip) {
      ScratchMark attempt=theory_scratch_mark();
      Theorem a=replay_object_compare(replay, hx.x,flip?hy.y:hy.x,true);
      Theorem b=a?replay_object_compare(replay, hx.y,flip?hy.x:hy.y,true):0;
      if(b) {
        middle=proof_congruence(hx.f,a,b);
        if(flip)middle=proof_trans(middle,eq_symmetric_values(hy.y,hy.x));
      } else theory_scratch_reset(attempt);
    }
  }
  else if(heads && hx.f==hy.f && replay_operator_decl(replay, hx.f)) {
    Theorem first=replay_object_compare(replay, hx.x,hy.x,true);
    Theorem second=first?(hx.x==hx.y && hy.x==hy.y?first:replay_object_compare(replay, hx.y,hy.y,true)):0;
    if(second)middle=proof_congruence(hx.f,first,second);
  }
  else if(heads && hx.f==hy.f && (hx.f==boolean.And || hx.f==boolean.Or)) {
    WalkMemo region={0};
    Theorem first=replay_formula_region(replay, x,hx.f,&region),second=replay_formula_region(replay, y,hy.f,&region);
    free(region.entries);
    Theorem aligned=boolean_associative_equal_with(get_thm(first)->f,get_thm(second)->f,
                        BOOLEAN_DEFAULT_BUDGET,compare,data);
    if(aligned)middle=proof_trans(first,proof_trans(aligned,proof_symm(second)));
  }
  else if(heads && hx.f==hy.f && (hx.f==quantifiers.All || hx.f==quantifiers.Exists)) {
    Theorem bodies=compare(hx.x,hy.x,data);
    if(bodies)middle=proof_diagonal_congruence(hx.f,bodies);
    else middle=fol_equal_quantified(x,y,compare,data);
  } else if(heads && hx.f==hy.f && replay_connective(hx.f)) {
    Theorem first=compare(hx.x,hy.x,data);
    Theorem second=first?(hx.x==hx.y && hy.x==hy.y?first:compare(hx.y,hy.y,data)):0;
    if(first && second)middle=proof_congruence(hx.f,first,second);
  } else {
    FolMatchOptions options={.work_limit=16384};
    middle=fol_match_with(x,y,&options);
  }
  if(!middle){theory_scratch_reset(mark);return 0;}
  return theory_scratch_return(mark,proof_trans(left,proof_trans(middle,proof_symm(right))));
}
Theorem replay_formula_definition_equal(Replay *replay, Symbol a,Symbol b,void *data) {
  return replay_formula_definition_compare(replay, a,b,data,false);
}
Theorem replay_formula_definition_equal_heads(Replay *replay, Symbol a,Symbol b,void *data) {
  return replay_formula_definition_compare(replay, a,b,data,true);
}
/* Plan a projection/flattening of existential blocks without generating a
 * proof. Binder names must match exactly; other alpha conversions use the
 * ordinary interpreter. Consume each tuple block as a whole. */
static bool replay_exists_path(Replay *replay, IrNode *source,QuantBlock *target,size_t at,ExistsPath *path,
                        size_t depth,size_t *length,size_t *budget) {
  if(!*budget || depth>=replay->proof_depth_limit)return false;
  --*budget;
  if(source==target->body && at==target->count){*length=depth;return true;}
  path[depth].source=source;
  if(ir_is(source,"?",2)) {
    QuantBlock q=replay_quant_block(replay, source);bool same=q.count<=target->count-at;
    for(size_t i=0;same && i<q.count;++i)same=q.binders[i]==target->binders[at+i];
    path[depth].action=1;
    bool found=same && replay_exists_path(replay, q.body,target,at+q.count,path,depth+1,length,budget);
    free(q.binders);return found;
  }
  if(ir_is(source,"&",2))for(unsigned i=0;i<2;++i) {
    path[depth].action=2+i;
    if(replay_exists_path(replay, source->args[i],target,at,path,depth+1,length,budget))return true;
  }
  return false;
}
static Theorem replay_existential_consequence(Replay *replay, Theorem known,IrNode *source,IrNode *target,Symbol value) {
  if(!ir_is(source,"?",2) || !ir_is(target,"?",2))return 0;
  QuantBlock q=replay_quant_block(replay, target);
  ExistsPath *path=replay_allocate(replay, replay->proof_depth_limit,sizeof(*path));size_t length=0,budget=16384;
  if(!replay_exists_path(replay, source,&q,0,path,0,&length,&budget)) {free(path);free(q.binders);return 0;}
  Binding *saved=replay->bindings,*bound=replay_allocate(replay, q.count,sizeof(*bound));
  Symbol *values=replay_allocate(replay, q.count,sizeof(*values));size_t count=0;
  known=replay_positive_meet(known);
  for(size_t i=0;i<length;++i) {
    if(path[i].action==1) {
      QuantBlock block=replay_quant_block(replay, path[i].source);
      Symbol quantified=replay_formula(replay, path[i].source);
      known=meet_rewrite(known,replay_formula_equal(replay, get_thm(known)->y,quantified));
      Symbol body=fol_body(quantified,true),w=fol_witness(quantified,true);
      Theorem law=proof_trans(quant_exists_witness(body),fol_evaluate(w,body));
      known=meet_rewrite(known,law);
      replay_selectors(w,values+count,block.count);
      for(size_t k=0;k<block.count;++k) {
        bound[count]=(Binding){.name=block.binders[k]->args[0],.value=values[count],.object=true,.next=replay->bindings};
        replay_binding_push(replay, bound+count);++count;
      }
      free(block.binders);
    } else {
      ThmBody h;replay_require(replay, replay_defined_head(replay, get_thm(known)->y,&h) && h.f==boolean.And,"existential path conjunction");
      known=meet_chain(known,meet_projection(h.x,h.y,path[i].action==3));
    }
  }
  known=meet_exists_intro(value,replay_tuple(values,count),known);
  replay_binding_restore(replay, saved);free(bound);free(values);free(path);free(q.binders);
  return replay_encode_meet(replay, known);
}
static Theorem replay_formula_consequence(Replay *replay, Symbol value,IrNode *syntax) {
  Dependencies *d=replay->dependencies+replay->current_record;
  if(d->count!=1)return 0;
  size_t k=replay->step_index[d->ids[0]];
  if(k==SIZE_MAX || !replay->steps[k].formula || !replay->steps[k].fact || replay->steps[k].guard)return 0;
  Theorem known=replay->steps[k].fact;
  if(get_thm(known)->x!=replay->C)return 0;
  uint64_t start=record_proof_input_steps();
  Theorem result=replay_existential_consequence(replay, known,replay->steps[k].formula,syntax,value);
  if(result) {
    replay->structural_formula_steps+=record_proof_input_steps()-start;++replay->structural_formula_records;return result;
  }
  Theorem order=tptp_formula_order(replay_fact_claim(known),value,replay_callback_defined_head,16384,replay->proof_depth_limit);
  if(!order) {
    ThmBody a,b;
    if(replay->abbreviation_count && replay_defined_head(replay, replay_fact_claim(known),&a) && replay_defined_head(replay, value,&b) &&
       a.f==b.f && (a.f==quantifiers.All || a.f==quantifiers.Exists)) {
      unsigned budget=16384;
      /* Optional replay shortcut: decline to the supplied IR derivation when
       * head alignment is insufficient. Input-label selection and object
       * comparison still need full model normalization to decide equality. */
      Theorem same=replay_formula_definition_equal_heads(replay, replay_fact_claim(known),value,&budget);
      if(same) {
        result=replay_encode_meet(replay, meet_rewrite(replay_positive_meet(known),same));
        replay->structural_formula_steps+=record_proof_input_steps()-start;++replay->structural_formula_records;return result;
      }
    }
    replay->structural_formula_attempt_steps+=record_proof_input_steps()-start;return 0;
  }
  result=replay_encode_meet(replay, meet_chain(replay_positive_meet(known),order));
  replay->structural_formula_steps+=record_proof_input_steps()-start;++replay->structural_formula_records;
  return result;
}
void replay_prove_step(Replay *replay, IrNode *n) {
  replay_require(replay, ir_is(n, "ir_step", 3) && n->args[0]->n == 0, "step record expected");
  replay->current_step = n->args[0]->name;
  const char *profile_step=getenv("MICROMATH_PROFILE_STEP");
  bool profile_this=profile_step && !strcmp(profile_step,replay->current_step);
  if(profile_this) {
    proof_profile_begin();
    const char *sample=getenv("MICROMATH_PROFILE_SAMPLE");
    if(sample) proof_profile_sample(strtoull(sample,NULL,10));
  }
  replay_require(replay, replay->step_index[n->args[0]->id] == SIZE_MAX, "duplicate step name");
  uint64_t start = record_proof_input_steps();
  IrNode *c = n->args[1], *j = n->args[2];
  bool is_clause = ir_is(c, "clause", 2);
  replay_require(replay, is_clause || ir_is(c, "formula", 1),
          "clause or formula conclusion expected");
  if (is_clause)
    replay_require(replay, !strcmp(c->args[1]->name, "[]"), "clause literal list expected");
  ScratchMark mark = theory_scratch_mark();
  replay->layout_slots = 0;
  if(replay->sharing_budget)proof_share_begin_bounded(replay->sharing_budget);
  bool abbreviation_definition = ir_is(j, "definition", 3);
  bool split_definition = ir_is(j, "split_def", 2);
  if (split_definition) {
    replay_require(replay, !is_clause, "split equivalence conclusion required");
    replay_define_split(replay, j);
  }
  if (abbreviation_definition)
    replay_define_abbreviation(replay, j);
  Binding *bs = is_clause ? replay_bind_variables(replay, c->args[0]) : NULL;
  Theorem t = 0;
  if (ir_is(j, "skolem_def", 3)) {
    replay_require(replay, !is_clause, "Skolem formula conclusion");
    t = replay_define_skolem(replay, j, c->args[0]);
  }
  Binding *definition_bound = NULL;
  IrNode *statement = is_clause ? NULL : c->args[0];
  if (abbreviation_definition && !is_clause && j->args[1]->n) {
    replay_require(replay, ir_is(statement, "!", 2) && statement->args[0]->n == j->args[1]->n,
            "predicate definition universal parameters");
    size_t count = j->args[1]->n;
    definition_bound = replay_allocate(replay, count, sizeof(*definition_bound));
    Symbol *values = replay_allocate(replay, count, sizeof(*values));
    replay_selectors(X, values, count);
    replay->layout_slots = count;
    for (size_t i = 0; i < count; ++i) {
      IrNode *b = statement->args[0]->args[i];
      replay_require(replay, ir_is(b, ":", 2) && ir_is(b->args[0], "$BOUND", 1) &&
                  ir_is(b->args[1], "$i", 0),
              "predicate definition bound parameter");
      for (size_t k = 0; k < i; ++k)
        replay_require(replay, definition_bound[k].name != b->args[0],
                "duplicate definition bound parameter");
      definition_bound[i] = (Binding){.name = b->args[0],
                                      .value = values[i],
                                      .object = true,
                                      .next = replay->bindings};
      replay_binding_push(replay, definition_bound + i);
    }
    free(values);
    statement = statement->args[1];
  }
  Step pending = {0};
  if(is_clause && !c->args[0]->n && ir_is(j,"proof",1))
    t=replay_incremental_clause(replay, j->args[0],c->args[1],&pending);
  Symbol value = pending.tree ? replay_tree_value(pending.tree)
                 : is_clause ? replay_clause(replay, c->args[1]) : replay_formula(replay, statement);
  if (is_clause && replay->split_count) value = replay_clause_guard(replay, &pending, c->args[1], value);
  replay->active_split_guard = pending.guard ? pending.guard : replay->base_guard;
  MaskFrame split_frame = {0};
  if (pending.guard) {
    split_frame = (MaskFrame){.value=split_guard_value(pending.guard), .parent=replay->C,
                               .definition=split_guard_mask(pending.guard), .outer=replay->masks};
    replay_mask_push(replay, &split_frame);
  }
  if (abbreviation_definition || split_definition) {
    t = split_definition && replay->use_split_model
            ? replay_split_definition_fact(replay, value)
            : replay_abbreviation_fact(replay, value, is_clause);
  } else if (t) {
  } else if (ir_is(j, "input", 2))
    t = is_clause ? replay_input_fact(replay, j->args[1], value, c->args[0])
                  : replay_formula_input(replay, j->args[1], value, NULL);
  else if (ir_is(j, "negated_conjecture", 1)) {
    replay_require(replay, replay->conjecture_record && replay->conjecture_record->args[0] == j->args[0],
            "unmatched negated conjecture");
    IrNode *cj = replay->conjecture_record->args[2];
    replay_require(replay, cj->args[1] == n->args[0], "conjecture negation reference");
    Symbol conjecture = replay_formula(replay, replay->conjecture_record->args[1]->args[0]);
    t = replay_formula_input(replay, cj->args[0], replay_neg(conjecture), NULL);
    t = replay_change(replay, t, value);
  } else {
    replay_require(replay, ir_is(j, "proof", 1), "unsupported or unresolved justification");
    IrNode *p = j->args[0];
    for (size_t i = 0; is_clause && i < c->args[0]->n; ++i) {
      IrNode *b = c->args[0]->args[i];
      replay_require(replay, ir_is(p, "lam", 3) && p->args[0] == b->args[0] &&
                  p->args[1] == b->args[1],
              "clause variable lambdas");
      p = p->args[2];
    }
    if(!is_clause)t=replay_formula_consequence(replay, value,statement);
    if(!t)t = is_clause ? replay_prove_signed_clause(replay, p, c->args[1], value, &pending)
                       : replay_change(replay, replay_eval_expected(replay, p, replay->C, 0, value), value);
  }
  t = theory_retain(t);
  if (pending.guard) replay_mask_pop(replay, &split_frame);
  replay->active_split_guard = NULL;
  replay_binding_restore(replay, NULL);
  free(bs);
  free(definition_bound);
  replay->step_index[n->args[0]->id] = replay->step_count;
  pending.name = n->args[0];
  pending.binders = is_clause ? c->args[0]
                     : (ir_is(j, "skolem_def", 3) || abbreviation_definition)
                         ? j->args[1] : NULL;
  pending.literals = is_clause ? c->args[1] : NULL;
  pending.formula = is_clause ? NULL : c->args[0];
  pending.fact = t;
  replay->steps[replay->step_count++] = pending;
  uint64_t cost = record_proof_input_steps() - start;
  if (split_definition) replay->split_definition_steps += cost;
  else if (replay->split_count && ir_is(j, "proof", 1)) {
    bool prop = pending.propositional;
    Dependencies *d = replay->dependencies + replay->current_record;
    for (size_t i = 0; i < d->count; ++i) {
      size_t k = replay->step_index[d->ids[i]];
      if (k != SIZE_MAX && !replay->steps[k].propositional) prop = false;
    }
    if (prop) { replay->split_propositional_steps += cost; ++replay->split_propositional_count; }
    else replay->split_first_order_steps += cost;
  }
  if (replay->show_costs)
    fprintf(stderr, "  %s: %" PRIu64 " kernel steps\n", replay->current_step,
            record_proof_input_steps() - start);
  if(profile_this) proof_profile_report(stderr);
  replay_clear_normalization(replay);
  replay_clear_motives(replay);
  if(replay->sharing_budget)proof_share_end();
  theory_scratch_reset(mark);
  Dependencies *d = replay->dependencies + replay->current_record;
  for (size_t i = 0; i < d->count; ++i)
    if (replay->last_use[d->ids[i]] == replay->current_record) {
      size_t j = replay->step_index[d->ids[i]];
      if (j != SIZE_MAX)
        replay_release_step(replay->steps + j);
    }
}
Theorem replay_finish(Replay *replay, Step *s) {
  replay_require(replay, !s->formula && !s->binders->n && !s->literals->n,
          "final step must be the empty clause");
  Theorem t = meet_refute_false(s->fact);
  if(replay->use_extra_model) {
    Symbol data=term(boolean.Pair,term(boolean.Pair,X,boolean.True),Y);
    t=proof_template_instantiate(t,X,data);
    Symbol original=replay_id(replay, "tptp.refutation_guard");
    Theorem clean=proof_congruence(boolean.And,proof_refl(original),ite_true(boolean.True,boolean.False));
    clean=proof_trans(clean,proof_equation_symm(proof_instantiate(boolean.identity,original,Y)));
    t=proof_trans(t,proof_diagonal_congruence(boolean.Not,clean));
  } else t = proof_template_instantiate(t, X, term(boolean.Pair, X, Y));
  Theorem bridge = proof_symm(replay_lemma(replay, "tptp.proof.negated_challenge"));
  t = proof_trans(t, proof_diagonal_congruence(boolean.Not, bridge));
  t = proof_trans(t, proof_equation_symm(proof_instantiate(
                         boolean.involution, replay->metadata.roles.challenge, Y)));
  t = proof_as_application(t, replay->metadata.roles.challenge, X, Y);
  Theorem dest = theory_scratch_reserve(1), x = proof_refl(X),
          y = proof_refl(Y), out = proof_refl(boolean.True);
  replay_require(replay, rule_substitute1(t, x, y, out, dest), "final challenge theorem");
  return dest;
}
