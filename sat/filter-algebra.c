#define _POSIX_C_SOURCE 200809L
#include "filter-internal.h"

static uint64_t filter_cut_visits;

static uint64_t filter_compose_cost[5];
static uint64_t filter_factor_cost[3];

static Filter **filter_literal_prefixes;

/* Binary orientations share CNF followed by the same antecedent filter.
 * At most one retained cofactor per signed SAT literal. */
static Filter **filter_binary_cofactors;
static Filter **filter_binary_orientations;

void filter_drop(Filter *f) {
  if (!f || --f->refs)
    return;
  filter_drop(f->plain);
  theory_release(f->cnf_fixed);
  theory_release(f->embedded);
  filter_drop(f->left);
  filter_drop(f->right);
  theory_release(f->signed_form);
  theory_release(f->signed_idempotent);
  theory_release(f->lazy_u);
  theory_release(f->lazy_v);
  theory_release(f->lazy_law);
  theory_release(f->form);
  theory_release(f->unary);
  theory_release(f->wrapped_form);
  theory_release(f->wrapped_dual);
  theory_release(f->definition);
  theory_release(f->form_equation[0]);
  theory_release(f->form_equation[1]);
  theory_release(f->opposite_zero);
  theory_release(f->partition);
  theory_release(f->idempotent);
  theory_release(f->or_neutral);
  if (f->carry) {
    theory_release(f->carry->transport);
    theory_release(f->carry->right);
    theory_release(f->carry->neutral);
    free(f->carry);
  }
  theory_release(f->carry_p);
  theory_release(f->carry_q);
  theory_release(f->carry_x);
  theory_release(f->carry_value);
  theory_release(f->right_zero);
  theory_release(f->dual);
  for (int i = 0; i < 2; ++i) {
    theory_release(f->split[i]);
    theory_release(f->cnf_exchange[i]);
    theory_release(f->arguments[i]);
  }
  free(f);
}

/* Preserve both useful views instead of re-deriving the same folding and
 * unfolding equalities at every use of a filter certificate. */
Theorem filter_form_equation(Filter *f, bool inverse) {
  if (!f->form_equation[inverse])
    f->form_equation[inverse] =
        theory_retain(inverse ? proof_equation_symm(f->form) : proof_equation(f->form));
  return f->form_equation[inverse];
}

Theorem filter_unary_at(Filter *f, Symbol t) {
  Theorem x = proof_app(X, X, t);
  return filter_substitute2(f->unary, x, x, f->unary);
}

Theorem filter_argument(Filter *f, bool second) {
  if (!f->arguments[second])
    f->arguments[second] = theory_retain(proof_app(second ? Y : X, X, f->s));
  return f->arguments[second];
}

Theorem filter_unary_at_filter(Filter *f, Filter *argument) {
  Theorem x = filter_argument(argument, false);
  return filter_substitute2(f->unary, x, x, f->unary);
}

static Filter *fleaf(Symbol p, Theorem un) {
  Filter *f = alloc(1, sizeof(*f));
  f->refs = 1;
  f->leaves = 1;
  f->p = p;
  f->unary = theory_retain(un);
  f->form = theory_retain(theory_define(boolean.And, p, Y));
  f->s = get_thm(f->form)->out;
  return f;
}

static BooleanLemma *filter_laws[FL_LAW_COUNT];

Theorem filter_boolean_law(enum FilterLaw kind, Symbol a, Symbol b, Symbol c) {
  if (!filter_laws[kind]) {
    Symbol p = unary(boolean.P0, X), q = unary(boolean.P1, X), r = Y, lhs = 0, rhs = 0;
    size_t count = 1;
    switch (kind) {
    case FL_INVOLUTION:
      lhs = p;
      rhs = filter_not(filter_not(p));
      break;
    case FL_DEMORGAN:
      lhs = filter_not(term(boolean.Or, p, q));
      rhs = filter_and(filter_not(p), filter_not(q));
      count = 2;
      break;
    case FL_SOURCE_ZERO:
      lhs = filter_and(filter_and(p, q), filter_not(q));
      rhs = boolean.False;
      count = 2;
      break;
    case FL_FALSE_LEFT:
      lhs = filter_and(boolean.False, p);
      rhs = boolean.False;
      break;
    case FL_AND_TRUE:
      lhs = p;
      rhs = filter_and(p, boolean.True);
      break;
    case FL_PARTITION:
      lhs = q;
      rhs = term(boolean.Or, filter_and(p, q), filter_and(filter_not(p), q));
      count = 2;
      break;
    case FL_OR_FALSE:
      lhs = term(boolean.Or, p, boolean.False);
      rhs = p;
      break;
    case FL_TRUE_LEFT:
      lhs = p;
      rhs = filter_and(boolean.True, p);
      break;
    case FL_RIGHT_LEAF:
      lhs = filter_and(filter_and(p, q), r);
      rhs = filter_and(q, filter_and(p, r));
      count = 3;
      break;
    case FL_OPPOSITES:
      lhs = filter_and(filter_and(p, filter_not(p)), q);
      rhs = boolean.False;
      count = 2;
      break;
    default: {
      unsigned bits = kind - FL_CUT_BASE;
      bool bl = bits & 1, br = bits & 2, hl = bits & 4, hr = bits & 8;
      Symbol lp = hl ? q : boolean.True, rp = hr ? r : boolean.True;
      lhs = filter_and(bl ? filter_and(p, lp) : q, br ? filter_and(p, rp) : r);
      rhs = filter_and(p, hl ? (hr ? filter_and(q, r) : q) : (hr ? r : boolean.True));
      count = 3;
      break;
    }
    }
    Symbol atoms[] = {p, q, r};
    theory_require(boolean_equation_acquire(lhs, rhs, count, atoms, BOOLEAN_DEFAULT_BUDGET,
                                            &filter_laws[kind]) == BOOLEAN_PROVED,
                   "retained filter schema");
  }
  Symbol args[] = {a, b, c};
  return boolean_lemma_apply(filter_laws[kind],
                             kind >= FL_CUT_BASE || kind == FL_RIGHT_LEAF
                                 ? 3
                                 : (kind == FL_DEMORGAN || kind == FL_SOURCE_ZERO ||
                                            kind == FL_PARTITION || kind == FL_OPPOSITES
                                        ? 2
                                        : 1),
                             args);
}

static void flaw_end(void) {
  for (size_t i = 0; i < FL_LAW_COUNT; ++i) {
    boolean_lemma_release(filter_laws[i]);
    filter_laws[i] = NULL;
  }
}

static Theorem filter_compose_template;

static bool filter_candidate_build;

/* Cache algebra only. Clause-local parent/selection links must never be shared.
 * Bounded retention also allows reuse after LRAT deletes the original clause. */
enum { FILTER_CERTIFICATE_CACHE = 4096 };

typedef struct {
  Symbol left, right;
  Theorem form, unary, definition, split[2], arguments[2], idempotent;
  Symbol carry_pack;
  Theorem carry_p, carry_q, carry_x, carry_value;
} FilterCertificate;

static FilterCertificate filter_certificates[FILTER_CERTIFICATE_CACHE];

static uint64_t filter_certificate_hits;
static uint64_t filter_certificate_misses;

static FilterCertificate *fcertificate(Filter *l, Filter *r) {
  return &filter_certificates[(lrat_hash(l->s) ^ lrat_hash(r->s + 1)) &
                              (FILTER_CERTIFICATE_CACHE - 1)];
}

static void fcertificate_clear(FilterCertificate *c) {
  theory_release(c->form);
  theory_release(c->unary);
  theory_release(c->definition);
  theory_release(c->split[0]);
  theory_release(c->split[1]);
  theory_release(c->arguments[0]);
  theory_release(c->arguments[1]);
  theory_release(c->idempotent);
  theory_release(c->carry_p);
  theory_release(c->carry_q);
  theory_release(c->carry_x);
  theory_release(c->carry_value);
  *c = (FilterCertificate){0};
}

static void fcertificate_store(Filter *f) {
  FilterCertificate *c = fcertificate(f->left, f->right);
  fcertificate_clear(c);
  *c = (FilterCertificate){
      f->left->s,
      f->right->s,
      theory_retain(f->form),
      theory_retain(f->unary),
      theory_retain(f->definition),
      {f->split[0] ? theory_retain(f->split[0]) : 0, f->split[1] ? theory_retain(f->split[1]) : 0},
      {f->arguments[0] ? theory_retain(f->arguments[0]) : 0,
       f->arguments[1] ? theory_retain(f->arguments[1]) : 0},
      f->idempotent ? theory_retain(f->idempotent) : 0,
      f->carry_pack,
      f->carry_p ? theory_retain(f->carry_p) : 0,
      f->carry_q ? theory_retain(f->carry_q) : 0,
      f->carry_x ? theory_retain(f->carry_x) : 0,
      f->carry_value ? theory_retain(f->carry_value) : 0};
}

static void fsplit_templates_prepare(void);

static void fsplit_finish(Filter *f, const Theorem *raw);

static Theorem filter_split_templates[2];

static Theorem fcompose_derive(Symbol a, Symbol b, Symbol mask) {
  Theorem e = proof_equation_symm(proof_instantiate3(boolean.associative, a, b, mask));
  return proof_as_application(e, boolean.And, filter_and(a, b), mask);
}

Filter *filter_compose(Filter *l, Filter *r) {
  if (!l)
    return filter_hold(r);
  if (!r)
    return filter_hold(l);
  bool binary = l == filter_state.cnf && r->literal && filter_binary_cofactors;
  if (binary && filter_binary_cofactors[r->literal_index])
    return filter_hold(filter_binary_cofactors[r->literal_index]);
  ScratchMark mark = theory_scratch_mark();
  uint64_t phase = record_proof_input_steps();
  Filter *f = alloc(1, sizeof(*f));
  ++filter_state.compositions;
  f->refs = 1;
  f->leaves = l->leaves + r->leaves;
  f->constants = l->constants || r->constants;
  f->left = filter_hold(l);
  f->right = filter_hold(r);
  FilterCertificate *saved = fcertificate(l, r);
  if (saved->form && saved->left == l->s && saved->right == r->s) {
    ++filter_certificate_hits;
    f->form = theory_retain(saved->form);
    f->unary = theory_retain(saved->unary);
    f->definition = theory_retain(saved->definition);
    f->split[0] = saved->split[0] ? theory_retain(saved->split[0]) : 0;
    f->split[1] = saved->split[1] ? theory_retain(saved->split[1]) : 0;
    for (unsigned i = 0; i < 2; ++i)
      if (saved->arguments[i])
        f->arguments[i] = theory_retain(saved->arguments[i]);
    if (saved->idempotent)
      f->idempotent = theory_retain(saved->idempotent);
    f->s = get_thm(f->definition)->out;
    f->p = get_thm(f->unary)->out;
    if (filter_candidate_build && !f->split[0]) {
      filter_split(f, 0);
      fcertificate_store(f);
    }
    goto done;
  }
  ++filter_certificate_misses;
  f->definition = theory_retain(theory_define(l->s, X, r->s));
  f->s = get_thm(f->definition)->out;
  Theorem pd = theory_define(boolean.And, l->p, r->p);
  f->p = get_thm(pd)->out;
  f->unary = theory_retain(filter_substitute2(pd, l->unary, r->unary, pd));
  uint64_t now = record_proof_input_steps();
  filter_compose_cost[0] += now - phase;
  phase = now;
  Theorem first = filter_substitute1(l->form, filter_unary_at_filter(l, r),
                                     filter_argument(r, true), f->definition);
  now = record_proof_input_steps();
  filter_compose_cost[1] += now - phase;
  phase = now;
  if (!filter_compose_template) {
    static const ProofRecipe recipe = {"filter composition with existing forms", .arity = 3,
                                       .derive = fcompose_derive};
    filter_compose_template = theory_retain(proof_recipe_template(&recipe));
  }
  Theorem facts[] = {first, r->form, pd};
  Symbol packed = term(boolean.Pair, l->p, r->p);
  if (filter_candidate_build) {
    fsplit_templates_prepare();
    Theorem templates[] = {filter_compose_template, filter_split_templates[1]}, results[2];
    proof_applications_instantiate_facts(2, templates, packed, Y, 3, facts, results);
    f->form = theory_retain(results[0]);
    Theorem raw[] = {0, results[1]};
    fsplit_finish(f, raw);
    /* L=L(X,L), instantiated at (X,R), consumes S=L(X,R) twice.
     * This yields S=L(X,S) directly, without unfolding either filter. */
    f->split[0] = theory_retain(filter_substitute1(
        filter_cached_idempotent(l), filter_argument(r, false), f->definition, f->definition));
  } else
    f->form = theory_retain(
        proof_application_instantiate_facts(filter_compose_template, packed, Y, 3, facts));
  now = record_proof_input_steps();
  filter_compose_cost[2] += now - phase;
  fcertificate_store(f);
done:
  if (binary)
    filter_binary_cofactors[r->literal_index] = filter_hold(f);
  theory_scratch_reset(mark);
  return f;
}

Filter *filter_lift(Symbol s) {
  Theorem d = proof_app(s, boolean.P0, boolean.P1);
  Symbol p = get_thm(d)->out;
  Theorem u = filter_substitute2(d, boolean.p0_unary, boolean.p1_unary, d);
  return fleaf(p, u);
}

static Filter *fembed_literal(Filter *plain) {
  if (!lrat_state.options.embedded)
    return plain;
  Theorem d = theory_define(boolean.And, filter_state.cnf->p, plain->p);
  Filter *f =
      fleaf(get_thm(d)->out, filter_substitute2(d, filter_state.cnf->unary, plain->unary, d));
  f->plain = plain;
  return f;
}

Filter *filter_literal(int64_t lit) {
  if (lrat_constant_literal(lit)) {
    Symbol p = lit ? boolean.True : boolean.False;
    Theorem borrowed = proof_app(p, X, X);
    Theorem u = filter_substitute1(borrowed, proof_refl(X), proof_refl(X), proof_refl(p));
    Filter *f = fleaf(p, u);
    f->constants = true;
    return f;
  }
  size_t k = lrat_literal_key(lit);
  if (!filter_state.literals[k]) {
    Filter *pos = filter_state.literals[k & ~(size_t)1];
    if (!pos) {
      pos = fembed_literal(filter_lift(lrat_atom(lit)));
      filter_state.literals[k & ~(size_t)1] = pos;
      pos->literal = true;
      pos->literal_index = k & ~(size_t)1;
    }
    if (k & 1) {
      Filter *base = pos->plain ? pos->plain : pos;
      Theorem d = theory_define(boolean.Not, base->p, base->p);
      filter_state.literals[k] = fembed_literal(
          fleaf(get_thm(d)->out, filter_substitute2(d, base->unary, base->unary, d)));
      Filter *negative = filter_state.literals[k];
      /* The operational negative filter is diff(Y,v(X)). Its And form is
       * certified once for the preparation algebra, never expanded by replay. */
      if (!lrat_state.options.embedded && !lrat_state.options.negative_and) {
        Theorem expanded = proof_expand(signed_filter(true), Y, pos->p);
        Theorem swapped = proof_equation(proof_instantiate(boolean.commutative, Y, negative->p));
        Theorem form =
            proof_as_application(proof_trans(expanded, swapped), boolean.And, negative->p, Y);
        theory_release(negative->form);
        negative->form = theory_retain(form);
        negative->s = get_thm(form)->out;
      }
      filter_state.literals[k]->literal = true;
      filter_state.literals[k]->literal_index = k;
    }
  }
  return filter_hold(filter_state.literals[k]);
}

/* Fold m=p AND m into m=filter(X,m). */
Theorem filter_fold(Filter *f, Symbol m, Theorem absorption) {
  return filter_substitute2(f->form, filter_unary_at(f, m), proof_app(Y, X, m), absorption);
}

static BooleanLemma *filter_split_lemmas[2];
static BooleanLemma *filter_idempotent_lemma;

/* Keep these schemas even when the caller has no general proof cache.
 * Formal atoms must be distinct, independently of the first actual clause. */
static Theorem fsetup_identity(int kind, Symbol p, Symbol q) {
  BooleanLemma **slot = kind == 2 ? &filter_idempotent_lemma : &filter_split_lemmas[kind];
  if (!*slot) {
    Symbol a = unary(boolean.P0, X), b = unary(boolean.P1, X), body;
    Symbol atoms[] = {a, b, Y};
    size_t count = 3;
    Symbol rhs;
    if (kind == 2) {
      body = filter_and(a, Y);
      rhs = filter_and(a, body);
      atoms[1] = Y;
      count = 2;
    } else {
      body = filter_and(filter_and(a, b), Y);
      rhs = filter_and(kind ? b : a, body);
    }
    theory_require(boolean_equation_acquire(body, rhs, count, atoms, BOOLEAN_DEFAULT_BUDGET,
                                            slot) == BOOLEAN_PROVED,
                   "filter setup schema");
  }
  Symbol args[] = {p, q, Y};
  if (kind == 2)
    args[1] = Y;
  return boolean_lemma_apply(*slot, kind == 2 ? 2 : 3, args);
}

static Theorem fsplit_left_derive(Symbol p, Symbol q, Symbol mask) {
  return proof_as_application(fsetup_identity(0, p, q), boolean.And, p,
                              filter_and(filter_and(p, q), mask));
}

static Theorem fsplit_right_derive(Symbol p, Symbol q, Symbol mask) {
  return proof_as_application(fsetup_identity(1, p, q), boolean.And, q,
                              filter_and(filter_and(p, q), mask));
}

static Theorem filter_idempotence_template;

static Theorem fidempotent_derive(Symbol p, Symbol mask, Symbol unused) {
  (void)unused;
  return proof_as_application(fsetup_identity(2, p, mask), boolean.And, p, filter_and(p, mask));
}

Theorem filter_cached_idempotent(Filter *f) {
  if (f->idempotent)
    return f->idempotent;
  ScratchMark mark = theory_scratch_mark();
  if (f->left) {
    /* S=L(X,R), S=L(X,S), S=R(X,S) imply S=S(X,S)
     * in one SUB2. Reuse the child certificates already prepared below. */
    Theorem left = filter_split(f, 0), right = filter_split(f, 1);
    f->idempotent =
        theory_retain(filter_substitute2(f->definition, filter_argument(f, false), right, left));
    FilterCertificate *saved = fcertificate(f->left, f->right);
    if (saved->definition && get_thm(saved->definition)->out == f->s && !saved->idempotent)
      saved->idempotent = theory_retain(f->idempotent);
    theory_scratch_reset(mark);
    return f->idempotent;
  }
  if (!filter_idempotence_template) {
    static const ProofRecipe recipe = {"filter idempotence with existing form", .arity = 2,
                                       .derive = fidempotent_derive};
    filter_idempotence_template = theory_retain(proof_recipe_template(&recipe));
  }
  Theorem raw =
      proof_application_instantiate_facts(filter_idempotence_template, f->p, Y, 1, &f->form);
  f->idempotent = theory_retain(
      filter_substitute2(f->form, filter_unary_at_filter(f, f), filter_argument(f, true), raw));
  theory_scratch_reset(mark);
  return f->idempotent;
}

static void fsplit_templates_prepare(void) {
  if (!filter_split_templates[0]) {
    static const ProofRecipe left = {"paired filter split left", .arity = 3,
                                     .derive = fsplit_left_derive};
    static const ProofRecipe right = {"paired filter split right", .arity = 3,
                                      .derive = fsplit_right_derive};
    filter_split_templates[0] = theory_retain(proof_recipe_template(&left));
    filter_split_templates[1] = theory_retain(proof_recipe_template(&right));
  }
}

static void fsplit_finish(Filter *f, const Theorem *raw) {
  Theorem x = filter_argument(f, false), y = filter_argument(f, true);
  Filter *children[] = {f->left, f->right};
  for (unsigned i = 0; i < 2; ++i) {
    if (!raw[i])
      continue;
    Theorem p = filter_substitute2(children[i]->unary, x, x, children[i]->unary);
    f->split[i] = theory_retain(filter_substitute2(children[i]->form, p, y, raw[i]));
  }
}

Theorem filter_split(Filter *f, int side) {
  if (f->split[side])
    return f->split[side];
  unsigned scope = proof_export_profile_scope(4);
  ScratchMark mark = theory_scratch_mark();
  uint64_t begin = record_proof_input_steps();
  fsplit_templates_prepare();
  /* Put the two fixed predicates together and leave the mask separate. Both
   * conclusions consume the same parent form and shared parameter evaluations. */
  Symbol packed = term(boolean.Pair, f->left->p, f->right->p);
  Theorem facts[] = {theory_define(boolean.And, f->left->p, f->right->p), f->form}, raw[2];
  proof_applications_instantiate_facts(2, filter_split_templates, packed, Y, 2, facts, raw);
  uint64_t middle = record_proof_input_steps();
  fsplit_finish(f, raw);
  filter_state.split_calls += 2;
  filter_state.split_boolean += middle - begin;
  filter_state.split_finish += record_proof_input_steps() - middle;
  theory_scratch_reset(mark);
  proof_export_profile_scope(scope);
  return f->split[side];
}

Theorem filter_idempotent(Filter *f) {
  unsigned scope = proof_export_profile_scope(3);
  Theorem e = proof_trans(filter_form_equation(f, false), fsetup_identity(2, f->p, Y));
  e = proof_trans(e,
                  proof_congruence(boolean.And, proof_refl(f->p), filter_form_equation(f, true)));
  Theorem result = filter_fold(f, f->s, proof_as_application(e, boolean.And, f->p, f->s));
  proof_export_profile_scope(scope);
  return result;
}

static Filter *fbalanced(const int64_t *v, size_t n) {
  if (!n)
    return NULL;
  if (n == 1)
    return filter_literal(filter_neg(v[0]));
  size_t a = (n + 1) / 2;
  Filter *l = fbalanced(v, a), *r = fbalanced(v + a, n - a), *f = filter_compose(l, r);
  filter_drop(l);
  filter_drop(r);
  return f;
}

void filter_clause_free(struct FilterClause *c) {
  if (!c)
    return;
  filter_small_free(c->small);
  while (c->orientations) {
    Orientation *o = c->orientations;
    c->orientations = o->next;
    filter_drop(o->tree);
    filter_program_drop(o->program);
    theory_release(o->law);
    free(o);
  }
  filter_drop(c->tree);
  filter_program_drop(c->program);
  theory_release(c->zero);
  free(c->buckets);
  free(c->index);
  free(c);
}

static Theorem filter_mask_right_template;

static Theorem fmask_right_derive(Symbol n, Symbol d, Symbol mask) {
  Theorem reassociate = proof_equation_symm(proof_instantiate3(boolean.associative, n, d, mask));
  return filter_substitute1(fsplit_right_derive(n, d, mask), proof_refl(d), reassociate,
                            reassociate);
}

/* Replay needs the root's child-extraction laws, not its predicate normal
 * form or unary certificate. Keep those lazy for any clause size; an alias
 * fallback can construct them later. */
static Filter *fmask(Filter *neg, Filter *prefix) {
  ScratchMark mark = theory_scratch_mark();
  Filter *f = alloc(1, sizeof(*f));
  f->refs = 1;
  f->leaves = neg->leaves + prefix->leaves;
  f->constants = neg->constants || prefix->constants;
  f->left = filter_hold(neg);
  f->right = filter_hold(prefix);
  f->definition = theory_retain(theory_define(neg->s, X, prefix->s));
  f->s = get_thm(f->definition)->out;
  if (!filter_mask_right_template) {
    static const ProofRecipe recipe = {"composition mask right absorption", .arity = 3,
                                       .derive = fmask_right_derive};
    filter_mask_right_template = theory_retain(proof_recipe_template(&recipe));
  }
  Theorem first = filter_substitute1(neg->form, filter_unary_at_filter(neg, prefix),
                                     filter_argument(prefix, true), f->definition);
  Theorem facts[] = {first, prefix->form};
  Symbol packed = term(boolean.Pair, neg->p, prefix->p);
  Theorem raw =
      proof_application_instantiate_facts(filter_mask_right_template, packed, Y, 2, facts);
  Theorem x = filter_argument(f, false), y = filter_argument(f, true);
  Theorem p = filter_substitute2(prefix->unary, x, x, prefix->unary);
  f->split[1] = theory_retain(filter_substitute2(prefix->form, p, y, raw));
  f->split[0] = theory_retain(filter_substitute1(
      filter_cached_idempotent(neg), filter_argument(prefix, false), f->definition, f->definition));
  ++filter_state.compositions;
  theory_scratch_reset(mark);
  return f;
}

static void fensure_form(Filter *f) {
  if (f->form)
    return;
  theory_require(f->left && f->right, "lazy clause root form");
  ScratchMark mark = theory_scratch_mark();
  Filter *l = f->left, *r = f->right;
  Theorem pd = theory_define(boolean.And, l->p, r->p);
  f->p = get_thm(pd)->out;
  f->unary = theory_retain(filter_substitute2(pd, l->unary, r->unary, pd));
  Theorem first = filter_substitute1(l->form, filter_unary_at_filter(l, r),
                                     filter_argument(r, true), f->definition);
  Theorem facts[] = {first, r->form, pd};
  f->form = theory_retain(proof_application_instantiate_facts(
      filter_compose_template, term(boolean.Pair, l->p, r->p), Y, 3, facts));
  theory_scratch_reset(mark);
}

/* Copy algebra while keeping parent links private to this clause. A cached
 * CNF/literal cofactor can also be a root in another still-live clause. */
static Filter *fclone_composition(Filter *saved) {
  Filter *f = alloc(1, sizeof(*f));
  f->refs = 1;
  f->s = saved->s;
  f->p = saved->p;
  f->leaves = saved->leaves;
  f->constants = saved->constants;
  f->left = filter_hold(saved->left);
  f->right = filter_hold(saved->right);
  f->form = theory_retain(saved->form);
  f->unary = theory_retain(saved->unary);
  f->definition = theory_retain(saved->definition);
  f->carry_pack = saved->carry_pack;
  f->carry_p = saved->carry_p ? theory_retain(saved->carry_p) : 0;
  f->carry_q = saved->carry_q ? theory_retain(saved->carry_q) : 0;
  f->carry_x = saved->carry_x ? theory_retain(saved->carry_x) : 0;
  f->carry_value = saved->carry_value ? theory_retain(saved->carry_value) : 0;
  f->right_zero = saved->right_zero ? theory_retain(saved->right_zero) : 0;
  for (unsigned i = 0; i < 2; ++i) {
    if (saved->split[i])
      f->split[i] = theory_retain(saved->split[i]);
    if (saved->arguments[i])
      f->arguments[i] = theory_retain(saved->arguments[i]);
  }
  return f;
}

/* Whole application schemas, rather than separately instantiated equations. */
enum EmbedLaw {
  EMBED_COVERAGE,
  EMBED_ANNIHILATION,
  EMBED_POSITIVE_DUAL,
  EMBED_NEGATIVE_DUAL,
  EMBED_CONTAINMENT,
  EMBED_POSITIVE_SIGNED,
  EMBED_NEGATIVE_SIGNED,
  EMBED_LAW_COUNT
};

static Theorem embed_templates[EMBED_LAW_COUNT];

static Theorem embed_derive(enum EmbedLaw kind, Symbol c, Symbol a, Symbol y) {
  Symbol atoms[] = {c, a, y}, p = filter_and(c, a), n = filter_and(c, filter_not(a));
  Symbol pos = filter_and(p, y), neg = filter_and(n, y), base = filter_and(c, y);
  if (kind == EMBED_COVERAGE)
    return proof_as_application(boolean_equation(base, term(boolean.Or, pos, neg), 3, atoms),
                                boolean.Or, pos, neg);
  if (kind == EMBED_ANNIHILATION)
    return proof_as_application(boolean_equation(boolean.False, filter_and(p, neg), 3, atoms),
                                boolean.And, p, neg);
  if (kind == EMBED_CONTAINMENT)
    return proof_as_application(boolean_equation(pos, filter_and(c, pos), 3, atoms), boolean.And, c,
                                pos);
  if (kind == EMBED_POSITIVE_SIGNED)
    return proof_as_application(boolean_equation(pos, filter_and(pos, a), 3, atoms), boolean.And,
                                pos, a);
  if (kind == EMBED_NEGATIVE_SIGNED) {
    Theorem expanded = proof_expand(signed_filter(true), neg, a);
    return proof_as_application(
        proof_trans(boolean_equation(neg, get_thm(expanded)->f, 3, atoms), proof_symm(expanded)),
        signed_filter(true), neg, a);
  }
  Symbol out = kind == EMBED_POSITIVE_DUAL ? pos : neg,
         opposite = kind == EMBED_POSITIVE_DUAL ? neg : pos;
  Theorem expanded = proof_expand(signed_filter(true), base, opposite);
  return proof_as_application(
      proof_trans(boolean_equation(out, get_thm(expanded)->f, 3, atoms), proof_symm(expanded)),
      signed_filter(true), base, opposite);
}

#define EMBED_DERIVE(i)                                                                            \
  static Theorem embed_derive_##i(Symbol c, Symbol a, Symbol y) {                                  \
    return embed_derive(i, c, a, y);                                                               \
  }
EMBED_DERIVE(0)
EMBED_DERIVE(1)
EMBED_DERIVE(2)
EMBED_DERIVE(3)
EMBED_DERIVE(4)
EMBED_DERIVE(5)
EMBED_DERIVE(6)
#undef EMBED_DERIVE
static Theorem embed_apply(enum EmbedLaw kind, Filter *p, Filter *n) {
  static const ProofRecipe recipes[] = {
      {"embedded coverage application", .arity = 3, .derive = embed_derive_0},
      {"embedded annihilation application", .arity = 3, .derive = embed_derive_1},
      {"embedded positive dual application", .arity = 3, .derive = embed_derive_2},
      {"embedded negative dual application", .arity = 3, .derive = embed_derive_3},
      {"embedded containment application", .arity = 3, .derive = embed_derive_4},
      {"embedded positive signed application", .arity = 3, .derive = embed_derive_5},
      {"embedded negative signed application", .arity = 3, .derive = embed_derive_6}};
  if (!embed_templates[kind])
    embed_templates[kind] = theory_retain(proof_recipe_template(recipes + kind));
  Theorem facts[] = {theory_node(p->p).definition, p->form, filter_state.cnf->form, 0, 0};
  if (n) {
    facts[3] = theory_node(n->p).definition;
    facts[4] = n->form;
  }
  return proof_application_instantiate_facts(embed_templates[kind],
                                             term(boolean.Pair, filter_state.cnf->p, p->plain->p),
                                             Y, n ? 5 : 3, facts);
}

/* CNF-relative literal filters. The ordinary predicate is kept
 * separately: the opposite of C AND a is C AND NOT a, not NOT(C AND a). */
Theorem filter_cnf_fixed(Filter *f) {
  if (f->cnf_fixed)
    return f->cnf_fixed;
  ScratchMark mark = theory_scratch_mark();
  Theorem result;
  if (f == filter_state.cnf)
    result = filter_cached_idempotent(f);
  else if (f->left) {
    result = filter_substitute1(filter_cnf_fixed(f->left), filter_argument(f->right, false),
                                f->definition, f->definition);
  } else {
    theory_require(f->plain != NULL, "embedded literal CNF containment");
    result = filter_fold(filter_state.cnf, f->s, embed_apply(EMBED_CONTAINMENT, f, NULL));
  }
  f->cnf_fixed = theory_retain(result);
  theory_scratch_reset(mark);
  return f->cnf_fixed;
}

static Theorem fembed_partition(Filter *p, Filter *n) {
  p->partition = theory_retain(embed_apply(EMBED_COVERAGE, p, n));
  return p->partition;
}

static Theorem fembed_opposites(Filter *p, Filter *n) {
  Theorem raw = embed_apply(EMBED_ANNIHILATION, p, n);
  p->opposite_zero = theory_retain(
      filter_substitute2(p->form, filter_unary_at(p, n->s), filter_argument(n, true), raw));
  return p->opposite_zero;
}

static Theorem fembed_dual(Filter *pos, Filter *neg) {
  if (!pos->dual) {
    bool negative = pos->literal_index & 1;
    pos->dual = theory_retain(embed_apply(negative ? EMBED_NEGATIVE_DUAL : EMBED_POSITIVE_DUAL,
                                          negative ? neg : pos, negative ? pos : neg));
  }
  return pos->dual;
}

/* Recorded per-literal carry lemmas. A composite tail's support is created
 * and charged on demand; it is not treated as a precomputed literal. */
static Symbol filter_carry_first;
static Symbol filter_carry_second;
static Symbol filter_carry_inner;

static Theorem filter_diff_zero;

static Theorem fdiff_zero(Symbol s) {
  if (!filter_diff_zero) {
    Symbol atom = X;
    Theorem e = boolean_equation(X, filter_and(X, filter_not(boolean.False)), 1, &atom);
    e = proof_trans(e, proof_symm(proof_expand(signed_filter(true), X, boolean.False)));
    filter_diff_zero =
        theory_retain(proof_as_application(e, signed_filter(true), X, boolean.False));
  }
  Theorem x = proof_app(X, s, Y), zero = proof_app(boolean.False, s, Y);
  return filter_substitute1(filter_diff_zero, x, zero, x);
}

static void fcarry_prepare(Filter *f) {
  if (f->carry)
    return;
  theory_require(f->literal && f->form, "literal carry preparation");
  ScratchMark mark = theory_scratch_mark();
  if (!filter_carry_first) {
    filter_carry_first = unary(boolean.P0, Y);
    filter_carry_second = unary(boolean.P1, Y);
    filter_carry_inner = filter_and(filter_carry_first, filter_carry_second);
  }
  FilterCarry *c = alloc(1, sizeof(*c));
  f->carry = c;
  c->u = filter_and(f->p, filter_carry_first);
  c->v = filter_and(c->u, filter_carry_second);
  Symbol atoms[] = {f->p, filter_carry_first, filter_carry_second};
  Theorem e = boolean_equation(c->v, filter_and(f->p, filter_carry_inner), 3, atoms);
  c->transport = theory_retain(filter_substitute2(
      f->form, filter_unary_at(f, filter_carry_inner), proof_app(Y, X, filter_carry_inner),
      proof_as_application(e, boolean.And, f->p, filter_carry_inner)));
  c->right = theory_retain(
      proof_as_application(boolean_equation(c->v, filter_and(filter_carry_first, c->v), 3, atoms),
                           boolean.And, filter_carry_first, c->v));
  c->neutral = theory_retain(fdiff_zero(c->v));
  (void)filter_cached_idempotent(f);
  theory_scratch_reset(mark);
}

static void fcarry_pack(Filter *b) {
  if (b->carry_pack)
    return;
  fensure_form(b);
  ScratchMark mark = theory_scratch_mark();
  Theorem d = theory_define(boolean.Pair, b->p, Y);
  b->carry_pack = get_thm(d)->out;
  Theorem y = proof_app(Y, X, b->carry_pack);
  Theorem p = filter_substitute1(boolean.pair1, d, d, proof_app(X, b->p, Y));
  Theorem q = filter_substitute1(boolean.pair2, d, d, proof_app(Y, b->p, Y));
  b->carry_p =
      theory_retain(filter_substitute2(theory_node(filter_carry_first).definition, y, y, p));
  b->carry_q =
      theory_retain(filter_substitute2(theory_node(filter_carry_second).definition, y, y, q));
  b->carry_x = theory_retain(proof_app(X, X, b->carry_pack));
  if (b->left && b->carry_value)
    fcertificate_store(b);
  theory_scratch_reset(mark);
}

static Filter *fcarry_compose(Filter *l, Filter *r, bool full) {
  theory_require(l->literal && r, "carry composition");
  ScratchMark mark = theory_scratch_mark();
  fcarry_prepare(l);
  fcarry_pack(r);
  Filter *f = alloc(1, sizeof(*f));
  f->refs = 1;
  f->left = filter_hold(l);
  f->right = filter_hold(r);
  f->leaves = l->leaves + r->leaves;
  f->constants = l->constants || r->constants;
  FilterCertificate *saved = fcertificate(l, r);
  if (full && saved->carry_value && saved->left == l->s && saved->right == r->s) {
    ++filter_certificate_hits;
    f->definition = theory_retain(saved->definition);
    f->s = get_thm(f->definition)->out;
    f->form = theory_retain(saved->form);
    f->unary = theory_retain(saved->unary);
    f->p = get_thm(f->unary)->out;
    f->carry_value = theory_retain(saved->carry_value);
    f->carry_pack = saved->carry_pack;
    f->carry_p = saved->carry_p ? theory_retain(saved->carry_p) : 0;
    f->carry_q = saved->carry_q ? theory_retain(saved->carry_q) : 0;
    f->carry_x = saved->carry_x ? theory_retain(saved->carry_x) : 0;
    f->idempotent = saved->idempotent ? theory_retain(saved->idempotent) : 0;
    for (unsigned i = 0; i < 2; ++i) {
      f->split[i] = theory_retain(saved->split[i]);
      f->arguments[i] = saved->arguments[i] ? theory_retain(saved->arguments[i]) : 0;
    }
    goto done;
  }
  ++filter_certificate_misses;
  f->definition = theory_retain(theory_define(l->s, X, r->s));
  f->s = get_thm(f->definition)->out;
  Theorem w = filter_substitute2(theory_node(filter_carry_inner).definition, r->carry_p, r->carry_q,
                                 r->form);
  Theorem v = filter_substitute2(l->carry->transport, r->carry_x, w, f->definition);
  f->carry_value = theory_retain(v);
  if (full) {
    Theorem pd = theory_define(boolean.And, l->p, r->p);
    f->p = get_thm(pd)->out;
    f->unary = theory_retain(filter_substitute2(pd, l->unary, r->unary, pd));
    Theorem p = filter_substitute2(l->unary, r->carry_x, r->carry_x, l->unary);
    Theorem u = filter_substitute2(theory_node(l->carry->u).definition, p, r->carry_p, pd);
    f->form =
        theory_retain(filter_substitute1(theory_node(l->carry->v).definition, u, r->carry_q, v));
  }
  f->split[0] = theory_retain(
      filter_substitute1(l->idempotent, filter_argument(r, false), f->definition, f->definition));
  Theorem x = filter_argument(f, false), y = filter_argument(f, true);
  Theorem raw = filter_substitute1(l->carry->right, r->carry_p, v, v);
  Theorem p = filter_substitute2(r->unary, x, x, r->unary);
  f->split[1] = theory_retain(filter_substitute2(r->form, p, y, raw));
  if (full)
    fcertificate_store(f);
done:
  ++filter_state.compositions;
  theory_scratch_reset(mark);
  return f;
}

static Theorem fright_zero(Filter *f) {
  if (!f->right_zero) {
    ScratchMark mark = theory_scratch_mark();
    Theorem proof;
    if (f->carry_value && f->left->carry) {
      Theorem x = f->right->carry_x;
      Theorem zero = filter_substitute2(boolean.false_constant, x, x, boolean.false_constant);
      proof = filter_substitute1(f->left->carry->neutral, f->carry_value, zero, f->carry_value);
    } else
      proof = fdiff_zero(f->s);
    f->right_zero = theory_retain(proof);
    theory_scratch_reset(mark);
  }
  return f->right_zero;
}

Theorem filter_dual_law(Filter *pos, Filter *neg) {
  if (lrat_state.options.embedded)
    return fembed_dual(pos, neg);
  if (!pos->dual) {
    ScratchMark mark = theory_scratch_mark();
    Theorem expanded = proof_expand(signed_filter(true), Y, neg->s);
    Theorem nn = proof_congruence(boolean.Not, filter_form_equation(neg, false),
                                  filter_form_equation(neg, false));
    expanded = proof_trans(expanded, proof_congruence(boolean.And, proof_refl(Y), nn));
    Symbol atoms[] = {filter_state.literals[pos->literal_index & ~(size_t)1]->p, Y};
    Theorem eq = boolean_equation(filter_and(pos->p, Y), get_thm(expanded)->f, 2, atoms);
    eq = proof_trans(filter_form_equation(pos, false), eq);
    eq = proof_trans(eq, proof_symm(expanded));
    pos->dual = theory_retain(proof_as_application(eq, signed_filter(true), Y, neg->s));
    theory_scratch_reset(mark);
  }
  return pos->dual;
}

/* Absorb the observer's True factor into a cached literal-level dual law.
 * No False=wholeClause intermediate, or per-clause Boolean normalization. */
static Theorem fwrapped_output(Filter *pos,Filter *neg,Filter *rest,Theorem factor,Theorem zero) {
  if(!neg->wrapped_form)neg->wrapped_form=theory_retain(theory_define(boolean.And,boolean.True,neg->s));
  if(!pos->wrapped_dual){
    Theorem eq=filter_boolean_law(FL_TRUE_LEFT,neg->s,Y,Y);
    Symbol d=get_thm(neg->wrapped_form)->out;
    eq=proof_as_application(eq,d,X,Y); // neg = D, by its actual definition
    Theorem dual=filter_dual_law(pos,neg);ThmBody h=*get_thm(dual);
    Theorem rewrite=proof_congruence(h.f,proof_refl(h.x),eq);
    pos->wrapped_dual=theory_retain(proof_as_application(proof_trans(proof_equation(dual),rewrite),h.f,h.x,d));
  }
  Theorem raw=filter_substitute2(neg->wrapped_form,proof_app(boolean.True,X,rest->s),factor,zero);
  return filter_substitute2(pos->wrapped_dual,filter_cnf_fixed(rest),raw,fright_zero(rest));
}

Theorem filter_dual_finish(Filter *pos, Filter *neg, Filter *mask, Theorem zero) {
  return filter_substitute2(filter_dual_law(pos, neg),
                            lrat_state.options.embedded ? filter_cnf_fixed(mask)
                                                        : filter_argument(mask, true),
                            zero, fright_zero(mask));
}

/* Reuse prefix algebra, but never its mutable parent links. */
Filter *filter_literal_prefix(int64_t literal) {
  Filter *n = filter_literal(filter_neg(literal));
  if (lrat_state.options.embedded)
    return n;
  size_t k = n->literal_index;
  if (!filter_literal_prefixes[k]) {
    Filter *p = fcarry_compose(n, filter_state.cnf, true);
    fcarry_pack(p);
    (void)fright_zero(p);
    filter_literal_prefixes[k] = p;
  }
  Filter *r = fclone_composition(filter_literal_prefixes[k]);
  filter_drop(n);
  return r;
}

/* Rest is opaque to the active output tree. Each link has a literal on the
 * left, so its normal form and extraction laws use the retained per-literal
 * carry schemas rather than a general composite/composite instantiation.
 * Build backwards iteratively; there is no clause-size cutoff. */
static Filter *fcarry_rest(const int64_t *v, size_t n) {
  if (!n)
    return filter_hold(filter_state.cnf);
  Filter *r = filter_literal_prefix(v[n - 1]);
  while (--n) {
    Filter *l = filter_literal(filter_neg(v[n - 1]));
    Filter *f = fcarry_compose(l, r, true);
    filter_drop(l);
    filter_drop(r);
    r = f;
  }
  return r;
}

/* Keep the passive block in the remote branch, e.g. ((a,b),(c,rest)). */
static Filter *factive_tree(const int64_t *v, size_t n, Filter *rest, bool root) {
  if (!n)
    return filter_hold(rest);
  if (lrat_state.options.embedded && !rest)
    return fbalanced(v, n);
  if (n == 1) {
    Filter *l = filter_literal(filter_neg(v[0])), *f = fcarry_compose(l, rest, !root);
    filter_drop(l);
    return f;
  }
  size_t left = (n + 1) / 2;
  Filter *l = fbalanced(v, left), *r = factive_tree(v + left, n - left, rest, false);
  Filter *f =
      l->literal ? fcarry_compose(l, r, !root) : (root ? fmask(l, r) : filter_compose(l, r));
  filter_drop(l);
  filter_drop(r);
  return f;
}

struct FilterClause *filter_candidate(Clause *c) {
  unsigned scope = proof_export_profile_scope(2);
  int64_t *v = alloc(c->literals.n, sizeof(*v));
  size_t n = 0, cap = 1;
  while (cap < 2 * c->literals.n + 1)
    cap *= 2;
  bool *occupied = alloc(cap, sizeof(*occupied));
  int64_t *keys = alloc(cap, sizeof(*keys));
  size_t *positions = alloc(cap, sizeof(*positions));
  bool *wanted = alloc(c->literals.n, sizeof(*wanted));
  for (size_t i = 0; i < c->literals.n; ++i) {
    int64_t l = c->literals.v[i];
    size_t at = lrat_hash((uint64_t)l) & (cap - 1);
    while (occupied[at] && keys[at] != l)
      at = (at + 1) & (cap - 1);
    if (!occupied[at]) {
      occupied[at] = true;
      keys[at] = l;
      positions[at] = n;
      v[n++] = l;
    }
    if (c->goal_bits && (c->goal_bits[i / 64] & (UINT64_C(1) << (i % 64))))
      wanted[positions[at]] = true;
  }
  free(occupied);
  free(keys);
  free(positions);
  filter_candidate_build = true;
  struct FilterClause *fc = alloc(1, sizeof(*fc));
  bool targeted = lrat_state.options.optimized && lrat_state.goals_planned && n >= 2;
  for (size_t i = 0; i < n; ++i)
    targeted &= !lrat_constant_literal(v[i]);
  if (targeted) {
    /* Distinct SAT IDs may name the same kernel expression. Keep the
     * established alias/idempotence path for those clauses. */
    Symbol *seen = alloc(cap, sizeof(*seen));
    for (size_t i = 0; i < n; ++i) {
      Filter *l = filter_literal(filter_neg(v[i]));
      size_t at = lrat_hash(l->s) & (cap - 1);
      while (seen[at] && seen[at] != l->s)
        at = (at + 1) & (cap - 1);
      if (seen[at])
        targeted = false;
      else
        seen[at] = l->s;
      filter_drop(l);
    }
    free(seen);
  }
  if (targeted) {
    int64_t *ordered = alloc(n, sizeof(*ordered));
    size_t active = 0;
    for (size_t i = 0; i < n; ++i)
      if (wanted[i])
        ordered[active++] = v[i];
    size_t at = active;
    for (size_t i = 0; i < n; ++i)
      if (!wanted[i])
        ordered[at++] = v[i];
    enum SmallMode mode =
        n <= 3 && active > 1 ? filter_small_choose(c, ordered, n, active) : SMALL_GENERIC;
    if (mode != SMALL_GENERIC)
      fc->small = filter_small_build(fc, ordered, n, mode);
    else {
      Filter *rest = (lrat_state.options.embedded && active == n)
                         ? NULL
                         : fcarry_rest(ordered + active, n - active);
      fc->tree = factive_tree(ordered, active, rest, true);
      filter_drop(rest);
    }
    fc->target_layout = true;
    free(ordered);
    if (lrat_state.options.clause_profile)
      fprintf(stderr,
              "Filter layout id=%llu width=%zu outputs=%zu goal_words=%zu small=%u mode=%s\n",
              (unsigned long long)c->id, n, active, c->goal_words, fc->small != NULL,
              lrat_small_mode_name(mode));
  } else if (n == 2 && !lrat_constant_literal(v[0]) && !lrat_constant_literal(v[1]) &&
             lrat_state.options.binary) {
    Filter *a = filter_literal(filter_neg(v[0])), *neg = filter_literal(filter_neg(v[1]));
    Filter *saved = filter_compose(filter_state.cnf, a), *prefix = fclone_composition(saved);
    fc->tree = fmask(neg, prefix);
    filter_drop(a);
    filter_drop(neg);
    filter_drop(saved);
    filter_drop(prefix);
  } else {
    Filter *r = fbalanced(v, n);
    bool lazy = n >= 2;
    for (size_t i = 0; i < n; ++i)
      lazy &= !lrat_constant_literal(v[i]);
    fc->tree = lazy ? fmask(filter_state.cnf, r) : filter_compose(filter_state.cnf, r);
    filter_drop(r);
  }
  filter_small_plan_forget(c);
  free(v);
  free(wanted);
  filter_candidate_build = false;
  filter_index(fc);
  proof_export_profile_scope(scope);
  return fc;
}

static void findex_walk(struct FilterClause *c, Filter *f, Filter *parent) {
  if (f->left) {
    f->parent = parent;
    findex_walk(c, f->left, f);
    findex_walk(c, f->right, f);
    return;
  }
  size_t i = ++c->index_used, b = lrat_hash(f->s) & (c->index_size - 1);
  c->index[i] = (LeafIndex){f->s, parent, c->buckets[b]};
  c->buckets[b] = i;
}

void filter_index(struct FilterClause *c) {
  if (c->buckets)
    return;
  c->index_size = 1;
  while (c->index_size < 2 * c->tree->leaves)
    c->index_size *= 2;
  c->buckets = alloc(c->index_size, sizeof(*c->buckets));
  c->index = alloc(c->tree->leaves + 1, sizeof(*c->index));
  findex_walk(c, c->tree, NULL);
}

static size_t fselect(struct FilterClause *c, Symbol target) {
  size_t count = 0;
  filter_index(c);
  for (size_t i = c->buckets[lrat_hash(target) & (c->index_size - 1)]; i; i = c->index[i].next)
    if (c->index[i].symbol == target) {
      ++count;
      for (Filter *p = c->index[i].parent; p && !p->selected; p = p->parent)
        p->selected = true;
    }
  return count;
}

/* Factor every occurrence of the output filter out, preserving untouched
 * subtrees. Repeated output literals are absorbed by idempotence. */
static Filter *fcut(Filter *f, Filter *target, Theorem *predicate, bool *found) {
  ++filter_cut_visits;
  if (f->left && !f->selected) {
    *found = false;
    return filter_hold(f);
  }
  f->selected = false;
  if (!f->left) {
    *found = f != filter_state.cnf && f->s == target->s;
    if (*found) {
      Symbol a = target->p;
      *predicate = filter_boolean_law(FL_AND_TRUE, a, Y, Y);
      return NULL;
    }
    return filter_hold(f);
  }
  bool left_target = !f->left->left && f->left != filter_state.cnf && f->left->s == target->s;
  bool right_target = !f->right->left && f->right != filter_state.cnf && f->right->s == target->s;
  if (left_target && !right_target && !f->right->selected) {
    *found = true;
    *predicate = proof_refl(f->p);
    return filter_hold(f->right);
  }
  if (right_target && !left_target && !f->left->selected) {
    *found = true;
    *predicate = proof_equation(proof_instantiate(boolean.commutative, f->left->p, target->p));
    return filter_hold(f->left);
  }
  bool bl, br;
  Theorem el = 0, er = 0;
  Filter *l = fcut(f->left, target, &el, &bl), *r = fcut(f->right, target, &er, &br);
  if (!bl && !br) {
    filter_drop(l);
    filter_drop(r);
    *found = false;
    return filter_hold(f);
  }
  *found = true;
  Filter *s = filter_compose(l, r);
  uint64_t phase = record_proof_input_steps();
  Symbol t = target->p, p = f->left->p, q = f->right->p;
  if (!bl)
    el = proof_refl(p);
  if (!br)
    er = proof_refl(q);
  Theorem e = proof_congruence(boolean.And, el, er);
  uint64_t now = record_proof_input_steps();
  filter_factor_cost[0] += now - phase;
  phase = now;
  Symbol lp = l ? l->p : boolean.True, rp = r ? r->p : boolean.True;
  unsigned flags = (bl ? 1 : 0) | (br ? 2 : 0) | (l ? 4 : 0) | (r ? 8 : 0);
  Theorem law = filter_boolean_law(FL_CUT_BASE + flags, t, lp, rp);
  now = record_proof_input_steps();
  filter_factor_cost[1] += now - phase;
  phase = now;
  e = proof_trans(e, law);
  filter_factor_cost[2] += record_proof_input_steps() - phase;
  *predicate = e;
  filter_drop(l);
  filter_drop(r);
  return s;
}

/* Cofactors and native input chains are evaluated through composition
 * definitions. Do not build predicate normal forms that those consumers never
 * use. Native chains have literal left children, so orientation shuffles need
 * only the already prepared literal forms, not composite forms. */
Filter *filter_compose_unfolded(Filter *l, Filter *r) {
  if (!l)
    return filter_hold(r);
  if (!r)
    return filter_hold(l);
  bool binary = l == filter_state.cnf && r->literal;
  if (binary) {
    Filter *saved = filter_binary_cofactors[r->literal_index];
    if (!saved)
      saved = filter_binary_orientations[r->literal_index];
    if (saved)
      return filter_hold(saved);
  }
  Filter *f = alloc(1, sizeof(*f));
  f->refs = 1;
  f->left = filter_hold(l);
  f->right = filter_hold(r);
  f->leaves = l->leaves + r->leaves;
  f->constants = l->constants || r->constants;
  f->definition = theory_retain(theory_define(l->s, X, r->s));
  f->s = get_thm(f->definition)->out;
  ++filter_state.compositions;
  if (binary)
    filter_binary_orientations[r->literal_index] = filter_hold(f);
  return f;
}

static Theorem fcofactor_application(Filter *l, Filter *r, Filter *out) {
  if (!l)
    return proof_app(Y, X, r ? r->s : Y);
  if (!r)
    return proof_refl(l->s);
  return out->definition;
}

/* Expand the ORIGINAL filters once to prove the conjunction shuffle.
 * Keep the root result unfolded for its immediate zero/complement use.
 * Only internal path steps need the reusable operator application form. */
static Theorem filter_exchange_template;
/* These are literal-pair equations, independent of the clause and RUP mask.
 * Keep only bounded immutable theorem handles, never mutable tree selections. */
enum { FILTER_EXCHANGE_CACHE = 32768 };
typedef struct {Symbol left,target;bool unfolded;Theorem fact;} FilterExchange;
static FilterExchange filter_exchanges[FILTER_EXCHANGE_CACHE];
static uint64_t filter_exchange_hits,filter_exchange_misses;


static Theorem fexchange_derive(Symbol a, Symbol b, Symbol mask) {
  return proof_as_application(filter_boolean_law(FL_CUT_BASE + 14, b, a, mask), boolean.And, b,
                              filter_and(a, mask));
}

static Theorem fexchange(Filter *l, Filter *target, bool unfolded) {
  unsigned slot = unfolded ? 0 : 1;
  if (l == filter_state.cnf && target->cnf_exchange[slot])
    return target->cnf_exchange[slot];
  size_t key=(lrat_hash(l->s)^lrat_hash(target->s+1)^slot)&(FILTER_EXCHANGE_CACHE-1);
  FilterExchange *saved=NULL;
  // No eviction: a recursive cofactor caller can still hold a returned handle
  // while preparing another pair. A full probe window simply stays uncached.
  for(size_t probe=0;probe<8;++probe){
    FilterExchange *entry=filter_exchanges+((key+probe)&(FILTER_EXCHANGE_CACHE-1));
    if(!entry->fact){saved=entry;break;}
    if(entry->left==l->s && entry->target==target->s && entry->unfolded==unfolded){
      ++filter_exchange_hits;return entry->fact;}
  }
  ++filter_exchange_misses;
  ScratchMark mark = theory_scratch_mark();
  if (!filter_exchange_template) {
    static const ProofRecipe recipe = {"filter shuffle with existing applications", .arity = 3,
                                       .derive = fexchange_derive};
    filter_exchange_template = theory_retain(proof_recipe_template(&recipe));
  }
  Theorem d = theory_define(l->s, X, target->s);
  Theorem first = filter_substitute1(l->form, filter_unary_at_filter(l, target),
                                     filter_argument(target, true), d);
  /* Unfold once. The retained shuffle consumes these three application
   * certificates directly, so no equation/congruence/folding round trip. */
  Theorem facts[] = {first, target->form, l->form};
  Symbol packed = term(boolean.Pair, l->p, target->p);
  Theorem result =
      proof_application_instantiate_facts(filter_exchange_template, packed, Y, 3, facts);
  if (!unfolded)
    result = filter_substitute2(target->form, filter_unary_at(target, l->s), proof_app(Y, X, l->s),
                                result);
  if (l == filter_state.cnf)
    target->cnf_exchange[slot] = theory_retain(result);
  if(!saved)return theory_scratch_return(mark,result);
  *saved=(FilterExchange){l->s,target->s,unfolded,theory_retain(result)};
  theory_scratch_reset(mark);return saved->fact;
}

Theorem filter_exchange_law(Filter *outer, Filter *inner) {
  return fexchange(outer, inner, false);
}

static Filter *fcut_function(Filter *f, Filter *target, Theorem *factor, bool root) {
  ++filter_cut_visits;
  f->selected = false;
  if (!f->left) {
    theory_require(f != filter_state.cnf && f->s == target->s, "unique filter target");
    *factor = proof_refl(f->s);
    return NULL;
  }
  bool left =
      f->left->left ? f->left->selected : f->left != filter_state.cnf && f->left->s == target->s;
  if (left) {
    Filter *part = fcut_function(f->left, target, factor, false), *co = filter_compose_unfolded(part, f->right);
    if (!part)
      *factor = f->definition;
    else
      *factor = filter_substitute1(*factor, proof_app(X, X, f->right->s),
                                   fcofactor_application(part, f->right, co), f->definition);
    filter_drop(part);
    theory_require(!root, "CNF root stays outside the target");
    return co;
  }
  Filter *part = fcut_function(f->right, target, factor, false), *co = filter_compose_unfolded(f->left, part);
  Theorem exchange = fexchange(f->left, target, root);
  if (!part) {
    *factor = exchange;
  } else {
    Symbol arg = part->s;
    Theorem x = proof_app(X, X, arg);
    Theorem d = theory_node(get_thm(exchange)->out).definition;
    Theorem value = filter_substitute2(d, x, *factor, f->definition);
    Theorem child = fcofactor_application(f->left, part, co);
    *factor = filter_substitute1(exchange, root ? filter_unary_at(target, arg) : x, child, value);
  }
  filter_drop(part);
  return co;
}

/* These identities are built lazily for each literal pair and then retained.
 * No work is spent on variables whose identities are never used. */
static Theorem filter_pair_template;
static Theorem filter_opposites_template;

static Theorem filter_or_identity_template;
static Theorem filter_or_left_identity_template;

static Theorem fpair_derive(Symbol p, Symbol mask, Symbol unused) {
  (void)unused;
  return proof_as_application(filter_boolean_law(FL_PARTITION, p, mask, Y), boolean.Or,
                              filter_and(p, mask), filter_and(filter_not(p), mask));
}

static Theorem fopposites_derive(Symbol p, Symbol mask, Symbol unused) {
  (void)unused;
  Theorem e = proof_symm(filter_boolean_law(FL_OPPOSITES, p, mask, Y));
  e = proof_trans(e,
                  proof_equation(proof_instantiate3(boolean.associative, p, filter_not(p), mask)));
  return proof_as_application(e, boolean.And, p, filter_and(filter_not(p), mask));
}

static Theorem for_identity_derive(Symbol p, Symbol unused, Symbol unused2) {
  (void)unused;
  (void)unused2;
  return proof_as_application(proof_symm(filter_boolean_law(FL_OR_FALSE, p, Y, Y)), boolean.Or, p,
                              boolean.False);
}

static Theorem for_left_identity_derive(Symbol p, Symbol unused, Symbol unused2) {
  (void)unused;
  (void)unused2;
  Theorem e =
      proof_trans(bool_or_commutative(boolean.False, p), filter_boolean_law(FL_OR_FALSE, p, Y, Y));
  return proof_as_application(proof_symm(e), boolean.Or, boolean.False, p);
}

static Theorem fpair_partition(size_t index) {
  Filter *p = filter_state.literals[index], *n = filter_state.literals[index + 1];
  if (p->partition)
    return p->partition;
  if (lrat_state.options.embedded)
    return fembed_partition(p, n);
  unsigned scope = proof_export_profile_scope(9);
  ScratchMark mark = theory_scratch_mark();
  if (!filter_pair_template) {
    static const ProofRecipe recipe = {"literal filter coverage", .arity = 2,
                                       .derive = fpair_derive};
    filter_pair_template = theory_retain(proof_recipe_template(&recipe));
  }
  Theorem facts[] = {p->form, n->form};
  p->partition =
      theory_retain(proof_application_instantiate_facts(filter_pair_template, p->p, Y, 2, facts));
  theory_scratch_reset(mark);
  proof_export_profile_scope(scope);
  return p->partition;
}

static Theorem fpair_opposites(size_t index) {
  Filter *p = filter_state.literals[index], *n = filter_state.literals[index + 1];
  if (p->opposite_zero)
    return p->opposite_zero;
  if (lrat_state.options.embedded)
    return fembed_opposites(p, n);
  unsigned scope = proof_export_profile_scope(9);
  ScratchMark mark = theory_scratch_mark();
  if (!filter_opposites_template) {
    static const ProofRecipe recipe = {"literal filter annihilation", .arity = 2,
                                       .derive = fopposites_derive};
    filter_opposites_template = theory_retain(proof_recipe_template(&recipe));
  }
  Theorem raw =
      proof_application_instantiate_facts(filter_opposites_template, p->p, Y, 1, &n->form);
  p->opposite_zero = theory_retain(
      filter_substitute2(p->form, filter_unary_at(p, n->s), proof_app(Y, X, n->s), raw));
  theory_scratch_reset(mark);
  proof_export_profile_scope(scope);
  return p->opposite_zero;
}

Theorem filter_pair_refute(size_t index, Symbol mask, Theorem positive, Theorem negative) {
  unsigned scope = proof_export_profile_scope(8);
  Theorem app =
      filter_substitute2(fpair_opposites(index), proof_app(X, X, mask), negative, positive);
  Theorem result =
      filter_substitute2(app, proof_refl(X), proof_refl(mask), proof_app(boolean.False, X, mask));
  proof_export_profile_scope(scope);
  return result;
}

Theorem filter_prepare_output_zero(Filter *pos, Symbol mask, Theorem zero, Theorem base) {
  if (lrat_state.options.optimized && lrat_state.options.embedded && base) {
    // The caller already has M=C(X,M) and False=negative(X,M). Apply
    // positive=diff(C,negative) directly, without constructing positive(X,M)
    // as an intermediate object and passing through an OR partition.
    Filter *neg = filter_state.literals[pos->literal_index ^ 1];
    theory_require(neg != NULL, "opposite filter for direct zero elimination");
    return filter_substitute2(filter_dual_law(pos, neg), base, zero, fdiff_zero(mask));
  }
  bool negative = pos->literal_index & 1;
  size_t pair = pos->literal_index & ~(size_t)1;
  Theorem partition = fpair_partition(pair);
  if (!filter_or_identity_template) {
    static const ProofRecipe recipe = {"filter OR False application", .arity = 1,
                                       .derive = for_identity_derive};
    filter_or_identity_template = theory_retain(proof_recipe_template(&recipe));
  }
  if (negative && !filter_or_left_identity_template) {
    static const ProofRecipe recipe = {"filter False OR application", .arity = 1,
                                       .derive = for_left_identity_derive};
    filter_or_left_identity_template = theory_retain(proof_recipe_template(&recipe));
  }
  Theorem app = proof_app(pos->s, X, mask);
  if (!pos->or_neutral)
    pos->or_neutral = theory_retain(proof_application_instantiate_facts(
        negative ? filter_or_left_identity_template : filter_or_identity_template, pos->s, Y, 0,
        NULL));
  /* Coverage gives mask=Or(output(X,mask),False). Instantiate the neutral
   * identity for the FILTER itself, so SUB2 immediately yields the directed
   * filter law. No equality conversion or symmetry detour is needed. */
  Theorem coverage = filter_substitute1(partition, negative ? zero : app, negative ? app : zero,
                                        lrat_state.options.embedded ? base : proof_app(Y, X, mask));
  Theorem false_at = proof_app(boolean.False, X, mask);
  return filter_substitute2(pos->or_neutral, negative ? false_at : app, negative ? app : false_at,
                            coverage);
}

static Theorem fprepare_output(Filter *pos, Filter *neg, Symbol mask, Theorem false_product) {
  Theorem zero = filter_substitute2(neg->form, filter_unary_at(neg, mask), proof_app(Y, X, mask),
                                    false_product);
  return filter_prepare_output_zero(pos, mask, zero, 0);
}

Orientation *filter_wrapped_orientation(struct FilterClause *c,int64_t lit,Theorem zero) {
  Filter *neg=filter_literal(filter_neg(lit)),*pos=filter_literal(lit),*rest;
  theory_require(fselect(c,neg->s)==1,"native unit unique output filter");
  Theorem factor;
  if(c->tree->left==neg){rest=filter_hold(c->tree->right);factor=c->tree->definition;}
  else rest=fcut_function(c->tree,neg,&factor,false);
  theory_require(rest!=NULL,"native unit nonempty cofactor");
  Orientation *o=alloc(1,sizeof(*o));o->lit=lit;o->tree=rest;
  o->law=theory_retain(fwrapped_output(pos,neg,rest,factor,zero));
  filter_drop(neg);filter_drop(pos);return o;
}

Orientation *filter_orientation(struct FilterClause *c, int64_t lit) {
  for (Orientation *o = c->orientations; o; o = o->next)
    if (o->lit == lit)
      return o;
  theory_require(!c->sealed, "prepared filter output exists");
  if (c->small) {
    unsigned scope = proof_export_profile_scope(6);
    ScratchMark mark = theory_scratch_mark();
    uint64_t start = record_proof_input_steps();
    Orientation *o = alloc(1, sizeof(*o));
    o->lit = lit;
    o->law = theory_retain(filter_small_output(c, lit, &o->tree));
    o->next = c->orientations;
    c->orientations = o;
    uint64_t steps = record_proof_input_steps() - start;
    filter_state.orientation_steps += steps;
    if (lrat_state.options.orientation_profile)
      fprintf(stderr,
              "Filter orientation literal=%lld width=%zu visited=0 created=0 cut=0 finish=%llu "
              "total=%llu\n",
              (long long)lit, filter_small_width(c->small), (unsigned long long)steps,
              (unsigned long long)steps);
    theory_scratch_reset(mark);
    proof_export_profile_scope(scope);
    return o;
  }
  unsigned scope = proof_export_profile_scope(6);
  ScratchMark mark = theory_scratch_mark();
  uint64_t start = record_proof_input_steps(), visits = filter_cut_visits,
           created = filter_state.compositions;
  uint64_t cc[5], fc[3];
  for (size_t i = 0; i < 5; ++i)
    cc[i] = filter_compose_cost[i];
  for (size_t i = 0; i < 3; ++i)
    fc[i] = filter_factor_cost[i];
  Filter *neg = filter_literal(filter_neg(lit)), *pos = filter_literal(lit);
  Theorem factor;
  bool found;
  size_t occurrences = fselect(c, neg->s);
  Filter *s;
  bool directed = occurrences == 1 && c->tree->left == neg;
  if (directed) {
    s = filter_hold(c->tree->right);
    factor = filter_substitute1(c->tree->definition, proof_refl(X), proof_refl(s->s), c->zero);
  } else if (occurrences == 1) {
    s = fcut_function(c->tree, neg, &factor, !c->target_layout);
  } else {
    fensure_form(c->tree);
    s = fcut(c->tree, neg, &factor, &found);
    theory_require(found && s, "filter orientation target");
    Theorem e = proof_trans(filter_form_equation(c->tree, false),
                            proof_congruence(boolean.And, factor, proof_refl(Y)));
    e = proof_trans(e, proof_equation(proof_instantiate3(boolean.associative, neg->p, s->p, Y)));
    e = proof_trans(
        e, proof_congruence(boolean.And, proof_refl(neg->p), filter_form_equation(s, true)));
    factor = proof_as_application(e, boolean.And, neg->p, s->s);
  }
  theory_require(s != NULL, "CNF cofactor");
  uint64_t cut_end = record_proof_input_steps();
  bool function = directed || (occurrences == 1 && c->target_layout);
  Theorem raw = directed ? factor
                         : filter_substitute1(factor, proof_refl(function ? X : neg->p),
                                              proof_refl(s->s), c->zero);
  Orientation *o = alloc(1, sizeof(*o));
  o->lit = lit;
  o->tree = s;
  if (lrat_state.options.optimized) {
    Theorem zero = function ? raw
                            : filter_substitute2(neg->form, filter_unary_at(neg, s->s),
                                                 filter_argument(s, true), raw);
    o->law = theory_retain(filter_dual_finish(pos, neg, s, zero));
  } else
    o->law = theory_retain(function ? filter_prepare_output_zero(pos, s->s, raw, 0)
                                    : fprepare_output(pos, neg, s->s, raw));
  o->next = c->orientations;
  c->orientations = o;
  uint64_t total = record_proof_input_steps() - start;
  filter_state.orientation_steps += total;
  if (lrat_state.options.orientation_profile)
    fprintf(
        stderr,
        "Filter orientation literal=%lld width=%zu visited=%llu created=%llu cut=%llu finish=%llu "
        "total=%llu\n",
        (long long)lit, c->tree->leaves - (lrat_state.options.embedded && c->target_layout ? 0 : 1),
        (unsigned long long)(filter_cut_visits - visits),
        (unsigned long long)(filter_state.compositions - created),
        (unsigned long long)(cut_end - start),
        (unsigned long long)(record_proof_input_steps() - cut_end), (unsigned long long)total);
  if (lrat_state.options.orientation_profile) {
    fprintf(stderr, "Filter detail literal=%lld width=%zu compose", (long long)lit,
            c->tree->leaves - (lrat_state.options.embedded && c->target_layout ? 0 : 1));
    for (size_t i = 0; i < 5; ++i)
      fprintf(stderr, " %llu", (unsigned long long)(filter_compose_cost[i] - cc[i]));
    fprintf(stderr, " factor");
    for (size_t i = 0; i < 3; ++i)
      fprintf(stderr, " %llu", (unsigned long long)(filter_factor_cost[i] - fc[i]));
    fprintf(stderr, "\n");
  }
  filter_drop(neg);
  filter_drop(pos);
  theory_scratch_reset(mark);
  proof_export_profile_scope(scope);
  return o;
}

/* A gated fixed point implies the ordinary signed literal. Cache this per
 * literal, so bridges never expand the CNF formula or the context mask. */
Theorem filter_signed_identity(Filter *f) {
  if (!f->signed_idempotent) {
    bool negative = f->literal_index & 1;
    Filter *p = filter_state.literals[f->literal_index & ~(size_t)1];
    f->signed_idempotent = theory_retain(embed_apply(
        negative ? EMBED_NEGATIVE_SIGNED : EMBED_POSITIVE_SIGNED, p, negative ? f : NULL));
  }
  return f->signed_idempotent;
}

void filter_algebra_begin(void) {
  /* Definitions are created only after recording begins. */
  filter_state.literals = alloc(2 * lrat_state.nvars, sizeof(*filter_state.literals));
  filter_binary_cofactors = alloc(2 * lrat_state.nvars, sizeof(*filter_binary_cofactors));
  filter_binary_orientations = alloc(2 * lrat_state.nvars, sizeof(*filter_binary_orientations));
  filter_literal_prefixes = alloc(2 * lrat_state.nvars, sizeof(*filter_literal_prefixes));
}

void filter_algebra_end(void) {
  if(lrat_state.options.profile)fprintf(stderr,"Filter exchange cache hits %llu; misses %llu; capacity %u\n",
      (unsigned long long)filter_exchange_hits,(unsigned long long)filter_exchange_misses,FILTER_EXCHANGE_CACHE);
  for(size_t i=0;i<FILTER_EXCHANGE_CACHE;++i){theory_release(filter_exchanges[i].fact);filter_exchanges[i]=(FilterExchange){0};}
  filter_exchange_hits=filter_exchange_misses=0;
  for (unsigned i = 0; i < EMBED_LAW_COUNT; ++i) {
    theory_release(embed_templates[i]);
    embed_templates[i] = 0;
  }
  for (size_t i = 0; i < 2 * lrat_state.nvars; ++i) {
    filter_drop(filter_literal_prefixes[i]);
    filter_drop(filter_binary_cofactors[i]);
    filter_drop(filter_binary_orientations[i]);
    filter_drop(filter_state.literals[i]);
  }
  free(filter_literal_prefixes);
  filter_literal_prefixes = NULL;
  free(filter_binary_cofactors);
  filter_binary_cofactors = NULL;
  free(filter_binary_orientations);
  filter_binary_orientations = NULL;
  free(filter_state.literals);
  filter_drop(filter_state.cnf);
  if (lrat_state.options.profile)
    fprintf(stderr, "Filter certificate cache hits %llu; misses %llu; capacity %u\n",
            (unsigned long long)filter_certificate_hits,
            (unsigned long long)filter_certificate_misses, FILTER_CERTIFICATE_CACHE);
  for (size_t i = 0; i < FILTER_CERTIFICATE_CACHE; ++i)
    fcertificate_clear(&filter_certificates[i]);
  filter_certificate_hits = filter_certificate_misses = 0;
  theory_release(filter_compose_template);
  filter_compose_template = 0;
  theory_release(filter_idempotence_template);
  filter_idempotence_template = 0;
  theory_release(filter_mask_right_template);
  filter_mask_right_template = 0;
  theory_release(filter_exchange_template);
  filter_exchange_template = 0;
  theory_release(filter_pair_template);
  filter_pair_template = 0;
  theory_release(filter_opposites_template);
  filter_opposites_template = 0;
  theory_release(filter_or_left_identity_template);
  filter_or_left_identity_template = 0;
  theory_release(filter_or_identity_template);
  filter_or_identity_template = 0;
  theory_release(filter_diff_zero);
  filter_diff_zero = 0;
  filter_carry_first = filter_carry_second = filter_carry_inner = 0;
  flaw_end();
  theory_release(filter_split_templates[0]);
  theory_release(filter_split_templates[1]);
  filter_split_templates[0] = filter_split_templates[1] = 0;
  boolean_lemma_release(filter_split_lemmas[0]);
  boolean_lemma_release(filter_split_lemmas[1]);
  boolean_lemma_release(filter_idempotent_lemma);
  filter_split_lemmas[0] = filter_split_lemmas[1] = filter_idempotent_lemma = NULL;

  filter_cut_visits = 0;
  memset(filter_compose_cost, 0, sizeof(filter_compose_cost));
  memset(filter_factor_cost, 0, sizeof(filter_factor_cost));
}
