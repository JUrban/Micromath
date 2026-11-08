/* Private unary-filter backend. Included by lrat.c to share its checked LRAT
 * parser and dependency plan. All facts are kernel-derived; no admissions. */
#include "prover/core/export.h"
#include "prover/core/recipes.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/meet.h"
typedef struct Filter Filter;
typedef struct FilterProgram FilterProgram;
static void fprogram_drop(FilterProgram *p);
struct SmallClause;
static void fsmall_free(struct SmallClause *s);
typedef struct FilterCarry {
  Symbol u,v;
  Theorem transport,right,neutral;
} FilterCarry;
typedef struct Orientation {
  int64_t lit;
  Filter *tree;
  FilterProgram *program;
  Theorem law;
  struct Orientation *next;
} Orientation;
struct Filter {
  size_t literal_index, leaves;
  bool literal, selected, constants;
  Filter *parent;
  Symbol s, p;
  Theorem form, unary, definition, split[2], cnf_exchange[2], opposite_zero, partition, form_equation[2],
          arguments[2], idempotent, or_neutral;
  Filter *left, *right;
  size_t refs;
  FilterCarry *carry; /* Per-literal schemas, never per literal pair. */
  Symbol carry_pack;
  Theorem carry_p,carry_q,carry_x,carry_value,right_zero,dual;
};
typedef struct LeafIndex {
  Symbol symbol;
  Filter *parent;
  size_t next;
} LeafIndex;
struct FilterClause {
  Filter *tree;
  FilterProgram *program;
  Theorem zero;
  Orientation *orientations;
  size_t *buckets, index_size, index_used;
  LeafIndex *index;
  bool target_layout, sealed;
  struct SmallClause *small;
};
static uint64_t filter_hot_steps, filter_hot_uses, filter_orientation_steps, filter_assumption_steps;
static uint64_t filter_cut_visits, filter_compositions;
static uint64_t filter_replay_tree, filter_replay_orientation, filter_replay_hot, filter_replay_other;
static uint64_t filter_compose_cost[5], filter_factor_cost[3];
static Filter *filter_cnf, **filter_literals;
static Filter **filter_literal_prefixes;
/* Binary orientations share CNF followed by the same antecedent filter.
 * At most one retained cofactor per signed SAT literal. */
static Filter **filter_binary_cofactors, **filter_binary_orientations;
static struct FilterClause **filter_globals;
static Theorem filter_false;
static Theorem fs1(Theorem t, Theorem a, Theorem b, Theorem c) {
  Theorem r = theory_scratch_reserve(1);
  theory_require(rule_substitute1(t, a, b, c, r), "filter SUB1");
  return r;
}
static Theorem fs2(Theorem t, Theorem a, Theorem b, Theorem c) {
  Theorem r = theory_scratch_reserve(1);
  theory_require(rule_substitute2(t, a, b, c, r), "filter SUB2");
  return r;
}
static Symbol fa(Symbol a, Symbol b) { return term(boolean.And, a, b); }
static Symbol fn(Symbol a) { return unary(boolean.Not, a); }
static Filter *fhold(Filter *f) {
  if (f)
    ++f->refs;
  return f;
}
static void fdrop(Filter *f) {
  if (!f || --f->refs)
    return;
  fdrop(f->left);
  fdrop(f->right);
  theory_release(f->form);
  theory_release(f->unary);
  theory_release(f->definition);
  theory_release(f->form_equation[0]);
  theory_release(f->form_equation[1]);
  theory_release(f->opposite_zero);
  theory_release(f->partition);
  theory_release(f->idempotent);
  theory_release(f->or_neutral);
  if(f->carry) {
    theory_release(f->carry->transport);theory_release(f->carry->right);
    theory_release(f->carry->neutral);free(f->carry);
  }
  theory_release(f->carry_p);theory_release(f->carry_q);theory_release(f->carry_x);
  theory_release(f->carry_value);theory_release(f->right_zero);theory_release(f->dual);
  for (int i = 0; i < 2; ++i) {
    theory_release(f->split[i]);
    theory_release(f->cnf_exchange[i]);
    theory_release(f->arguments[i]);
  }
  free(f);
}
/* Preserve both useful views instead of re-deriving the same folding and
 * unfolding equalities at every use of a filter certificate. */
static Theorem fview(Filter *f, bool inverse) {
  if (!f->form_equation[inverse])
    f->form_equation[inverse] =
        theory_retain(inverse ? proof_equation_symm(f->form) : proof_equation(f->form));
  return f->form_equation[inverse];
}
static Theorem f_unary_at(Filter *f, Symbol t) {
  Theorem x = proof_app(X, X, t);
  return fs2(f->unary, x, x, f->unary);
}
static Theorem fargument(Filter *f, bool second) {
  if (!f->arguments[second])
    f->arguments[second] = theory_retain(proof_app(second ? Y : X, X, f->s));
  return f->arguments[second];
}
static Theorem f_unary_at_filter(Filter *f, Filter *argument) {
  Theorem x = fargument(argument, false);
  return fs2(f->unary, x, x, f->unary);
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
/* Fixed schemas are acquired with distinct formal atoms, then retained for
 * the session. Concrete operations never rediscover their Boolean shapes. */
enum FilterLaw {
  FL_INVOLUTION,
  FL_DEMORGAN,
  FL_SOURCE_ZERO,
  FL_FALSE_LEFT,
  FL_AND_TRUE,
  FL_PARTITION,
  FL_OR_FALSE,
  FL_TRUE_LEFT,
  FL_OPPOSITES,
  FL_RIGHT_LEAF,
  FL_CUT_BASE,
  FL_LAW_COUNT = FL_CUT_BASE + 16
};
static BooleanLemma *filter_laws[FL_LAW_COUNT];
static Theorem flaw(enum FilterLaw kind, Symbol a, Symbol b, Symbol c) {
  if (!filter_laws[kind]) {
    Symbol p = unary(boolean.P0, X), q = unary(boolean.P1, X), r = Y, lhs = 0, rhs = 0;
    size_t count = 1;
    switch (kind) {
    case FL_INVOLUTION:
      lhs = p;
      rhs = fn(fn(p));
      break;
    case FL_DEMORGAN:
      lhs = fn(term(boolean.Or, p, q));
      rhs = fa(fn(p), fn(q));
      count = 2;
      break;
    case FL_SOURCE_ZERO:
      lhs = fa(fa(p, q), fn(q));
      rhs = boolean.False;
      count = 2;
      break;
    case FL_FALSE_LEFT:
      lhs = fa(boolean.False, p);
      rhs = boolean.False;
      break;
    case FL_AND_TRUE:
      lhs = p;
      rhs = fa(p, boolean.True);
      break;
    case FL_PARTITION:
      lhs = q;
      rhs = term(boolean.Or, fa(p, q), fa(fn(p), q));
      count = 2;
      break;
    case FL_OR_FALSE:
      lhs = term(boolean.Or, p, boolean.False);
      rhs = p;
      break;
    case FL_TRUE_LEFT:
      lhs = p;
      rhs = fa(boolean.True, p);
      break;
    case FL_RIGHT_LEAF:
      lhs = fa(fa(p, q), r);
      rhs = fa(q, fa(p, r));
      count = 3;
      break;
    case FL_OPPOSITES:
      lhs = fa(fa(p, fn(p)), q);
      rhs = boolean.False;
      count = 2;
      break;
    default: {
      unsigned bits = kind - FL_CUT_BASE;
      bool bl = bits & 1, br = bits & 2, hl = bits & 4, hr = bits & 8;
      Symbol lp = hl ? q : boolean.True, rp = hr ? r : boolean.True;
      lhs = fa(bl ? fa(p, lp) : q, br ? fa(p, rp) : r);
      rhs = fa(p, hl ? (hr ? fa(q, r) : q) : (hr ? r : boolean.True));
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
  return boolean_lemma_apply(
      filter_laws[kind],
      kind >= FL_CUT_BASE || kind == FL_RIGHT_LEAF
          ? 3
          : (kind == FL_DEMORGAN || kind == FL_SOURCE_ZERO || kind == FL_PARTITION || kind == FL_OPPOSITES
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
static uint64_t filter_certificate_hits, filter_certificate_misses;
static FilterCertificate *fcertificate(Filter *l, Filter *r) {
  return &filter_certificates[(hash(l->s) ^ hash(r->s + 1)) & (FILTER_CERTIFICATE_CACHE - 1)];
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
  *c = (FilterCertificate){f->left->s, f->right->s, theory_retain(f->form),
                          theory_retain(f->unary), theory_retain(f->definition),
                          {f->split[0] ? theory_retain(f->split[0]) : 0,
                           f->split[1] ? theory_retain(f->split[1]) : 0},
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
static Theorem fsplit(Filter *f, int side);
static Theorem fcached_idempotent(Filter *f);
static Theorem filter_split_templates[2];
static Theorem fcompose_derive(Symbol a, Symbol b, Symbol mask) {
  Theorem e = proof_equation_symm(proof_instantiate3(boolean.associative, a, b, mask));
  return proof_as_application(e, boolean.And, fa(a, b), mask);
}
static Filter *fcompose(Filter *l, Filter *r) {
  if (!l)
    return fhold(r);
  if (!r)
    return fhold(l);
  bool binary = l == filter_cnf && r->literal && filter_binary_cofactors;
  if (binary && filter_binary_cofactors[r->literal_index])
    return fhold(filter_binary_cofactors[r->literal_index]);
  ScratchMark mark = theory_scratch_mark();
  uint64_t phase = record_proof_input_steps();
  Filter *f = alloc(1, sizeof(*f));
  ++filter_compositions;
  f->refs = 1;
  f->leaves = l->leaves + r->leaves;
  f->constants = l->constants || r->constants;
  f->left = fhold(l);
  f->right = fhold(r);
  FilterCertificate *saved = fcertificate(l, r);
  if (saved->form && saved->left == l->s && saved->right == r->s) {
    ++filter_certificate_hits;
    f->form = theory_retain(saved->form);
    f->unary = theory_retain(saved->unary);
    f->definition = theory_retain(saved->definition);
    f->split[0] = saved->split[0] ? theory_retain(saved->split[0]) : 0;
    f->split[1] = saved->split[1] ? theory_retain(saved->split[1]) : 0;
    for (unsigned i = 0; i < 2; ++i)
      if (saved->arguments[i]) f->arguments[i] = theory_retain(saved->arguments[i]);
    if (saved->idempotent) f->idempotent = theory_retain(saved->idempotent);
    f->s = get_thm(f->definition)->out;
    f->p = get_thm(f->unary)->out;
    if (filter_candidate_build && !f->split[0]) {
      fsplit(f, 0);
      fcertificate_store(f);
    }
    goto done;
  }
  ++filter_certificate_misses;
  f->definition = theory_retain(theory_define(l->s, X, r->s));
  f->s = get_thm(f->definition)->out;
  Theorem pd = theory_define(boolean.And, l->p, r->p);
  f->p = get_thm(pd)->out;
  f->unary = theory_retain(fs2(pd, l->unary, r->unary, pd));
  uint64_t now = record_proof_input_steps();
  filter_compose_cost[0] += now - phase;
  phase = now;
  Theorem first = fs1(l->form, f_unary_at_filter(l, r), fargument(r, true), f->definition);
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
    f->split[0] = theory_retain(
        fs1(fcached_idempotent(l), fargument(r, false), f->definition, f->definition));
  } else
    f->form = theory_retain(proof_application_instantiate_facts(filter_compose_template, packed, Y, 3, facts));
  now = record_proof_input_steps();
  filter_compose_cost[2] += now - phase;
  fcertificate_store(f);
done:
  if (binary)
    filter_binary_cofactors[r->literal_index] = fhold(f);
  theory_scratch_reset(mark);
  return f;
}
static Filter *flift(Symbol s) {
  Theorem d = proof_app(s, boolean.P0, boolean.P1);
  Symbol p = get_thm(d)->out;
  Theorem u = fs2(d, boolean.p0_unary, boolean.p1_unary, d);
  return fleaf(p, u);
}
static Filter *fliteral(int64_t lit) {
  if (constant_literal(lit)) {
    Symbol p = lit ? boolean.True : boolean.False;
    Theorem borrowed = proof_app(p, X, X);
    Theorem u = fs1(borrowed, proof_refl(X), proof_refl(X), proof_refl(p));
    Filter *f = fleaf(p, u);
    f->constants = true;
    return f;
  }
  size_t k = key(lit);
  if (!filter_literals[k]) {
    Filter *pos = filter_literals[k & ~(size_t)1];
    if (!pos) {
      pos = flift(atom_value(lit));
      filter_literals[k & ~(size_t)1] = pos;
      pos->literal = true;
      pos->literal_index = k & ~(size_t)1;
    }
    if (k & 1) {
      Theorem d = theory_define(boolean.Not, pos->p, pos->p);
      filter_literals[k] = fleaf(get_thm(d)->out, fs2(d, pos->unary, pos->unary, d));
      Filter *negative = filter_literals[k];
      /* The operational negative filter is diff(Y,v(X)). Its And form is
       * certified once for the preparation algebra, never expanded by replay. */
      if (!getenv("MICROMATH_FILTER_AND_NEGATIVE")) {
        Theorem expanded = proof_expand(signed_filter(true), Y, pos->p);
        Theorem swapped = proof_equation(proof_instantiate(boolean.commutative, Y, negative->p));
        Theorem form = proof_as_application(proof_trans(expanded, swapped), boolean.And, negative->p, Y);
        theory_release(negative->form);
        negative->form = theory_retain(form);
        negative->s = get_thm(form)->out;
      }
      filter_literals[k]->literal = true;
      filter_literals[k]->literal_index = k;
    }
  }
  return fhold(filter_literals[k]);
}
static int64_t fneg(int64_t l) { return l == 0 ? INT64_MIN : l == INT64_MIN ? 0 : -l; }
/* Fold m=p AND m into m=filter(X,m). */
static Theorem ffold(Filter *f, Symbol m, Theorem absorption) {
  return fs2(f->form, f_unary_at(f, m), proof_app(Y, X, m), absorption);
}
static uint64_t filter_split_calls, filter_split_boolean, filter_split_finish;
static BooleanLemma *filter_split_lemmas[2], *filter_idempotent_lemma;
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
      body = fa(a, Y);
      rhs = fa(a, body);
      atoms[1] = Y;
      count = 2;
    } else {
      body = fa(fa(a, b), Y);
      rhs = fa(kind ? b : a, body);
    }
    theory_require(boolean_equation_acquire(body, rhs, count, atoms, BOOLEAN_DEFAULT_BUDGET, slot) ==
                       BOOLEAN_PROVED,
                   "filter setup schema");
  }
  Symbol args[] = {p, q, Y};
  if (kind == 2)
    args[1] = Y;
  return boolean_lemma_apply(*slot, kind == 2 ? 2 : 3, args);
}
static Theorem fsplit_left_derive(Symbol p, Symbol q, Symbol mask) {
  return proof_as_application(fsetup_identity(0, p, q), boolean.And, p, fa(fa(p, q), mask));
}
static Theorem fsplit_right_derive(Symbol p, Symbol q, Symbol mask) {
  return proof_as_application(fsetup_identity(1, p, q), boolean.And, q, fa(fa(p, q), mask));
}
static Theorem filter_idempotence_template;
static Theorem fidempotent_derive(Symbol p, Symbol mask, Symbol unused) {
  (void)unused;
  return proof_as_application(fsetup_identity(2, p, mask), boolean.And, p, fa(p, mask));
}
static Theorem fcached_idempotent(Filter *f) {
  if (f->idempotent)
    return f->idempotent;
  ScratchMark mark = theory_scratch_mark();
  if (f->left) {
    /* S=L(X,R), S=L(X,S), S=R(X,S) imply S=S(X,S)
     * in one SUB2. Reuse the child certificates already prepared below. */
    Theorem left = fsplit(f, 0), right = fsplit(f, 1);
    f->idempotent = theory_retain(fs2(f->definition, fargument(f, false), right, left));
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
  Theorem raw = proof_application_instantiate_facts(filter_idempotence_template, f->p, Y, 1, &f->form);
  f->idempotent = theory_retain(fs2(f->form, f_unary_at_filter(f, f), fargument(f, true), raw));
  theory_scratch_reset(mark);
  return f->idempotent;
}
static void fsplit_templates_prepare(void) {
  if (!filter_split_templates[0]) {
    static const ProofRecipe left = {"paired filter split left", .arity = 3, .derive = fsplit_left_derive};
    static const ProofRecipe right = {"paired filter split right", .arity = 3, .derive = fsplit_right_derive};
    filter_split_templates[0] = theory_retain(proof_recipe_template(&left));
    filter_split_templates[1] = theory_retain(proof_recipe_template(&right));
  }
}
static void fsplit_finish(Filter *f, const Theorem *raw) {
  Theorem x = fargument(f, false), y = fargument(f, true);
  Filter *children[] = {f->left, f->right};
  for (unsigned i = 0; i < 2; ++i) {
    if (!raw[i])
      continue;
    Theorem p = fs2(children[i]->unary, x, x, children[i]->unary);
    f->split[i] = theory_retain(fs2(children[i]->form, p, y, raw[i]));
  }
}
static Theorem fsplit(Filter *f, int side) {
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
  filter_split_calls += 2;
  filter_split_boolean += middle - begin;
  filter_split_finish += record_proof_input_steps() - middle;
  theory_scratch_reset(mark);
  proof_export_profile_scope(scope);
  return f->split[side];
}
static Theorem fidempotent(Filter *f) {
  unsigned scope = proof_export_profile_scope(3);
  Theorem e = proof_trans(fview(f, false), fsetup_identity(2, f->p, Y));
  e = proof_trans(e, proof_congruence(boolean.And, proof_refl(f->p), fview(f, true)));
  Theorem result = ffold(f, f->s, proof_as_application(e, boolean.And, f->p, f->s));
  proof_export_profile_scope(scope);
  return result;
}
static Filter *fbalanced(const int64_t *v, size_t n) {
  if (!n)
    return NULL;
  if (n == 1)
    return fliteral(fneg(v[0]));
  size_t a = (n + 1) / 2;
  Filter *l = fbalanced(v, a), *r = fbalanced(v + a, n - a), *f = fcompose(l, r);
  fdrop(l);
  fdrop(r);
  return f;
}
static void fclause_free(struct FilterClause *c) {
  if (!c)
    return;
  fsmall_free(c->small);
  while (c->orientations) {
    Orientation *o = c->orientations;
    c->orientations = o->next;
    fdrop(o->tree);
    fprogram_drop(o->program);
    theory_release(o->law);
    free(o);
  }
  fdrop(c->tree);
  fprogram_drop(c->program);
  theory_release(c->zero);
  free(c->buckets);
  free(c->index);
  free(c);
}
static void findex(struct FilterClause *c);
static Theorem filter_mask_right_template;
static Theorem fmask_right_derive(Symbol n, Symbol d, Symbol mask) {
  Theorem reassociate = proof_equation_symm(proof_instantiate3(boolean.associative, n, d, mask));
  return fs1(fsplit_right_derive(n, d, mask), proof_refl(d), reassociate, reassociate);
}
/* Replay needs the root's child-extraction laws, not its predicate normal
 * form or unary certificate. Keep those lazy for any clause size; an alias
 * fallback can construct them later. */
static Filter *fmask(Filter *neg, Filter *prefix) {
  ScratchMark mark = theory_scratch_mark();
  Filter *f = alloc(1, sizeof(*f));
  f->refs = 1; f->leaves = neg->leaves + prefix->leaves;
  f->constants = neg->constants || prefix->constants;
  f->left = fhold(neg); f->right = fhold(prefix);
  f->definition = theory_retain(theory_define(neg->s, X, prefix->s));
  f->s = get_thm(f->definition)->out;
  if (!filter_mask_right_template) {
    static const ProofRecipe recipe = {"composition mask right absorption", .arity = 3,
                                       .derive = fmask_right_derive};
    filter_mask_right_template = theory_retain(proof_recipe_template(&recipe));
  }
  Theorem first = fs1(neg->form, f_unary_at_filter(neg, prefix), fargument(prefix, true), f->definition);
  Theorem facts[] = {first, prefix->form};
  Symbol packed = term(boolean.Pair, neg->p, prefix->p);
  Theorem raw = proof_application_instantiate_facts(filter_mask_right_template, packed, Y, 2, facts);
  Theorem x = fargument(f, false), y = fargument(f, true);
  Theorem p = fs2(prefix->unary, x, x, prefix->unary);
  f->split[1] = theory_retain(fs2(prefix->form, p, y, raw));
  f->split[0] = theory_retain(
      fs1(fcached_idempotent(neg), fargument(prefix, false), f->definition, f->definition));
  ++filter_compositions;
  theory_scratch_reset(mark);
  return f;
}
static void fensure_form(Filter *f) {
  if (f->form) return;
  theory_require(f->left && f->right, "lazy clause root form");
  ScratchMark mark = theory_scratch_mark();
  Filter *l = f->left, *r = f->right;
  Theorem pd = theory_define(boolean.And, l->p, r->p);
  f->p = get_thm(pd)->out;
  f->unary = theory_retain(fs2(pd, l->unary, r->unary, pd));
  Theorem first = fs1(l->form, f_unary_at_filter(l, r), fargument(r, true), f->definition);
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
  f->s = saved->s; f->p = saved->p;
  f->leaves = saved->leaves; f->constants = saved->constants;
  f->left = fhold(saved->left); f->right = fhold(saved->right);
  f->form = theory_retain(saved->form);
  f->unary = theory_retain(saved->unary);
  f->definition = theory_retain(saved->definition);
  f->carry_pack=saved->carry_pack;
  f->carry_p=saved->carry_p?theory_retain(saved->carry_p):0;
  f->carry_q=saved->carry_q?theory_retain(saved->carry_q):0;
  f->carry_x=saved->carry_x?theory_retain(saved->carry_x):0;
  f->carry_value=saved->carry_value?theory_retain(saved->carry_value):0;
  f->right_zero=saved->right_zero?theory_retain(saved->right_zero):0;
  for (unsigned i = 0; i < 2; ++i) {
    if (saved->split[i]) f->split[i] = theory_retain(saved->split[i]);
    if (saved->arguments[i]) f->arguments[i] = theory_retain(saved->arguments[i]);
  }
  return f;
}
#include "filter-carry.inc"
#include "filter-small.inc"
static struct FilterClause *fcandidate(Clause *c) {
  unsigned scope = proof_export_profile_scope(2);
  int64_t *v = alloc(c->literals.n, sizeof(*v));
  size_t n = 0, cap = 1;
  while (cap < 2 * c->literals.n + 1)
    cap *= 2;
  bool *occupied = alloc(cap, sizeof(*occupied));
  int64_t *keys = alloc(cap, sizeof(*keys));
  size_t *positions=alloc(cap,sizeof(*positions));
  bool *wanted=alloc(c->literals.n,sizeof(*wanted));
  for (size_t i = 0; i < c->literals.n; ++i) {
    int64_t l = c->literals.v[i];
    size_t at = hash((uint64_t)l) & (cap - 1);
    while (occupied[at] && keys[at] != l)
      at = (at + 1) & (cap - 1);
    if (!occupied[at]) {
      occupied[at] = true;
      keys[at] = l;
      positions[at]=n;
      v[n++] = l;
    }
    if(c->goal_bits && (c->goal_bits[i/64]&(UINT64_C(1)<<(i%64))))wanted[positions[at]]=true;
  }
  free(occupied);
  free(keys);
  free(positions);
  filter_candidate_build = true;
  struct FilterClause *fc = alloc(1, sizeof(*fc));
  bool targeted=filter_optimized && goals_planned && n>=2;
  for(size_t i=0;i<n;++i)targeted &= !constant_literal(v[i]);
  if(targeted) {
    /* Distinct SAT IDs may name the same kernel expression. Keep the
     * established alias/idempotence path for those clauses. */
    Symbol *seen=alloc(cap,sizeof(*seen));
    for(size_t i=0;i<n;++i) {
      Filter *l=fliteral(fneg(v[i]));size_t at=hash(l->s)&(cap-1);
      while(seen[at] && seen[at]!=l->s)at=(at+1)&(cap-1);
      if(seen[at])targeted=false;else seen[at]=l->s;
      fdrop(l);
    }
    free(seen);
  }
  if(targeted) {
    int64_t *ordered=alloc(n,sizeof(*ordered));size_t active=0;
    for(size_t i=0;i<n;++i)if(wanted[i])ordered[active++]=v[i];
    size_t at=active;
    for(size_t i=0;i<n;++i)if(!wanted[i])ordered[at++]=v[i];
    if(n<=3 && active>1 && !getenv("MICROMATH_FILTER_NO_SMALL"))fc->small=fsmall_build(fc,ordered,n);
    else {
      Filter *rest=fcarry_rest(ordered+active,n-active);
      fc->tree=factive_tree(ordered,active,rest,true);fdrop(rest);
    }
    fc->target_layout=true;free(ordered);
    if(getenv("MICROMATH_FILTER_CLAUSE_PROFILE"))fprintf(stderr,
        "Filter layout id=%llu width=%zu outputs=%zu goal_words=%zu small=%u\n",
        (unsigned long long)c->id,n,active,c->goal_words,fc->small!=NULL);
  } else if (n == 2 && !constant_literal(v[0]) && !constant_literal(v[1]) &&
      getenv("MICROMATH_FILTER_BINARY")) {
    Filter *a = fliteral(fneg(v[0])), *neg = fliteral(fneg(v[1]));
    Filter *saved = fcompose(filter_cnf, a), *prefix = fclone_composition(saved);
    fc->tree = fmask(neg, prefix);
    fdrop(a); fdrop(neg); fdrop(saved); fdrop(prefix);
  } else {
    Filter *r = fbalanced(v, n);
    bool lazy = n >= 2;
    for (size_t i = 0; i < n; ++i) lazy &= !constant_literal(v[i]);
    fc->tree = lazy ? fmask(filter_cnf, r) : fcompose(filter_cnf, r);
    fdrop(r);
  }
  free(v);
  free(wanted);
  filter_candidate_build = false;
  findex(fc);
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
  size_t i = ++c->index_used, b = hash(f->s) & (c->index_size - 1);
  c->index[i] = (LeafIndex){f->s, parent, c->buckets[b]};
  c->buckets[b] = i;
}
static void findex(struct FilterClause *c) {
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
  findex(c);
  for (size_t i = c->buckets[hash(target) & (c->index_size - 1)]; i; i = c->index[i].next)
    if (c->index[i].symbol == target) {
      ++count;
      for (Filter *p = c->index[i].parent; p && !p->selected; p = p->parent)
        p->selected = true;
    }
  return count;
}
/* Input conversion follows the original signed source tree, one local De
 * Morgan proof per node. Return also p=Not(actual source expression). */
static Filter *fsource(Clause *c, size_t at, Theorem *negative) {
  Node n = c->nodes[at];
  Filter *f;
  if (n.left == SIZE_MAX) {
    int64_t lit = n.index == SIZE_MAX ? 0 : c->literals.v[n.index];
    f = fliteral(fneg(lit));
    Filter *atom = flift(n.symbol);
    Symbol actual = n.negative ? fn(atom->p) : atom->p;
    if (f->p == fn(actual))
      *negative = proof_refl(f->p);
    else if (n.negative)
      *negative = flaw(FL_INVOLUTION, atom->p, Y, Y);
    else {
      theory_require(actual == boolean.True && f->p == boolean.False, "constant source complement");
      *negative = flaw(FL_INVOLUTION, boolean.False, Y, Y);
    }
    fdrop(atom);
    return f;
  }
  Theorem nl, nr;
  Filter *l = fsource(c, n.left, &nl), *r = fsource(c, n.right, &nr);
  f = fcompose(l, r);
  Filter *a = flift(c->nodes[n.left].symbol), *b = flift(c->nodes[n.right].symbol), *s = flift(n.symbol);
  Theorem lifted = fs1(n.definition, proof_app(c->nodes[n.left].symbol, boolean.P0, boolean.P1),
                       proof_app(c->nodes[n.right].symbol, boolean.P0, boolean.P1),
                       proof_app(n.symbol, boolean.P0, boolean.P1));
  Theorem e = proof_trans(proof_equation(lifted), signed_expand(n.signs, a->p, b->p));
  e = proof_congruence(boolean.Not, e, e);
  Symbol av = n.signs & 1 ? fn(a->p) : a->p, bv = n.signs & 2 ? fn(b->p) : b->p;
  e = proof_trans(e, flaw(FL_DEMORGAN, av, bv, Y));
  e = proof_trans(e, proof_congruence(boolean.And, proof_symm(nl), proof_symm(nr)));
  *negative = proof_symm(e);
  fdrop(a);
  fdrop(b);
  fdrop(s);
  fdrop(l);
  fdrop(r);
  return f;
}
static void finput(Clause *c) {
  unsigned scope = proof_export_profile_scope(1);
  if (!filter_cnf)
    filter_cnf = flift(cnf);
  ScratchMark mark = theory_scratch_mark();
  Theorem neg;
  Filter *r = fsource(c, c->root, &neg);
  struct FilterClause *fc = alloc(1, sizeof(*fc));
  fc->tree = fcompose(filter_cnf, r);
  Theorem absorption;
  Theorem bc = theory_define(cnf, boolean.P0, boolean.P1), cc = proof_app(c->symbol, boolean.P0, boolean.P1);
  if (c->truth) {
    Theorem tr = fs1(c->truth, proof_app(X, boolean.P0, boolean.P1), proof_app(Y, boolean.P0, boolean.P1),
                     proof_app(boolean.True, boolean.P0, boolean.P1));
    absorption = meet_from_truth(filter_cnf->p, proof_equation(tr));
  } else
    absorption = fs1(c->absorption, bc, cc, bc);
  /* Importer uses signed roots only for leaf clauses. */
  Symbol actual = c->nodes[c->root].negative ? fn(get_thm(cc)->out) : get_thm(cc)->out;
  if (c->nodes[c->root].negative) {
    /* signed negative-unit absorption already refers to the positive atom. */
    Theorem ex = proof_expand(signed_filter(true), filter_cnf->p, get_thm(cc)->out);
    absorption =
        proof_as_application(proof_trans(proof_equation(absorption), ex), boolean.And, filter_cnf->p, actual);
  }
  Symbol n = fn(actual);
  Theorem law = flaw(FL_SOURCE_ZERO, filter_cnf->p, actual, Y);
  law = proof_trans(proof_congruence(boolean.And, proof_equation(absorption), proof_refl(n)), law);
  law = proof_trans(proof_congruence(boolean.And, proof_refl(filter_cnf->p), neg), law);
  Theorem form = proof_trans(fview(fc->tree, false), proof_congruence(boolean.And, law, proof_refl(Y)));
  form = proof_trans(form, flaw(FL_FALSE_LEFT, Y, Y, Y)); /* False AND Y handled below */
  fc->zero = theory_retain(proof_symm(form));
  c->filtered = fc;
  findex(fc);
  fdrop(r);
  theory_scratch_reset(mark);
  proof_export_profile_scope(scope);
}
/* Factor every occurrence of the output filter out, preserving untouched
 * subtrees. Repeated output literals are absorbed by idempotence. */
static Filter *fcut(Filter *f, Filter *target, Theorem *predicate, bool *found) {
  ++filter_cut_visits;
  if (f->left && !f->selected) {
    *found = false;
    return fhold(f);
  }
  f->selected = false;
  if (!f->left) {
    *found = f != filter_cnf && f->s == target->s;
    if (*found) {
      Symbol a = target->p;
      *predicate = flaw(FL_AND_TRUE, a, Y, Y);
      return NULL;
    }
    return fhold(f);
  }
  bool left_target = !f->left->left && f->left != filter_cnf && f->left->s == target->s;
  bool right_target = !f->right->left && f->right != filter_cnf && f->right->s == target->s;
  if (left_target && !right_target && !f->right->selected) {
    *found = true;
    *predicate = proof_refl(f->p);
    return fhold(f->right);
  }
  if (right_target && !left_target && !f->left->selected) {
    *found = true;
    *predicate = proof_equation(proof_instantiate(boolean.commutative, f->left->p, target->p));
    return fhold(f->left);
  }
  bool bl, br;
  Theorem el = 0, er = 0;
  Filter *l = fcut(f->left, target, &el, &bl), *r = fcut(f->right, target, &er, &br);
  if (!bl && !br) {
    fdrop(l);
    fdrop(r);
    *found = false;
    return fhold(f);
  }
  *found = true;
  Filter *s = fcompose(l, r);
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
  Theorem law = flaw(FL_CUT_BASE + flags, t, lp, rp);
  now = record_proof_input_steps();
  filter_factor_cost[1] += now - phase;
  phase = now;
  e = proof_trans(e, law);
  filter_factor_cost[2] += record_proof_input_steps() - phase;
  *predicate = e;
  fdrop(l);
  fdrop(r);
  return s;
}
/* Cofactors are only evaluated through composition definitions. Do not build
 * predicate normal forms that would immediately be unfolded during factoring. */
static Filter *fcofactor(Filter *l, Filter *r) {
  if (!l)
    return fhold(r);
  if (!r)
    return fhold(l);
  bool binary = l == filter_cnf && r->literal;
  if (binary) {
    Filter *saved = filter_binary_cofactors[r->literal_index];
    if (!saved)
      saved = filter_binary_orientations[r->literal_index];
    if (saved)
      return fhold(saved);
  }
  Filter *f = alloc(1, sizeof(*f));
  f->refs = 1;
  f->left = fhold(l);
  f->right = fhold(r);
  f->leaves = l->leaves + r->leaves;
  f->constants = l->constants || r->constants;
  f->definition = theory_retain(theory_define(l->s, X, r->s));
  f->s = get_thm(f->definition)->out;
  ++filter_compositions;
  if (binary)
    filter_binary_orientations[r->literal_index] = fhold(f);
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
static Theorem fexchange_derive(Symbol a, Symbol b, Symbol mask) {
  return proof_as_application(flaw(FL_CUT_BASE + 14, b, a, mask), boolean.And, b, fa(a, mask));
}
static Theorem fexchange(Filter *l, Filter *target, bool unfolded) {
  unsigned slot = unfolded ? 0 : 1;
  if (l == filter_cnf && target->cnf_exchange[slot])
    return target->cnf_exchange[slot];
  ScratchMark mark = theory_scratch_mark();
  if (!filter_exchange_template) {
    static const ProofRecipe recipe = {"filter shuffle with existing applications", .arity = 3,
                                       .derive = fexchange_derive};
    filter_exchange_template = theory_retain(proof_recipe_template(&recipe));
  }
  Theorem d = theory_define(l->s, X, target->s);
  Theorem first = fs1(l->form, f_unary_at_filter(l, target), fargument(target, true), d);
  /* Unfold once. The retained shuffle consumes these three application
   * certificates directly, so no equation/congruence/folding round trip. */
  Theorem facts[] = {first, target->form, l->form};
  Symbol packed = term(boolean.Pair, l->p, target->p);
  Theorem result = proof_application_instantiate_facts(filter_exchange_template, packed, Y, 3, facts);
  if (!unfolded)
    result = fs2(target->form, f_unary_at(target, l->s), proof_app(Y, X, l->s), result);
  if (l == filter_cnf)
    target->cnf_exchange[slot] = theory_retain(result);
  return theory_scratch_return(mark, result);
}
static Filter *fcut_function(Filter *f, Filter *target, Theorem *factor, bool root) {
  ++filter_cut_visits;
  f->selected = false;
  if (!f->left) {
    theory_require(f != filter_cnf && f->s == target->s, "unique filter target");
    *factor = proof_refl(f->s);
    return NULL;
  }
  bool left = f->left->left ? f->left->selected : f->left != filter_cnf && f->left->s == target->s;
  if (left) {
    Filter *part = fcut_function(f->left, target, factor, false), *co = fcofactor(part, f->right);
    if (!part)
      *factor = f->definition;
    else
      *factor = fs1(*factor, proof_app(X, X, f->right->s), fcofactor_application(part, f->right, co),
                    f->definition);
    fdrop(part);
    theory_require(!root, "CNF root stays outside the target");
    return co;
  }
  Filter *part = fcut_function(f->right, target, factor, false), *co = fcofactor(f->left, part);
  Theorem exchange = fexchange(f->left, target, root);
  if (!part) {
    *factor = exchange;
  } else {
    Symbol arg = part->s;
    Theorem x = proof_app(X, X, arg);
    Theorem d = theory_node(get_thm(exchange)->out).definition;
    Theorem value = fs2(d, x, *factor, f->definition);
    Theorem child = fcofactor_application(f->left, part, co);
    *factor = fs1(exchange, root ? f_unary_at(target, arg) : x, child, value);
  }
  fdrop(part);
  return co;
}
/* These identities are built lazily for each literal pair and then retained.
 * No work is spent on variables whose identities are never used. */
static Theorem filter_pair_template, filter_opposites_template;
static Theorem filter_or_identity_template, filter_or_left_identity_template;
static Theorem fpair_derive(Symbol p, Symbol mask, Symbol unused) {
  (void)unused;
  return proof_as_application(flaw(FL_PARTITION, p, mask, Y), boolean.Or, fa(p, mask), fa(fn(p), mask));
}
static Theorem fopposites_derive(Symbol p, Symbol mask, Symbol unused) {
  (void)unused;
  Theorem e = proof_symm(flaw(FL_OPPOSITES, p, mask, Y));
  e = proof_trans(e, proof_equation(proof_instantiate3(boolean.associative, p, fn(p), mask)));
  return proof_as_application(e, boolean.And, p, fa(fn(p), mask));
}
static Theorem for_identity_derive(Symbol p, Symbol unused, Symbol unused2) {
  (void)unused;
  (void)unused2;
  return proof_as_application(proof_symm(flaw(FL_OR_FALSE, p, Y, Y)), boolean.Or, p, boolean.False);
}
static Theorem for_left_identity_derive(Symbol p, Symbol unused, Symbol unused2) {
  (void)unused;
  (void)unused2;
  Theorem e = proof_trans(bool_or_commutative(boolean.False, p), flaw(FL_OR_FALSE, p, Y, Y));
  return proof_as_application(proof_symm(e), boolean.Or, boolean.False, p);
}
static Theorem fpair_partition(size_t index) {
  Filter *p = filter_literals[index], *n = filter_literals[index + 1];
  if (p->partition)
    return p->partition;
  unsigned scope = proof_export_profile_scope(9);
  ScratchMark mark = theory_scratch_mark();
  if (!filter_pair_template) {
    static const ProofRecipe recipe = {"literal filter coverage", .arity = 2, .derive = fpair_derive};
    filter_pair_template = theory_retain(proof_recipe_template(&recipe));
  }
  Theorem facts[] = {p->form, n->form};
  p->partition = theory_retain(proof_application_instantiate_facts(filter_pair_template, p->p, Y, 2, facts));
  theory_scratch_reset(mark);
  proof_export_profile_scope(scope);
  return p->partition;
}
static Theorem fpair_opposites(size_t index) {
  Filter *p = filter_literals[index], *n = filter_literals[index + 1];
  if (p->opposite_zero)
    return p->opposite_zero;
  unsigned scope = proof_export_profile_scope(9);
  ScratchMark mark = theory_scratch_mark();
  if (!filter_opposites_template) {
    static const ProofRecipe recipe = {"literal filter annihilation", .arity = 2,
                                       .derive = fopposites_derive};
    filter_opposites_template = theory_retain(proof_recipe_template(&recipe));
  }
  Theorem raw = proof_application_instantiate_facts(filter_opposites_template, p->p, Y, 1, &n->form);
  p->opposite_zero = theory_retain(fs2(p->form, f_unary_at(p, n->s), proof_app(Y, X, n->s), raw));
  theory_scratch_reset(mark);
  proof_export_profile_scope(scope);
  return p->opposite_zero;
}
static Theorem fpair_refute(size_t index, Symbol mask, Theorem positive, Theorem negative) {
  unsigned scope = proof_export_profile_scope(8);
  Theorem app = fs2(fpair_opposites(index), proof_app(X, X, mask), negative, positive);
  Theorem result = fs2(app, proof_refl(X), proof_refl(mask), proof_app(boolean.False, X, mask));
  proof_export_profile_scope(scope);
  return result;
}
static Theorem fprepare_output_zero(Filter *pos, Symbol mask, Theorem zero) {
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
        negative ? filter_or_left_identity_template : filter_or_identity_template, pos->s, Y, 0, NULL));
  /* Coverage gives mask=Or(output(X,mask),False). Instantiate the neutral
   * identity for the FILTER itself, so SUB2 immediately yields the directed
   * filter law. No equality conversion or symmetry detour is needed. */
  Theorem coverage = fs1(partition, negative ? zero : app, negative ? app : zero, proof_app(Y, X, mask));
  Theorem false_at = proof_app(boolean.False, X, mask);
  return fs2(pos->or_neutral, negative ? false_at : app, negative ? app : false_at, coverage);
}
static Theorem fprepare_output(Filter *pos, Filter *neg, Symbol mask, Theorem false_product) {
  Theorem zero = fs2(neg->form, f_unary_at(neg, mask), proof_app(Y, X, mask), false_product);
  return fprepare_output_zero(pos, mask, zero);
}
static Orientation *forientation(struct FilterClause *c, int64_t lit) {
  for (Orientation *o = c->orientations; o; o = o->next)
    if (o->lit == lit)
      return o;
  theory_require(!c->sealed, "prepared filter output exists");
  if(c->small) {
    unsigned scope=proof_export_profile_scope(6);ScratchMark mark=theory_scratch_mark();
    uint64_t start=record_proof_input_steps();Orientation *o=alloc(1,sizeof(*o));o->lit=lit;
    o->law=theory_retain(fsmall_output(c,lit,&o->tree));o->next=c->orientations;c->orientations=o;
    uint64_t steps=record_proof_input_steps()-start;filter_orientation_steps+=steps;
    if(getenv("MICROMATH_FILTER_ORIENTATION_PROFILE"))fprintf(stderr,
        "Filter orientation literal=%lld width=%zu visited=0 created=0 cut=0 finish=%llu total=%llu\n",
        (long long)lit,c->small->count,(unsigned long long)steps,(unsigned long long)steps);
    theory_scratch_reset(mark);proof_export_profile_scope(scope);return o;
  }
  unsigned scope = proof_export_profile_scope(6);
  ScratchMark mark = theory_scratch_mark();
  uint64_t start = record_proof_input_steps(), visits = filter_cut_visits, created = filter_compositions;
  uint64_t cc[5], fc[3];
  for (size_t i = 0; i < 5; ++i)
    cc[i] = filter_compose_cost[i];
  for (size_t i = 0; i < 3; ++i)
    fc[i] = filter_factor_cost[i];
  Filter *neg = fliteral(fneg(lit)), *pos = fliteral(lit);
  Theorem factor;
  bool found;
  size_t occurrences = fselect(c, neg->s);
  Filter *s;
  bool directed = occurrences == 1 && c->tree->left == neg;
  if (directed) {
    s = fhold(c->tree->right);
    factor = fs1(c->tree->definition, proof_refl(X), proof_refl(s->s), c->zero);
  } else if (occurrences == 1) {
    s = fcut_function(c->tree, neg, &factor, !c->target_layout);
  } else {
    fensure_form(c->tree);
    s = fcut(c->tree, neg, &factor, &found);
    theory_require(found && s, "filter orientation target");
    Theorem e = proof_trans(fview(c->tree, false), proof_congruence(boolean.And, factor, proof_refl(Y)));
    e = proof_trans(e, proof_equation(proof_instantiate3(boolean.associative, neg->p, s->p, Y)));
    e = proof_trans(e, proof_congruence(boolean.And, proof_refl(neg->p), fview(s, true)));
    factor = proof_as_application(e, boolean.And, neg->p, s->s);
  }
  theory_require(s != NULL, "CNF cofactor");
  uint64_t cut_end = record_proof_input_steps();
  bool function=directed || (occurrences==1 && c->target_layout);
  Theorem raw = directed ? factor : fs1(factor, proof_refl(function?X:neg->p), proof_refl(s->s), c->zero);
  Orientation *o = alloc(1, sizeof(*o));
  o->lit = lit;
  o->tree = s;
  if(filter_optimized) {
    Theorem zero=function?raw:fs2(neg->form,f_unary_at(neg,s->s),fargument(s,true),raw);
    o->law=theory_retain(fdual_finish(pos,neg,s,zero));
  }else o->law = theory_retain(function ? fprepare_output_zero(pos, s->s, raw) : fprepare_output(pos, neg, s->s, raw));
  o->next = c->orientations;
  c->orientations = o;
  uint64_t total = record_proof_input_steps() - start;
  filter_orientation_steps += total;
  if (getenv("MICROMATH_FILTER_ORIENTATION_PROFILE"))
    fprintf(stderr,
            "Filter orientation literal=%lld width=%zu visited=%llu created=%llu cut=%llu finish=%llu "
            "total=%llu\n",
            (long long)lit, c->tree->leaves - 1, (unsigned long long)(filter_cut_visits - visits),
            (unsigned long long)(filter_compositions - created), (unsigned long long)(cut_end - start),
            (unsigned long long)(record_proof_input_steps() - cut_end), (unsigned long long)total);
  if (getenv("MICROMATH_FILTER_ORIENTATION_PROFILE")) {
    fprintf(stderr, "Filter detail literal=%lld width=%zu compose", (long long)lit, c->tree->leaves - 1);
    for (size_t i = 0; i < 5; ++i)
      fprintf(stderr, " %llu", (unsigned long long)(filter_compose_cost[i] - cc[i]));
    fprintf(stderr, " factor");
    for (size_t i = 0; i < 3; ++i)
      fprintf(stderr, " %llu", (unsigned long long)(filter_factor_cost[i] - fc[i]));
    fprintf(stderr, "\n");
  }
  fdrop(neg);
  fdrop(pos);
  theory_scratch_reset(mark);
  proof_export_profile_scope(scope);
  return o;
}
static Theorem filter_projection, filter_base;
static Symbol filter_mask;
static void fassumptions(Filter *f, Theorem fact) {
  if (!f->left) {
    if (f == filter_cnf) {
      filter_base = fact;
      return;
    }
    if (f->literal) {
      local[f->literal_index] = fact;
      epoch[f->literal_index] = round_id;
    }
    return;
  }
  unsigned scope = proof_export_profile_scope(5);
  Theorem l = fs1(fsplit(f, 0), filter_projection, fact, fact),
          r = fs1(fsplit(f, 1), filter_projection, fact, fact);
  proof_export_profile_scope(scope);
  fassumptions(f->left, l);
  fassumptions(f->right, r);
}
static uint64_t filter_materialization_steps;
static bool fknown(size_t k) { return epoch[k] == round_id || filter_globals[k]; }
static Theorem fevaluate(Filter *f) {
  if (!f->left) {
    if (f == filter_cnf)
      return filter_base;
    if (f->literal) {
      size_t i = f->literal_index;
      if (epoch[i] != round_id) {
        theory_require(filter_globals[i] != NULL, "filter known leaf");
        uint64_t start = record_proof_input_steps();
        int64_t lit = (int64_t)(i / 2 + 1) * (i & 1 ? -1 : 1);
        Orientation *o = forientation(filter_globals[i], lit);
        theory_require(o->tree == filter_cnf, "global unit cofactor");
        local[i] = fs1(o->law, filter_projection, filter_base, filter_base);
        epoch[i] = round_id;
        filter_materialization_steps += record_proof_input_steps() - start;
      }
      return local[i];
    }
    theory_require(f->p == boolean.True, "identity filter leaf");
    return ffold(f, filter_mask,
                 proof_as_application(flaw(FL_TRUE_LEFT, filter_mask, Y, Y), boolean.And, f->p, filter_mask));
  }
  Theorem l = fevaluate(f->left), r = fevaluate(f->right);
  return fs2(f->definition, filter_projection, r, l);
}
static Theorem fclose_zero(Filter *f, Theorem zero) {
  unsigned scope = proof_export_profile_scope(8);
  Theorem evaluated = fevaluate(f);
  Theorem app = fs2(zero, filter_projection, proof_app(Y, X, filter_mask), evaluated);
  Theorem result = fs2(app, proof_refl(X), proof_refl(filter_mask), proof_app(boolean.False, X, filter_mask));
  proof_export_profile_scope(scope);
  return result;
}
static Theorem ftrue_predicate(Filter *f) {
  if (!f->left) {
    theory_require(f->p == boolean.True, "empty clause predicate");
    return proof_refl(boolean.True);
  }
  Theorem e = proof_congruence(boolean.And, ftrue_predicate(f->left), ftrue_predicate(f->right));
  return proof_trans(e, proof_symm(flaw(FL_AND_TRUE, boolean.True, Y, Y)));
}
static void fregister(Clause *c) {
  bool empty = true;
  for (size_t i = 0; i < c->literals.n; ++i)
    empty &= c->literals.v[i] == 0;
  if (empty) {
    Filter *tree = c->filtered->tree;
    Theorem e = fview(tree, false);
    if (tree != filter_cnf) {
      theory_require(tree->left == filter_cnf, "empty clause CNF factor");
      Theorem pred = proof_congruence(boolean.And, proof_refl(filter_cnf->p), ftrue_predicate(tree->right));
      pred = proof_trans(pred, proof_symm(flaw(FL_AND_TRUE, filter_cnf->p, Y, Y)));
      e = proof_trans(e, proof_congruence(boolean.And, pred, proof_refl(Y)));
    }
    e = proof_trans(e, fview(filter_cnf, true));
    theory_release(filter_false);
    filter_false = theory_retain(proof_trans(c->filtered->zero, e));
    return;
  }
  if (c->literals.n != 1 || constant_literal(c->literals.v[0]))
    return;
  size_t k = key(c->literals.v[0]);
  Filter *literal = fliteral(c->literals.v[0]);
  fdrop(literal);
  if (!filter_globals[k]) {
    filter_globals[k] = alloc(1, sizeof(**filter_globals));
    filter_globals[k]->tree = fhold(c->filtered->tree);
    filter_globals[k]->zero = theory_retain(c->filtered->zero);
  }
  if (filter_globals[k ^ 1]) {
    size_t pos = k & ~(size_t)1;
    int64_t l = (int64_t)(pos / 2 + 1);
    Orientation *op = forientation(filter_globals[pos], l), *on = forientation(filter_globals[pos + 1], -l);
    Symbol m = filter_cnf->s;
    theory_release(filter_false);
    filter_false = theory_retain(fpair_refute(pos, m, op->law, on->law));
  }
}
#include "filter-lifetime.inc"
static void frup(Reader *r, Clause *c, Numbers hints) {
  uint64_t replay_start = record_proof_input_steps(), orientation_start = filter_orientation_steps,
           hot_start = filter_hot_steps;
  ScratchMark mark = theory_scratch_mark();
  ++round_id;
  uint64_t tree_begin = record_proof_input_steps();
  c->filtered = fcandidate(c);
  uint64_t tree_steps = record_proof_input_steps() - tree_begin;
  filter_mask = c->filtered->tree->s;
  filter_projection = proof_app(X, X, filter_mask);
  filter_base = 0;
  uint64_t as = record_proof_input_steps();
  uint64_t split_calls = filter_split_calls, split_bool = filter_split_boolean,
           split_finish = filter_split_finish;
  BooleanProverStats bs = boolean_prover_stats();
  Filter *root_tree = c->filtered->tree;
  uint64_t root_steps = 0;
  if(c->filtered->small) {
    struct SmallClause *s=c->filtered->small;filter_base=s->cnf;
    for(size_t i=0;i<s->count;++i) {
      size_t k=key(-s->literals[i]);local[k]=s->assumptions[i];epoch[k]=round_id;
    }
  } else if (root_tree->left) {
    /* The root's split laws already have exactly the current-mask shape.
     * Re-instantiating them through root idempotence produces the same facts. */
    Theorem left = fsplit(root_tree, 0), right = fsplit(root_tree, 1);
    fassumptions(root_tree->left, left);
    fassumptions(root_tree->right, right);
  } else {
    Theorem root = fidempotent(root_tree);
    root_steps = record_proof_input_steps() - as;
    fassumptions(root_tree, root);
  }
  uint64_t assumption_steps = record_proof_input_steps() - as;
  filter_assumption_steps += assumption_steps;
  if (getenv("MICROMATH_FILTER_CLAUSE_PROFILE")) {
    BooleanProverStats be = boolean_prover_stats();
    fprintf(stderr,
            "Filter setup id=%llu width=%zu tree=%llu root=%llu split_calls=%llu split_boolean=%llu "
            "split_finish=%llu edges=%llu assumptions=%llu bool_builds=%llu bool_hits=%llu bool_work=%llu\n",
            (unsigned long long)c->id, c->literals.n, (unsigned long long)tree_steps,
            (unsigned long long)root_steps, (unsigned long long)(filter_split_calls - split_calls),
            (unsigned long long)(filter_split_boolean - split_bool),
            (unsigned long long)(filter_split_finish - split_finish),
            (unsigned long long)(assumption_steps - root_steps - (filter_split_boolean - split_bool) -
                                 (filter_split_finish - split_finish)),
            (unsigned long long)assumption_steps, (unsigned long long)(be.builds - bs.builds),
            (unsigned long long)(be.cache_hits - bs.cache_hits), (unsigned long long)(be.work - bs.work));
  }
  Theorem contradiction = filter_false ? fclose_zero(filter_cnf, filter_false) : 0;
  for (size_t k = 0; k < 2 * nvars; k += 2)
    if (!contradiction && fknown(k) && fknown(k + 1)) {
      Theorem positive = fevaluate(filter_literals[k]), negative = fevaluate(filter_literals[k + 1]);
      contradiction = fpair_refute(k, filter_mask, positive, negative);
      break;
    }
  for (size_t i = 0; i < hints.n; ++i) {
    if (hints.v[i] < 0)
      fail(r, "RAT unsupported");
    Clause *used = lookup(hints.v[i]);
    if (!used || !used->active || used == c)
      fail(r, "unknown, deleted, or self-referencing hint");
    if (contradiction)
      continue;
    int64_t unit = 0;
    bool sat = false, multiple = false;
    for (size_t j = 0; j < used->literals.n; ++j) {
      int64_t lit = used->literals.v[j];
      if (lit == INT64_MIN) {
        sat = true;
        break;
      }
      if (lit == 0)
        continue;
      if (fknown(key(lit))) {
        sat = true;
        break;
      }
      if (!fknown(key(-lit))) {
        if (unit && unit != lit)
          multiple = true;
        unit = lit;
      }
    }
    if (sat) {
      ++skipped_count;
      continue;
    }
    if (multiple)
      fail(r, "hint is neither unit nor conflicting");
    theory_require(used->filtered && (used->filtered->zero || used->filtered->sealed), "filter input certificate");
    if (!unit) {
      theory_require(used->filtered->zero, "prepared filter conflict exists");
      contradiction = used->filtered->sealed
          ? fprogram_close(used->filtered->program, used->filtered->zero)
          : fclose_zero(used->filtered->tree, used->filtered->zero);
      ++conflict_count;
    } else {
      Orientation *o = forientation(used->filtered, unit);
      unsigned scope = proof_export_profile_scope(7);
      uint64_t start = record_proof_input_steps(), materialized = filter_materialization_steps;
      Theorem v = o->program ? fprogram_evaluate(o->program) : fevaluate(o->tree);
      local[key(unit)] = fs1(o->law, filter_projection, v, v);
      uint64_t steps = record_proof_input_steps() - start - (filter_materialization_steps - materialized);
      theory_require((o->program ? o->program->constants || steps == o->program->leaves
                                 : o->tree->constants || steps == o->tree->leaves), "filter width application count");
      filter_hot_steps += steps;
      ++filter_hot_uses;
      epoch[key(unit)] = round_id;
      ++unit_count;
      proof_export_profile_scope(scope);
    }
  }
  if (!contradiction)
    fail(r, "RUP hints do not establish a contradiction");
  c->filtered->zero = theory_retain(contradiction);
  fregister(c);
  if (!c->literals.n) {
    theory_release(filter_false);
    filter_false = theory_retain(contradiction);
  }
  fseal_clause(c);
  uint64_t orientations = filter_orientation_steps - orientation_start, hot = filter_hot_steps - hot_start;
  uint64_t total = record_proof_input_steps() - replay_start;
  theory_require(total >= tree_steps + assumption_steps + orientations + hot, "filter phase accounting");
  filter_replay_tree += tree_steps;
  filter_replay_orientation += orientations;
  filter_replay_hot += hot;
  filter_replay_other += total - tree_steps - assumption_steps - orientations - hot;
  theory_scratch_reset(mark);
}
static Theorem ffinish(void) {
  theory_require(filter_false, "filter final contradiction");
  Symbol pair = term(boolean.Pair, X, Y);
  Theorem bp = fs2(theory_define(cnf, boolean.P0, boolean.P1), proof_app(boolean.P0, pair, boolean.True),
                   proof_app(boolean.P1, pair, boolean.True), proof_refl(cnf));
  Theorem identity = proof_instantiate(boolean.identity, cnf, Y);
  Theorem v = fs2(filter_cnf->form, bp, proof_app(Y, pair, boolean.True), identity);
  Theorem z = fs1(filter_false, proof_app(X, pair, boolean.True), proof_app(Y, pair, boolean.True),
                  proof_app(boolean.False, pair, boolean.True));
  return fs2(v, proof_refl(pair), proof_refl(boolean.True), z);
}
