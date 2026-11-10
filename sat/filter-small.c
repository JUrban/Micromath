#define _POSIX_C_SOURCE 200809L
#include "filter-internal.h"

struct SmallClause;

/* Joint binary/ternary preparation. All templates are recorded, per literal;
 * pair-specific evaluation belongs to the clause and is retained explicitly. */
typedef struct {
  Symbol p, s;
  Theorem form, un, idem, dual;
} SmallLit;

typedef struct {
  Symbol s, u, v, k;
  Theorem def, normal, cfix, meet, transport, reverse, reverse_def, x, p, q, g, h, py, rf, zero, xd,
      right_zero;
} SmallPrefix;

static Symbol small_projp;
static Symbol small_projq;
static Symbol small_generic_c;
static Symbol small_generic_h;

static SmallLit small_cnf;

static Theorem small_unary(SmallLit *l, Symbol arg) {
  Theorem x = proof_app(X, X, arg);
  return filter_substitute2(l->un, x, x, l->un);
}

static SmallPrefix small_prefix_prepare(SmallLit *n) {
  SmallPrefix d = {0};
  if (lrat_state.options.embedded) {
    /* The literal already contains C: N(X,C(X,Y))=N(X,Y). */
    Theorem app = theory_define(n->s, X, small_cnf.s);
    Theorem form = filter_substitute1(n->form, small_unary(n, small_cnf.s),
                                      filter_argument(filter_state.cnf, true), app);
    Theorem e = proof_trans(proof_equation(form),
                            proof_congruence(boolean.And, proof_refl(n->p),
                                             filter_form_equation(filter_state.cnf, false)));
    /* Expose only C in the gated predicate; the remaining atom stays opaque. */
    Symbol atom = get_thm(theory_node(n->p).definition)->y;
    Symbol atoms[] = {small_cnf.p, atom, Y};
    e = proof_trans(
        proof_equation(n->form),
        proof_trans(boolean_equation(filter_and(n->p, Y), get_thm(e)->f, 3, atoms), proof_symm(e)));
    d.def = proof_as_application(e, n->s, X, small_cnf.s);
  } else
    d.def = theory_define(n->s, X, small_cnf.s);
  d.s = get_thm(d.def)->out;
  d.normal =
      filter_substitute1(n->form, small_unary(n, small_cnf.s), proof_app(Y, X, small_cnf.s), d.def);
  Symbol args[] = {n->p, small_cnf.s};
  Symbol body = filter_and(args[0], args[1]);
  Theorem e = boolean_equation(body, filter_and(small_cnf.s, body), 2, args);
  e = proof_trans(proof_equation(d.normal), e);
  e = proof_trans(e, proof_congruence(boolean.And, proof_refl(small_cnf.s),
                                      proof_symm(proof_equation(d.normal))));
  d.meet = proof_as_application(e, boolean.And, small_cnf.s, d.s);
  /* C(D)=D, by expanding C and the small_prefix_prepare once. */
  Symbol full = filter_and(n->p, filter_and(small_cnf.p, Y)), atoms[] = {n->p, small_cnf.p, Y};
  e = proof_trans(proof_equation(d.normal),
                  proof_congruence(boolean.And, proof_refl(n->p), proof_equation(small_cnf.form)));
  Theorem f = proof_trans(e, boolean_equation(full, filter_and(small_cnf.p, full), 3, atoms));
  f = proof_trans(f, proof_congruence(boolean.And, proof_refl(small_cnf.p), proof_symm(e)));
  d.cfix = filter_substitute2(small_cnf.form, small_unary(&small_cnf, d.s), proof_app(Y, X, d.s),
                              proof_as_application(f, boolean.And, small_cnf.p, d.s));
  /* Per-literal transport: (D(X,P) AND Q)=N(X,C(X,P) AND Q). */
  Theorem ud = theory_define(d.s, X, small_projp);
  d.u = get_thm(ud)->out;
  Theorem vdef = theory_define(boolean.And, d.u, small_projq);
  d.v = get_thm(vdef)->out;
  Theorem c_at = theory_define(small_cnf.s, X, small_projp);
  Theorem n_at = filter_substitute1(d.def, proof_app(X, X, small_projp), c_at, ud);
  Theorem uform = filter_substitute1(n->form, small_unary(n, small_generic_c),
                                     proof_app(Y, X, small_generic_c), n_at);
  e = proof_congruence(boolean.And, proof_equation(uform), proof_refl(small_projq));
  e = proof_trans(e, proof_equation(proof_instantiate3(boolean.associative, n->p, small_generic_c,
                                                       small_projq)));
  d.transport =
      filter_substitute2(n->form, small_unary(n, small_generic_h), proof_app(Y, X, small_generic_h),
                         proof_as_application(e, boolean.And, n->p, small_generic_h));
  d.reverse_def = theory_define(boolean.And, small_projq, d.u);
  Theorem swapped = proof_equation(proof_instantiate(boolean.commutative, small_projq, d.u));
  d.reverse = filter_substitute1(d.transport, proof_refl(X), proof_refl(small_generic_h), swapped);
  /* Everything below depends only on D and the common CNF. */
  d.k = term(boolean.Pair, Y, d.s);
  d.x = proof_app(X, X, d.k);
  d.p = proof_template_substitute(small_projp, X, d.k);
  d.q = proof_template_substitute(small_projq, X, d.k);
  d.g = filter_substitute2(c_at, d.x, d.p, proof_refl(small_cnf.s));
  d.h = filter_substitute2(theory_node(small_generic_h).definition, d.g, d.q, d.meet);
  d.xd = proof_app(X, X, d.s);
  d.py = proof_app(Y, X, d.s);
  d.rf = proof_refl(d.s);
  d.zero = proof_app(boolean.False, X, d.s);
  Symbol only = d.s;
  Theorem dz = boolean_equation(d.s, filter_and(d.s, unary(boolean.Not, boolean.False)), 1, &only);
  dz = proof_trans(dz, proof_symm(proof_expand(signed_filter(true), d.s, boolean.False)));
  d.right_zero = proof_as_application(dz, signed_filter(true), d.s, boolean.False);
  return d;
}

static Theorem small_transport(SmallPrefix *f, SmallPrefix *argument, Theorem meet, bool reverse) {
  Theorem u = filter_substitute2(theory_node(f->u).definition, argument->x, argument->p, f->rf);
  Theorem v = reverse ? filter_substitute2(f->reverse_def, argument->q, u, meet)
                      : filter_substitute2(theory_node(f->v).definition, u, argument->q, meet);
  return filter_substitute1(reverse ? f->reverse : f->transport, argument->x, argument->h, v);
}

typedef struct {
  Symbol u, t, h, r;
  Theorem td, hd, rd, transport, assume, cnf, dual, right_zero;
  Symbol pair_v[3], pair_h[3];
  Theorem pair_transport[3], pair_meet[3];
} SmallTernary;

static Symbol small_context;
static Symbol small_base;
static Symbol small_slot[3];
static Symbol small_base_c;

static Theorem small_at_context(SmallLit *l, Symbol arg) {
  Theorem x = proof_app(X, small_context, arg);
  return filter_substitute2(l->un, x, x, proof_app(l->p, small_context, small_context));
}

static SmallTernary small_ternary_prepare(unsigned i, SmallLit *n, SmallLit *p, SmallPrefix *d) {
  SmallTernary t = {0};
  Theorem ud = theory_define(d->s, small_context, small_base);
  t.u = get_thm(ud)->out;
  Symbol parts[3] = {small_slot[0], small_slot[1], small_slot[2]};
  parts[i] = t.u;
  t.t = filter_and(parts[0], filter_and(parts[1], parts[2]));
  t.td = theory_node(t.t).definition;
  unsigned j = (i + 1) % 3, k = (i + 2) % 3;
  if (j > k) {
    unsigned z = j;
    j = k;
    k = z;
  }
  t.h = filter_and(small_base_c, filter_and(small_slot[j], small_slot[k]));
  t.hd = theory_node(t.h).definition;
  Theorem cbase = theory_node(small_base_c).definition;
  Theorem nd = filter_substitute1(d->def, proof_app(X, small_context, small_base), cbase, ud);
  Theorem uform = filter_substitute1(n->form, small_at_context(n, small_base_c),
                                     proof_app(Y, small_context, small_base_c), nd);
  Theorem forms[3] = {proof_refl(parts[0]), proof_refl(parts[1]), proof_refl(parts[2])};
  forms[i] = proof_equation(uform);
  Theorem expanded =
      proof_congruence(boolean.And, forms[0], proof_congruence(boolean.And, forms[1], forms[2]));
  Symbol np = term(n->p, small_context, small_context);
  Symbol atoms[] = {np, small_base_c, small_slot[j], small_slot[k]};
  Theorem e =
      proof_trans(expanded, boolean_equation(get_thm(expanded)->f, filter_and(np, t.h), 4, atoms));
  t.transport =
      filter_substitute2(n->form, small_at_context(n, t.h), proof_app(Y, small_context, t.h),
                         proof_as_application(e, boolean.And, np, t.h));
  t.assume =
      filter_substitute1(n->idem, proof_app(X, small_context, t.h), t.transport, t.transport);
  /* All placements contain C(X,small_base), hence are fixed by C. */
  Theorem cform = filter_substitute1(small_cnf.form, small_at_context(&small_cnf, small_base),
                                     proof_app(Y, small_context, small_base), cbase);
  Theorem nce = proof_trans(proof_equation(uform),
                            proof_congruence(boolean.And, proof_refl(np), proof_equation(cform)));
  forms[i] = nce;
  expanded =
      proof_congruence(boolean.And, forms[0], proof_congruence(boolean.And, forms[1], forms[2]));
  Symbol cp = term(small_cnf.p, small_context, small_context);
  Symbol catoms[] = {np, cp, small_base, small_slot[j], small_slot[k]};
  e = proof_trans(expanded, boolean_equation(get_thm(expanded)->f,
                                             filter_and(cp, get_thm(expanded)->f), 5, catoms));
  e = proof_trans(e, proof_congruence(boolean.And, proof_refl(cp), proof_symm(expanded)));
  t.cnf = filter_substitute2(small_cnf.form, small_at_context(&small_cnf, t.t),
                             proof_app(Y, small_context, t.t),
                             proof_as_application(e, boolean.And, cp, t.t));
  t.rd = theory_define(p->s, small_context, t.h);
  t.r = get_thm(t.rd)->out;
  Theorem covered = proof_app(Y, small_context, t.h);
  if (lrat_state.options.embedded) {
    Theorem he = proof_congruence(boolean.And, proof_equation(cform),
                                  proof_refl(filter_and(small_slot[j], small_slot[k])));
    Symbol ha[] = {cp, small_base, small_slot[j], small_slot[k]};
    Theorem hfix =
        proof_trans(he, boolean_equation(get_thm(he)->f, filter_and(cp, get_thm(he)->f), 4, ha));
    hfix = proof_trans(hfix, proof_congruence(boolean.And, proof_refl(cp), proof_symm(he)));
    covered = filter_substitute2(small_cnf.form, small_at_context(&small_cnf, t.h), covered,
                                 proof_as_application(hfix, boolean.And, cp, t.h));
  }
  t.dual = filter_substitute1(p->dual, covered, t.transport, t.rd);
  Symbol h = t.h;
  e = boolean_equation(h, filter_and(h, unary(boolean.Not, boolean.False)), 1, &h);
  e = proof_trans(e, proof_symm(proof_expand(signed_filter(true), h, boolean.False)));
  t.right_zero = proof_as_application(e, signed_filter(true), h, boolean.False);
  /* Per-literal pair transport, with the partner left as a generic small_slot.
   */
  for (unsigned k = i + 1; k < 3; ++k) {
    t.pair_v[k] = filter_and(t.u, small_slot[k]);
    t.pair_h[k] = filter_and(small_base_c, small_slot[k]);
    Theorem ve = proof_congruence(boolean.And, proof_equation(uform), proof_refl(small_slot[k]));
    Symbol pa[] = {np, small_base_c, small_slot[k]};
    Theorem pe =
        proof_trans(ve, boolean_equation(get_thm(ve)->f, filter_and(np, t.pair_h[k]), 3, pa));
    t.pair_transport[k] = filter_substitute2(
        n->form, small_at_context(n, t.pair_h[k]), proof_app(Y, small_context, t.pair_h[k]),
        proof_as_application(pe, boolean.And, np, t.pair_h[k]));
    pe = proof_trans(
        ve, boolean_equation(get_thm(ve)->f, filter_and(small_base_c, get_thm(ve)->f), 3, pa));
    pe = proof_trans(pe, proof_congruence(boolean.And, proof_refl(small_base_c), proof_symm(ve)));
    t.pair_meet[k] = proof_as_application(pe, boolean.And, small_base_c, t.pair_v[k]);
  }
  return t;
}

typedef struct {
  Theorem *v;
  size_t n, cap;
} SmallOwner;

static Theorem small_keep(SmallOwner *o, Theorem t) {
  if (!t)
    return 0;
  if (o->n == o->cap) {
    size_t cap = o->cap ? 2 * o->cap : 32;
    Theorem *v = realloc(o->v, cap * sizeof(*v));
    theory_require(v != NULL, "small proof ownership");
    o->v = v;
    o->cap = cap;
  }
  return o->v[o->n++] = theory_retain(t);
}

static void small_keep_fields(SmallOwner *o, Theorem **fields, size_t n) {
  for (size_t i = 0; i < n; ++i)
    *fields[i] = small_keep(o, *fields[i]);
}

static void small_release(SmallOwner *o) {
  for (size_t i = 0; i < o->n; ++i)
    theory_release(o->v[i]);
  free(o->v);
}

typedef struct {
  SmallOwner owner;
  Filter *pos, *neg;
  SmallLit p, n;
  SmallPrefix d;
  SmallTernary t[3];
  bool ready[3];
  Symbol ka;
  Theorem kap, kaq, ka_data, ka_tail, ka_false, ka_refl, base_un, slot_un, base_ka, slot_ka;
} SmallLiteral;

struct SmallClause {
  bool cheap;
  Filter *cheap_neg[3];
  Theorem cheap_direction[3];
  SmallOwner owner;
  size_t count;
  int64_t literals[3];
  SmallLiteral *literal[3];
  Theorem assumptions[3], cnf, oriented[2];
  Symbol pack;
  Theorem xarg, xp, eval[4], ue[3], inner[3], te[3], pair[3], he[3], rp, fp, ge, small_h[3];
  Filter *cofactor[3];
};

static SmallLiteral **filter_small_literals;

static SmallOwner small_globals;

static Theorem small_cnf_ref;

static void small_init(void) {
  if (small_globals.n)
    return;
  small_cnf = (SmallLit){filter_state.cnf->p,
                         filter_state.cnf->s,
                         filter_state.cnf->form,
                         filter_state.cnf->unary,
                         0,
                         0};
  small_projp = unary(boolean.P0, Y);
  small_projq = unary(boolean.P1, Y);
  small_generic_c = term(filter_state.cnf->s, X, small_projp);
  small_generic_h = filter_and(small_generic_c, small_projq);
  small_context = unary(boolean.P0, X);
  Symbol tail = unary(boolean.P1, X);
  small_base = unary(boolean.P0, tail);
  small_slot[0] = unary(boolean.P1, tail);
  small_slot[1] = small_projp;
  small_slot[2] = small_projq;
  small_base_c = term(filter_state.cnf->s, small_context, small_base);
  Symbol symbols[] = {small_projp, small_projq,   small_generic_c, small_generic_h, small_context,
                      small_base,  small_slot[0], small_slot[1],   small_slot[2],   small_base_c};
  for (size_t i = 0; i < sizeof(symbols) / sizeof(*symbols); ++i)
    small_keep(&small_globals, proof_refl(symbols[i]));
  small_cnf_ref = small_keep(&small_globals, proof_refl(filter_state.cnf->s));
}

static SmallLiteral *small_literal(int64_t literal, unsigned position, bool ternary) {
  small_init();
  Filter *neg = filter_literal(filter_neg(literal)), *pos = filter_literal(literal);
  size_t key = neg->literal_index;
  if (!filter_small_literals)
    filter_small_literals = alloc(2 * lrat_state.nvars, sizeof(*filter_small_literals));
  SmallLiteral *s = filter_small_literals[key];
  if (!s) {
    s = alloc(1, sizeof(*s));
    filter_small_literals[key] = s;
    s->neg = filter_hold(neg);
    s->pos = filter_hold(pos);
    Filter *prefix = filter_literal_prefix(literal);
    filter_drop(prefix);
    s->n = (SmallLit){neg->p, neg->s, neg->form, neg->unary, filter_cached_idempotent(neg), 0};
    s->p = (SmallLit){pos->p, pos->s, pos->form, pos->unary, 0, filter_dual_law(pos, neg)};
    s->d = small_prefix_prepare(&s->n);
    SmallPrefix *d = &s->d;
    Theorem *fields[] = {&d->def,     &d->normal,      &d->cfix, &d->meet, &d->transport,
                         &d->reverse, &d->reverse_def, &d->x,    &d->p,    &d->q,
                         &d->g,       &d->h,           &d->py,   &d->rf,   &d->zero,
                         &d->xd,      &d->right_zero};
    small_keep_fields(&s->owner, fields, sizeof(fields) / sizeof(*fields));
  }
  if (ternary && !s->ready[position]) {
    s->t[position] = small_ternary_prepare(position, &s->n, &s->p, &s->d);
    SmallTernary *t = &s->t[position];
    Theorem *fields[] = {&t->td,     &t->hd,  &t->rd,   &t->transport,
                         &t->assume, &t->cnf, &t->dual, &t->right_zero};
    small_keep_fields(&s->owner, fields, sizeof(fields) / sizeof(*fields));
    for (unsigned i = 0; i < 3; ++i) {
      t->pair_transport[i] = small_keep(&s->owner, t->pair_transport[i]);
      t->pair_meet[i] = small_keep(&s->owner, t->pair_meet[i]);
    }
    s->ready[position] = true;
  }
  if (ternary && position == 0 && !s->ka) {
    s->ka = term(boolean.Pair, X, s->d.k);
    s->kap = proof_app(boolean.P0, s->d.k, s->d.k);
    s->kaq = proof_app(boolean.P1, s->d.k, s->d.k);
    s->ka_data = proof_app(boolean.P0, s->ka, s->ka);
    s->ka_tail = proof_app(boolean.P1, s->ka, s->ka);
    s->ka_false = proof_app(boolean.False, s->ka, s->ka);
    s->ka_refl = proof_refl(s->ka);
    s->base_un = filter_substitute2(theory_node(small_base).definition, boolean.p1_unary,
                                    boolean.p1_unary, theory_node(small_base).definition);
    s->slot_un = filter_substitute2(theory_node(small_slot[0]).definition, boolean.p1_unary,
                                    boolean.p1_unary, theory_node(small_slot[0]).definition);
    s->base_ka =
        filter_substitute2(theory_node(small_base).definition, s->ka_tail, s->ka_tail, s->kap);
    s->slot_ka =
        filter_substitute2(theory_node(small_slot[0]).definition, s->ka_tail, s->ka_tail, s->kaq);
    Theorem *fields[] = {&s->kap,     &s->kaq,     &s->ka_data, &s->ka_tail, &s->ka_false,
                         &s->ka_refl, &s->base_un, &s->slot_un, &s->base_ka, &s->slot_ka};
    small_keep_fields(&s->owner, fields, sizeof(fields) / sizeof(*fields));
  }
  filter_drop(pos);
  filter_drop(neg);
  return s;
}

static Filter *small_composition(Filter *l, Filter *r, Theorem definition) {
  Filter *f = alloc(1, sizeof(*f));
  f->refs = 1;
  f->left = filter_hold(l);
  f->right = filter_hold(r);
  f->leaves = l->leaves + r->leaves;
  f->constants = l->constants || r->constants;
  f->definition = theory_retain(definition);
  f->s = get_thm(definition)->out;
  ++filter_state.compositions;
  return f;
}

static void small_cofactor(struct SmallClause *s, unsigned i) {
  if (s->cofactor[i])
    return;
  SmallOwner *o = &s->owner;
  SmallTernary *t = &s->literal[i]->t[i];
  unsigned j = (i + 1) % 3, k = (i + 2) % 3;
  if (j > k) {
    unsigned z = j;
    j = k;
    k = z;
  }
  if (!s->ge)
    s->ge = small_keep(o, filter_substitute2(theory_node(small_base_c).definition, s->xp,
                                             s->eval[0], small_cnf_ref));
  if (!s->small_h[k])
    s->small_h[k] =
        small_keep(o, filter_substitute2(theory_node(s->literal[0]->t[0].pair_h[k]).definition,
                                         s->ge, s->eval[k + 1], s->literal[k]->d.meet));
  if (!s->pair[i])
    s->pair[i] = small_keep(o, theory_define(boolean.And, s->literal[j]->d.s, s->literal[k]->d.s));
  SmallTernary *tj = &s->literal[j]->t[j];
  Theorem v = (j == 1 && k == 2) ? s->inner[1]
                                 : filter_substitute2(theory_node(tj->pair_v[k]).definition,
                                                      s->ue[j], s->eval[k + 1], s->pair[i]);
  Theorem composition = filter_substitute1(tj->pair_transport[k], s->xp, s->small_h[k], v);
  Theorem meet = filter_substitute1(tj->pair_meet[k], s->ge, v, v);
  Theorem pair = i ? filter_substitute2(theory_node(get_thm(t->hd)->y).definition, s->eval[j + 1],
                                        s->eval[k + 1], s->pair[i])
                   : s->inner[0];
  s->he[i] = small_keep(o, filter_substitute2(t->hd, s->ge, pair, meet));
  Filter *prefix = filter_literal_prefix(s->literals[k]);
  s->cofactor[i] = small_composition(s->literal[j]->neg, prefix, composition);
  filter_drop(prefix);
}

/* Joint binary preparation using global schemas and ordinary literal facts.
 * There is no additional per-literal prefix or positional package. */
static Theorem cheap_binary[2];

static Theorem cheap_binary_0(Symbol p, Symbol q, Symbol y) {
  Symbol a[] = {p, q, y}, m = filter_and(filter_and(p, y), filter_and(q, y));
  return proof_as_application(boolean_equation(m, filter_and(p, filter_and(q, y)), 3, a),
                              boolean.And, p, filter_and(q, y));
}

static Theorem cheap_binary_1(Symbol p, Symbol q, Symbol y) {
  Symbol a[] = {p, q, y}, m = filter_and(filter_and(p, y), filter_and(q, y));
  return proof_as_application(boolean_equation(m, filter_and(q, filter_and(p, y)), 3, a),
                              boolean.And, q, filter_and(p, y));
}

static void cheap_templates(void) {
  static const ProofRecipe recipes[] = {
      {"filter binary direction 0", .arity = 3, .derive = cheap_binary_0},
      {"filter binary direction 1", .arity = 3, .derive = cheap_binary_1}};
  if (!cheap_binary[0])
    for (unsigned i = 0; i < 2; ++i)
      cheap_binary[i] = theory_retain(proof_recipe_template(recipes + i));
}

static struct SmallClause *small_light(struct FilterClause *clause, const int64_t *v) {
  cheap_templates();
  struct SmallClause *s = alloc(1, sizeof(*s));
  s->count = 2;
  s->cheap = true;
  SmallOwner *o = &s->owner;
  for (size_t i = 0; i < 2; ++i) {
    s->literals[i] = v[i];
    s->cheap_neg[i] = filter_literal(filter_neg(v[i]));
  }
  for (size_t i = 0; i < 2; ++i)
    s->cofactor[i] = filter_hold(s->cheap_neg[1 - i]);
  Theorem facts[] = {s->cheap_neg[0]->form, s->cheap_neg[1]->form,
                     theory_define(boolean.And, s->cheap_neg[0]->s, s->cheap_neg[1]->s)},
          raw[2];
  proof_applications_instantiate_facts(2, cheap_binary,
                                       term(boolean.Pair, s->cheap_neg[0]->p, s->cheap_neg[1]->p),
                                       Y, 3, facts, raw);
  for (size_t i = 0; i < 2; ++i) {
    Filter *f = s->cheap_neg[i], *co = s->cofactor[i];
    s->cheap_direction[i] = small_keep(o, filter_substitute2(f->form, filter_unary_at_filter(f, co),
                                                             filter_argument(co, true), raw[i]));
    s->assumptions[i] =
        small_keep(o, filter_substitute1(filter_cached_idempotent(f), filter_argument(co, false),
                                         s->cheap_direction[i], s->cheap_direction[i]));
  }
  s->cnf = small_keep(o, filter_substitute1(filter_cnf_fixed(s->cheap_neg[0]),
                                            filter_argument(s->cofactor[0], false),
                                            s->cheap_direction[0], s->cheap_direction[0]));
  clause->tree = small_composition(s->cheap_neg[0], s->cofactor[0], s->cheap_direction[0]);
  return s;
}

static Theorem cheap_output(struct SmallClause *s, unsigned i, Theorem zero, Filter **mask) {
  *mask = filter_hold(s->cofactor[i]);
  Theorem denied =
      filter_substitute1(s->cheap_direction[i], proof_refl(X), proof_refl((*mask)->s), zero);
  Filter *pos = filter_literal(s->literals[i]);
  Theorem result = filter_dual_finish(pos, s->cheap_neg[i], *mask, denied);
  filter_drop(pos);
  return result;
}

struct SmallClause *filter_small_build(struct FilterClause *clause, const int64_t *v, size_t n,
                                       enum SmallMode mode) {
  if (mode == SMALL_LIGHT)
    return small_light(clause, v);
  struct SmallClause *s = alloc(1, sizeof(*s));
  s->count = n;
  SmallOwner *o = &s->owner;
  for (size_t i = 0; i < n; ++i) {
    s->literals[i] = v[i];
    s->literal[i] = small_literal(v[i], i, n == 3);
  }
  if (n == 2) {
    SmallPrefix *a = &s->literal[0]->d, *b = &s->literal[1]->d;
    Theorem md = theory_define(boolean.And, a->s, b->s);
    s->oriented[0] = small_keep(o, small_transport(a, b, md, false));
    s->oriented[1] = small_keep(o, small_transport(b, a, md, true));
    for (unsigned i = 0; i < 2; ++i)
      s->assumptions[i] =
          small_keep(o, filter_substitute1(s->literal[i]->n.idem, s->literal[1 - i]->d.xd,
                                           s->oriented[i], s->oriented[i]));
    Theorem composed = filter_substitute2(a->def, b->xd, b->cfix, s->oriented[0]);
    s->cnf = small_keep(o, filter_substitute1(a->cfix, b->xd, composed, composed));
    Filter *tail = filter_literal_prefix(v[1]);
    clause->tree = small_composition(s->literal[0]->neg, tail, s->oriented[0]);
    filter_drop(tail);
    return s;
  }
  SmallLiteral *a = s->literal[0];
  Theorem pack = theory_define(boolean.Pair, s->literal[1]->d.s, s->literal[2]->d.s);
  s->pack = get_thm(pack)->out;
  s->xarg = small_keep(o, proof_app(X, a->ka, s->pack));
  Theorem yp = proof_app(Y, a->ka, s->pack);
  s->xp = small_keep(o, filter_substitute2(boolean.p0_unary, s->xarg, s->xarg, a->ka_data));
  Theorem bp = filter_substitute1(boolean.pair1, pack, pack,
                                  proof_app(X, s->literal[1]->d.s, s->literal[2]->d.s));
  Theorem bq = filter_substitute1(boolean.pair2, pack, pack,
                                  proof_app(Y, s->literal[1]->d.s, s->literal[2]->d.s));
  s->eval[0] = small_keep(o, filter_substitute2(a->base_un, s->xarg, s->xarg, a->base_ka));
  s->eval[1] = small_keep(o, filter_substitute2(a->slot_un, s->xarg, s->xarg, a->slot_ka));
  s->eval[2] = small_keep(o, filter_substitute2(theory_node(small_slot[1]).definition, yp, yp, bp));
  s->eval[3] = small_keep(o, filter_substitute2(theory_node(small_slot[2]).definition, yp, yp, bq));
  for (unsigned i = 0; i < 3; ++i)
    s->ue[i] = small_keep(o, filter_substitute2(theory_node(s->literal[i]->t[i].u).definition,
                                                s->xp, s->eval[0], s->literal[i]->d.rf));
  s->pair[0] = small_keep(o, theory_define(boolean.And, s->literal[1]->d.s, s->literal[2]->d.s));
  Theorem md = theory_define(boolean.And, a->d.s, get_thm(s->pair[0])->out);
  for (unsigned i = 0; i < 3; ++i) {
    SmallTernary *t = &s->literal[i]->t[i];
    Theorem args[3] = {s->eval[1], s->eval[2], s->eval[3]};
    args[i] = s->ue[i];
    s->inner[i] = small_keep(o, filter_substitute2(theory_node(get_thm(t->td)->y).definition,
                                                   args[1], args[2], s->pair[0]));
    s->te[i] = small_keep(o, filter_substitute2(t->td, args[0], s->inner[i], md));
    s->assumptions[i] = small_keep(o, filter_substitute1(t->assume, s->xp, s->te[i], s->te[i]));
  }
  s->cnf = small_keep(o, filter_substitute1(a->t[0].cnf, s->xp, s->te[0], s->te[0]));
  small_cofactor(s, 0);
  Theorem definition = filter_substitute1(a->t[0].transport, s->xp, s->he[0], s->te[0]);
  clause->tree = small_composition(a->neg, s->cofactor[0], definition);
  return s;
}

Theorem filter_small_output(struct FilterClause *c, int64_t lit, Filter **mask) {
  struct SmallClause *s = c->small;
  unsigned i = 0;
  while (i < s->count && s->literals[i] != lit)
    ++i;
  theory_require(i < s->count, "small clause output literal");
  if (s->cheap)
    return cheap_output(s, i, c->zero, mask);
  if (s->count == 2) {
    SmallPrefix *d = &s->literal[1 - i]->d;
    Theorem zero = filter_substitute1(s->oriented[i], proof_refl(X), d->rf, c->zero);
    *mask = filter_literal_prefix(s->literals[1 - i]);
    return filter_substitute2(s->literal[i]->p.dual, lrat_state.options.embedded ? d->cfix : d->py,
                              zero, d->right_zero);
  }
  SmallOwner *o = &s->owner;
  SmallTernary *t = &s->literal[i]->t[i];
  small_cofactor(s, i);
  if (!s->rp)
    s->rp = small_keep(o, proof_refl(s->pack));
  if (!s->fp)
    s->fp = small_keep(
        o, filter_substitute2(boolean.false_constant, s->xarg, s->xarg, s->literal[0]->ka_false));
  Theorem neutral = filter_substitute1(t->right_zero, s->he[i], s->fp, s->he[i]);
  Theorem zero = filter_substitute1(s->te[i], s->literal[0]->ka_refl, s->rp, c->zero);
  Theorem value = filter_substitute2(t->dual, s->he[i], zero, neutral);
  *mask = filter_hold(s->cofactor[i]);
  return filter_substitute1(t->rd, s->xp, s->he[i], value);
}

void filter_small_free(struct SmallClause *s) {
  if (!s)
    return;
  for (unsigned i = 0; i < 3; ++i)
    filter_drop(s->cofactor[i]);
  for (unsigned i = 0; i < 3; ++i)
    filter_drop(s->cheap_neg[i]);
  small_release(&s->owner);
  free(s);
}

static void small_policy_end(void);

void filter_small_end(void) {
  for (unsigned i = 0; i < 2; ++i) {
    theory_release(cheap_binary[i]);
    cheap_binary[i] = 0;
  }
  if (filter_small_literals)
    for (size_t i = 0; i < 2 * lrat_state.nvars; ++i) {
      SmallLiteral *s = filter_small_literals[i];
      if (!s)
        continue;
      small_release(&s->owner);
      filter_drop(s->pos);
      filter_drop(s->neg);
      free(s);
    }
  free(filter_small_literals);
  filter_small_literals = NULL;
  small_release(&small_globals);
  small_globals = (SmallOwner){0};
  small_cnf_ref = 0;
  small_projp = small_projq = small_generic_c = small_generic_h = 0;
  small_context = small_base = small_base_c = 0;
  memset(small_slot, 0, sizeof(small_slot));
  small_cnf = (SmallLit){0};
  small_policy_end();
}

/* Cost estimates affect reconstruction strategy only. Planning and selection
 * perform no kernel operations and retain no LRAT hint/literal history. */
typedef struct {
  uint64_t prefix, position[3];
} SmallDemand;

static SmallDemand *small_demand;

static uint64_t small_remaining[2];
static uint64_t small_planned[2];
static uint64_t small_choices[3];

static bool small_ternary_started;

/* Exact eligibility for ordinary learned binary/ternary clauses. Inputs can
 * be shortened by historical globals, so their preparation is not forecast. */
static bool fsmall_plan_shape(Clause *c, int64_t v[3], size_t *active) {
  size_t n = c->literals.n;
  if (c->id <= lrat_state.initial_count || !c->needed || n < 2 || n > 3 || !c->goal_bits)
    return false;
  *active = 0;
  for (size_t i = 0; i < n; ++i) {
    int64_t lit = c->literals.v[i];
    if (lrat_constant_literal(lit))
      return false;
    for (size_t j = 0; j < i; ++j)
      if ((lit < 0) == (c->literals.v[j] < 0) && lrat_atom(lit) == lrat_atom(c->literals.v[j]))
        return false;
    if (c->goal_bits[0] & (UINT64_C(1) << i))
      v[(*active)++] = lit;
  }
  if (*active < 2 || (lrat_state.options.lazy && c->proof_uses == 1))
    return false;
  size_t at = *active;
  for (size_t i = 0; i < n; ++i)
    if (!(c->goal_bits[0] & (UINT64_C(1) << i)))
      v[at++] = c->literals.v[i];
  return true;
}

void filter_small_plan_record(Clause *c) {
  if (lrat_state.options.small != SMALL_AUTO || !lrat_state.options.embedded || c->small_counted)
    return;
  int64_t v[3];
  size_t active;
  if (!fsmall_plan_shape(c, v, &active))
    return;
  if (!small_demand)
    small_demand = alloc(2 * lrat_state.nvars, sizeof(*small_demand));
  size_t n = c->literals.n;
  for (size_t i = 0; i < n; ++i) {
    SmallDemand *d = small_demand + lrat_literal_key(-v[i]);
    ++d->prefix;
    if (n == 3)
      ++d->position[i];
  }
  ++small_remaining[n - 2];
  ++small_planned[n - 2];
  c->small_counted = true;
}

void filter_small_plan_forget(Clause *c) {
  if (!c->small_counted)
    return;
  int64_t v[3];
  size_t active;
  theory_require(fsmall_plan_shape(c, v, &active), "counted small clause shape");
  size_t n = c->literals.n;
  for (size_t i = 0; i < n; ++i) {
    SmallDemand *d = small_demand + lrat_literal_key(-v[i]);
    theory_require(d->prefix && (n != 3 || d->position[i]), "small demand accounting");
    --d->prefix;
    if (n == 3)
      --d->position[i];
  }
  theory_require(small_remaining[n - 2] != 0, "small clause accounting");
  --small_remaining[n - 2];
  c->small_counted = false;
}

/* Fixed-point step units, so even a highly reused package is charged. */
static uint64_t fsmall_charge(uint64_t steps, uint64_t uses) {
  uint64_t cost = steps * 1024;
  if (!uses)
    uses = 1;
  return cost / uses + (cost % uses != 0);
}

enum SmallMode filter_small_choose(Clause *c, const int64_t *v, size_t n, size_t active) {
  enum SmallMode choice = SMALL_GENERIC;
  if (lrat_state.options.small == SMALL_HEAVY)
    choice = SMALL_HEAVY;
  else if (lrat_state.options.small == SMALL_LIGHT) {
    if (lrat_state.options.embedded && n == 2)
      choice = SMALL_LIGHT;
  } else if (lrat_state.options.small == SMALL_AUTO && lrat_state.options.embedded) {
    /* Measured warm complete preparation, including requested directions.
     * The two-output ternary estimate deliberately favors the generic path. */
    uint64_t best = (n == 2 ? 46 : active == 3 ? 111 : 90) * 1024;
    bool forecast = c->small_counted;
    if (n == 2) {
      uint64_t light = 28 * 1024;
      if (!cheap_binary[0])
        light += fsmall_charge(4096, forecast ? small_remaining[0] : 0);
      if (light + 4 * 1024 < best) {
        best = light;
        choice = SMALL_LIGHT;
      }
    }
    uint64_t heavy = (n == 2 ? 15 : active == 3 ? 60 : 49) * 1024;
    if (!small_globals.n)
      heavy += fsmall_charge(4096, forecast ? small_remaining[0] + small_remaining[1] : 0);
    if (n == 3 && !small_ternary_started)
      heavy += fsmall_charge(12288, forecast ? small_remaining[1] : 0);
    static const uint64_t position_cost[] = {400, 280, 224};
    for (size_t i = 0; i < n; ++i) {
      size_t k = lrat_literal_key(-v[i]);
      SmallLiteral *literal = filter_small_literals ? filter_small_literals[k] : NULL;
      SmallDemand *d = forecast ? small_demand + k : NULL;
      /* Charge twice the measured concrete setup to allow for candidates
       * whose other prerequisites make them choose a different strategy. */
      if (!literal)
        heavy += fsmall_charge(2 * 224, d ? d->prefix : 0);
      if (n == 3 && (!literal || !literal->ready[i]))
        heavy += fsmall_charge(2 * position_cost[i], d ? d->position[i] : 0);
    }
    if (heavy * 5 < best * 4)
      choice = SMALL_HEAVY;
  }
  ++small_choices[choice];
  if (choice == SMALL_HEAVY && n == 3)
    small_ternary_started = true;
  return choice;
}

void filter_small_plan_clear(void) {
  free(small_demand);
  small_demand = NULL;
  memset(small_remaining, 0, sizeof(small_remaining));
  memset(small_planned, 0, sizeof(small_planned));
}

static void small_policy_end(void) {
  if (lrat_state.options.profile)
    fprintf(stderr,
            "Filter small policy %s: generic %llu; light %llu; heavy %llu; planned binary %llu; "
            "ternary %llu\n",
            lrat_small_mode_name(lrat_state.options.small), (unsigned long long)small_choices[0],
            (unsigned long long)small_choices[1], (unsigned long long)small_choices[2],
            (unsigned long long)small_planned[0], (unsigned long long)small_planned[1]);
  filter_small_plan_clear();
  memset(small_choices, 0, sizeof(small_choices));
  small_ternary_started = false;
}

/* Install the already prepared assumptions without revealing package layout. */
Theorem filter_small_assumptions(const struct SmallClause *s) {
  for (size_t i = 0; i < s->count; ++i) {
    size_t k = lrat_literal_key(-s->literals[i]);
    filter_set_local(k, s->assumptions[i]);
  }
  return s->cnf;
}

size_t filter_small_width(const struct SmallClause *s) {
  return s->count;
}
