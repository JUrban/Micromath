/* Joint binary/ternary preparation. All templates are recorded, per literal;
 * pair-specific evaluation belongs to the clause and is retained explicitly. */
typedef struct {
  Symbol p, s;
  Theorem form, un, idem, dual;
} SmallLit;
typedef struct {
  Symbol s, u, v, k;
  Theorem def, normal, cfix, meet, transport, reverse, reverse_def, x, p, q, g,
      h, py, rf, zero, xd, right_zero;
} SmallPrefix;
static Symbol small_projp, small_projq, small_generic_c, small_generic_h;
static SmallLit small_cnf;

static Theorem small_unary(SmallLit *l, Symbol arg) {
  Theorem x = proof_app(X, X, arg);
  return fs2(l->un, x, x, l->un);
}

static SmallPrefix small_prefix_prepare(SmallLit *n) {
  SmallPrefix d = {0};
  if(filter_embed) {
    /* The literal already contains C: N(X,C(X,Y))=N(X,Y). */
    Theorem app=theory_define(n->s,X,small_cnf.s);
    Theorem form=fs1(n->form,small_unary(n,small_cnf.s),fargument(filter_cnf,true),app);
    Theorem e=proof_trans(proof_equation(form),proof_congruence(boolean.And,proof_refl(n->p),fview(filter_cnf,false)));
    /* Expose only C in the gated predicate; the remaining atom stays opaque. */
    Symbol atom=get_thm(theory_node(n->p).definition)->y;
    Symbol atoms[]={small_cnf.p,atom,Y};
    e=proof_trans(proof_equation(n->form),proof_trans(boolean_equation(fa(n->p,Y),get_thm(e)->f,3,atoms),proof_symm(e)));
    d.def=proof_as_application(e,n->s,X,small_cnf.s);
  } else d.def = theory_define(n->s, X, small_cnf.s);
  d.s = get_thm(d.def)->out;
  d.normal = fs1(n->form, small_unary(n, small_cnf.s),
                 proof_app(Y, X, small_cnf.s), d.def);
  Symbol args[] = {n->p, small_cnf.s};
  Symbol body = fa(args[0], args[1]);
  Theorem e = boolean_equation(body, fa(small_cnf.s, body), 2, args);
  e = proof_trans(proof_equation(d.normal), e);
  e = proof_trans(e, proof_congruence(boolean.And, proof_refl(small_cnf.s),
                                      proof_symm(proof_equation(d.normal))));
  d.meet = proof_as_application(e, boolean.And, small_cnf.s, d.s);
  /* C(D)=D, by expanding C and the small_prefix_prepare once. */
  Symbol full = fa(n->p, fa(small_cnf.p, Y)), atoms[] = {n->p, small_cnf.p, Y};
  e = proof_trans(proof_equation(d.normal),
                  proof_congruence(boolean.And, proof_refl(n->p),
                                   proof_equation(small_cnf.form)));
  Theorem f =
      proof_trans(e, boolean_equation(full, fa(small_cnf.p, full), 3, atoms));
  f = proof_trans(
      f, proof_congruence(boolean.And, proof_refl(small_cnf.p), proof_symm(e)));
  d.cfix =
      fs2(small_cnf.form, small_unary(&small_cnf, d.s), proof_app(Y, X, d.s),
          proof_as_application(f, boolean.And, small_cnf.p, d.s));
  /* Per-literal transport: (D(X,P) AND Q)=N(X,C(X,P) AND Q). */
  Theorem ud = theory_define(d.s, X, small_projp);
  d.u = get_thm(ud)->out;
  Theorem vdef = theory_define(boolean.And, d.u, small_projq);
  d.v = get_thm(vdef)->out;
  Theorem c_at = theory_define(small_cnf.s, X, small_projp);
  Theorem n_at = fs1(d.def, proof_app(X, X, small_projp), c_at, ud);
  Theorem uform = fs1(n->form, small_unary(n, small_generic_c),
                      proof_app(Y, X, small_generic_c), n_at);
  e = proof_congruence(boolean.And, proof_equation(uform),
                       proof_refl(small_projq));
  e = proof_trans(
      e, proof_equation(proof_instantiate3(boolean.associative, n->p,
                                           small_generic_c, small_projq)));
  d.transport =
      fs2(n->form, small_unary(n, small_generic_h),
          proof_app(Y, X, small_generic_h),
          proof_as_application(e, boolean.And, n->p, small_generic_h));
  d.reverse_def = theory_define(boolean.And, small_projq, d.u);
  Theorem swapped =
      proof_equation(proof_instantiate(boolean.commutative, small_projq, d.u));
  d.reverse =
      fs1(d.transport, proof_refl(X), proof_refl(small_generic_h), swapped);
  /* Everything below depends only on D and the common CNF. */
  d.k = term(boolean.Pair, Y, d.s);
  d.x = proof_app(X, X, d.k);
  d.p = proof_template_substitute(small_projp, X, d.k);
  d.q = proof_template_substitute(small_projq, X, d.k);
  d.g = fs2(c_at, d.x, d.p, proof_refl(small_cnf.s));
  d.h = fs2(theory_node(small_generic_h).definition, d.g, d.q, d.meet);
  d.xd = proof_app(X, X, d.s);
  d.py = proof_app(Y, X, d.s);
  d.rf = proof_refl(d.s);
  d.zero = proof_app(boolean.False, X, d.s);
  Symbol only = d.s;
  Theorem dz = boolean_equation(d.s, fa(d.s, unary(boolean.Not, boolean.False)),
                                1, &only);
  dz = proof_trans(
      dz, proof_symm(proof_expand(signed_filter(true), d.s, boolean.False)));
  d.right_zero =
      proof_as_application(dz, signed_filter(true), d.s, boolean.False);
  return d;
}

static Theorem small_transport(SmallPrefix *f, SmallPrefix *argument,
                               Theorem meet, bool reverse) {
  Theorem u =
      fs2(theory_node(f->u).definition, argument->x, argument->p, f->rf);
  Theorem v = reverse ? fs2(f->reverse_def, argument->q, u, meet)
                      : fs2(theory_node(f->v).definition, u, argument->q, meet);
  return fs1(reverse ? f->reverse : f->transport, argument->x, argument->h, v);
}

typedef struct {
  Symbol u, t, h, r;
  Theorem td, hd, rd, transport, assume, cnf, dual, right_zero;
  Symbol pair_v[3], pair_h[3];
  Theorem pair_transport[3], pair_meet[3];
} SmallTernary;
static Symbol small_context, small_base, small_slot[3], small_base_c;
static Theorem small_at_context(SmallLit *l, Symbol arg) {
  Theorem x = proof_app(X, small_context, arg);
  return fs2(l->un, x, x, proof_app(l->p, small_context, small_context));
}

static SmallTernary small_ternary_prepare(unsigned i, SmallLit *n, SmallLit *p,
                                          SmallPrefix *d) {
  SmallTernary t = {0};
  Theorem ud = theory_define(d->s, small_context, small_base);
  t.u = get_thm(ud)->out;
  Symbol parts[3] = {small_slot[0], small_slot[1], small_slot[2]};
  parts[i] = t.u;
  t.t = fa(parts[0], fa(parts[1], parts[2]));
  t.td = theory_node(t.t).definition;
  unsigned j = (i + 1) % 3, k = (i + 2) % 3;
  if (j > k) {
    unsigned z = j;
    j = k;
    k = z;
  }
  t.h = fa(small_base_c, fa(small_slot[j], small_slot[k]));
  t.hd = theory_node(t.h).definition;
  Theorem cbase = theory_node(small_base_c).definition;
  Theorem nd = fs1(d->def, proof_app(X, small_context, small_base), cbase, ud);
  Theorem uform = fs1(n->form, small_at_context(n, small_base_c),
                      proof_app(Y, small_context, small_base_c), nd);
  Theorem forms[3] = {proof_refl(parts[0]), proof_refl(parts[1]),
                      proof_refl(parts[2])};
  forms[i] = proof_equation(uform);
  Theorem expanded = proof_congruence(
      boolean.And, forms[0], proof_congruence(boolean.And, forms[1], forms[2]));
  Symbol np = term(n->p, small_context, small_context);
  Symbol atoms[] = {np, small_base_c, small_slot[j], small_slot[k]};
  Theorem e = proof_trans(
      expanded, boolean_equation(get_thm(expanded)->f, fa(np, t.h), 4, atoms));
  t.transport =
      fs2(n->form, small_at_context(n, t.h), proof_app(Y, small_context, t.h),
          proof_as_application(e, boolean.And, np, t.h));
  t.assume =
      fs1(n->idem, proof_app(X, small_context, t.h), t.transport, t.transport);
  /* All placements contain C(X,small_base), hence are fixed by C. */
  Theorem cform = fs1(small_cnf.form, small_at_context(&small_cnf, small_base),
                      proof_app(Y, small_context, small_base), cbase);
  Theorem nce = proof_trans(
      proof_equation(uform),
      proof_congruence(boolean.And, proof_refl(np), proof_equation(cform)));
  forms[i] = nce;
  expanded = proof_congruence(
      boolean.And, forms[0], proof_congruence(boolean.And, forms[1], forms[2]));
  Symbol cp = term(small_cnf.p, small_context, small_context);
  Symbol catoms[] = {np, cp, small_base, small_slot[j], small_slot[k]};
  e = proof_trans(expanded,
                  boolean_equation(get_thm(expanded)->f,
                                   fa(cp, get_thm(expanded)->f), 5, catoms));
  e = proof_trans(
      e, proof_congruence(boolean.And, proof_refl(cp), proof_symm(expanded)));
  t.cnf = fs2(small_cnf.form, small_at_context(&small_cnf, t.t),
              proof_app(Y, small_context, t.t),
              proof_as_application(e, boolean.And, cp, t.t));
  t.rd = theory_define(p->s, small_context, t.h);
  t.r = get_thm(t.rd)->out;
  Theorem covered=proof_app(Y,small_context,t.h);
  if(filter_embed) {
    Theorem he=proof_congruence(boolean.And,proof_equation(cform),proof_refl(fa(small_slot[j],small_slot[k])));
    Symbol ha[]={cp,small_base,small_slot[j],small_slot[k]};
    Theorem hfix=proof_trans(he,boolean_equation(get_thm(he)->f,fa(cp,get_thm(he)->f),4,ha));
    hfix=proof_trans(hfix,proof_congruence(boolean.And,proof_refl(cp),proof_symm(he)));
    covered=fs2(small_cnf.form,small_at_context(&small_cnf,t.h),covered,
                 proof_as_application(hfix,boolean.And,cp,t.h));
  }
  t.dual = fs1(p->dual, covered, t.transport, t.rd);
  Symbol h = t.h;
  e = boolean_equation(h, fa(h, unary(boolean.Not, boolean.False)), 1, &h);
  e = proof_trans(
      e, proof_symm(proof_expand(signed_filter(true), h, boolean.False)));
  t.right_zero = proof_as_application(e, signed_filter(true), h, boolean.False);
  /* Per-literal pair transport, with the partner left as a generic small_slot.
   */
  for (unsigned k = i + 1; k < 3; ++k) {
    t.pair_v[k] = fa(t.u, small_slot[k]);
    t.pair_h[k] = fa(small_base_c, small_slot[k]);
    Theorem ve = proof_congruence(boolean.And, proof_equation(uform),
                                  proof_refl(small_slot[k]));
    Symbol pa[] = {np, small_base_c, small_slot[k]};
    Theorem pe = proof_trans(
        ve, boolean_equation(get_thm(ve)->f, fa(np, t.pair_h[k]), 3, pa));
    t.pair_transport[k] =
        fs2(n->form, small_at_context(n, t.pair_h[k]),
            proof_app(Y, small_context, t.pair_h[k]),
            proof_as_application(pe, boolean.And, np, t.pair_h[k]));
    pe = proof_trans(ve,
                     boolean_equation(get_thm(ve)->f,
                                      fa(small_base_c, get_thm(ve)->f), 3, pa));
    pe = proof_trans(pe, proof_congruence(boolean.And, proof_refl(small_base_c),
                                          proof_symm(ve)));
    t.pair_meet[k] =
        proof_as_application(pe, boolean.And, small_base_c, t.pair_v[k]);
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
  Theorem kap, kaq, ka_data, ka_tail, ka_false, ka_refl, base_un, slot_un,
      base_ka, slot_ka;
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
  Theorem xarg, xp, eval[4], ue[3], inner[3], te[3], pair[3], he[3], rp, fp, ge,
      small_h[3];
  Filter *cofactor[3];
};
static SmallLiteral **filter_small_literals;
static SmallOwner small_globals;
static Theorem small_cnf_ref;
static void small_init(void) {
  if (small_globals.n)
    return;
  small_cnf = (SmallLit){
      filter_cnf->p, filter_cnf->s, filter_cnf->form, filter_cnf->unary, 0, 0};
  small_projp = unary(boolean.P0, Y);
  small_projq = unary(boolean.P1, Y);
  small_generic_c = term(filter_cnf->s, X, small_projp);
  small_generic_h = fa(small_generic_c, small_projq);
  small_context = unary(boolean.P0, X);
  Symbol tail = unary(boolean.P1, X);
  small_base = unary(boolean.P0, tail);
  small_slot[0] = unary(boolean.P1, tail);
  small_slot[1] = small_projp;
  small_slot[2] = small_projq;
  small_base_c = term(filter_cnf->s, small_context, small_base);
  Symbol symbols[] = {small_projp,     small_projq,   small_generic_c,
                      small_generic_h, small_context, small_base,
                      small_slot[0],   small_slot[1], small_slot[2],
                      small_base_c};
  for (size_t i = 0; i < sizeof(symbols) / sizeof(*symbols); ++i)
    small_keep(&small_globals, proof_refl(symbols[i]));
  small_cnf_ref = small_keep(&small_globals, proof_refl(filter_cnf->s));
}
static SmallLiteral *small_literal(int64_t literal, unsigned position,
                                   bool ternary) {
  small_init();
  Filter *neg = fliteral(fneg(literal)), *pos = fliteral(literal);
  size_t key = neg->literal_index;
  if (!filter_small_literals)
    filter_small_literals = alloc(2 * nvars, sizeof(*filter_small_literals));
  SmallLiteral *s = filter_small_literals[key];
  if (!s) {
    s = alloc(1, sizeof(*s));
    filter_small_literals[key] = s;
    s->neg = fhold(neg);
    s->pos = fhold(pos);
    Filter *prefix = fliteral_prefix(literal);
    fdrop(prefix);
    s->n = (SmallLit){
        neg->p, neg->s, neg->form, neg->unary, fcached_idempotent(neg), 0};
    s->p = (SmallLit){pos->p,     pos->s, pos->form,
                      pos->unary, 0,      fdual_law(pos, neg)};
    s->d = small_prefix_prepare(&s->n);
    SmallPrefix *d = &s->d;
    Theorem *fields[] = {&d->def,       &d->normal,  &d->cfix,        &d->meet,
                         &d->transport, &d->reverse, &d->reverse_def, &d->x,
                         &d->p,         &d->q,       &d->g,           &d->h,
                         &d->py,        &d->rf,      &d->zero,        &d->xd,
                         &d->right_zero};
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
    s->base_un = fs2(theory_node(small_base).definition, boolean.p1_unary,
                     boolean.p1_unary, theory_node(small_base).definition);
    s->slot_un = fs2(theory_node(small_slot[0]).definition, boolean.p1_unary,
                     boolean.p1_unary, theory_node(small_slot[0]).definition);
    s->base_ka =
        fs2(theory_node(small_base).definition, s->ka_tail, s->ka_tail, s->kap);
    s->slot_ka = fs2(theory_node(small_slot[0]).definition, s->ka_tail,
                     s->ka_tail, s->kaq);
    Theorem *fields[] = {&s->kap,      &s->kaq,     &s->ka_data, &s->ka_tail,
                         &s->ka_false, &s->ka_refl, &s->base_un, &s->slot_un,
                         &s->base_ka,  &s->slot_ka};
    small_keep_fields(&s->owner, fields, sizeof(fields) / sizeof(*fields));
  }
  fdrop(pos);
  fdrop(neg);
  return s;
}
static Filter *small_composition(Filter *l, Filter *r, Theorem definition) {
  Filter *f = alloc(1, sizeof(*f));
  f->refs = 1;
  f->left = fhold(l);
  f->right = fhold(r);
  f->leaves = l->leaves + r->leaves;
  f->constants = l->constants || r->constants;
  f->definition = theory_retain(definition);
  f->s = get_thm(definition)->out;
  ++filter_compositions;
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
    s->ge = small_keep(o, fs2(theory_node(small_base_c).definition, s->xp,
                              s->eval[0], small_cnf_ref));
  if (!s->small_h[k])
    s->small_h[k] =
        small_keep(o, fs2(theory_node(s->literal[0]->t[0].pair_h[k]).definition,
                          s->ge, s->eval[k + 1], s->literal[k]->d.meet));
  if (!s->pair[i])
    s->pair[i] = small_keep(
        o, theory_define(boolean.And, s->literal[j]->d.s, s->literal[k]->d.s));
  SmallTernary *tj = &s->literal[j]->t[j];
  Theorem v = (j == 1 && k == 2) ? s->inner[1]
                                 : fs2(theory_node(tj->pair_v[k]).definition,
                                       s->ue[j], s->eval[k + 1], s->pair[i]);
  Theorem composition = fs1(tj->pair_transport[k], s->xp, s->small_h[k], v);
  Theorem meet = fs1(tj->pair_meet[k], s->ge, v, v);
  Theorem pair = i ? fs2(theory_node(get_thm(t->hd)->y).definition,
                         s->eval[j + 1], s->eval[k + 1], s->pair[i])
                   : s->inner[0];
  s->he[i] = small_keep(o, fs2(t->hd, s->ge, pair, meet));
  Filter *prefix = fliteral_prefix(s->literals[k]);
  s->cofactor[i] = small_composition(s->literal[j]->neg, prefix, composition);
  fdrop(prefix);
}
#include "filter-cheap.inc"
static struct SmallClause *fsmall_build(struct FilterClause *clause,
                                        const int64_t *v, size_t n) {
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
          small_keep(o, fs1(s->literal[i]->n.idem, s->literal[1 - i]->d.xd,
                            s->oriented[i], s->oriented[i]));
    Theorem composed = fs2(a->def, b->xd, b->cfix, s->oriented[0]);
    s->cnf = small_keep(o, fs1(a->cfix, b->xd, composed, composed));
    Filter *tail = fliteral_prefix(v[1]);
    clause->tree = small_composition(s->literal[0]->neg, tail, s->oriented[0]);
    fdrop(tail);
    return s;
  }
  SmallLiteral *a = s->literal[0];
  Theorem pack =
      theory_define(boolean.Pair, s->literal[1]->d.s, s->literal[2]->d.s);
  s->pack = get_thm(pack)->out;
  s->xarg = small_keep(o, proof_app(X, a->ka, s->pack));
  Theorem yp = proof_app(Y, a->ka, s->pack);
  s->xp = small_keep(o, fs2(boolean.p0_unary, s->xarg, s->xarg, a->ka_data));
  Theorem bp = fs1(boolean.pair1, pack, pack,
                   proof_app(X, s->literal[1]->d.s, s->literal[2]->d.s));
  Theorem bq = fs1(boolean.pair2, pack, pack,
                   proof_app(Y, s->literal[1]->d.s, s->literal[2]->d.s));
  s->eval[0] = small_keep(o, fs2(a->base_un, s->xarg, s->xarg, a->base_ka));
  s->eval[1] = small_keep(o, fs2(a->slot_un, s->xarg, s->xarg, a->slot_ka));
  s->eval[2] =
      small_keep(o, fs2(theory_node(small_slot[1]).definition, yp, yp, bp));
  s->eval[3] =
      small_keep(o, fs2(theory_node(small_slot[2]).definition, yp, yp, bq));
  for (unsigned i = 0; i < 3; ++i)
    s->ue[i] = small_keep(o, fs2(theory_node(s->literal[i]->t[i].u).definition,
                                 s->xp, s->eval[0], s->literal[i]->d.rf));
  s->pair[0] = small_keep(
      o, theory_define(boolean.And, s->literal[1]->d.s, s->literal[2]->d.s));
  Theorem md = theory_define(boolean.And, a->d.s, get_thm(s->pair[0])->out);
  for (unsigned i = 0; i < 3; ++i) {
    SmallTernary *t = &s->literal[i]->t[i];
    Theorem args[3] = {s->eval[1], s->eval[2], s->eval[3]};
    args[i] = s->ue[i];
    s->inner[i] = small_keep(o, fs2(theory_node(get_thm(t->td)->y).definition,
                                    args[1], args[2], s->pair[0]));
    s->te[i] = small_keep(o, fs2(t->td, args[0], s->inner[i], md));
    s->assumptions[i] =
        small_keep(o, fs1(t->assume, s->xp, s->te[i], s->te[i]));
  }
  s->cnf = small_keep(o, fs1(a->t[0].cnf, s->xp, s->te[0], s->te[0]));
  small_cofactor(s, 0);
  Theorem definition = fs1(a->t[0].transport, s->xp, s->he[0], s->te[0]);
  clause->tree = small_composition(a->neg, s->cofactor[0], definition);
  return s;
}
static Theorem fsmall_output(struct FilterClause *c, int64_t lit,
                             Filter **mask) {
  struct SmallClause *s = c->small;
  unsigned i = 0;
  while (i < s->count && s->literals[i] != lit)
    ++i;
  theory_require(i < s->count, "small clause output literal");
  if(s->cheap) return cheap_output(s,i,c->zero,mask);
  if (s->count == 2) {
    SmallPrefix *d = &s->literal[1 - i]->d;
    Theorem zero = fs1(s->oriented[i], proof_refl(X), d->rf, c->zero);
    *mask = fliteral_prefix(s->literals[1 - i]);
    return fs2(s->literal[i]->p.dual, filter_embed ? d->cfix : d->py, zero, d->right_zero);
  }
  SmallOwner *o = &s->owner;
  SmallTernary *t = &s->literal[i]->t[i];
  small_cofactor(s, i);
  if (!s->rp)
    s->rp = small_keep(o, proof_refl(s->pack));
  if (!s->fp)
    s->fp = small_keep(o, fs2(boolean.false_constant, s->xarg, s->xarg,
                              s->literal[0]->ka_false));
  Theorem neutral = fs1(t->right_zero, s->he[i], s->fp, s->he[i]);
  Theorem zero = fs1(s->te[i], s->literal[0]->ka_refl, s->rp, c->zero);
  Theorem value = fs2(t->dual, s->he[i], zero, neutral);
  *mask = fhold(s->cofactor[i]);
  return fs1(t->rd, s->xp, s->he[i], value);
}
static void fsmall_free(struct SmallClause *s) {
  if (!s)
    return;
  for (unsigned i = 0; i < 3; ++i)
    fdrop(s->cofactor[i]);
  for(unsigned i=0;i<3;++i) fdrop(s->cheap_neg[i]);
  small_release(&s->owner);
  free(s);
}
static void fsmall_end(void) {
  for(unsigned i=0;i<2;++i) {theory_release(cheap_binary[i]);cheap_binary[i]=0;}
  if (filter_small_literals)
    for (size_t i = 0; i < 2 * nvars; ++i) {
      SmallLiteral *s = filter_small_literals[i];
      if (!s)
        continue;
      small_release(&s->owner);
      fdrop(s->pos);
      fdrop(s->neg);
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
}
