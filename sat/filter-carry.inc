/* Recorded per-literal carry lemmas. A composite tail's support is created
 * and charged on demand; it is not treated as a precomputed literal. */
static Symbol filter_carry_first, filter_carry_second, filter_carry_inner;
static Theorem filter_diff_zero;

static Theorem fdiff_zero(Symbol s) {
  if (!filter_diff_zero) {
    Symbol atom = X;
    Theorem e = boolean_equation(X, fa(X, fn(boolean.False)), 1, &atom);
    e = proof_trans(
        e, proof_symm(proof_expand(signed_filter(true), X, boolean.False)));
    filter_diff_zero = theory_retain(
        proof_as_application(e, signed_filter(true), X, boolean.False));
  }
  Theorem x = proof_app(X, s, Y), zero = proof_app(boolean.False, s, Y);
  return fs1(filter_diff_zero, x, zero, x);
}
static void fcarry_prepare(Filter *f) {
  if (f->carry)
    return;
  theory_require(f->literal && f->form, "literal carry preparation");
  ScratchMark mark = theory_scratch_mark();
  if (!filter_carry_first) {
    filter_carry_first = unary(boolean.P0, Y);
    filter_carry_second = unary(boolean.P1, Y);
    filter_carry_inner = fa(filter_carry_first, filter_carry_second);
  }
  FilterCarry *c = alloc(1, sizeof(*c));
  f->carry = c;
  c->u = fa(f->p, filter_carry_first);
  c->v = fa(c->u, filter_carry_second);
  Symbol atoms[] = {f->p, filter_carry_first, filter_carry_second};
  Theorem e = boolean_equation(c->v, fa(f->p, filter_carry_inner), 3, atoms);
  c->transport = theory_retain(
      fs2(f->form, f_unary_at(f, filter_carry_inner),
          proof_app(Y, X, filter_carry_inner),
          proof_as_application(e, boolean.And, f->p, filter_carry_inner)));
  c->right = theory_retain(proof_as_application(
      boolean_equation(c->v, fa(filter_carry_first, c->v), 3, atoms),
      boolean.And, filter_carry_first, c->v));
  c->neutral = theory_retain(fdiff_zero(c->v));
  (void)fcached_idempotent(f);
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
  Theorem p = fs1(boolean.pair1, d, d, proof_app(X, b->p, Y));
  Theorem q = fs1(boolean.pair2, d, d, proof_app(Y, b->p, Y));
  b->carry_p =
      theory_retain(fs2(theory_node(filter_carry_first).definition, y, y, p));
  b->carry_q =
      theory_retain(fs2(theory_node(filter_carry_second).definition, y, y, q));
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
  f->left = fhold(l);
  f->right = fhold(r);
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
  Theorem w = fs2(theory_node(filter_carry_inner).definition, r->carry_p,
                  r->carry_q, r->form);
  Theorem v = fs2(l->carry->transport, r->carry_x, w, f->definition);
  f->carry_value = theory_retain(v);
  if (full) {
    Theorem pd = theory_define(boolean.And, l->p, r->p);
    f->p = get_thm(pd)->out;
    f->unary = theory_retain(fs2(pd, l->unary, r->unary, pd));
    Theorem p = fs2(l->unary, r->carry_x, r->carry_x, l->unary);
    Theorem u = fs2(theory_node(l->carry->u).definition, p, r->carry_p, pd);
    f->form = theory_retain(
        fs1(theory_node(l->carry->v).definition, u, r->carry_q, v));
  }
  f->split[0] = theory_retain(
      fs1(l->idempotent, fargument(r, false), f->definition, f->definition));
  Theorem x = fargument(f, false), y = fargument(f, true);
  Theorem raw = fs1(l->carry->right, r->carry_p, v, v);
  Theorem p = fs2(r->unary, x, x, r->unary);
  f->split[1] = theory_retain(fs2(r->form, p, y, raw));
  if (full)
    fcertificate_store(f);
done:
  ++filter_compositions;
  theory_scratch_reset(mark);
  return f;
}
static Theorem fright_zero(Filter *f) {
  if (!f->right_zero) {
    ScratchMark mark = theory_scratch_mark();
    Theorem proof;
    if (f->carry_value && f->left->carry) {
      Theorem x = f->right->carry_x;
      Theorem zero = fs2(boolean.false_constant, x, x, boolean.false_constant);
      proof =
          fs1(f->left->carry->neutral, f->carry_value, zero, f->carry_value);
    } else
      proof = fdiff_zero(f->s);
    f->right_zero = theory_retain(proof);
    theory_scratch_reset(mark);
  }
  return f->right_zero;
}
static Theorem fdual_law(Filter *pos, Filter *neg) {
  if (filter_embed) return fembed_dual(pos,neg);
  if (!pos->dual) {
    ScratchMark mark = theory_scratch_mark();
    Theorem expanded = proof_expand(signed_filter(true), Y, neg->s);
    Theorem nn =
        proof_congruence(boolean.Not, fview(neg, false), fview(neg, false));
    expanded =
        proof_trans(expanded, proof_congruence(boolean.And, proof_refl(Y), nn));
    Symbol atoms[] = {filter_literals[pos->literal_index & ~(size_t)1]->p, Y};
    Theorem eq =
        boolean_equation(fa(pos->p, Y), get_thm(expanded)->f, 2, atoms);
    eq = proof_trans(fview(pos, false), eq);
    eq = proof_trans(eq, proof_symm(expanded));
    pos->dual =
        theory_retain(proof_as_application(eq, signed_filter(true), Y, neg->s));
    theory_scratch_reset(mark);
  }
  return pos->dual;
}
static Theorem fdual_finish(Filter *pos, Filter *neg, Filter *mask,
                            Theorem zero) {
  return fs2(fdual_law(pos, neg), filter_embed ? fcnf(mask) : fargument(mask, true), zero,
             fright_zero(mask));
}
/* Reuse prefix algebra, but never its mutable parent links. */
static Filter *fliteral_prefix(int64_t literal) {
  Filter *n = fliteral(fneg(literal));
  if (filter_embed) return n;
  size_t k = n->literal_index;
  if (!filter_literal_prefixes[k]) {
    Filter *p = fcarry_compose(n, filter_cnf, true);
    fcarry_pack(p);
    (void)fright_zero(p);
    filter_literal_prefixes[k] = p;
  }
  Filter *r = fclone_composition(filter_literal_prefixes[k]);
  fdrop(n);
  return r;
}
/* Rest is opaque to the active output tree. Each link has a literal on the
 * left, so its normal form and extraction laws use the retained per-literal
 * carry schemas rather than a general composite/composite instantiation.
 * Build backwards iteratively; there is no clause-size cutoff. */
static Filter *fcarry_rest(const int64_t *v, size_t n) {
  if (!n)
    return fhold(filter_cnf);
  Filter *r = fliteral_prefix(v[n - 1]);
  while (--n) {
    Filter *l = fliteral(fneg(v[n - 1]));
    Filter *f = fcarry_compose(l, r, true);
    fdrop(l);
    fdrop(r);
    r = f;
  }
  return r;
}
/* Keep the passive block in the remote branch, e.g. ((a,b),(c,rest)). */
static Filter *factive_tree(const int64_t *v, size_t n, Filter *rest,
                            bool root) {
  if (!n)
    return fhold(rest);
  if (filter_embed && !rest) return fbalanced(v,n);
  if (n == 1) {
    Filter *l = fliteral(fneg(v[0])), *f = fcarry_compose(l, rest, !root);
    fdrop(l);
    return f;
  }
  size_t left = (n + 1) / 2;
  Filter *l = fbalanced(v, left),
         *r = factive_tree(v + left, n - left, rest, false);
  Filter *f = l->literal ? fcarry_compose(l, r, !root)
                         : (root ? fmask(l, r) : fcompose(l, r));
  fdrop(l);
  fdrop(r);
  return f;
}
