#include "prover/core/recipes.h"
#include "prover/logic/binder.h"
#include "prover/logic/guarded.h"

static void exact(Theorem t, Symbol left, Symbol right) {
  ThmBody h = *get_thm(t);
  theory_require(h.out == left && h.f == right && h.x == X && h.y == Y,
                 "binder equality endpoints");
}

static Theorem propagate(BinderPropagation f, Symbol body, Symbol env) {
  Theorem result = proof_template_instantiate(proof_equation(f.propagation), body, env);
  exact(result, ctx_comp(unary(f.op, body), env), unary(f.op, quant_rebase(body, env)));
  return result;
}

/* eta is only an environment map: we do NOT assume pair(p0(z),p1(z))=z.
 * Propagation at ctxId nevertheless gives f(P ** eta)=f(P). */
static Symbol eta(void) { return term(boolean.Pair, context.Bvar0, context.Tail); }

static Theorem binder_eta(BinderPropagation f, Symbol p) {
  ScratchMark mark = theory_scratch_mark();
  Theorem tail = proof_trans(proof_expand(context.Lift, context.Id, context.Id),
                            ctx_left_identity(context.Tail));
  Theorem env = proof_congruence(boolean.Pair, proof_refl(context.Bvar0), tail);
  Theorem body = proof_congruence(context.Comp, proof_refl(p), env);
  Theorem result = proof_trans(proof_symm(ctx_right_identity(unary(f.op, p))),
                              propagate(f, p, context.Id));
  result = proof_trans(result, proof_congruence(f.op, body, body));
  result = proof_symm(result);
  exact(result, unary(f.op, ctx_comp(p, eta())), unary(f.op, p));
  return theory_scratch_return(mark, result);
}

/* Transport f through an extra Boolean binding. The body's own bound
 * variable remains the head; the Boolean tag occupies the next position. */
static Theorem tagged_application(BinderPropagation f, Symbol tagged, Symbol value) {
  ScratchMark mark = theory_scratch_mark();
  Symbol env = ctx_extend(value);
  Theorem result = proof_trans(proof_expand(context.Let, value, unary(f.op, tagged)),
                              propagate(f, tagged, env));
  Theorem tail_value = value == boolean.True ? ctx_true(context.Tail) :
    value == boolean.False ? ctx_false(context.Tail) : proof_refl(ctx_comp(value, context.Tail));
  Theorem lifted = proof_trans(proof_expand(context.Lift, env, env),
    ctx_congruence(boolean.Pair, value, context.Id, context.Tail));
  lifted = proof_trans(lifted, proof_congruence(boolean.Pair, tail_value, ctx_left_identity(context.Tail)));
  Theorem rebasing = proof_congruence(boolean.Pair, proof_refl(context.Bvar0), lifted);
  Theorem body = proof_congruence(context.Comp, proof_refl(tagged), rebasing);
  body = proof_trans(body, ctx_normalize(tagged, get_thm(rebasing)->f));
  result = proof_trans(result, proof_congruence(f.op, body, body));
  return theory_scratch_return(mark, result);
}

/* f(I(c ** Tail,P ** eta,Q ** eta)) = I(c,f(P),f(Q)), for rounded c.
 * Derived from propagation and the existing let/ite axiom, not admitted. */
static Theorem binder_selection(BinderPropagation f, Symbol c, Theorem rounded, Symbol p, Symbol q) {
  ScratchMark mark = theory_scratch_mark();
  exact(rounded, c, ite_round(c));
  Symbol skip_tag = term(boolean.Pair, context.Bvar0, ctx_comp(context.Tail, context.Tail));
  Symbol tagged = ite(ctx_comp(context.Bvar0, context.Tail),
                      ctx_comp(p, skip_tag), ctx_comp(q, skip_tag));
  Symbol pe = ctx_comp(p, eta()), qe = ctx_comp(q, eta());
  Theorem result = proof_symm(tagged_application(f, tagged, c));
  exact(result, unary(f.op, ite(ctx_comp(c, context.Tail), pe, qe)),
        ctx_let(c, unary(f.op, tagged)));
  result = proof_trans(result, proof_congruence(context.Let, rounded, proof_refl(unary(f.op, tagged))));
  result = proof_trans(result, ctx_let_ite(c, boolean.True, boolean.False, unary(f.op, tagged)));
  Theorem yes = tagged_application(f, tagged, boolean.True);
  Theorem simplify = ite_true(pe, qe);
  yes = proof_trans(yes, proof_congruence(f.op, simplify, simplify));
  yes = proof_trans(yes, binder_eta(f, p));
  Theorem no = tagged_application(f, tagged, boolean.False);
  simplify = ite_false(pe, qe);
  no = proof_trans(no, proof_congruence(f.op, simplify, simplify));
  no = proof_trans(no, binder_eta(f, q));
  result = proof_trans(result, ite_rewrite(proof_refl(c), yes, no));
  exact(result, unary(f.op, ite(ctx_comp(c, context.Tail), pe, qe)),
        ite(c, unary(f.op, p), unary(f.op, q)));
  return theory_scratch_return(mark, result);
}

static Theorem binder_extensionality_schema(BinderPropagation f) {
  Symbol p = X, q = Y;
  ScratchMark mark = theory_scratch_mark();
  Symbol equal = eq_value(p, q), c = quant_all(equal);
  Symbol shifted = quant_rebase(equal, context.Tail);
  Symbol pe = ctx_comp(p, eta()), qe = ctx_comp(q, eta());
  Theorem at_head = quant_all_eliminate(context.Bvar0, shifted);
  at_head = logic_change_guard(at_head, proof_symm(quant_all_context(equal, context.Tail)));
  Theorem evaluation = quant_rebase_at(context.Bvar0, equal, context.Tail);
  evaluation = proof_trans(evaluation, ctx_congruence(equality_axioms.Eq, p, q, eta()));
  evaluation = ite_rewrite(evaluation, proof_refl(boolean.True), proof_refl(boolean.False));
  evaluation = proof_trans(evaluation, proof_symm(eq_proposition(pe, qe)));
  at_head = logic_rewrite(at_head, evaluation);

  Theorem selected = eq_conditional_select(at_head);
  Theorem applied = proof_congruence(f.op, selected, selected);
  Theorem rounded = quant_all_proposition(equal);
  Theorem selection = proof_trans(proof_symm(binder_selection(f, c, rounded, p, q)), applied);
  selection = proof_trans(selection, binder_eta(f, q));
  Theorem result = eq_conditional_intro(c, unary(f.op, p), unary(f.op, q), selection);
  result = logic_change_guard(result, proof_symm(rounded));
  ThmBody h = *get_thm(result);
  theory_require(h.out == boolean.True && h.f == boolean.Impl && h.x == c &&
    h.y == eq_value(unary(f.op, p), unary(f.op, q)), "binder extensionality conclusion");
  return theory_scratch_return(mark, result);
}

Theorem binder_extensionality(BinderPropagation f, Symbol p, Symbol q) {
  ScratchMark mark = theory_scratch_mark();
  /* Keep arbitrary bodies opaque during context normalization. Prove the
   * schema on X,Y, then substitute even when p and q have definitions. */
  Theorem schema = binder_extensionality_schema(f);
  Theorem result = (p == X && q == Y) ? schema :
    proof_application_instantiate_facts(schema,p,q,0,NULL);
  return theory_scratch_return(mark, result);
}
