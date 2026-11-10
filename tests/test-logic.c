#include "prover/core/library.h"
#include "prover/core/setup.h"
#include <stdio.h>
#include <string.h>
#include "prover/logic/guarded.h"
#include "prover/sets/context.h"
#include "prover/logic/meet.h"

static Theorem wrong_membership(Symbol element, void *data) {
  (void)data;
  return proof_refl(set_in(element, boolean.True));
}

static unsigned checks;
static void exact(Theorem t, Symbol left, Symbol right) {
  ThmBody h = *get_thm(t);
  theory_require(h.out == left && h.f == right && h.x == X && h.y == Y, "logical equality");
  ++checks;
}
static void arrow(Theorem t, Symbol guard, Symbol claim) {
  ThmBody h = *get_thm(t);
  theory_require(h.out == boolean.True && h.f == boolean.Impl && h.x == guard && h.y == claim, "guarded logical theorem");
  ++checks;
}

static void order(Theorem t,Symbol a,Symbol b) {
  ThmBody h=*get_thm(t);
  theory_require(h.out==a && h.f==boolean.And && h.x==a && h.y==b,"raw order theorem");
  ++checks;
}
static void rules_at(Symbol p, Symbol q, Symbol r) {
  ScratchMark mark = theory_scratch_mark();
  /* p,q,r are deliberately opaque and have no rounding laws. */
  Symbol pq = term(boolean.Impl, p, q), qr = term(boolean.Impl, q, r);
  Symbol guard = term(boolean.And, pq, qr);
  Theorem assumed = logic_assume(guard);
  Theorem first = logic_and_left(assumed), second = logic_and_right(assumed);
  arrow(first, guard, pq);
  arrow(second, guard, qr);
  Theorem composed = logic_compose_under(first, second);
  arrow(composed, guard, term(boolean.Impl, p, r));
  arrow(logic_uncurry(composed), term(boolean.And, guard, p), r);
  arrow(logic_curry(logic_uncurry(composed)), guard, term(boolean.Impl, p, r));
  arrow(logic_apply(logic_under(p, first), bool_and_projection(guard, p, true)),
        term(boolean.And, guard, p), q);
  exact(logic_close(logic_from_truth(boolean.True, proof_symm(bool_implies_refl(p)))),
        boolean.True, term(boolean.Impl, p, p));
  arrow(logic_from_truth(r, proof_symm(bool_implies_refl(p))), r, term(boolean.Impl, p, p));

  /* Both implication encodings work without rounding any opaque value. */
  Symbol meet=term(boolean.And,p,q),outer=term(boolean.And,meet,r);
  Theorem mp=meet_projection(p,q,false),mq=meet_projection(p,q,true);
  order(mp,meet,p); order(mq,meet,q);
  order(meet_conjoin(mp,mq),meet,meet);
  /* A guard premise must not collapse the requested conjunction target. */
  Theorem identity=meet_conjoin(mp,mq);
  order(meet_conjoin(identity,mp),meet,term(boolean.And,meet,p));
  order(meet_conjoin(identity,identity),meet,term(boolean.And,meet,meet));
  order(meet_chain(meet_projection(meet,r,false),mp),outer,p);
  order(meet_from_implication(logic_extract(meet,p)),meet,p);
  order(meet_from_truth(p,proof_symm(bool_implies_refl(q))),p,term(boolean.Impl,q,q));
  order(meet_rewrite(mp,proof_symm(bool_and_idempotent(p))),meet,term(boolean.And,p,p));
  /* Descend once, retaining meet form internally and returning implications
   * only at leaves. These opaque atoms have no Boolean-valuedness proofs. */
  LogicConjunctionSplit split=logic_prepare_conjunction_split(outer);Theorem children[2],leaves[2];
  Theorem root=proof_as_application(proof_symm(bool_and_idempotent(outer)),boolean.And,outer,outer);
  logic_conjunction_split(&split,root,3,2,children);
  order(children[0],outer,meet);arrow(children[1],outer,r);
  logic_conjunction_split(&split,children[0],3,3,leaves);
  arrow(leaves[0],outer,p);arrow(leaves[1],outer,q);
  logic_conjunction_split(&split,children[0],1,0,leaves);
  order(leaves[0],outer,p);theory_require(!leaves[1],"unselected right conjunction child");
  logic_conjunction_split(&split,children[0],2,2,leaves);
  arrow(leaves[1],outer,q);theory_require(!leaves[0],"unselected left conjunction child");
  Symbol impossible=term(boolean.And,p,unary(boolean.Not,p));
  exact(meet_refute(meet_projection(p,unary(boolean.Not,p),false),
    meet_projection(p,unary(boolean.Not,p),true)),boolean.True,unary(boolean.Not,impossible));
  Symbol empty=term(boolean.And,p,boolean.False);
  exact(meet_refute_false(meet_projection(p,boolean.False,true)),boolean.True,unary(boolean.Not,empty));

  /* Eliminate an opaque, unrounded disjunction under a common guard. */
  Symbol either=term(boolean.Or,p,q);
  Symbol both=term(boolean.And,term(boolean.Impl,p,r),term(boolean.Impl,q,r));
  Symbol cases_guard=term(boolean.And,either,both);
  Theorem first_case=logic_apply(logic_weaken(term(boolean.And,cases_guard,p),
    logic_and_left(logic_extract(cases_guard,both))),
    logic_extract(term(boolean.And,cases_guard,p),p));
  Theorem second_case=logic_apply(logic_weaken(term(boolean.And,cases_guard,q),
    logic_and_right(logic_extract(cases_guard,both))),
    logic_extract(term(boolean.And,cases_guard,q),q));
  arrow(logic_or_cases(logic_extract(cases_guard,either),first_case,second_case),cases_guard,r);
  arrow(logic_or_intro(logic_assume(p),q,false),p,either);
  arrow(logic_or_intro(logic_assume(q),p,true),q,either);
  Symbol contradiction=term(boolean.And,p,unary(boolean.Not,p));
  Theorem assumed_contradiction=logic_assume(contradiction);
  arrow(logic_contradiction(logic_and_left(assumed_contradiction),
    logic_and_right(assumed_contradiction),r),contradiction,r);
  exact(logic_refute(logic_and_left(assumed_contradiction),logic_and_right(assumed_contradiction)),
    boolean.True,unary(boolean.Not,contradiction));
  arrow(logic_extract(term(boolean.And,p,q),p),term(boolean.And,p,q),p);
  arrow(logic_extract(term(boolean.And,p,q),q),term(boolean.And,p,q),q);

  /* A reflexive operand needs no binary congruence, but the raw guard is
   * still preserved and the changing operand still needs propagation. */
  Symbol key=eq_value(p,q);
  Theorem changing=logic_assume(key);
  Theorem unchanged=logic_from_truth(key,proof_equation(eq_reflexive(r)));
  arrow(logic_eq_transitive(logic_from_truth(key,proof_equation(eq_reflexive(p))),changing),key,key);
  arrow(logic_eq_transitive(changing,logic_from_truth(key,proof_equation(eq_reflexive(q)))),key,key);
  arrow(logic_eq_transitive(changing,logic_eq_symmetry(changing)),key,eq_value(p,p));
  arrow(logic_eq_congruence(sets.In,changing,unchanged),key,eq_value(set_in(p,r),set_in(q,r)));
  arrow(logic_eq_congruence(sets.In,unchanged,changing),key,eq_value(set_in(r,p),set_in(r,q)));
  arrow(eq_right_congruence(sets.In,p,q,r),key,eq_value(set_in(r,p),set_in(r,q)));
  arrow(logic_eq_argument(sets.In,changing,r,false),key,eq_value(set_in(p,r),set_in(q,r)));
  arrow(logic_eq_argument(sets.In,changing,r,true),key,eq_value(set_in(r,p),set_in(r,q)));
  /* Compare the shared equality-to-implication bridge with the original
   * masked equality proof under a guard containing an opaque Boolean. */
  Symbol rewrite_guard=term(boolean.And,r,term(boolean.And,key,p));
  Theorem premise=logic_extract(rewrite_guard,p), equality=logic_extract(rewrite_guard,key);
  arrow(logic_eq_rewrite(premise,equality),rewrite_guard,q);
  arrow(eq_conditional_implication(equality,X,X,premise),rewrite_guard,q);
  Symbol a = eq_value(p, q), b = set_in(q, r);
  Symbol connectives[] = { boolean.Not, boolean.And, boolean.Or, boolean.Impl, prover_iff(), prover_xor() };
  for (size_t i = 0; i < sizeof(connectives) / sizeof(connectives[0]); ++i) {
    Symbol formula = term(connectives[i], a, b);
    exact(logic_proposition(formula), formula, ite_round(formula));
    exact(ite_round_boolean(connectives[i], p, q), ite_round(term(connectives[i], p, q)),
          term(connectives[i], ite_round(p), ite_round(q)));
  }
  Symbol quantified[] = { quant_exists(p), quant_all(p), quant_exists_and(p, q),
                           quant_all_implies(p, q), set_subset(p, q), ite_round(p) };
  for (size_t i = 0; i < sizeof(quantified) / sizeof(quantified[0]); ++i)
    exact(logic_proposition(quantified[i]), quantified[i], ite_round(quantified[i]));
  theory_scratch_reset(mark);
}

int main(int argc, char **argv) {
  theory_require(init(), "kernel initialization");
  axioms_init();

  Symbol p = theory_opaque("P"), q = theory_opaque("Q"), r = theory_opaque("R");
  if (argc > 1) {
    if (!strcmp(argv[1], "bad-close")) logic_close(logic_assume(p));
    else if (!strcmp(argv[1], "bad-round")) logic_proposition(p);
    else if (!strcmp(argv[1], "bad-apply-guard"))
      logic_apply(logic_assume(term(boolean.Impl,p,q)),logic_assume(p));
    else if (!strcmp(argv[1], "bad-apply-argument")) {
      Symbol pq=term(boolean.Impl,p,q), guard=term(boolean.And,pq,r);
      logic_apply(logic_extract(guard,pq),logic_extract(guard,r));
    }
    else if (!strcmp(argv[1], "bad-congruence-guard"))
      logic_eq_congruence(sets.In,logic_assume(eq_value(p,q)),
        logic_from_truth(r,proof_equation(eq_reflexive(r))));
    else if (!strcmp(argv[1], "bad-eq-rewrite-guard"))
      logic_eq_rewrite(logic_assume(p),logic_assume(eq_value(p,q)));
    else if (!strcmp(argv[1], "bad-eq-rewrite-source")) {
      Symbol key=eq_value(p,q), guard=term(boolean.And,key,q);
      logic_eq_rewrite(logic_extract(guard,q),logic_extract(guard,key));
    }
    else if (!strcmp(argv[1], "bad-eq-argument"))
      logic_eq_argument(context.Comp,logic_assume(eq_value(p,q)),r,true);
    else if (!strcmp(argv[1], "bad-weaken")) logic_weaken(p,logic_assume(q));
    else if (!strcmp(argv[1], "bad-contradiction-guard"))
      logic_contradiction(logic_assume(p),logic_assume(unary(boolean.Not,p)),r);
    else if (!strcmp(argv[1], "bad-contradiction-claims")) {
      Symbol guard=term(boolean.And,p,q);
      logic_contradiction(logic_and_left(logic_assume(guard)),logic_and_right(logic_assume(guard)),r);
    }
    else if (!strcmp(argv[1], "bad-refute-guard"))
      logic_refute(logic_assume(p),logic_assume(unary(boolean.Not,p)));
    else if (!strcmp(argv[1], "bad-refute-claims")) {
      Symbol guard=term(boolean.And,p,q);
      logic_refute(logic_extract(guard,p),logic_extract(guard,q));
    }
    else if (!strcmp(argv[1], "bad-meet-chain"))
      meet_chain(meet_projection(p,q,false),meet_projection(q,r,false));
    else if (!strcmp(argv[1], "bad-meet-conjoin"))
      meet_conjoin(meet_projection(p,q,false),meet_projection(q,r,false));
    else if (!strcmp(argv[1], "bad-meet-refute"))
      meet_refute(meet_projection(p,q,false),meet_projection(p,q,true));
    else if (!strcmp(argv[1], "bad-cases-guard"))
      logic_or_cases(logic_assume(term(boolean.Or,p,q)),logic_assume(p),logic_assume(q));
    else if (!strcmp(argv[1], "bad-cases-result")) {
      Symbol either=term(boolean.Or,p,q);
      logic_or_cases(logic_assume(either),bool_and_projection(either,p,true),
        bool_and_projection(either,q,true));
    }
    else if (!strcmp(argv[1], "bad-witness")) {
      Symbol point = term(boolean.Impl, set_in(r, p), set_in(r, q));
      set_subset_intro(p, q, logic_assume(point));
    } else if (!strcmp(argv[1], "bad-inverse")) {
      quant_exists_compose(p, ctx_extend(q), context.Tail, proof_refl(context.Id));
    } else if (!strcmp(argv[1], "bad-set-inverse")) {
      set_select_compose(p, q, ctx_extend(r), context.Tail, proof_refl(context.Id));
    } else if (!strcmp(argv[1], "bad-membership")) {
      set_equal_membership(p, q, wrong_membership, NULL);
    } else theory_require(false, "unknown negative test");
    return 0; /* A negative test reaching this line is a failure. */
  }
  rules_at(p, q, r);
  rules_at(X, Y, p);
  size_t reserved = theory_reserved_count(), symbols = theory_symbol_count();
  for (unsigned i = 0; i < 3; ++i) rules_at(p, q, r);
  theory_require(theory_reserved_count() == reserved && theory_symbol_count() == symbols,
                 "logic machinery retains no intermediate proofs");
  theory_require(theory_scratch_mark() == 0,
                 "logic scratch released");
  printf("Passed %u logic checks, including deductions under unrounded opaque guards.\n", checks);
  return 0;
}
