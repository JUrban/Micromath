#include "setup.h"
#include <stdio.h>
#include <string.h>
#include "proving-fol.h"

static unsigned checks;
static void arrow(Theorem t, Symbol guard, Symbol conclusion) {
  ThmBody h = *get_thm(t);
  theory_require(h.out == boolean.True && h.f == boolean.Impl && h.x == guard && h.y == conclusion,
                 "first-order proof result");
  ++checks;
}

static void nested(Symbol guard, Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  Symbol body = eq_value(ctx_bvar(1), ctx_bvar(1));
  Symbol all = quant_all(quant_all(body));
  Symbol first = fol_witness(all, false);
  Symbol inner = get_thm(fol_evaluate(first, fol_body(all, false)))->f;
  Theorem reflexive = logic_from_truth(guard, proof_equation(eq_reflexive(first)));
  Theorem result = fol_all_intro(all, fol_all_intro(inner, reflexive));
  arrow(result, guard, all);
  result = fol_all_eliminate(fol_all_eliminate(result, a), b);
  arrow(result, guard, eq_value(a, a));

  Symbol pair = term(boolean.Pair, ctx_bvar(1), context.Bvar0);
  Symbol target = term(boolean.Pair, ctx_lift(ctx_lift(a)), ctx_lift(ctx_lift(b)));
  Symbol exists = quant_exists(quant_exists(eq_value(pair, target)));
  Symbol at_a = get_thm(fol_evaluate(a, fol_body(exists, true)))->f;
  reflexive = logic_from_truth(guard, proof_equation(eq_reflexive(term(boolean.Pair, a, b))));
  result = fol_exists_intro(exists, a, fol_exists_intro(at_a, b, reflexive));
  arrow(result, guard, exists);
  Symbol w = fol_witness(exists, true);
  result = fol_exists_eliminate(result);
  Symbol w2 = fol_witness(get_thm(result)->y, true);
  result = fol_exists_eliminate(result);
  arrow(result, guard, eq_value(term(boolean.Pair, w, w2), term(boolean.Pair, a, b)));

  Symbol eq = eq_value(a, b), p = term(boolean.And, guard, eq);
  Theorem equality = logic_extract(p, eq), same = logic_from_truth(p, proof_equation(eq_reflexive(guard)));
  arrow(logic_eq_congruence(boolean.Pair, equality, same), p,
        eq_value(term(boolean.Pair, a, guard), term(boolean.Pair, b, guard)));
  theory_scratch_reset(mark);
}

static void equation(Theorem t, Symbol first, Symbol second) {
  ThmBody h=*get_thm(t);
  theory_require(h.out==first && h.f==second && h.x==X && h.y==Y,"binder equality");
  ++checks;
}

static void binder_equalities(Symbol value) {
  ScratchMark mark=theory_scratch_mark();
  Symbol body=set_in(context.Bvar0,ctx_lift(context.Bvar0));
  Symbol normalized=set_in(context.Bvar0,ctx_lift(value));
  Symbol rebased=quant_rebase(body,ctx_extend(value));
  equation(fol_equal(quant_all(normalized),quant_all(rebased)),quant_all(normalized),quant_all(rebased));
  equation(fol_equal(quant_exists(rebased),quant_exists(normalized)),quant_exists(rebased),quant_exists(normalized));
  /* Matching bodies written with the binary quantifier notation. */
  Symbol binary=quant_all_implies(body,body), unary_form=quant_all(term(boolean.Impl,body,body));
  equation(fol_equal(binary,unary_form),binary,unary_form);
  /* Nested binders still use the checked witness fallback when direct
   * rebasing cannot normalize the complete body. */
  body=quant_all(quant_all(eq_value(ctx_bvar(2),ctx_bvar(1))));
  normalized=quant_all(quant_all(eq_value(ctx_lift(ctx_lift(value)),ctx_bvar(1))));
  Symbol evaluated=get_thm(fol_evaluate(value,body))->f;
  equation(fol_equal(normalized,evaluated),normalized,evaluated);
  theory_scratch_reset(mark);
}

static void simultaneous_universals(Symbol a, Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  Symbol body=set_in(context.Bvar0,ctx_lift(a));
  Symbol second=eq_value(context.Bvar0,ctx_lift(b));
  Symbol all=quant_all(body), other=quant_all_implies(body,second);
  Symbol conjunction=term(boolean.And,all,other);
  Theorem hypothesis=logic_assume(conjunction);
  Theorem first=fol_all_eliminate(logic_and_left(hypothesis),b);
  Theorem next=fol_all_eliminate(logic_and_right(hypothesis),b);
  ThmBody expected=*get_thm(bool_implications_conjoin(first,next));
  Theorem result=fol_all_eliminate_both(hypothesis,b);
  theory_require(!memcmp(get_thm(result),&expected,sizeof(expected)),"simultaneous universal elimination matches separate elimination");
  ++checks;
  theory_scratch_reset(mark);
}

int main(int argc, char **argv) {
  theory_require(init(), "kernel initialization");
  axioms_init();

  Symbol p = theory_opaque("guard"), a = theory_opaque("a"), b = theory_opaque("b");
  if (argc > 1) {
    Symbol body = eq_value(context.Bvar0, ctx_lift(a));
    Theorem wrong = logic_from_truth(p, proof_equation(eq_reflexive(a)));
    if (!strcmp(argv[1], "bad-all"))
      fol_all_intro(quant_all(body), wrong);
    else if (!strcmp(argv[1], "bad-exists"))
      fol_exists_intro(quant_exists(body), b, wrong);
    else if (!strcmp(argv[1], "bad-atoms"))
      fol_equal(set_in(a, b), eq_value(a, b));
    else if (!strcmp(argv[1], "bad-rebased"))
      fol_equal(quant_all(eq_value(context.Bvar0,ctx_lift(a))),
        quant_all(quant_rebase(eq_value(context.Bvar0,ctx_lift(context.Bvar0)),ctx_extend(b))));
    else if (!strcmp(argv[1], "bad-round"))
      fol_evaluate(b,term(boolean.And,set_in(context.Bvar0,ctx_lift(a)),ctx_lift(p)));
    else if (!strcmp(argv[1], "bad-extract"))
      logic_extract(term(boolean.And, p, a), b);
    else
      theory_require(false, "unknown negative test");
    return 0;
  }
  simultaneous_universals(a,b);
  simultaneous_universals(X,Y);
  nested(p, a, b);
  nested(p, X, Y);
  binder_equalities(a);
  binder_equalities(X);
  size_t reserved = theory_reserved_count(), symbols = theory_symbol_count();
  for (unsigned i = 0; i < 3; ++i) {
    simultaneous_universals(a,b);
    nested(p, a, b);
    binder_equalities(a);
  }
  theory_require(theory_reserved_count() == reserved && theory_symbol_count() == symbols &&
                     theory_scratch_mark() == 0,
                 "first-order scratch released");
  printf("Passed %u nested first-order and guarded congruence checks.\n", checks);
  return 0;
}
