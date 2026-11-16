#include "prover/core/setup.h"
#include <stdio.h>
#include <string.h>
#include "prover/logic/fol.h"
#include "prover/core/cache.h"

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
  /* Nested binders compare directly; no quantified-implication fallback. */
  body=quant_all(quant_all(eq_value(ctx_bvar(2),ctx_bvar(1))));
  normalized=quant_all(quant_all(eq_value(ctx_lift(ctx_lift(value)),ctx_bvar(1))));
  Symbol evaluated=get_thm(fol_evaluate(value,body))->f;
  Theorem matched=fol_match(normalized,evaluated);
  theory_require(matched!=0,"lazy nested binder comparison");
  equation(matched,normalized,evaluated);
  theory_scratch_reset(mark);
}

static void lazy_comparison(Symbol f, Symbol a, Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  /* An opaque head needs no propagation axiom for kernel congruence. */
  Symbol assigned=ctx_let(a,context.Bvar0);
  Symbol first=term(f,assigned,b), second=term(f,a,b);
  Theorem matched=fol_match(first,second);
  theory_require(matched!=0,"lazy opaque application comparison");
  equation(matched,first,second);
  /* Non-invertible context maps are allowed by the derived pair law. */
  first=ctx_comp(set_upair(a,b),context.Tail);
  second=set_upair(ctx_comp(a,context.Tail),ctx_comp(b,context.Tail));
  matched=fol_match(first,second);
  theory_require(matched!=0,"lazy pair transport comparison");
  equation(matched,first,second);
  /* Unchanged branches must not be unfolded just because another argument
   * needs substitution. In particular f is not known to be pointwise. */
  Symbol closed=set_subset(set_bigunion(a),set_upair(a,b));
  first=term(boolean.And,closed,ctx_let(b,context.Bvar0));
  second=term(boolean.And,closed,b);
  matched=fol_match(first,second);
  theory_require(matched!=0,"lazy shared subtree comparison");
  equation(matched,first,second);
  /* Reject real differences, unproved pointwise propagation and pair eta. */
  ScratchMark before=theory_scratch_mark();
  theory_require(!fol_match(a,b),"distinct opaque atoms do not match");
  theory_require(!fol_match(ctx_comp(f,a),f),"opaque context dependence retained");
  theory_require(!fol_match(term(boolean.Pair,context.Bvar0,context.Tail),context.Id),"no pair eta assumption");
  theory_require(!fol_match(ite_round(a),a),"no implicit roundedness assumption");
  theory_require(!fol_match(ite_round(eq_value(a,b)),eq_value(a,a)),
                 "rounding does not identify distinct predicates");
  theory_require(theory_scratch_mark()==before,"failed matches release scratch");
  /* A rounded predicate is equal to its unrounded representation only
   * when its Boolean-valuedness can itself be proved. */
  Symbol predicate=term(boolean.Or,eq_value(a,b),unary(boolean.Not,set_in(a,b)));
  equation(fol_match(ite_round(predicate),predicate),ite_round(predicate),predicate);
  equation(fol_match(predicate,ite_round(predicate)),predicate,ite_round(predicate));
  FolMatchOptions protected_predicate={.work_limit=100,.boundaries=&predicate,.boundary_count=1};
  theory_require(!fol_match_with(ite_round(predicate),predicate,&protected_predicate),
                 "roundedness matching respects explicit unfolding boundaries");
  Symbol definition=term(boolean.And,X,unary(boolean.Not,Y));
  first=term(definition,a,b);
  second=term(boolean.And,a,unary(boolean.Not,b));
  matched=fol_match(first,second);
  theory_require(matched!=0,"lazy definition exposure");
  equation(matched,first,second);
  FolMatchOptions options={.work_limit=100,.boundaries=&definition,.boundary_count=1};
  before=theory_scratch_mark();
  theory_require(!fol_match_with(first,second,&options),"explicit unfolding boundary");
  theory_require(theory_scratch_mark()==before,"guarded match releases scratch");
  first=term(definition,assigned,b);
  second=term(definition,a,b);
  matched=fol_match_with(first,second,&options);
  theory_require(matched!=0,"congruence works across an unfolding boundary");
  equation(matched,first,second);
  options.work_limit=0;
  theory_require(!fol_match_with(first,second,&options),"matching work bound");
  proof_cache_begin(128);
  Symbol body=term(definition,ctx_lift(a),ctx_lift(b));
  fol_evaluate(a,body); /* A cached expanded result must not cross the scope. */
  FolFold scope;
  fol_fold_begin(&scope,definition);
  equation(fol_evaluate(a,body),ite_round(ctx_let(a,body)),ite_round(term(definition,a,b)));
  /* Grow the scoped index and restore shadowed operators across removals.
   * This also exercises cache invalidation when the outer fold survives. */
  FolFold nested_scopes[96];
  for(size_t i=0;i<96;++i)fol_fold_begin(nested_scopes+i,definition);
  for(size_t i=96;i--;) {
    fol_fold_end(nested_scopes+i);
    equation(fol_evaluate(a,body),ite_round(ctx_let(a,body)),ite_round(term(definition,a,b)));
  }
  fol_fold_end(&scope);
  /* The folded and ordinary representations still compare exactly. */
  matched=fol_match(ite_round(term(definition,a,b)),ite_round(term(boolean.And,a,unary(boolean.Not,b))));
  theory_require(matched!=0,"folded definition agrees with expansion");
  proof_cache_end();
  /* A recursor-like definition transports its value argument pointwise,
   * while its predicate argument keeps the new bound head. */
  Symbol binder=term(boolean.Pair,X,quant_choice(Y));
  Symbol bound_call=term(binder,ctx_lift(a),f),env=ctx_extend(b);
  fol_fold_binder_begin(&scope,binder,2);
  equation(fol_value(b,bound_call),ctx_let(b,bound_call),term(binder,a,quant_rebase(f,env)));
  fol_fold_end(&scope);
  /* Function data is weakened past a formula binder, then rebased when
   * that formula is instantiated. Cancel the two only inside the operator
   * that consumes the data under an actual argument binder. */
  Symbol function=ctx_let(X,Y);
  Symbol weakened=ctx_comp(f,ctx_keep(context.Tail));
  body=term(function,ctx_lift(a),weakened);
  fol_fold_function_data_begin(&scope,function);
  equation(fol_value(b,body),ctx_let(b,body),term(function,a,f));
  fol_fold_end(&scope);
  /* Cancellation follows from binder transport, including a definition
   * whose function data is consumed by choice rather than directly by let. */
  Symbol choice_body=term(binder,ctx_lift(a),weakened);
  fol_fold_function_data_begin(&scope,binder);
  equation(fol_value(b,choice_body),ctx_let(b,choice_body),term(binder,a,f));
  fol_fold_end(&scope);
  /* Ordinary binder folding retains its documented rebased normal form. */
  fol_fold_binder_begin(&scope,function,2);
  equation(fol_value(b,body),ctx_let(b,body),
           term(function,a,quant_rebase(weakened,ctx_extend(b))));
  fol_fold_end(&scope);
  /* The alias predates registration of a proved diagonal law. Comparing
   * it later must bridge the alias before unfolding the canonical call. */
  Symbol diagonal=term(boolean.And,X,X);
  Symbol alias=get_thm(theory_define(diagonal,X,X))->out;
  theory_unary(diagonal,theory_keep(proof_substitute(diagonal,X,X)));
  equation(fol_equal(unary(boolean.Not,diagonal),unary(boolean.Not,alias)),
    unary(boolean.Not,diagonal),unary(boolean.Not,alias));
  theory_scratch_reset(mark);
}

static void object_substitution(Symbol f,Symbol a,Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  Symbol env=ctx_extend(a),mapped=ctx_comp(f,env);
  equation(fol_match(ctx_let(a,f),mapped),ctx_let(a,f),mapped);
  Symbol other=ctx_comp(f,ctx_comp(context.Id,env));
  equation(fol_match(other,mapped),other,mapped);
  Symbol hypothesis=eq_value(a,b);
  arrow(fol_object_congruence(logic_assume(hypothesis),f),hypothesis,
    eq_value(mapped,ctx_comp(f,ctx_extend(b))));
  /* Reconstructing the input pair is valid under a binder, but not as an
   * identity on arbitrary contexts. Choice extensionality supplies the law. */
  Symbol eta=term(boolean.Pair,context.Bvar0,context.Tail),rebased=ctx_comp(f,eta);
  theory_require(!fol_match(rebased,f),"no unrestricted context eta");
  equation(fol_equal(quant_choice(rebased),quant_choice(f)),quant_choice(rebased),quant_choice(f));
  equation(fol_equal(quant_all(rebased),quant_all(f)),quant_all(rebased),quant_all(f));
  /* A cached match must still honor explicit boundaries and zero fuel. */
  proof_cache_begin(128);
  Symbol op=term(boolean.And,X,unary(boolean.Not,Y));
  Symbol lhs=term(op,a,b),rhs=term(boolean.And,a,unary(boolean.Not,b));
  equation(fol_equal(lhs,rhs),lhs,rhs);
  FolMatchOptions limits={.work_limit=100,.boundaries=&op,.boundary_count=1};
  theory_require(!fol_match_with(lhs,rhs,&limits),"cached equality respects boundary");
  limits.boundary_count=0; limits.work_limit=0;
  theory_require(!fol_match_with(lhs,rhs,&limits),"cached equality respects work bound");
  proof_cache_end();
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

static void opaque_predicates(Symbol p, Symbol a, Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  Symbol body=term(boolean.And,set_in(context.Bvar0,ctx_lift(a)),ctx_lift(p));
  equation(fol_evaluate(b,body),ite_round(ctx_let(b,body)),term(boolean.And,set_in(b,a),ite_round(p)));
  body=unary(conditional.RoundBool,X);
  equation(fol_evaluate(b,body),ite_round(ctx_let(b,body)),ite_round(ctx_comp(X,ctx_extend(b))));
  theory_scratch_reset(mark);
}

static void supplied_values(Symbol a,Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  Symbol tuple=term(boolean.Pair,unary(boolean.P0,context.Bvar0),unary(boolean.P1,context.Bvar0));
  Symbol body=eq_value(tuple,ctx_lift(b));
  Theorem value=fol_compose(tuple,ctx_extend(a));
  ThmBody saved=*get_thm(value);
  Theorem facts[]={value,value}; /* Duplicate supplied equations are harmless. */
  Symbol expected=get_thm(fol_evaluate(a,body))->f;
  equation(fol_evaluate_using(a,body,2,facts),ite_round(ctx_let(a,body)),expected);
  /* Facts for another environment cannot rewrite this witness's tuple. */
  expected=get_thm(fol_evaluate(b,body))->f;
  equation(fol_evaluate_using(b,body,2,facts),ite_round(ctx_let(b,body)),expected);
  theory_require(!memcmp(get_thm(value),&saved,sizeof(saved)),"evaluation preserves supplied theorem");
  theory_scratch_reset(mark);
}

/* Raw imported definitions may retain f(X,X) after f has been proved unary.
 * Exercise both the lazy comparison and the stack normalizer with that alias. */
static void unary_aliases(Symbol a,Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  Symbol alias=get_thm(theory_define(context.Lift,X,X))->out;
  Symbol expression=ctx_comp(alias,ctx_extend(a));
  equation(fol_equal(expression,X),expression,X);
  Symbol body=ctx_lift(alias),environment=term(boolean.Pair,a,ctx_extend(b));
  equation(ctx_normalize(body,environment),ctx_comp(body,environment),X);
  Symbol function=get_thm(theory_define(boolean.And,unary(boolean.Not,X),X))->out;
  Theorem unary_law=fol_prove_unary(function);
  ThmBody expected={function,function,X,X};
  theory_require(!memcmp(get_thm(unary_law),&expected,sizeof(expected)),"derived unary law");
  theory_require(fol_prove_unary(function)==unary_law,"reuse derived unary law");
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
      logic_proposition(p);
    else if (!strcmp(argv[1], "bad-fold")) {
      FolFold scope;
      fol_fold_begin(&scope,context.Lift);
      fol_evaluate(a,unary(context.Lift,b));
    }
    else if (!strcmp(argv[1], "bad-extract"))
      logic_extract(term(boolean.And, p, a), b);
    else
      theory_require(false, "unknown negative test");
    return 0;
  }
  /* A unary operation applied to the formal X is the operation's own node, so ctxLift(X) = ctxComp(X,ctxTail) and
   * its unfolding is the identity.  An unreduced let(w,ctxLift(X)) must still evaluate to X (the environment has to be
   * normalized when the head step makes no progress). */
  {
    Symbol values[3]={X,Y,term(boolean.Pair,X,Y)};
    for (int i=0;i<3;++i) {
      ScratchMark mark=theory_scratch_mark();
      Symbol v=values[i];
      fol_equal(ctx_let(p,ctx_lift(v)),v);
      fol_equal(ctx_let(p,ctx_lift(ctx_lift(v))),ctx_lift(v));
      theory_scratch_reset(mark);
      ++checks;
    }
  }
  unary_aliases(a,b);
  supplied_values(a,b);
  opaque_predicates(p,a,b);
  object_substitution(p,a,b);
  lazy_comparison(p,a,b);
  simultaneous_universals(a,b);
  simultaneous_universals(X,Y);
  nested(p, a, b);
  nested(p, X, Y);
  binder_equalities(a);
  binder_equalities(X);
  size_t reserved = theory_reserved_count(), symbols = theory_symbol_count();
  for (unsigned i = 0; i < 3; ++i) {
    supplied_values(a,b);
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
