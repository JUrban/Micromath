#include "definitions/arithmetic.h"
#include "definitions/graphs.h"
#include "prover/arithmetic/theorems.h"
#include "prover/four-color/internal.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/theorems.h"

static Theorem apply(Theorem rule, Theorem premise) {
  Symbol expected = view(get_thm(rule)->y,boolean.Impl).x;
  return logic_apply(rule,fol_align_conclusion(premise,expected));
}

static Theorem set_law(DefinitionState *s, const char *name, Symbol a, Symbol b, Symbol guard) {
  const SetTheoryChallenge *c = set_theory_challenge(name);
  Theorem proof = require_set_theory_theorem(s,c);
  Symbol op = require_set_theory_challenge(s,c);
  proof = proof_template_instantiate(proof_equation(proof),a,b);
  return fol_rewrite(logic_from_truth(guard,proof),opened(op,a,b));
}

static Theorem arithmetic_law(DefinitionState *s, const char *name, Symbol a, Symbol b, Symbol guard) {
  const DefinitionChallenge *c = arithmetic_challenge(name);
  Theorem proof = require_arithmetic_theorem(s,c);
  Symbol op = definition_require(s,&c->recipe);
  proof = proof_template_instantiate(proof_equation(proof),a,b);
  return fol_rewrite(logic_from_truth(guard,proof),opened(op,a,b));
}

/* A color witness makes the ordinal-palette predicate satisfiable. Its
 * membership minimum is below the supplied palette in ordinal order. */
Theorem graph_chromatic_bound(DefinitionState *s, Symbol target) {
  ScratchMark mark = theory_scratch_mark();
  Symbol nat = require_natural(s), ordinal = require_ordinal(s), color = require_graph_coloring(s);
  Symbol chromatic = require_chromatic_number(s), le = require_integer_le(s);
  Symbol minimum = require_membership_minimum(s), less = require_integer_less(s);
  const char *laws[] = {"membership-minimum","ordinal-comparison","nat-member"};
  for (size_t i = 0; i < sizeof(laws)/sizeof(*laws); ++i)
    (void)require_set_theory_theorem(s,set_theory_challenge(laws[i]));
  (void)require_arithmetic_theorem(s,arithmetic_challenge("int-less-natural"));
  FolOperator operators[] = {{nat,0,1},{ordinal,0,1},{color,0,2},{minimum,1,1},{less,0,2},{le,0,2}};
  FolFold scopes[sizeof(operators)/sizeof(*operators)];
  fol_operators_begin(scopes,sizeof(operators)/sizeof(*operators),operators);

  ThmBody statement = view(get_thm(opened(target,X,Y))->f,boolean.Impl);
  Symbol guard = statement.x, palette = unary(boolean.P0,Y), assignment = unary(boolean.P1,Y);
  Theorem given = logic_assume(guard), paletteNat = logic_and_left(given), paletteColor = logic_and_right(given);
  Theorem paletteOrd = logic_and_left(fol_rewrite(paletteNat,opened(nat,palette,palette)));
  Theorem definition = opened(chromatic,X,X);
  Symbol selected = get_thm(definition)->f, predicate = view(selected,minimum).x;
  Symbol exists = quant_exists(predicate);
  Symbol paletteRow = get_thm(fol_evaluate(palette,predicate))->f;
  Symbol hasColor = view(paletteRow,boolean.And).y;
  Theorem suppliedColor = opened(color,X,Y);
  Symbol colorPair = term(boolean.Pair,palette,assignment);
  Theorem pairedColor = opened(color,X,colorPair);
  Theorem sameColor = fol_equal(get_thm(suppliedColor)->f,get_thm(pairedColor)->f);
  Theorem pack = proof_trans(suppliedColor,sameColor);
  paletteColor = fol_rewrite(paletteColor,proof_trans(pack,proof_symm(pairedColor)));
  Theorem witness = fol_exists_intro(hasColor,assignment,paletteColor);
  Theorem nonempty = fol_exists_intro(exists,palette,bool_implications_conjoin(paletteOrd,witness));
  Theorem found = apply(set_law(s,"membership-minimum",predicate,predicate,guard),nonempty);
  Theorem evaluate = proof_trans(ite_round_definition(ctx_let(selected,predicate)),fol_evaluate(selected,predicate));
  Theorem selectedRow = fol_rewrite(logic_and_left(found),evaluate);
  Theorem selectedOrd = logic_and_left(selectedRow);
  Theorem comparison = apply(set_law(s,"ordinal-comparison",selected,palette,guard),
      bool_implications_conjoin(selectedOrd,paletteOrd));

  Symbol larger = set_in(palette,selected), noLarger = unary(boolean.Not,larger);
  Symbol largerGuard = both(guard,larger);
  Theorem absent = apply(fol_all_eliminate(logic_weaken(largerGuard,logic_and_right(found)),palette),
      logic_and_right(logic_assume(largerGuard)));
  Theorem present = bool_implications_conjoin(paletteOrd,witness);
  absent = fol_align_conclusion(absent,unary(boolean.Not,paletteRow));
  Theorem contradiction = logic_contradiction(logic_weaken(largerGuard,present),absent,boolean.False);
  Theorem noMember = fol_rewrite(logic_curry(contradiction),
      boolean_equation(term(boolean.Impl,larger,boolean.False),noLarger,1,&larger));

  Symbol smaller = set_in(selected,palette), same = eq_value(selected,palette);
  Symbol alternatives = term(boolean.Or,smaller,same);
  Symbol reduction = term(boolean.Impl,both(get_thm(comparison)->y,noLarger),alternatives);
  Symbol atoms[] = {smaller,same,larger};
  Theorem possible = apply(logic_from_truth(guard,boolean_tautology(reduction,3,atoms)),
      bool_implications_conjoin(comparison,noMember));
  Symbol smallerGuard = both(guard,smaller), sameGuard = both(guard,same);
  Theorem below = apply(set_law(s,"nat-member",palette,selected,smallerGuard),
      bool_implications_conjoin(logic_weaken(smallerGuard,paletteNat),logic_and_right(logic_assume(smallerGuard))));
  Theorem equal = logic_eq_rewrite(logic_weaken(sameGuard,paletteNat),
      fol_object_congruence(logic_eq_symmetry(logic_and_right(logic_assume(sameGuard))),unary(nat,context.Bvar0)));
  Theorem selectedNat = logic_or_cases(possible,below,equal);
  Theorem order = apply(arithmetic_law(s,"int-less-natural",palette,selected,guard),
      bool_implications_conjoin(paletteNat,selectedNat));
  Theorem noStrict = logic_eq_rewrite(noMember,
      fol_object_congruence(logic_eq_symmetry(order),unary(boolean.Not,context.Bvar0)));
  Theorem bound = fol_rewrite_reverse(noStrict,opened(le,selected,palette));
  Theorem result = bool_implications_conjoin(selectedNat,bound);
  Symbol raw = unary(chromatic,X);
  Theorem change = logic_from_truth(guard,proof_equation(eq_introduce(proof_symm(definition))));
  Symbol row = both(unary(nat,context.Bvar0),term(le,context.Bvar0,ctx_lift(palette)));
  result = logic_eq_rewrite(result,fol_object_congruence(change,row));
  result = fol_align_conclusion(result,both(unary(nat,raw),term(le,raw,palette)));
  fol_operators_end(scopes,sizeof(operators)/sizeof(*operators));
  return theory_scratch_return(mark,fol_align_conclusion(result,statement.y));
}
