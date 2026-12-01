#include "theorems.h"
#include "prover/sets/cardinals.h"
#include "definitions/functions.h"
#include "definitions/set-theory.h"
#include "prover/arithmetic/theorems.h"
#include "prover/core/lemma-store.h"
#include "prover/core/profile.h"
#include "prover/core/recipes.h"
#include "prover/core/setup.h"
#include "prover/logic/ite-rewrite.h"
#include "prover/logic/boolean-prover.h"
#include "prover/sets/algebra.h"
#include "prover/sets/graphs.h"
#include "prover/sets/theorems.h"
#include <string.h>
static DefinitionState *state;
static Symbol both(Symbol a, Symbol b) { return term(boolean.And, a, b); }
static Symbol neg(Symbol a) { return unary(boolean.Not, a); }
static Symbol norm(Symbol a) { return unary(require_to_list(state), a); }
static Symbol len(Symbol a) { return unary(require_list_length(state), a); }
static Symbol valid(Symbol a) { return unary(require_is_list(state), a); }
static Symbol cat(Symbol a, Symbol b) {
  return term(require_list_concat(state), a, b);
}
static Symbol single(Symbol a) {
  return unary(require_list_singleton(state), a);
}
static Symbol nat(Symbol a) { return unary(require_natural(state), a); }
static Symbol add(Symbol a, Symbol b) {
  return term(require_integer_add(state), a, b);
}
static Symbol sub(Symbol a, Symbol b) {
  return term(require_integer_sub(state), a, b);
}
static Symbol at(Symbol a, Symbol b) {
  return term(require_graph_apply(state), a, b);
}
static Theorem opened(Symbol f, Symbol x, Symbol y) {
  ScratchMark mark = theory_scratch_mark();
  Theorem def = theory_node(f).definition;
  theory_require(def != 0, "list definition");
  ThmBody d = *get_thm(def);
  Theorem a = proof_template_substitute(d.x, x, y),
          b = d.x == d.y ? a : proof_template_substitute(d.y, x, y),
          application = proof_app(d.f, get_thm(a)->out, get_thm(b)->out),
          out = theory_scratch_reserve(1);
  theory_require(rule_substitute2(def, a, b, application, out),
                 "list definition application");
  return theory_scratch_return(mark, proof_equation_symm(out));
}
static ThmBody app(Symbol v, Symbol f) {
  if (v == f)
    return (ThmBody){v, f, X, theory_node(f).unary ? X : Y};
  Theorem d = theory_node(v).definition;
  if (!d || get_thm(d)->f != f)
    theory_diagnose_terms("list application", f, v);
  theory_require(d && get_thm(d)->f == f, "list application");
  return *get_thm(d);
}
static Theorem chain(Theorem a, Theorem b) {
  if (get_thm(a)->f != get_thm(b)->out)
    a = proof_trans(a, fol_equal(get_thm(a)->f, get_thm(b)->out));
  return proof_trans(a, b);
}
static Theorem exact(Theorem t) {
  t = proof_equation(t);
  ThmBody d = app(get_thm(t)->f, equality_axioms.Eq);
  return eq_eliminate(proof_as_application(t, equality_axioms.Eq, d.x, d.y));
}
static Theorem under(Symbol g, Theorem t) {
  return logic_from_truth(g, proof_equation(eq_introduce(t)));
}
static Theorem equal_chain(Theorem a, Theorem b) {
  ThmBody x = app(get_thm(a)->y, equality_axioms.Eq),
          y = app(get_thm(b)->y, equality_axioms.Eq);
  if (x.y != y.x)
    a = logic_eq_transitive(a, under(get_thm(a)->x, fol_equal(x.y, y.x)));
  return logic_eq_transitive(a, b);
}
static Theorem match(Theorem t, Symbol target) {
  return fol_align_conclusion(t, target);
}
static Theorem map(Symbol op, Theorem eq) {
  fol_prove_unary(op);
  FolFold f;
  fol_fold_begin(&f, op);
  Theorem t = fol_object_congruence(eq, unary(op, context.Bvar0));
  fol_fold_end(&f);
  return t;
}
static Theorem arg(Symbol op, Theorem eq, Symbol fixed, bool second) {
  if (!theory_node(op).definition)
    return logic_eq_argument(op, eq, fixed, second);
  FolFold f;
  fol_fold_begin(&f, op);
  Theorem t = fol_object_congruence(
      eq, term(op, second ? ctx_lift(fixed) : context.Bvar0,
               second ? context.Bvar0 : ctx_lift(fixed)));
  fol_fold_end(&f);
  return t;
}
static Theorem use_truth(Theorem t, Theorem premise) {
  ThmBody d = app(get_thm(t)->f, boolean.Impl);
  return bool_implication_transitive(
      match(premise, d.x), proof_as_application(t, boolean.Impl, d.x, d.y));
}
static Theorem external(const DefinitionChallenge *c,
                        Theorem (*load)(DefinitionState *,
                                        const DefinitionChallenge *),
                        Symbol a, Symbol b) {
  Symbol f = definition_require(state, &c->recipe);
  Theorem t = chain(proof_equation(load(state, c)), opened(f, X, Y));
  return proof_equation(proof_template_instantiate(t, a, b));
}
static Theorem arithmetic(const char *n, Symbol a, Symbol b) {
  return external(arithmetic_challenge(n), require_arithmetic_theorem, a, b);
}
static Theorem set_law(const char *n, Symbol a, Symbol b) {
  return external(set_theory_challenge(n), require_set_theory_theorem, a, b);
}
static Theorem truth(const char *n, Symbol a, Symbol b) {
  return external(list_challenge(n), require_list_theorem, a, b);
}
static Theorem eq_law(const char *n, Symbol a, Symbol b) {
  return exact(truth(n, a, b));
}
static Theorem use(const char *n, Symbol a, Symbol b, Theorem p) {
  return use_truth(truth(n, a, b), p);
}
static Theorem select_value(Symbol c, Symbol a, Symbol b, bool yes) {
  Symbol g = yes ? c : neg(c);
  Theorem t;
  if (yes) {
    Theorem u = ite_same_then(c, a, b, a);
    Theorem v = ite_diagonal(c, a);
    t = chain(u, v);
  } else {
    t = ite_rewrite(proof_refl(g), proof_symm(ite_swap(c, b, a)),
                    proof_refl(b));
    t = chain(chain(t, ite_same_then(g, b, a, b)), ite_diagonal(g, b));
  }
  return conditional_predicate_with_round(
      conditional_selection(g, ite(c, a, b), yes ? a : b, t),
      logic_proposition(g));
}
static Theorem normalize_case(Symbol x, Theorem condition, bool yes) {
  Symbol g = get_thm(condition)->x;
  Theorem selection = bool_implication_transitive(
      condition, select_value(valid(x), x, boolean.False, yes));
  return equal_chain(under(g, opened(require_to_list(state), x, x)), selection);
}
static Theorem length_def(Symbol x) {
  FolFold u;
  fol_unfold_begin(&u, require_list_length(state));
  Theorem t = fol_equal(len(x), unary(require_function_domain(state), norm(x)));
  fol_fold_end(&u);
  return t;
}
static Theorem list_parts(Symbol x, Theorem p) {
  Theorem d = opened(require_is_list(state), x, x);
  return match(fol_rewrite(p, d), both(fun_function(x), nat(fun_domain(x))));
}
static Theorem make_list(Symbol x, Theorem function, Theorem natural) {
  Theorem d = opened(require_is_list(state), x, x);
  return fol_rewrite_reverse(
      match(bool_implications_conjoin(function, natural), get_thm(d)->f), d);
}
static Theorem empty_list(void) {
  FolFold raw;
  fol_unfold_begin(&raw, require_function_graph(state));
  Theorem image =
      set_image_empty(term(boolean.Pair, context.Bvar0, context.Bvar0));
  Theorem function = fun_image_function(boolean.False, context.Bvar0);
  function = chain(function, fol_equal(get_thm(function)->f,
                                       fun_function(get_thm(image)->out)));
  function = chain(function,
                   proof_diagonal_congruence(require_function(state), image));
  Theorem domain = set_image_empty(unary(boolean.P0, context.Bvar0));
  Theorem natural = logic_from_truth(boolean.True, set_law("nat-zero", X, Y));
  natural = fol_rewrite_reverse(
      natural, proof_diagonal_congruence(require_natural(state), domain));
  Theorem result = logic_close(make_list(
      boolean.False, logic_from_truth(boolean.True, function), natural));
  fol_fold_end(&raw);
  return result;
}
static Theorem identity(void) {
  return normalize_case(X, logic_assume(valid(X)), true);
}
static Theorem normalized_valid(void) {
  Symbol p = valid(X), cases = term(boolean.Or, p, neg(p));
  Theorem branches[2];
  for (unsigned i = 0; i < 2; ++i) {
    Symbol g = both(boolean.True, i ? neg(p) : p);
    Theorem cond = logic_and_right(logic_assume(g)),
            e = normalize_case(X, cond, !i),
            v = i ? logic_from_truth(g, truth("list-empty", X, Y)) : cond;
    branches[i] = fol_eq_rewrite_bounded(
        v, fol_object_congruence(logic_eq_symmetry(e), valid(context.Bvar0)),
        NULL);
  }
  (void)cases;
  return logic_close(logic_or_cases(
      logic_from_truth(boolean.True, proof_symm(bool_or_complement(p))),
      branches[0], branches[1]));
}
static Theorem idempotent(void) {
  return logic_close(
      use("to-list-identity", norm(X), Y,
          logic_from_truth(boolean.True, truth("to-list-valid", X, Y))));
}
static Theorem length_natural(void) {
  Theorem p = list_parts(
      norm(X), logic_from_truth(boolean.True, truth("to-list-valid", X, Y)));
  return logic_close(fol_rewrite_reverse(
      logic_and_right(p),
      proof_diagonal_congruence(require_natural(state), length_def(X))));
}
static Theorem length_normalized(void) {
  FolFold u;
  fol_unfold_begin(&u, require_list_length(state));
  Theorem t = proof_equation(eq_introduce(chain(
      chain(length_def(norm(X)),
            proof_diagonal_congruence(require_function_domain(state),
                                      eq_law("to-list-idempotent", X, Y))),
      proof_symm(length_def(X)))));
  fol_fold_end(&u);
  return t;
}
static Theorem normalized_empty(void) {
  return exact(logic_close(
      use("to-list-identity", boolean.False, Y,
          logic_from_truth(boolean.True, truth("list-empty", X, Y)))));
}
static Theorem length_empty(void) {
  Theorem d = chain(length_def(boolean.False),
                    proof_diagonal_congruence(require_function_domain(state),
                                              normalized_empty()));
  return proof_equation(eq_introduce(
      chain(d, set_image_empty(unary(boolean.P0, context.Bvar0)))));
}
static Theorem nonempty_valid(void){
 Symbol p=valid(X),g=neg(eq_value(len(X),boolean.False)),h=both(g,neg(p));
 Theorem normalized=normalize_case(X,logic_and_right(logic_assume(h)),false);
 Theorem zero=under(h,proof_symm(eq_law("list-length-normalized",X,Y)));
 zero=equal_chain(zero,map(require_list_length(state),normalized));
 zero=equal_chain(zero,under(h,eq_law("list-length-empty",X,Y)));
 zero=fol_align_conclusion(zero,eq_value(len(X),boolean.False));
 Theorem no=logic_contradiction(zero,logic_and_left(logic_assume(h)),p);
 return logic_or_cases(logic_from_truth(g,proof_symm(bool_or_complement(p))),logic_and_right(logic_assume(both(g,p))),no);
}
static Theorem singleton_properties(void) {
  return logic_from_truth(boolean.True,
                          fun_singleton_properties(boolean.False, X));
}
static Theorem singleton_def(Symbol x) {
  return opened(require_list_singleton(state), x, x);
}
static Theorem single_valid(void) {
  Theorem props = singleton_properties(),
          function = logic_and_left(logic_and_left(props)),
          domain = logic_and_left(logic_and_right(props));
  Theorem one = logic_from_truth(boolean.True,
                                 set_law("nat-successor", boolean.False, Y));
  one = fol_apply_bounded(
      one, logic_from_truth(boolean.True, set_law("nat-zero", X, Y)), NULL);
  Theorem oe = arithmetic_successor_zero(state);
  one = fol_rewrite(one, proof_diagonal_congruence(require_natural(state), oe));
  one = fol_rewrite(
      one, proof_diagonal_congruence(require_natural(state), set_truth()));
  Theorem n = fol_eq_rewrite_bounded(
      one, fol_object_congruence(logic_eq_symmetry(domain), nat(context.Bvar0)),
      NULL);
  Theorem result = make_list(get_thm(singleton_def(X))->f, function, n);
  return logic_close(fol_rewrite_reverse(
      result,
      proof_diagonal_congruence(require_is_list(state), singleton_def(X))));
}
static Theorem normalized_single(Symbol x) {
  return exact(logic_close(use(
      "to-list-identity", single(x), Y,
      logic_from_truth(boolean.True, truth("list-singleton-valid", x, Y)))));
}
static Theorem single_length(void) {
  Theorem d = chain(
      length_def(single(X)),
      proof_diagonal_congruence(require_function_domain(state),
                                chain(normalized_single(X), singleton_def(X))));
  Theorem dom = exact(
      logic_close(logic_and_left(logic_and_right(singleton_properties()))));
  return proof_equation(
      eq_introduce(chain(chain(d, dom), proof_symm(set_truth()))));
}
static Theorem single_value(void) {
  Symbol edge = term(boolean.Pair, boolean.False, X), s = set_singleton(edge);
  Theorem function = logic_and_left(logic_and_left(singleton_properties())),
          member = logic_from_truth(boolean.True,
                                    proof_symm(set_singleton_contains(edge))),
          v = use_truth(proof_equation(fun_apply_value(s, boolean.False, X)),
              bool_implications_conjoin(function, member));
  Theorem d =
      chain(proof_congruence(require_graph_apply(state), singleton_def(X),
                             proof_refl(boolean.False)),
            opened(require_graph_apply(state), s, boolean.False));
  return logic_close(equal_chain(under(boolean.True, d), v));
}
static Theorem concat_valid(void) {
  Theorem d = opened(require_list_concat(state), X, Y);
  ThmBody graph = app(get_thm(d)->f, require_function_graph(state));
  Theorem function = logic_from_truth(
              boolean.True, fun_graph_function(state, graph.x, graph.y)),
          domain = logic_from_truth(boolean.True,
                                    fun_graph_domain(state, graph.x, graph.y));
  Theorem sum = logic_and_left(use_truth(
      arithmetic("natural-add-interval", len(X), len(Y)),
      bool_implications_conjoin(
          logic_from_truth(boolean.True, truth("list-length-natural", X, X)),
          logic_from_truth(boolean.True, truth("list-length-natural", Y, Y)))));
  sum = fol_eq_rewrite_bounded(
      sum, fol_object_congruence(logic_eq_symmetry(domain), nat(context.Bvar0)),
      NULL);
  Theorem result = make_list(get_thm(d)->f, function, sum);
  return logic_close(fol_rewrite_reverse(
      result, proof_diagonal_congruence(require_is_list(state), d)));
}
static Theorem normalized_concat(Symbol a, Symbol b) {
  return exact(logic_close(
      use("to-list-identity", cat(a, b), Y,
          logic_from_truth(boolean.True, truth("list-concat-valid", a, b)))));
}
static Theorem concat_length(void) {
  Theorem d = opened(require_list_concat(state), X, Y);
  ThmBody graph = app(get_thm(d)->f, require_function_graph(state));
  Theorem t =
      chain(length_def(cat(X, Y)),
            proof_diagonal_congruence(require_function_domain(state),
                                      chain(normalized_concat(X, Y), d)));
  return proof_equation(
      eq_introduce(chain(t, exact(fun_graph_domain(state, graph.x, graph.y)))));
}
static Theorem concat_normalized(void) {
  Symbol c = require_list_concat(state);
  Theorem d = opened(c, norm(X), norm(Y));
  ThmBody graph = app(get_thm(d)->f, require_function_graph(state)),
          old = app(get_thm(opened(c, X, Y))->f, require_function_graph(state));
  Theorem length = proof_congruence(require_integer_add(state),
                                    eq_law("list-length-normalized", X, Y),
                                    eq_law("list-length-normalized", Y, Y));
  // Evaluate the two guarded bodies with their shared named operators.
  Theorem args[2] = {eq_law("to-list-idempotent", X, Y),
                     eq_law("to-list-idempotent", Y, Y)};
  Theorem left =
              proof_congruence(require_graph_apply(state),
                               proof_diagonal_congruence(context.Lift, args[0]),
                               proof_refl(context.Bvar0)),
          right = proof_congruence(
              require_graph_apply(state),
              proof_diagonal_congruence(context.Lift, args[1]),
              proof_congruence(
                  require_integer_sub(state), proof_refl(context.Bvar0),
                  proof_diagonal_congruence(
                      context.Lift, eq_law("list-length-normalized", X, Y))));
  Theorem test = proof_congruence(
      sets.In, proof_refl(context.Bvar0),
      proof_diagonal_congruence(context.Lift,
                                eq_law("list-length-normalized", X, Y)));
  Theorem body = proof_congruence(conditional.Ite, test,
                                  proof_congruence(boolean.Pair, left, right));
  body = chain(fol_equal(graph.y, get_thm(body)->out), body);
  body = chain(body, fol_equal(get_thm(body)->f, old.y));
  Theorem result = chain(
      chain(d, proof_congruence(require_function_graph(state), length, body)),
      proof_symm(opened(c, X, Y)));
  return proof_equation(eq_introduce(result));
}
static Theorem concat_value(void) {
  Symbol a = boolean.P0, b = boolean.P1, g = set_in(Y, add(len(a), len(b)));
  Theorem d = opened(require_list_concat(state), a, b);
  ThmBody graph = app(get_thm(d)->f, require_function_graph(state));
  Theorem t =
      bool_implication_transitive(match(logic_assume(g), set_in(Y, graph.x)),
                                  fun_graph_value(state, graph.x, graph.y, Y));
  t = equal_chain(t, under(g, fol_value(Y, graph.y)));
  Theorem opening =
      chain(proof_congruence(require_graph_apply(state), d, proof_refl(Y)),
            opened(require_graph_apply(state), get_thm(d)->f, Y));
  return equal_chain(under(g, opening), t);
}
/* Natural interval interfaces, using the existing disjoint translated-interval
 * theorem. This avoids re-proving arithmetic order inside each list law. */
static Theorem natural_int(Symbol n, Theorem natural) {
  return use_truth(arithmetic("to-int-identity", n, n),
                   use_truth(arithmetic("int-natural", n, n), natural));
}
static Theorem sum_partition(Symbol n, Symbol m, Theorem nn, Theorem nm) {
  return use_truth(arithmetic("natural-add-interval", n, m),
                   bool_implications_conjoin(nn, nm));
}
static Theorem length_nat(Symbol x, Symbol g) {
  return logic_from_truth(g, truth("list-length-natural", x, x));
}
static Theorem sum_left(Symbol n, Symbol k, Theorem partition,
                        Theorem member) {
  Theorem equality = logic_and_left(logic_and_right(partition));
  ThmBody un =
      app(app(get_thm(equality)->y, equality_axioms.Eq).x, sets.Union2);
  Theorem joined =
      fol_rewrite_reverse(logic_or_intro(member, set_in(k, un.y), false),
                          set_union2_membership(k, n, un.y));
  return fol_eq_rewrite_bounded(joined, arg(sets.In, equality, k, true), NULL);
}
/* k in m -> (n+k in n+m && !(n+k in n)) && (n+k)-n=k. */
static Theorem sum_right(Symbol n, Symbol m, Symbol k, Theorem nn, Theorem nm,
                         Theorem member) {
  Symbol g = get_thm(member)->x;
  Theorem partition = sum_partition(n, m, nn, nm),
          equality = logic_and_left(logic_and_right(partition));
  ThmBody un =
      app(app(get_thm(equality)->y, equality_axioms.Eq).x, sets.Union2);
  Symbol body = add(ctx_lift(n), context.Bvar0), shifted = add(n, k);
  Theorem same = under(g, fol_value(k, body));
  Theorem image = fol_exists_intro(
      get_thm(set_image_membership(shifted, m, body))->f, k,
      bool_implications_conjoin(member, logic_eq_symmetry(same)));
  image = fol_rewrite_reverse(image, set_image_membership(shifted, m, body));
  Theorem joined =
      fol_rewrite_reverse(logic_or_intro(image, set_in(shifted, n), true),
                          set_union2_membership(shifted, n, un.y));
  joined = fol_eq_rewrite_bounded(joined, arg(sets.In, equality, shifted, true),
                                  NULL);
  Theorem dj = fol_rewrite(logic_and_right(logic_and_right(partition)),
                           set_disjoint_symmetric(n, un.y)),
          outside = set_disjoint_member(un.y, n, shifted, dj, image);
  Theorem nk = use_truth(set_law("nat-member", m, k),
                         bool_implications_conjoin(nm, member)),
          cancel =
              equal_chain(under(g, arithmetic_translation_cancel(state, n, k)),
                          natural_int(k, nk));
  return bool_implications_conjoin(bool_implications_conjoin(joined, outside),
                                   cancel);
}
static Theorem selected_value(bool right) {
  Symbol a = boolean.P0, b = boolean.P1, n = len(a), m = len(b),
         g = set_in(Y, right ? m : n), idx = right ? add(n, Y) : Y;
  Theorem member = logic_assume(g), nn = length_nat(a, g),
          nm = length_nat(b, g), parts = 0, inside;
  if (right) {
    parts = sum_right(n, m, Y, nn, nm, member);
    inside = logic_and_left(logic_and_left(parts));
  } else
    inside = sum_left(n, Y, sum_partition(n, m, nn, nm), member);
  Theorem value = use("list-concat-value", X, idx, inside),
          pick = bool_implication_transitive(
              right ? logic_and_right(logic_and_left(parts)) : member,
              select_value(set_in(idx, n), at(norm(a), idx),
                           at(norm(b), sub(idx, n)), !right));
  value = equal_chain(value, pick);
  if (right)
    value = equal_chain(value, arg(require_graph_apply(state),
                                   logic_and_right(parts), norm(b), true));
  return value;
}
static Theorem concat_left(void) { return selected_value(false); }
static Theorem concat_right(void) { return selected_value(true); }
/* Pointwise equality for already valid lists. The graph extensionality recipe
 * is general; this adapter keeps list length/evaluation named for its caller.
 */
static Theorem list_extensional(Symbol a, Symbol b, Theorem va, Theorem vb,
                                Theorem lengths,
                                Theorem (*values)(Symbol, Symbol, void *),
                                void *data) {
  Symbol g = get_thm(va)->x;
  Theorem fa = logic_and_left(list_parts(a, va)),
          fb = logic_and_left(list_parts(b, vb));
  Theorem na = use("to-list-identity", a, a, va),
          nb = use("to-list-identity", b, b, vb);
  Theorem da = equal_chain(under(g, length_def(a)),
                           map(require_function_domain(state), na)),
          db = equal_chain(under(g, length_def(b)),
                           map(require_function_domain(state), nb));
  Theorem domains =
              equal_chain(equal_chain(logic_eq_symmetry(da), lengths), db),
          law = fun_extensionality(a, b);
  ThmBody guard = app(get_thm(law)->x, boolean.And),
          rest = app(guard.y, boolean.And);
  Symbol q = rest.y, k = fol_witness(q, false),
         h = both(g, set_in(k, fun_domain(a)));
  Theorem mem = fol_eq_rewrite_bounded(
      logic_and_right(logic_assume(h)),
      arg(sets.In, logic_weaken(h, logic_eq_symmetry(da)), k, true), NULL);
  Symbol hg = both(g, set_in(k, len(a)));
  Theorem atvalue = values(k, hg, data);
  // Replace the caller's length premise with the derived domain membership.
  atvalue = fol_apply_bounded(logic_weaken(h, logic_curry(atvalue)), mem, NULL);
  FolFold raw;
  fol_unfold_begin(&raw, require_graph_apply(state));
  Theorem all = fol_all_intro(q, logic_curry(atvalue));
  fol_fold_end(&raw);
  return bool_implication_transitive(
      match(bool_implications_conjoin(bool_implications_conjoin(fa, fb),
                                      bool_implications_conjoin(domains, all)),
            get_thm(law)->x),
      law);
}
static Theorem empty_value(Symbol k, Symbol g, void *data) {
  bool left = *(bool *)data;
  Symbol c = left ? cat(boolean.False, X) : cat(X, boolean.False);
  Theorem n = length_nat(X, g);
  Theorem length = eq_law("list-concat-length", left ? boolean.False : X,
                          left ? X : boolean.False);
  length =
      chain(length,
            proof_congruence(
                require_integer_add(state),
                left ? eq_law("list-length-empty", X, Y) : proof_refl(len(X)),
                left ? proof_refl(len(X)) : eq_law("list-length-empty", X, Y)));
  Theorem normalized = equal_chain(
      under(g,
            exact(arithmetic(left ? "int-add-zero-left" : "int-add-zero-right",
                             len(X), len(X)))),
      natural_int(len(X), n));
  Theorem count = equal_chain(under(g, length), normalized);
  Theorem mem = fol_eq_rewrite_bounded(logic_and_right(logic_assume(g)),
                                       arg(sets.In, count, k, true), NULL);
  Theorem v;
  if (left) {
    v = use("list-concat-right-value", term(boolean.Pair, boolean.False, X), k,
            mem);
    Theorem index = chain(proof_congruence(require_integer_add(state),
                                           eq_law("list-length-empty", X, Y),
                                           proof_refl(k)),
                          exact(arithmetic("int-add-zero-left", k, k)));
    Theorem nk = use_truth(set_law("nat-member", len(X), k),
                           bool_implications_conjoin(n, mem));
    Theorem ki = equal_chain(under(g, index), natural_int(k, nk));
    v = equal_chain(
        logic_eq_symmetry(arg(require_graph_apply(state), ki, c, true)), v);
  } else
    v = use("list-concat-left-value", term(boolean.Pair, X, boolean.False), k,
            mem);
  return v;
}
static Theorem empty_identity(bool left) {
  Symbol c = left ? cat(boolean.False, X) : cat(X, boolean.False),
         g = boolean.True;
  Theorem va = logic_from_truth(g, truth("list-concat-valid",
                                         left ? boolean.False : X,
                                         left ? X : boolean.False)),
          vb = logic_from_truth(g, truth("to-list-valid", X, Y));
  Theorem length = eq_law("list-concat-length", left ? boolean.False : X,
                          left ? X : boolean.False);
  length =
      chain(length,
            proof_congruence(
                require_integer_add(state),
                left ? eq_law("list-length-empty", X, Y) : proof_refl(len(X)),
                left ? proof_refl(len(X)) : eq_law("list-length-empty", X, Y)));
  length =
      chain(length,
            exact(arithmetic(left ? "int-add-zero-left" : "int-add-zero-right",
                             len(X), len(X))));
  Theorem sizes =
      equal_chain(under(g, length), natural_int(len(X), length_nat(X, g)));
  sizes = equal_chain(
      sizes, under(g, proof_symm(eq_law("list-length-normalized", X, Y))));
  return logic_close(
      list_extensional(c, norm(X), va, vb, sizes, empty_value, &left));
}
static Theorem empty_left(void) { return empty_identity(true); }
static Theorem empty_right(void) { return empty_identity(false); }

typedef struct {
  Symbol a, b, c, n, m, p, ab, bc, left, right;
  Theorem leftLength, rightLength;
} AssocView;
static Theorem left_at(Symbol a, Symbol b, Symbol k, Theorem mem) {
  return use("list-concat-left-value", term(boolean.Pair, a, b), k, mem);
}
static Theorem right_at(Symbol a, Symbol b, Symbol k, Theorem mem) {
  return use("list-concat-right-value", term(boolean.Pair, a, b), k, mem);
}
static Theorem remove_concat_norm(Symbol a, Symbol b, Symbol k, Symbol g) {
  return under(g, proof_congruence(require_graph_apply(state),
                                   normalized_concat(a, b), proof_refl(k)));
}
static Theorem assoc_first(AssocView *v, Symbol k, Theorem member) {
  Symbol g = get_thm(member)->x;
  Theorem part = sum_partition(v->n, v->m, length_nat(v->a, g),
                               length_nat(v->b, g)),
          inside = sum_left(v->n, k, part, member);
  inside = fol_rewrite_reverse(
      inside, proof_congruence(sets.In, proof_refl(k),
                               eq_law("list-concat-length", v->a, v->b)));
  Theorem l = equal_chain(left_at(v->ab, v->c, k, inside),
                          remove_concat_norm(v->a, v->b, k, g));
  l = equal_chain(l, left_at(v->a, v->b, k, member));
  return equal_chain(l, logic_eq_symmetry(left_at(v->a, v->bc, k, member)));
}
static Theorem assoc_middle(AssocView *v, Symbol j, Theorem member) {
  Symbol g = get_thm(member)->x, k = add(v->n, j);
  Theorem first = sum_right(v->n, v->m, j, length_nat(v->a, g),
                            length_nat(v->b, g), member),
          inside = logic_and_left(logic_and_left(first));
  inside = fol_rewrite_reverse(
      inside, proof_congruence(sets.In, proof_refl(k),
                               eq_law("list-concat-length", v->a, v->b)));
  Theorem l = equal_chain(left_at(v->ab, v->c, k, inside),
                          remove_concat_norm(v->a, v->b, k, g));
  l = equal_chain(l, right_at(v->a, v->b, j, member));
  Theorem last = sum_partition(v->m, v->p, length_nat(v->b, g),
                               length_nat(v->c, g)),
          jm = sum_left(v->m, j, last, member);
  jm = fol_rewrite_reverse(
      jm, proof_congruence(sets.In, proof_refl(j),
                           eq_law("list-concat-length", v->b, v->c)));
  Theorem r = equal_chain(right_at(v->a, v->bc, j, jm),
                          remove_concat_norm(v->b, v->c, j, g));
  r = equal_chain(r, left_at(v->b, v->c, j, member));
  return equal_chain(l, logic_eq_symmetry(r));
}
static Theorem assoc_last(AssocView *v, Symbol j, Theorem member) {
  Symbol g = get_thm(member)->x, k = add(add(v->n, v->m), j), mj = add(v->m, j);
  Theorem l = right_at(v->ab, v->c, j, member);
  Theorem index =
      proof_congruence(require_integer_add(state),
                       eq_law("list-concat-length", v->a, v->b), proof_refl(j));
  l = equal_chain(
      under(g, proof_symm(proof_congruence(require_graph_apply(state),
                                           proof_refl(v->left), index))),
      l);
  Theorem rest = sum_right(v->m, v->p, j, length_nat(v->b, g),
                           length_nat(v->c, g), member),
          inside = logic_and_left(logic_and_left(rest));
  inside = fol_rewrite_reverse(
      inside, proof_congruence(sets.In, proof_refl(mj),
                               eq_law("list-concat-length", v->b, v->c)));
  Theorem r = equal_chain(right_at(v->a, v->bc, mj, inside),
                          remove_concat_norm(v->b, v->c, mj, g));
  r = equal_chain(r, right_at(v->b, v->c, j, member));
  Theorem assoc =
      exact(arithmetic("int-add-assoc", term(boolean.Pair, v->n, v->m), j));
  r = equal_chain(under(g, proof_congruence(require_graph_apply(state),
                                            proof_refl(v->right), assoc)),
                  r);
  (void)k;
  return equal_chain(l, logic_eq_symmetry(r));
}
static Theorem index_transport(AssocView *v, Theorem equation, Theorem index) {
  return equal_chain(
      equal_chain(arg(require_graph_apply(state), index, v->left, true),
                  equation),
      arg(require_graph_apply(state), logic_eq_symmetry(index), v->right,
          true));
}
static Theorem interval_cases(Symbol n, Symbol k, Theorem partition,
                              Theorem member, Symbol *shift) {
  Theorem eq = logic_and_left(logic_and_right(partition));
  ThmBody un = app(app(get_thm(eq)->y, equality_axioms.Eq).x, sets.Union2);
  *shift = un.y;
  member = fol_eq_rewrite_bounded(
      member, arg(sets.In, logic_eq_symmetry(eq), k, true), NULL);
  return fol_rewrite(member, set_union2_membership(k, n, *shift));
}
static Theorem assoc_values(Symbol k, Symbol g, void *data) {
  AssocView *v = data;
  Theorem nn = length_nat(v->a, g), nm = length_nat(v->b, g),
          np = length_nat(v->c, g), first = sum_partition(v->n, v->m, nn, nm),
          outer =
              sum_partition(add(v->n, v->m), v->p, logic_and_left(first), np);
  Theorem member =
      fol_rewrite(logic_and_right(logic_assume(g)),
                  proof_congruence(sets.In, proof_refl(k), v->leftLength));
  Symbol shifted;
  Theorem cases =
              interval_cases(add(v->n, v->m), k, outer, member, &shifted),
          branches[2];
  ThmBody cs = app(get_thm(cases)->y, boolean.Or);
  Symbol h = both(g, cs.x), innerShift;
  Theorem inner = interval_cases(v->n, k, logic_weaken(h, first),
                                 logic_and_right(logic_assume(h)), &innerShift);
  ThmBody ic = app(get_thm(inner)->y, boolean.Or);
  Symbol ih = both(h, ic.x);
  Theorem easy = assoc_first(v, k, logic_and_right(logic_assume(ih)));
  ih = both(h, ic.y);
  Symbol body = add(ctx_lift(v->n), context.Bvar0);
  Theorem exists = fol_rewrite(logic_and_right(logic_assume(ih)),
                               set_image_membership(k, v->m, body));
  Symbol j = fol_witness(get_thm(exists)->y, true);
  Theorem witness = fol_exists_eliminate(exists),
          jeq = match(logic_and_right(witness), eq_value(k, add(v->n, j))),
          middle = index_transport(
              v, assoc_middle(v, j, logic_and_left(witness)), jeq);
  branches[0] = logic_or_cases(inner, easy, middle);
  h = both(g, cs.y);
  body = add(ctx_lift(add(v->n, v->m)), context.Bvar0);
  exists = fol_rewrite(logic_and_right(logic_assume(h)),
                       set_image_membership(k, v->p, body));
  j = fol_witness(get_thm(exists)->y, true);
  witness = fol_exists_eliminate(exists);
  jeq = match(logic_and_right(witness), eq_value(k, add(add(v->n, v->m), j)));
  branches[1] =
      index_transport(v, assoc_last(v, j, logic_and_left(witness)), jeq);
  return logic_or_cases(cases, branches[0], branches[1]);
}
static Theorem concat_assoc(void) {
  AssocView v = {0};
  v.a = boolean.P0;
  v.b = boolean.P1;
  v.c = Y;
  v.n = len(v.a);
  v.m = len(v.b);
  v.p = len(v.c);
  v.ab = cat(v.a, v.b);
  v.bc = cat(v.b, v.c);
  v.left = cat(v.ab, v.c);
  v.right = cat(v.a, v.bc);
  Symbol op = require_integer_add(state);
  v.leftLength =
      chain(eq_law("list-concat-length", v.ab, v.c),
            proof_congruence(op, eq_law("list-concat-length", v.a, v.b),
                             proof_refl(v.p)));
  v.rightLength =
      chain(eq_law("list-concat-length", v.a, v.bc),
            proof_congruence(op, proof_refl(v.n),
                             eq_law("list-concat-length", v.b, v.c)));
  Theorem sizes = chain(
      chain(v.leftLength, exact(arithmetic("int-add-assoc",
                                           term(boolean.Pair, v.n, v.m), v.p))),
      proof_symm(v.rightLength));
  Theorem l = logic_from_truth(boolean.True,
                               truth("list-concat-valid", v.ab, v.c)),
          r = logic_from_truth(boolean.True,
                               truth("list-concat-valid", v.a, v.bc));
  return logic_close(list_extensional(
      v.left, v.right, l, r, under(boolean.True, sizes), assoc_values, &v));
}
static Theorem cons_valid(void) {
  Theorem d = opened(require_list_cons(state), X, Y);
  return chain(
      truth("list-concat-valid", single(X), Y),
      proof_diagonal_congruence(require_is_list(state), proof_symm(d)));
}
static Theorem snoc_valid(void) {
  Theorem d = opened(require_list_snoc(state), X, Y);
  return chain(
      truth("list-concat-valid", X, single(Y)),
      proof_diagonal_congruence(require_is_list(state), proof_symm(d)));
}
static Theorem shortcut_length(bool snoc) {
  Symbol op = snoc ? require_list_snoc(state) : require_list_cons(state),
         element = snoc ? Y : X, list = snoc ? X : Y, n = len(list),
         addop = require_integer_add(state);
  Theorem t = chain(
      proof_diagonal_congruence(require_list_length(state), opened(op, X, Y)),
      eq_law("list-concat-length", snoc ? X : single(X), snoc ? single(Y) : Y));
  t = chain(t, proof_congruence(
                   addop,
                   snoc ? proof_refl(n)
                        : eq_law("list-singleton-length", element, element),
                   snoc ? eq_law("list-singleton-length", element, element)
                        : proof_refl(n)));
  if (!snoc)
    t = chain(t, exact(arithmetic("int-add-comm", boolean.True, n)));
  Theorem nn = length_nat(list, boolean.True),
          successor = arithmetic_natural_successor_add(state, nn);
  Theorem fixed = use_truth(arithmetic("to-nat-identity", n, n), nn);
  Theorem step = equal_chain(
      under(boolean.True, opened(require_natural_successor(state), n, n)),
      map(require_successor(state), fixed));
  step = equal_chain(step, successor);
  return logic_close(
      equal_chain(under(boolean.True, t), logic_eq_symmetry(step)));
}
static Theorem cons_length(void) { return shortcut_length(false); }
static Theorem snoc_length(void) { return shortcut_length(true); }
static Theorem zero_in_single_length(Symbol element) {
  Theorem m =
      chain(proof_congruence(sets.In, proof_refl(boolean.False), set_truth()),
            set_singleton_contains(boolean.False));
  m = proof_symm(m);
  m = chain(m, proof_congruence(sets.In, proof_refl(boolean.False),
                                proof_symm(eq_law("list-singleton-length",
                                                  element, element))));
  return logic_from_truth(boolean.True, m);
}
static Theorem cons_head(void) {
  Symbol s = single(X);
  Theorem v = left_at(s, Y, boolean.False, zero_in_single_length(X));
  v = equal_chain(
      v, under(boolean.True, proof_congruence(require_graph_apply(state),
                                              normalized_single(X),
                                              proof_refl(boolean.False))));
  v = equal_chain(v, under(boolean.True, eq_law("list-singleton-value", X, Y)));
  Theorem d = proof_congruence(require_graph_apply(state),
                               opened(require_list_cons(state), X, Y),
                               proof_refl(boolean.False));
  return logic_close(equal_chain(under(boolean.True, d), v));
}
static Theorem head_or_empty(void){
  Theorem d=opened(require_list_head_or(state),boolean.False,X);
  Symbol head=at(norm(boolean.False),boolean.False);
  Theorem test=chain(proof_congruence(equality_axioms.Eq,eq_law("list-length-empty",X,Y),proof_refl(boolean.False)),proof_equation_symm(eq_reflexive(boolean.False)));
  d=chain(d,proof_congruence(conditional.Ite,test,proof_refl(term(boolean.Pair,X,head))));
  return eq_introduce(chain(d,ite_true(X,head)));
}
static Theorem head_or_cons(void){
  Symbol a=boolean.P0,l=boolean.P1,w=term(require_list_cons(state),a,l),n=len(l),head=at(norm(w),boolean.False),test=eq_value(len(w),boolean.False);
  Theorem size=eq_law("list-cons-length",a,l),nn=length_nat(l,boolean.True),normal=use_truth(arithmetic("to-nat-identity",n,Y),nn);
  Theorem next=equal_chain(under(boolean.True,opened(require_natural_successor(state),n,n)),map(require_successor(state),normal));
  size=chain(size,exact(logic_close(next)));
  Theorem no=logic_from_truth(boolean.True,set_law("successor-nonzero",n,Y));
  no=fol_rewrite_reverse(no,proof_diagonal_congruence(boolean.Not,proof_congruence(equality_axioms.Eq,size,proof_refl(boolean.False))));
  Theorem selected=bool_implication_transitive(no,select_value(test,Y,head,false));
  Theorem fixed=use("to-list-identity",w,Y,logic_from_truth(boolean.True,truth("list-cons-valid",a,l)));
  Theorem value=chain(proof_congruence(require_graph_apply(state),exact(logic_close(fixed)),proof_refl(boolean.False)),eq_law("list-cons-head",a,l));
  return eq_introduce(chain(chain(opened(require_list_head_or(state),w,Y),exact(logic_close(selected))),value));
}
static Theorem snoc_last(void) {
  Symbol s = single(Y), n = len(X);
  Theorem v = right_at(X, s, boolean.False, zero_in_single_length(Y)),
          index =
              equal_chain(under(boolean.True,
                                exact(arithmetic("int-add-zero-right", n, n))),
                          natural_int(n, length_nat(X, boolean.True)));
  v = equal_chain(logic_eq_symmetry(
                      arg(require_graph_apply(state), index, cat(X, s), true)),
                  v);
  v = equal_chain(
      v, under(boolean.True, proof_congruence(require_graph_apply(state),
                                              normalized_single(Y),
                                              proof_refl(boolean.False))));
  v = equal_chain(v, under(boolean.True, eq_law("list-singleton-value", Y, Y)));
  return logic_close(
      equal_chain(under(boolean.True,
                        proof_congruence(require_graph_apply(state),
                                         opened(require_list_snoc(state), X, Y),
                                         proof_refl(n))),
                  v));
}

static Theorem singleton_image(void) {
  Theorem image=exact(logic_close(logic_and_right(logic_and_right(singleton_properties()))));
  return eq_introduce(chain(proof_diagonal_congruence(require_function_image(state),singleton_def(X)),image));
}
static Theorem valid_length_at(Symbol x,Theorem valid) {
  return equal_chain(under(get_thm(valid)->x,length_def(x)),
                     map(require_function_domain(state),use("to-list-identity",x,x,valid)));
}
static Theorem length_valid(void) { return valid_length_at(X,logic_assume(valid(X))); }
static Theorem snoc_old_value(void) {
  Symbol v=unary(boolean.P0,Y),i=unary(boolean.P1,Y),g=set_in(i,len(X));
  Theorem old=left_at(X,single(v),i,logic_assume(g));
  return equal_chain(under(g,proof_congruence(require_graph_apply(state),opened(require_list_snoc(state),X,v),proof_refl(i))),old);
}
static Theorem snoc_characterization(void) {
  Symbol l=boolean.P0,x=boolean.P1,f=Y,n=len(l),snoc=term(require_list_snoc(state),l,x);
  Symbol challenge=definition_require(state,&list_challenge("list-snoc-characterization")->recipe);
  Symbol guard=app(get_thm(opened(challenge,X,Y))->f,boolean.Impl).x;
  Theorem given=logic_assume(guard),ff=logic_and_left(given),rest=logic_and_right(given),domain=logic_and_left(rest),old=logic_and_left(logic_and_right(rest)),last=logic_and_right(logic_and_right(rest));
  Theorem sv=logic_from_truth(guard,truth("list-snoc-valid",l,x)),sf=logic_and_left(list_parts(snoc,sv));
  Theorem sd=equal_chain(logic_eq_symmetry(valid_length_at(snoc,sv)),under(guard,eq_law("list-snoc-length",l,x)));
  Theorem domains=equal_chain(domain,logic_eq_symmetry(sd)),law=fun_extensionality(f,snoc);
  Symbol all=app(app(get_thm(law)->x,boolean.And).y,boolean.And).y,k=fol_witness(all,false),g=both(guard,set_in(k,fun_domain(f)));
  Theorem member=logic_and_right(logic_assume(g));
  member=fol_eq_rewrite_bounded(member,arg(sets.In,logic_weaken(g,domain),k,true),NULL);
  Theorem nn=length_nat(l,g),fixed=use_truth(arithmetic("to-nat-identity",n,n),nn);
  Theorem next=equal_chain(under(g,opened(require_natural_successor(state),n,n)),map(require_successor(state),fixed));
  member=fol_eq_rewrite_bounded(member,arg(sets.In,next,k,true),NULL);
  Theorem alternatives=fol_rewrite(member,exact(set_law("successor-membership",n,k))),branches[2];
  Symbol h=both(g,set_in(k,n));
  Theorem left=fol_apply_bounded(fol_all_eliminate(logic_weaken(h,old),k),logic_and_right(logic_assume(h)),NULL);
  Theorem right=use("list-snoc-old-value",l,term(boolean.Pair,x,k),logic_and_right(logic_assume(h)));
  branches[0]=equal_chain(left,logic_eq_symmetry(right));
  h=both(g,eq_value(k,n));Theorem same=logic_and_right(logic_assume(h));
  left=equal_chain(arg(require_graph_apply(state),same,f,true),logic_weaken(h,last));
  right=equal_chain(arg(require_graph_apply(state),same,snoc,true),under(h,eq_law("list-snoc-last",l,x)));
  branches[1]=equal_chain(left,logic_eq_symmetry(right));
  Theorem values=logic_or_cases(alternatives,branches[0],branches[1]);
  FolFold raw;fol_unfold_begin(&raw,require_graph_apply(state));
  values=fol_all_intro(all,logic_curry(values));fol_fold_end(&raw);
  return bool_implication_transitive(match(bool_implications_conjoin(bool_implications_conjoin(ff,sf),bool_implications_conjoin(domains,values)),get_thm(law)->x),law);
}

/* Function range as values over its domain. Keep named application at this
 * boundary; the graph library itself has no dependency on list definitions. */
static Theorem range_values(Symbol f,Theorem function) {
  /* Saved graph recipes may retain the named function predicate. Match the
   * actual recipe premise rather than assuming its expanded representation. */
  Theorem law=fun_range_evaluation(f);
  Theorem t=bool_implication_transitive(match(function,get_thm(law)->x),law);
  FolFold raw;fol_unfold_begin(&raw,require_graph_apply(state));
  t=match(t,eq_value(fun_image(f),set_image(fun_domain(f),at(ctx_lift(f),context.Bvar0))));
  fol_fold_end(&raw);return t;
}
/* Range membership through named graph application. */
static Theorem list_range_origin(Symbol f,Symbol z,Theorem member,Theorem function,Symbol *k) {
  Theorem values=range_values(f,function);
  member=fol_eq_rewrite_bounded(member,arg(sets.In,values,z,true),NULL);
  member=fol_rewrite(member,set_image_membership(z,fun_domain(f),at(ctx_lift(f),context.Bvar0)));
  *k=fol_witness(get_thm(member)->y,true);return fol_exists_eliminate(member);
}
static Theorem list_range_member(Symbol f,Symbol k,Theorem function,Theorem member) {
  Theorem law=fun_apply_range(f,k),t=bool_implication_transitive(match(bool_implications_conjoin(function,member),get_thm(law)->x),law);
  FolFold raw;fol_unfold_begin(&raw,require_graph_apply(state));t=match(t,set_in(at(f,k),fun_image(f)));fol_fold_end(&raw);return t;
}
static Theorem concat_image(void) {
  Symbol f=cat(X,Y),a=norm(X),b=norm(Y),n=len(X),m=len(Y),range=fun_image(f),target=set_union2(fun_image(a),fun_image(b));
  Theorem validities[]={logic_from_truth(boolean.True,truth("list-concat-valid",X,Y)),logic_from_truth(boolean.True,truth("to-list-valid",X,X)),logic_from_truth(boolean.True,truth("to-list-valid",Y,Y))};
  Theorem functions[]={logic_and_left(list_parts(f,validities[0])),logic_and_left(list_parts(a,validities[1])),logic_and_left(list_parts(b,validities[2]))};
  Theorem domain=equal_chain(logic_eq_symmetry(valid_length_at(f,validities[0])),under(boolean.True,eq_law("list-concat-length",X,Y))),inclusions[2];
  for(unsigned reverse=0;reverse<2;++reverse){
    Symbol from=reverse?target:range,to=reverse?range:target,z=set_subset_witness(from,to),g=both(boolean.True,set_in(z,from));Theorem member=logic_and_right(logic_assume(g)),result,branches[2];
    if(!reverse){
      Symbol k;Theorem origin=list_range_origin(f,z,member,logic_weaken(g,functions[0]),&k),km=fol_eq_rewrite_bounded(logic_and_left(origin),arg(sets.In,logic_weaken(g,domain),k,true),NULL);
      Symbol shifted;Theorem partition=sum_partition(n,m,length_nat(X,g),length_nat(Y,g)),cases=interval_cases(n,k,partition,km,&shifted);ThmBody alternatives=app(get_thm(cases)->y,boolean.Or);
      for(unsigned side=0;side<2;++side){
        Symbol h=both(g,side?alternatives.y:alternatives.x),index=k;Theorem indexMember=logic_and_right(logic_assume(h)),same=logic_weaken(h,logic_and_right(origin));
        if(side){Theorem ex=fol_rewrite(indexMember,set_image_membership(k,m,add(ctx_lift(n),context.Bvar0)));index=fol_witness(get_thm(ex)->y,true);Theorem picked=fol_exists_eliminate(ex);indexMember=logic_and_left(picked);Theorem indexEq=match(logic_and_right(picked),eq_value(k,add(n,index)));same=equal_chain(same,arg(require_graph_apply(state),indexEq,f,true));same=equal_chain(same,right_at(X,Y,index,indexMember));}
        else same=equal_chain(same,left_at(X,Y,index,indexMember));
        Symbol source=side?b:a;Theorem sourceDomain=under(h,length_def(side?Y:X));indexMember=fol_eq_rewrite_bounded(indexMember,arg(sets.In,sourceDomain,index,true),NULL);
        Theorem in=list_range_member(source,index,logic_weaken(h,functions[side+1]),indexMember);in=fol_eq_rewrite_bounded(in,arg(sets.In,logic_eq_symmetry(same),fun_image(source),false),NULL);
        branches[side]=logic_or_intro(in,set_in(z,fun_image(side?a:b)),side);
      }
      result=fol_rewrite_reverse(logic_or_cases(cases,branches[0],branches[1]),set_union2_membership(z,fun_image(a),fun_image(b)));
    }else{
      Theorem cases=fol_rewrite(member,set_union2_membership(z,fun_image(a),fun_image(b)));
      for(unsigned side=0;side<2;++side){
        Symbol source=side?b:a,h=both(g,set_in(z,fun_image(source))),k;Theorem origin=list_range_origin(source,z,logic_and_right(logic_assume(h)),logic_weaken(h,functions[side+1]),&k);
        Theorem km=fol_eq_rewrite_bounded(logic_and_left(origin),arg(sets.In,under(h,proof_symm(length_def(side?Y:X))),k,true),NULL);
        Theorem partition=sum_partition(n,m,length_nat(X,h),length_nat(Y,h)),inside=side?logic_and_left(logic_and_left(sum_right(n,m,k,length_nat(X,h),length_nat(Y,h),km))):sum_left(n,k,partition,km);
        Symbol index=side?add(n,k):k;Theorem value=side?right_at(X,Y,k,km):left_at(X,Y,k,km),same=equal_chain(logic_and_right(origin),logic_eq_symmetry(value));
        inside=fol_eq_rewrite_bounded(inside,arg(sets.In,logic_weaken(h,logic_eq_symmetry(domain)),index,true),NULL);
        Theorem in=list_range_member(f,index,logic_weaken(h,functions[0]),inside);branches[side]=fol_eq_rewrite_bounded(in,arg(sets.In,logic_eq_symmetry(same),range,false),NULL);
      }
      result=logic_or_cases(cases,branches[0],branches[1]);
    }
    inclusions[reverse]=set_subset_intro(from,to,logic_curry(result));
  }
  return logic_close(fol_rewrite(bool_implications_conjoin(inclusions[0],inclusions[1]),set_extensionality(range,target)));
}
static Theorem snoc_image(void) {
  Theorem result=chain(proof_diagonal_congruence(require_function_image(state),opened(require_list_snoc(state),X,Y)),eq_law("list-concat-image",X,single(Y)));
  Theorem singleImage=chain(proof_diagonal_congruence(require_function_image(state),normalized_single(Y)),eq_law("list-singleton-image",Y,Y));
  result=chain(result,proof_congruence(sets.Union2,proof_refl(fun_image(norm(X))),singleImage));
  return proof_equation(eq_introduce(result));
}

/* No property of the binder body is needed on an empty domain. */
static Theorem map_empty(void) {
  Symbol map=require_list_map(state),graph=require_function_graph(state);
  Theorem outer=opened(map,boolean.False,Y);
  ThmBody g=app(get_thm(outer)->f,graph);
  Theorem length=eq_law("list-length-empty",X,Y);
  Theorem result=chain(outer,proof_congruence(graph,length,proof_refl(g.y)));
  result=chain(result,opened(graph,boolean.False,g.y));
  ThmBody image=app(get_thm(result)->f,sets.Image);
  result=chain(result,set_image_empty(image.y));
  return eq_introduce(result);
}

typedef Theorem (*Derivation)(void);
#include "destructors.inc"
#include "finite.inc"
#include "sequences.inc"
#include "maps.inc"
#include "induction.inc"
#include "boolean-folds.inc"
#include "graphs.inc"
#include "counts.inc"
#include "rotation.inc"
#include "unique.inc"
#include "last.inc"
#include "path.inc"
#include "cycle.inc"
#include "ordered.inc"
static Theorem cons_positive_in_tail(void){
  Symbol head=unary(boolean.P0,X),tail=unary(boolean.P1,X),i=Y;
  ConsUnique p=cons_unique_setup(head,tail);
  Symbol given=set_in(i,len(p.whole));
  Theorem bound=fol_rewrite(logic_assume(given),proof_congruence(sets.In,proof_refl(i),ordinal_cons_length(head,tail)));
  IndexSplit rows=split_cons_index(&p,i,bound);
  Symbol g=get_thm(rows.noValue)->x;
  Theorem typed=logic_from_truth(g,truth("list-cons-valid",head,tail));
  Theorem norm=use("to-list-identity",p.whole,Y,typed);
  Theorem normalized=arg(require_graph_apply(state),norm,i,false);
  Theorem at=equal_chain(normalized,rows.noValue);
  return order_at_range(tail,rows.previous,rows.previousBound,logic_eq_symmetry(at));
}
#include "prefix.inc"
#include "path-range.inc"
#include "path-outside.inc"
#include "concat-path.inc"
#include "concat-path-split.inc"
#include "concat-injective-split.inc"
#include "snoc-path.inc"
#include "first-split.inc"
#include "collision.inc"
static Theorem cyclic_index(void){
 Symbol n=len(X),g=set_in(Y,n),succ=require_successor(state),next=require_natural_successor(state),si=unary(next,Y),same=eq_value(si,n),j=ite(same,boolean.False,si);
 Theorem nn=logic_from_truth(g,truth("list-length-natural",X,Y)),ny=use_truth(set_law("nat-member",n,Y),bool_implications_conjoin(nn,logic_assume(g)));
 Theorem on=logic_and_left(fol_rewrite(nn,opened(require_natural(state),n,n))),oy=logic_and_left(fol_rewrite(ny,opened(require_natural(state),Y,Y)));
 Theorem order=use_truth(set_law("ordinal-successor-comparison",Y,n),bool_implications_conjoin(oy,on)),member=logic_eq_rewrite(logic_assume(g),logic_eq_symmetry(order));
 Theorem normal=use_truth(arithmetic("to-nat-identity",Y,Y),ny),nextValue=equal_chain(under(g,opened(next,Y,Y)),map(succ,normal));
 member=fol_eq_rewrite_bounded(member,arg(sets.In,logic_eq_symmetry(nextValue),unary(succ,n),false),NULL);
 Theorem cases=fol_rewrite(member,exact(set_law("successor-membership",n,si)));
 Theorem nz=set_member_nonempty(n,Y,logic_assume(g)),zeroOrder=use_truth(set_law("ordinal-zero-order",n,Y),on),zero=logic_eq_rewrite(nz,logic_eq_symmetry(zeroOrder));
 Symbol yes=both(g,same),no=both(g,neg(same));Theorem first=logic_eq_rewrite(logic_weaken(yes,zero),arg(sets.In,logic_eq_symmetry(logic_weaken(yes,select_value(same,boolean.False,si,true))),n,false));
 Symbol atoms[]={set_in(si,n),same},form=term(boolean.Impl,both(term(boolean.Or,atoms[0],atoms[1]),neg(atoms[1])),atoms[0]);
 Theorem second=use_truth(boolean_tautology(form,2,atoms),bool_implications_conjoin(logic_weaken(no,cases),logic_and_right(logic_assume(no))));
 second=logic_eq_rewrite(second,arg(sets.In,logic_eq_symmetry(logic_weaken(no,select_value(same,boolean.False,si,false))),n,false));
 Theorem split=logic_from_truth(g,proof_symm(bool_or_complement(same)));(void)j;return logic_or_cases(split,first,second);
}
static Derivation derivation(const char *n) {
  if(!strcmp(n,"list-rotate-by-zero"))return rotate_by_zero;
  if(!strcmp(n,"list-rotate-by-step"))return rotate_by_step;
  if(!strcmp(n,"list-rotate-by-head"))return rotate_by_head;
  if(!strcmp(n,"list-cons-injective"))return cons_injective;
  if(!strcmp(n,"list-cons-positive-in-tail"))return cons_positive_in_tail;
  if(!strcmp(n,"list-last-or-empty"))return last_or_empty;
  if(!strcmp(n,"list-last-or-cons"))return last_or_cons;
  if(!strcmp(n,"list-last-or-snoc"))return last_or_snoc;
  if(!strcmp(n,"list-last-or-member"))return last_or_member;
  if(!strcmp(n,"list-last-or-map"))return last_or_map;
  if(!strcmp(n,"list-path-cons"))return path_cons;
  if(!strcmp(n,"list-cycle-path"))return cycle_path;
  if(!strcmp(n,"list-ordered-empty"))return ordered_empty;
  if(!strcmp(n,"list-ordered-members"))return ordered_members;
  if(!strcmp(n,"list-ordered-same"))return ordered_same;
  if(!strcmp(n,"list-ordered-cons"))return ordered_cons;
  if(!strcmp(n,"list-prefix-take"))return prefix_take;
  if(!strcmp(n,"list-prefix-transitive"))return prefix_transitive;
  if(!strcmp(n,"list-first-matching-split"))return first_matching_split;
  if(!strcmp(n,"list-map-collision-factor"))return map_collision_factor;
  if(!strcmp(n,"list-map-normalized"))return map_normalized;
  if(!strcmp(n,"list-injective-range-count"))return list_injective_range_count;
  if(!strcmp(n,"list-prefix-cons"))return prefix_cons;
  if(!strcmp(n,"list-prefix-range"))return prefix_range;
  if(!strcmp(n,"list-simple-path-closed-range"))return simple_path_closed_range;
  if(!strcmp(n,"list-path-closed-range"))return path_closed_range;
  if(!strcmp(n,"list-path-membership-outside"))return list_path_membership_outside;
  if(!strcmp(n,"list-path-membership-inside"))return list_path_membership_inside;
  if(!strcmp(n,"list-path-value-successor"))return path_value_successor;
  if(!strcmp(n,"list-simple-path-value-predecessor"))return simple_path_value_predecessor;
  if(!strcmp(n,"list-concat-path"))return concat_linked;
  if(!strcmp(n,"list-concat-path-split"))return concat_path_split;
  if(!strcmp(n,"list-concat-injective"))return concat_injective;
  if(!strcmp(n,"list-concat-injective-split"))return concat_injective_split;
  if(!strcmp(n,"list-concat-cons-shorter"))return concat_cons_shorter;
  if(!strcmp(n,"list-concat-block-lengths"))return concat_block_lengths;
  if(!strcmp(n,"list-concat-right-last"))return concat_right_last;
  if(!strcmp(n,"list-concat-ordered-right"))return concat_ordered_right;
  if(!strcmp(n,"list-ordered-from-head"))return ordered_from_head;
  if(!strcmp(n,"list-last-or-fallback"))return last_or_fallback;
  if(!strcmp(n,"list-prefix-injective"))return prefix_injective;
  if(!strcmp(n,"list-prefix-path"))return prefix_path;
  if(!strcmp(n,"list-prefix-ordered"))return prefix_ordered;
  if(!strcmp(n,"list-prefix-cut"))return prefix_cut;
  if(!strcmp(n,"list-ordered-last"))return ordered_last;
  if(!strcmp(n,"list-last-at-index"))return list_last_at_index;
  if(!strcmp(n,"list-snoc-prefix"))return snoc_prefix;
  if(!strcmp(n,"list-snoc-injective"))return snoc_injective;
  if(!strcmp(n,"list-path-snoc"))return path_snoc;
  if(!strcmp(n,"list-path-snoc-split"))return path_snoc_split;
  if(!strcmp(n,"list-snoc-cons"))return snoc_cons;
  if(!strcmp(n,"list-snoc-normalized"))return snoc_normalized;
  if(!strcmp(n,"natural-and-fold-zero"))return natural_and_fold_zero;
  if(!strcmp(n,"natural-and-fold-successor"))return natural_and_fold_successor;
  if(!strcmp(n,"natural-and-fold-round"))return natural_and_fold_round;
  if(!strcmp(n,"natural-and-fold-head"))return natural_and_fold_head;
  if(!strcmp(n,"natural-and-fold-congruence"))return natural_and_fold_congruence;
  if(!strcmp(n,"natural-and-fold-split"))return natural_and_fold_split;
  if(!strcmp(n,"natural-and-fold-member"))return natural_and_fold_member;
  if(!strcmp(n,"list-and-fold-empty"))return list_and_fold_empty;
  if(!strcmp(n,"list-and-fold-round"))return list_and_fold_round;
  if(!strcmp(n,"list-and-fold-cons"))return list_and_fold_cons;
  if(!strcmp(n,"list-and-fold-raw-cons"))return list_and_fold_raw_cons;
  if(!strcmp(n,"list-and-fold-normalized"))return list_and_fold_normalized;
  if(!strcmp(n,"list-and-fold-raw-concat"))return list_and_fold_raw_concat;
  if(!strcmp(n,"list-and-fold-concat"))return list_and_fold_concat;
  if(!strcmp(n,"natural-or-fold-zero"))return natural_or_fold_zero;
  if(!strcmp(n,"natural-or-fold-successor"))return natural_or_fold_successor;
  if(!strcmp(n,"natural-or-fold-singleton"))return natural_or_fold_singleton;
  if(!strcmp(n,"natural-or-fold-head"))return natural_or_fold_head;
  if(!strcmp(n,"natural-or-fold-congruence"))return natural_or_fold_congruence;
  if(!strcmp(n,"natural-or-fold-round"))return natural_or_fold_round;
  if(!strcmp(n,"list-or-fold-round"))return list_or_fold_round;
  if(!strcmp(n,"list-or-fold-empty"))return list_or_fold_empty;
  if(!strcmp(n,"list-or-fold-raw-cons"))return list_or_fold_raw_cons;
  if(!strcmp(n,"list-or-fold-raw-concat"))return list_or_fold_raw_concat;
  if(!strcmp(n,"list-or-fold-indexed"))return list_or_fold_indexed;
  if(!strcmp(n,"natural-or-fold-recursion"))return natural_or_fold_recursion;
  if(!strcmp(n,"natural-or-fold-upper-bound"))return natural_or_fold_upper_bound;
  if(!strcmp(n,"natural-and-fold-round-map"))return natural_and_fold_round_map;
  if(!strcmp(n,"natural-or-fold-scale"))return natural_or_fold_scale;
  if(!strcmp(n,"finite-or-fold-scale"))return finite_or_fold_scale;
  if(!strcmp(n,"finite-or-fold-upper-bound"))return finite_or_fold_upper_bound;
  if(!strcmp(n,"finite-or-fold-image"))return finite_or_fold_image;
  if(!strcmp(n,"finite-or-fold-union"))return finite_or_fold_union;
  if(!strcmp(n,"finite-or-fold-product"))return finite_or_fold_product;
  if(!strcmp(n,"finite-or-fold-singleton"))return finite_or_fold_singleton;
  if(!strcmp(n,"finite-choice-or-fold-round"))return finite_choice_or_fold_round;
  if(!strcmp(n,"finite-choice-or-fold-recursion-round"))return finite_choice_or_fold_recursion_round;
  if(!strcmp(n,"list-head-or-empty"))return head_or_empty;
  if(!strcmp(n,"list-head-or-cons"))return head_or_cons;
  if(!strcmp(n,"list-structural-induction"))return structural_induction;
  if(!strcmp(n,"list-snoc-induction"))return snoc_induction;
  if(!strcmp(n,"list-map-valid"))return map_valid;
  if(!strcmp(n,"list-map-length"))return map_length;
  if(!strcmp(n,"list-map-value"))return map_value;
  if(!strcmp(n,"list-map-image"))return map_image;
  if(!strcmp(n,"list-map-singleton"))return map_singleton;
  if(!strcmp(n,"list-map-concat"))return map_concat;
  if(!strcmp(n,"list-map-cons"))return map_cons;
  if(!strcmp(n,"list-map-snoc"))return map_snoc;
  if(!strcmp(n,"list-map-prefix"))return map_prefix;
  if(!strcmp(n,"list-map-empty"))return map_empty;
  if(!strcmp(n,"list-cons-tail-value"))return cons_tail_value;
  if(!strcmp(n,"list-cons-equality"))return cons_equality;
  if(!strcmp(n,"list-concat-equality"))return concat_equality;
  if(!strcmp(n,"list-nonempty-decomposition"))return nonempty_decomposition;
  if(!strcmp(n,"list-nonempty-snoc-decomposition"))return nonempty_snoc_decomposition;
  if(!strcmp(n,"list-nonempty-valid"))return nonempty_valid;
  if(!strcmp(n,"list-tail-cons"))return tail_cons;
  if(!strcmp(n,"list-tail-length-bound"))return tail_length_bound;
  if(!strcmp(n,"list-tail-length-shorter"))return tail_length_shorter;
  if(!strcmp(n,"list-tail-empty"))return tail_empty;
  if(!strcmp(n,"list-tail-normalized"))return tail_normalized;
  if(!strcmp(n,"list-concat-image"))return concat_image;
  if(!strcmp(n,"finite-predicate-chain"))return finite_predicate_chain;
  if(!strcmp(n,"finite-sequence-constant"))return finite_sequence_constant;
  if(!strcmp(n,"list-index-induction"))return list_index_induction;
  if(!strcmp(n,"bounded-induction"))return bounded_induction;
  if(!strcmp(n,"list-finite"))return list_finite;
  if(!strcmp(n,"list-cyclic-index"))return cyclic_index;
  if(!strcmp(n,"list-image-finite"))return list_image_finite;
  if(!strcmp(n,"list-cardinality"))return list_cardinality;
  if(!strcmp(n,"list-image-cardinality"))return list_image_cardinality;
  if(!strcmp(n,"finite-list-enumeration"))return finite_list_enumeration;
  if(!strcmp(n,"finite-list-image"))return finite_list_image;
  if (!strcmp(n,"list-snoc-image")) return snoc_image;
  if (!strcmp(n,"list-singleton-image")) return singleton_image;
  if (!strcmp(n,"list-length-valid")) return length_valid;
  if (!strcmp(n,"list-snoc-old-value")) return snoc_old_value;
  if (!strcmp(n,"list-snoc-characterization")) return snoc_characterization;
  if (!strcmp(n, "list-empty"))
    return empty_list;
  if (!strcmp(n, "to-list-valid"))
    return normalized_valid;
  if (!strcmp(n, "to-list-identity"))
    return identity;
  if (!strcmp(n, "to-list-idempotent"))
    return idempotent;
  if (!strcmp(n, "list-length-natural"))
    return length_natural;
  if (!strcmp(n, "list-length-normalized"))
    return length_normalized;
  if (!strcmp(n, "list-length-empty"))
    return length_empty;
  if (!strcmp(n, "list-singleton-valid"))
    return single_valid;
  if (!strcmp(n, "list-singleton-length"))
    return single_length;
  if (!strcmp(n, "list-singleton-value"))
    return single_value;
  if (!strcmp(n, "list-concat-valid"))
    return concat_valid;
  if (!strcmp(n, "list-concat-length"))
    return concat_length;
  if (!strcmp(n, "list-concat-normalized"))
    return concat_normalized;
  if (!strcmp(n, "list-concat-value"))
    return concat_value;

  if (!strcmp(n, "list-concat-left-value"))
    return concat_left;
  if (!strcmp(n, "list-concat-right-value"))
    return concat_right;
  if (!strcmp(n, "list-concat-empty-left"))
    return empty_left;
  if (!strcmp(n, "list-concat-empty-right"))
    return empty_right;

  if (!strcmp(n, "list-concat-assoc"))
    return concat_assoc;
  if (!strcmp(n, "list-cons-normalized"))
    return cons_normalized;
  if (!strcmp(n, "list-cons-concat"))return cons_concat;
  if (!strcmp(n, "list-tail-bounded-value"))return tail_bounded_value;
  if (!strcmp(n, "list-graph-shape"))return graph_shape;
  if (!strcmp(n, "list-prefix-graph-cons"))return prefix_graph_cons;
  if (!strcmp(n, "list-tail-prefix-graph"))return tail_prefix_graph;
  if (!strcmp(n, "list-graph-cons"))return graph_cons;
  if (!strcmp(n, "list-prefix-count-cons"))return prefix_count_cons;
  if (!strcmp(n, "list-prefix-rank-cons"))return prefix_rank_cons;
  if (!strcmp(n, "list-filter-count-cons"))return filter_count_cons;
  if (!strcmp(n, "list-cons-valid"))
    return cons_valid;
  if (!strcmp(n, "list-snoc-valid"))
    return snoc_valid;
  if (!strcmp(n, "list-cons-length"))
    return cons_length;
  if (!strcmp(n, "list-snoc-length"))
    return snoc_length;
  if (!strcmp(n, "list-cons-head"))
    return cons_head;
  if (!strcmp(n, "list-snoc-last"))
    return snoc_last;

  return NULL;
}
bool list_proof_available(const DefinitionChallenge *c) {
  return c && derivation(c->name);
}
static void dependencies(const char *name) {
  if(!strcmp(name,"list-map-collision-factor")){
    const char *const laws[]={"list-empty","list-snoc-induction","list-map-valid","list-map-empty","list-map-snoc","list-map-normalized",
      "list-map-image","list-map-concat","list-snoc-injective","list-first-matching-split","list-concat-injective-split",
      "list-concat-assoc","list-snoc-cons","list-snoc-valid","list-snoc-normalized","list-singleton-valid",
      "list-concat-empty-right","to-list-valid","to-list-identity","to-list-idempotent"};
    for(unsigned i=0;i<sizeof(laws)/sizeof(*laws);++i)(void)require_list_theorem(state,list_challenge(laws[i]));
    (void)fun_empty_properties();
  }
  const char *deps[12] = {0};
  if(!strncmp(name,"list-rotate-by-",15)){
    (void)arithmetic("to-nat-identity",X,Y);
    (void)arithmetic("to-nat-closed",X,Y);
    (void)set_law("nat-zero",X,Y);
    (void)set_law("nat-successor",X,Y);
    (void)set_law("nat-recursion-zero",X,Y);
    (void)arithmetic("nat-recursion-normalized-step",X,Y);
    if(!strcmp(name,"list-rotate-by-head"))(void)arithmetic("nat-recursion-head",X,Y);
  }
  if(!strcmp(name,"list-cons-injective")||!strcmp(name,"list-path-cons")){
    deps[0]="list-cons-length";deps[1]="list-cons-head";deps[2]="list-cons-valid";
    deps[3]="list-cons-tail-value";deps[4]="list-length-natural";deps[5]="list-length-valid";
    deps[6]="list-length-normalized";deps[7]="to-list-valid";
    const char *rules[]={"nat-successor","nat-member","nat-predecessor","ordinal-successor-comparison",
      "ordinal-zero-order","successor-nonzero","successor-injective"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
    (void)arithmetic("to-nat-identity",X,Y);
    if(!strcmp(name,"list-cons-injective")){
      (void)fun_injective_values(X,X,Y);
      (void)fun_injective_from_values(X);
      (void)fun_apply_range(X,Y);
      (void)fun_range_evaluation(X);
    }else{
      deps[8]="to-list-identity";
      (void)set_law("nat-zero",X,Y);
    }
  }
  if(!strcmp(name,"list-last-or-empty"))deps[0]="list-length-empty";
  if(!strcmp(name,"list-ordered-empty"))deps[0]="list-length-empty";
  if(!strcmp(name,"list-prefix-take")){
    deps[0]="list-graph-shape";deps[1]="to-list-identity";
    (void)arithmetic("to-nat-identity",X,Y);
    (void)fun_graph_value(state,X,Y,X);
  }
  if(!strcmp(name,"list-first-matching-split")){
    const char *items[]={"list-structural-induction","list-cons-valid","list-cons-normalized","list-empty",
      "to-list-valid","to-list-identity","list-cons-concat","list-concat-empty-left"};
    memcpy(deps,items,sizeof(items));
    (void)list_cons_image(state,X,Y);
  }
  if(!strcmp(name,"list-prefix-cons")){
    const char *items[]={"list-cons-length","list-length-natural","list-cons-valid","list-cons-head","list-cons-tail-value",
      "to-list-identity","to-list-valid","list-length-valid","list-length-normalized"};
    memcpy(deps,items,sizeof(items));
    const char *rules[]={"nat-successor","nat-member","nat-predecessor","ordinal-successor-comparison","ordinal-successor-subset"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
    (void)arithmetic("to-nat-identity",X,Y);
  }
  if(!strcmp(name,"list-cons-positive-in-tail")){
    const char *items[]={"list-cons-length","list-length-natural","list-cons-valid","list-cons-head","list-cons-tail-value",
      "to-list-identity","to-list-valid","list-length-valid","list-length-normalized"};
    memcpy(deps,items,sizeof(items));
    const char *rules[]={"nat-successor","nat-member","nat-predecessor","ordinal-successor-comparison"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
    (void)arithmetic("to-nat-identity",X,Y);(void)fun_apply_range(X,Y);
  }
  if(!strcmp(name,"list-prefix-cut")){
    deps[0]="list-prefix-take";deps[1]="list-length-natural";deps[2]="list-length-valid";
    deps[3]="list-length-normalized";deps[4]="to-list-valid";
    const char *rules[]={"transitive-successor-subset","ordinal-difference-separation","nat-member",
      "nat-successor","ordinal-zero-order","successor-nonzero","nat-successor-union"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
    (void)fun_apply_range(X,Y);
  }
  if(!strcmp(name,"list-prefix-range")||!strcmp(name,"list-prefix-injective")){
    deps[0]="to-list-valid";deps[1]="list-length-normalized";deps[2]="list-length-valid";
    (void)fun_apply_range(X,Y);
    (void)fun_range_evaluation(X);
    if(!strcmp(name,"list-prefix-injective")){
      (void)fun_injective_values(X,X,Y);
      (void)fun_injective_from_values(X);
    }
  }
  if(!strcmp(name,"list-ordered-last")||!strcmp(name,"list-last-at-index")){
    (void)set_law("successor-nonzero",X,Y);
    (void)set_law("nat-successor-union",X,Y);
    if(!strcmp(name,"list-ordered-last")){
      deps[0]="to-list-valid";deps[1]="list-length-normalized";deps[2]="list-length-valid";deps[3]="list-length-natural";
      const char *rules[]={"nat-member","successor-membership","nat-predecessor","ordinal-subset-order"};
      for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
      (void)fun_range_evaluation(X);
    }
  }
  if(!strcmp(name,"list-snoc-prefix")||!strcmp(name,"list-snoc-injective")||
     !strcmp(name,"list-path-snoc")||!strcmp(name,"list-path-snoc-split")){
    deps[0]="list-snoc-valid";deps[1]="list-snoc-length";deps[2]="list-snoc-last";deps[3]="list-snoc-old-value";
    deps[4]="list-length-natural";deps[5]="to-list-identity";
    (void)arithmetic("to-nat-identity",X,Y);
    (void)set_law("successor-membership",X,Y);
    (void)set_law("successor-nonzero",X,Y);
    (void)set_law("nat-successor-union",X,Y);
    if(!strcmp(name,"list-path-snoc"))(void)set_law("nat-member",X,Y);
    if(!strcmp(name,"list-path-snoc-split")){
      deps[6]="list-snoc-prefix";deps[7]="list-prefix-path";
      (void)set_law("nat-predecessor",X,Y);
    }
    if(!strcmp(name,"list-snoc-injective")){
      deps[6]="to-list-valid";deps[7]="list-length-normalized";deps[8]="list-length-valid";
      (void)fun_injective_values(X,X,Y);
      (void)fun_injective_from_values(X);
      (void)fun_apply_range(X,Y);
    }
  }
  if(!strcmp(name,"list-snoc-cons"))deps[0]="list-cons-concat";
  if(!strcmp(name,"list-snoc-normalized")){
    deps[0]="list-concat-normalized";deps[1]="list-singleton-valid";deps[2]="to-list-identity";
  }
  if(!strncmp(name,"list-ordered-",13)&&strcmp(name,"list-ordered-empty")&&strcmp(name,"list-ordered-last")){
    deps[0]="to-list-valid";deps[1]="list-length-normalized";deps[2]="list-length-valid";
    (void)fun_apply_range(X,Y);
    (void)fun_range_evaluation(X);
    if(!strcmp(name,"list-ordered-cons")){
      deps[3]="list-cons-length";deps[4]="list-cons-head";deps[5]="list-cons-valid";
      deps[6]="list-cons-tail-value";deps[7]="list-length-natural";deps[8]="to-list-identity";
      const char *rules[]={"nat-successor","nat-member","nat-predecessor","ordinal-successor-comparison",
        "ordinal-successor-subset","ordinal-zero-order","successor-nonzero"};
      for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
      (void)arithmetic("to-nat-identity",X,Y);
    }
  }
  if(!strcmp(name,"list-last-or-cons")){
    deps[0]="list-cons-length";deps[1]="list-cons-head";deps[2]="list-cons-valid";
    deps[3]="list-cons-tail-value";deps[4]="list-length-natural";deps[5]="to-list-identity";
    const char *rules[]={"nat-successor-union","nat-predecessor","successor-nonzero","successor-membership"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
    (void)arithmetic("to-nat-identity",X,Y);
  }
  if(!strcmp(name,"list-last-or-member")){
    deps[0]="list-length-natural";deps[1]="list-length-normalized";deps[2]="to-list-valid";deps[3]="list-length-valid";
    (void)set_law("nat-predecessor",X,Y);
    (void)set_law("successor-membership",X,Y);
    (void)fun_apply_range(X,Y);
  }
  if(!strcmp(name,"list-last-or-snoc")){
    deps[0]="list-snoc-length";deps[1]="list-snoc-last";deps[2]="list-snoc-valid";
    deps[3]="list-length-natural";deps[4]="to-list-identity";
    (void)set_law("nat-successor-union",X,Y);
    (void)set_law("successor-nonzero",X,Y);
    (void)arithmetic("to-nat-identity",X,Y);
  }
  if(!strcmp(name,"list-last-or-map")){
    deps[0]="list-map-length";deps[1]="list-map-value";deps[2]="list-map-valid";
    deps[3]="list-length-natural";deps[4]="to-list-identity";
    (void)set_law("nat-predecessor",X,Y);
    (void)set_law("successor-membership",X,Y);
  }
  if(!strcmp(name,"list-cycle-path")){
    deps[0]="list-length-natural";
    const char *rules[]={"nat-successor","nat-member","nat-predecessor","nat-successor-union","successor-membership",
      "membership-irreflexive","ordinal-subset-order","transitive-successor-subset"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
    (void)arithmetic("to-nat-identity",X,Y);
  }
  if(!strcmp(name,"list-head-or-empty"))deps[0]="list-length-empty";
  if(!strcmp(name,"list-head-or-cons")){
    deps[0]="list-cons-length";deps[1]="list-length-natural";deps[2]="list-cons-valid";
    deps[3]="to-list-identity";deps[4]="list-cons-head";
    require_set_theory_theorem(state,set_theory_challenge("successor-nonzero"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
  }
  if(!strcmp(name,"list-structural-induction")||!strcmp(name,"list-snoc-induction")){
    deps[0]=!strcmp(name,"list-snoc-induction")?"list-nonempty-snoc-decomposition":"list-nonempty-decomposition";
    deps[1]="list-length-natural";
    deps[2]="to-list-valid";deps[3]="list-length-valid";
    require_set_theory_theorem(state,set_theory_challenge("nat-induction"));
    require_set_theory_theorem(state,set_theory_challenge("successor-membership"));
  }
  if(!strcmp(name,"list-nonempty-snoc-decomposition")){
    deps[0]="list-prefix-take";deps[1]="list-snoc-characterization";deps[2]="list-length-natural";
    deps[3]="list-length-valid";deps[4]="to-list-valid";deps[5]="list-length-normalized";deps[6]="list-last-at-index";
    (void)set_law("nat-predecessor",X,Y);
    (void)arithmetic("to-nat-identity",X,Y);
  }
  if(!strcmp(name,"list-concat-equality")){
    deps[0]="list-concat-left-value";deps[1]="list-concat-right-value";
    deps[2]="list-concat-length";deps[3]="list-concat-normalized";
    deps[4]="to-list-valid";deps[5]="list-length-normalized";
    deps[6]="to-list-identity";deps[7]="list-length-natural";
    require_arithmetic_theorem(state,arithmetic_challenge("int-add-cancel-left"));
    require_arithmetic_theorem(state,arithmetic_challenge("int-natural"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-int-identity"));
    (void)fun_extensionality(X,Y);
  }
  if(!strcmp(name,"list-cons-equality")){deps[0]="list-cons-head";deps[1]="list-tail-cons";deps[2]="list-cons-normalized";}
  if(!strcmp(name,"list-cons-normalized")){deps[0]="to-list-identity";deps[1]="list-singleton-valid";deps[2]="list-concat-normalized";}
  if(!strcmp(name,"list-cons-concat"))deps[0]="list-concat-assoc";
  if(!strcmp(name,"list-graph-shape")){
    deps[0]="list-length-valid";(void)fun_graph_function(state,X,Y);(void)fun_graph_domain(state,X,Y);
  }
  if(!strcmp(name,"list-prefix-count-cons")){
    deps[0]="list-cons-valid";deps[1]="to-list-identity";
    deps[2]="list-cons-head";deps[3]="list-cons-tail-value";
    require_cardinal_theorem(state,cardinal_challenge("natural-filter-shift"));
    (void)set_select_congruence(X,Y,Y);
  }
  if(!strcmp(name,"list-prefix-rank-cons")){
    deps[0]="list-prefix-count-cons";deps[1]="list-length-natural";deps[2]="list-cons-length";
    require_cardinal_theorem(state,cardinal_challenge("natural-filter-restrict"));
    require_set_theory_theorem(state,set_theory_challenge("ordinal-successor-subset"));
    require_set_theory_theorem(state,set_theory_challenge("nat-successor"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
  }
  if(!strcmp(name,"list-filter-count-cons")){
    deps[0]="list-prefix-rank-cons";deps[1]="list-length-natural";deps[2]="list-cons-length";
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
    (void)set_subset_reflexive(X);(void)set_lattice_selected(false,X,Y);
  }
  if(!strcmp(name,"list-graph-cons")){
    deps[0]="list-graph-shape";deps[1]="list-cons-length";deps[2]="list-cons-valid";
    deps[3]="list-cons-head";deps[4]="list-cons-tail-value";deps[5]="to-list-identity";
    (void)set_law("nat-successor",X,Y);(void)set_law("nat-member",X,Y);(void)set_law("nat-cases",X,Y);
    (void)set_law("ordinal-successor-comparison",X,Y);(void)arithmetic("to-nat-identity",X,Y);
    (void)fun_graph_value(state,X,Y,X);
  }
  if(!strcmp(name,"list-prefix-graph-cons")){
    deps[0]="list-graph-cons";deps[1]="list-cons-valid";deps[2]="to-list-identity";
    deps[3]="list-cons-head";deps[4]="list-cons-tail-value";
    (void)fun_graph_congruence(state,X,X,Y);
  }
  if(!strcmp(name,"list-tail-prefix-graph")){
    deps[0]="list-cons-valid";deps[1]="to-list-identity";deps[2]="list-cons-tail-value";
    (void)set_law("nat-member",X,Y);(void)arithmetic("int-add-comm",X,Y);
    (void)arithmetic_natural_successor_add(state,logic_assume(nat(X)));
    (void)fun_graph_congruence(state,X,X,Y);
  }
  if(!strcmp(name,"list-tail-bounded-value")){
    deps[0]="list-nonempty-decomposition";deps[1]="list-tail-normalized";deps[2]="list-tail-empty";
    deps[3]="list-length-empty";deps[4]="list-cons-tail-value";deps[5]="list-length-natural";
    (void)set_law("ordinal-successor-comparison",X,Y);
  }
  if(!strcmp(name,"list-tail-length-bound")||!strcmp(name,"list-tail-length-shorter")){
    deps[0]="list-nonempty-decomposition";deps[1]="list-tail-normalized";deps[2]="list-tail-empty";
    deps[3]="list-length-empty";
  }
  if(!strcmp(name,"list-cons-tail-value")) {
    deps[0]="list-concat-right-value";deps[1]="list-singleton-length";deps[2]="list-length-natural";
    require_set_theory_theorem(state,set_theory_challenge("nat-member"));
    require_arithmetic_theorem(state,arithmetic_challenge("int-add-comm"));
    (void)arithmetic_natural_successor_add(state,logic_assume(nat(X)));
  }
  if(!strcmp(name,"list-nonempty-decomposition")) {
    deps[0]="list-length-natural";deps[1]="to-list-valid";deps[2]="list-length-normalized";
    deps[3]="to-list-identity";deps[4]="list-cons-valid";deps[5]="list-cons-length";
    deps[6]="list-cons-head";deps[7]="list-cons-tail-value";
    const char*names[]={"nat-predecessor","nat-member","ordinal-successor-comparison"};
    for(size_t i=0;i<sizeof names/sizeof*names;++i)
      require_set_theory_theorem(state,set_theory_challenge(names[i]));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
    require_arithmetic_theorem(state,arithmetic_challenge("int-add-comm"));
    (void)arithmetic_natural_successor_add(state,logic_assume(nat(X)));
    (void)fun_extensionality(X,Y);
  }
  if(!strcmp(name,"list-nonempty-valid")){deps[0]="list-length-normalized";deps[1]="list-length-empty";}
  if(!strcmp(name,"list-tail-cons")) {
    deps[0]="list-cons-length";deps[1]="list-cons-valid";deps[2]="to-list-identity";
    deps[3]="to-list-valid";deps[4]="list-concat-right-value";deps[5]="list-singleton-length";
    require_set_theory_theorem(state,set_theory_challenge("nat-successor-union"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
    (void)fun_extensionality(X,Y);
  }
  if(!strcmp(name,"list-tail-empty"))deps[0]="list-length-empty";
  if(!strcmp(name,"list-tail-normalized")){deps[0]="list-length-normalized";deps[1]="to-list-idempotent";}

  if(!strcmp(name,"list-cyclic-index")){
    deps[0]="list-length-natural";
    const char*names[]={"nat-member","ordinal-successor-comparison","successor-membership","ordinal-zero-order"};
    for(unsigned i=0;i<4;++i)require_set_theory_theorem(state,set_theory_challenge(names[i]));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
  }
  if(!strcmp(name,"list-index-induction")){deps[0]="bounded-induction";deps[1]="list-length-natural";}
  if(!strcmp(name,"list-simple-path-closed-range")||!strcmp(name,"list-path-closed-range")||
     !strcmp(name,"list-simple-path-value-predecessor")){
    deps[0]="bounded-induction";deps[1]="list-length-natural";deps[2]="list-length-valid";
    deps[3]="list-length-normalized";deps[4]="to-list-valid";
    const char *rules[]={"nat-member","ordinal-successor-comparison","transitive-successor-subset"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
    (void)fun_apply_range(X,Y);
    (void)fun_range_evaluation(X);
    if(strcmp(name,"list-path-closed-range")){
      const char *simpleRules[]={"nat-predecessor","successor-membership","membership-irreflexive"};
      for(unsigned i=0;i<sizeof(simpleRules)/sizeof(*simpleRules);++i)(void)set_law(simpleRules[i],X,Y);
      (void)fun_injective_values(X,X,Y);
    }
  }
  if(!strcmp(name,"list-path-value-successor")){
    deps[0]="list-last-at-index";deps[1]="list-length-natural";
    const char *rules[]={"nat-member","nat-successor","transitive-successor-subset","ordinal-subset-order"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
  }
  if(!strcmp(name,"list-path-membership-outside")||!strcmp(name,"list-path-membership-inside")){
    deps[0]="list-path-closed-range";deps[1]="list-length-natural";deps[2]="list-length-valid";
    deps[3]="list-length-normalized";deps[4]="to-list-valid";
    (void)set_law("ordinal-zero-order",X,Y);(void)fun_range_evaluation(X);(void)fun_apply_range(X,Y);
  }
  if(!strcmp(name,"list-concat-cons-shorter")){
    deps[0]="list-cons-length";deps[1]="list-concat-length";deps[2]="list-length-natural";
    const char *const rules[]={"nat-zero","nat-successor","ordinal-successor-comparison"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
    const char *const arith[]={"to-nat-identity","natural-add-membership","int-add-comm"};
    for(unsigned i=0;i<sizeof(arith)/sizeof(*arith);++i)(void)arithmetic(arith[i],X,Y);
    (void)arithmetic_successor_zero(state);
    (void)arithmetic_natural_successor_add(state,logic_assume(nat(X)));
  }
  if(!strcmp(name,"list-concat-block-lengths")){
    deps[0]="list-concat-length";deps[1]="list-length-natural";
    const char *const arith[]={"natural-add-membership","int-add-zero-right","int-natural","to-int-identity","int-add-comm","int-add-assoc"};
    for(unsigned i=0;i<sizeof(arith)/sizeof(*arith);++i)(void)arithmetic(arith[i],X,Y);
    (void)set_law("nat-zero",X,Y);
  }
  if(!strcmp(name,"list-concat-path")||!strcmp(name,"list-concat-path-split")||!strcmp(name,"list-concat-injective")||
     !strcmp(name,"list-concat-injective-split")||
     !strcmp(name,"list-concat-right-last")||!strcmp(name,"list-concat-ordered-right")){
    deps[0]="list-concat-valid";deps[1]="list-concat-length";deps[2]="to-list-identity";
    deps[3]="list-length-natural";deps[4]="list-concat-left-value";deps[5]="list-concat-right-value";
    (void)arithmetic("natural-add-interval",X,Y);
    const char *rules[]={"nat-member","nat-successor","nat-zero","nat-predecessor",
      "successor-membership","transitive-successor-subset","ordinal-subset-order"};
    for(unsigned i=0;i<sizeof(rules)/sizeof(*rules);++i)(void)set_law(rules[i],X,Y);
    const char *arith[]={"natural-add-membership","to-int-identity","int-natural","int-add-zero-right","int-add-succ-right","int-succ-natural"};
    for(unsigned i=0;i<sizeof(arith)/sizeof(*arith);++i)(void)arithmetic(arith[i],X,Y);
    if(!strcmp(name,"list-concat-path")||!strcmp(name,"list-concat-path-split")||
       !strcmp(name,"list-concat-right-last"))deps[6]="list-last-at-index";
    if(!strcmp(name,"list-concat-path-split"))(void)set_law("ordinal-zero-order",X,Y);
    if(!strcmp(name,"list-concat-injective")||!strcmp(name,"list-concat-injective-split")){
      deps[6]="list-length-valid";deps[7]="list-length-normalized";deps[8]="to-list-valid";
      (void)fun_injective_values(X,X,Y);(void)fun_injective_from_values(X);
      (void)fun_apply_range(X,Y);(void)fun_range_evaluation(X);
    }
    if(!strcmp(name,"list-concat-injective-split"))(void)arithmetic("int-add-cancel-left",X,Y);
  }
  if(!strcmp(name,"list-ordered-from-head")){
    deps[0]="list-length-valid";deps[1]="list-length-normalized";deps[2]="to-list-valid";
    (void)fun_range_evaluation(X);
  }
  if(!strcmp(name,"list-concat-image")) {deps[0]="list-concat-valid";deps[1]="to-list-valid";deps[2]="list-length-valid";deps[3]="list-concat-length";deps[4]="list-concat-left-value";deps[5]="list-concat-right-value";(void)fun_range_evaluation(X);}
  if(!strcmp(name,"list-snoc-image")) {deps[0]="list-concat-image";deps[1]="list-singleton-image";deps[2]="list-singleton-valid";deps[3]="to-list-identity";}

  if (!strcmp(name,"list-length-valid")) deps[0]="to-list-identity";
  if (!strcmp(name,"list-snoc-old-value")) deps[0]="list-concat-left-value";
  if (!strcmp(name,"list-snoc-characterization")) {
    deps[0]="list-length-valid";deps[1]="list-snoc-valid";deps[2]="list-snoc-length";deps[3]="list-snoc-old-value";deps[4]="list-snoc-last";
    require_set_theory_theorem(state,set_theory_challenge("successor-membership"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
    (void)fun_extensionality(X,Y);

  }
  if (!strcmp(name, "list-concat-assoc")) {
    deps[0] = "list-concat-left-value";
    deps[1] = "list-concat-right-value";
    deps[2] = "list-concat-length";
    (void)fun_extensionality(X, Y);
    require_arithmetic_theorem(state, arithmetic_challenge("int-add-assoc"));
  }
  if (!strcmp(name, "list-cons-valid") || !strcmp(name, "list-snoc-valid"))
    deps[0] = "list-concat-valid";
  if (!strcmp(name, "list-cons-length") || !strcmp(name, "list-snoc-length")) {
    deps[0] = "list-singleton-length";
    deps[1] = "list-concat-length";
    require_arithmetic_theorem(state, arithmetic_challenge("int-add-comm"));
    require_arithmetic_theorem(state, arithmetic_challenge("to-nat-identity"));
    (void)arithmetic_natural_successor_add(state, logic_assume(nat(X)));
  }
  if (!strcmp(name, "list-cons-head") || !strcmp(name, "list-snoc-last")) {
    deps[0] = "list-singleton-length";
    deps[1] = "list-singleton-value";
    deps[2] = "list-concat-left-value";
    deps[3] = "list-concat-right-value";
    require_arithmetic_theorem(state,
                               arithmetic_challenge("int-add-zero-right"));
  }

  if (!strcmp(name, "list-concat-left-value") ||
      !strcmp(name, "list-concat-right-value")) {
    deps[0] = "list-concat-value";
    deps[1] = "list-length-natural";
    require_arithmetic_theorem(state,
                               arithmetic_challenge("natural-add-interval"));
  }
  if (!strcmp(name, "list-concat-right-value") ||
      !strcmp(name, "list-concat-empty-left") ||
      !strcmp(name, "list-concat-empty-right")) {
    require_set_theory_theorem(state, set_theory_challenge("nat-member"));
    require_arithmetic_theorem(state, arithmetic_challenge("int-natural"));
    require_arithmetic_theorem(state, arithmetic_challenge("to-int-identity"));
    (void)arithmetic_translation_cancel(state, X, Y);
  }
  if (!strcmp(name, "list-concat-empty-left") ||
      !strcmp(name, "list-concat-empty-right")) {
    deps[0] = "list-concat-left-value";
    deps[1] = "list-concat-right-value";
    deps[2] = "list-concat-length";
    deps[3] = "list-length-empty";
    deps[4] = "list-length-normalized";
    require_arithmetic_theorem(state,
                               arithmetic_challenge("int-add-zero-left"));
    require_arithmetic_theorem(state,
                               arithmetic_challenge("int-add-zero-right"));
    (void)fun_extensionality(X, Y);
  }

  if (!strcmp(name, "to-list-valid") || !strcmp(name, "list-length-empty")) {
    deps[0] = "list-empty";
    deps[1] = "to-list-identity";
  }
  if (!strcmp(name, "to-list-idempotent")) {
    deps[0] = "to-list-valid";
    deps[1] = "to-list-identity";
  }
  if (!strcmp(name, "list-length-natural"))
    deps[0] = "to-list-valid";
  if (!strcmp(name, "list-length-normalized"))
    deps[0] = "to-list-idempotent";
  if (!strcmp(name, "list-singleton-length")) {
    deps[0] = "list-singleton-valid";
    deps[1] = "to-list-identity";
  }
  if (!strcmp(name, "list-concat-valid")) {
    deps[0] = "list-length-natural";
    require_arithmetic_theorem(state,
                               arithmetic_challenge("natural-add-interval"));
  }
  if (!strcmp(name, "list-concat-length")) {
    deps[0] = "list-concat-valid";
    deps[1] = "to-list-identity";
  }
  if (!strcmp(name, "list-concat-normalized")) {
    deps[0] = "list-length-normalized";
    deps[1] = "to-list-idempotent";
  }
  if(!strcmp(name,"list-map-image")){
    deps[0]="list-map-valid";deps[1]="list-map-length";deps[2]="list-map-value";
    deps[3]="to-list-valid";deps[4]="to-list-identity";(void)fun_range_evaluation(X);
  }
  if(!strcmp(name,"list-map-empty"))deps[0]="list-length-empty";
  for (unsigned i = 0; i < 12 && deps[i]; ++i)
    require_list_theorem(state, list_challenge(deps[i]));
  if (!strcmp(name, "list-empty") || !strcmp(name, "list-singleton-valid"))
    require_set_theory_theorem(state, set_theory_challenge("nat-zero"));
  if (!strcmp(name, "list-singleton-valid")) {
    require_set_theory_theorem(state, set_theory_challenge("nat-successor"));
    (void)arithmetic_successor_zero(state);
  }
  if (!strcmp(name, "list-concat-value"))
    (void)fun_graph_value(state, X, Y, X);
}
typedef struct {
  DefinitionState *s;
  const DefinitionChallenge *c;
  Symbol symbol;
} Request;
static Theorem build(void *data) {
  Request *r = data;
  DefinitionState *previous = state;
  state = r->s;
  axioms_prove_metadata();
  dependencies(r->c->name);
  finite_list_dependencies(r->c->name);
  map_dependencies(r->c->name);
  boolean_fold_dependencies(r->c->name);
  (void)ite_same_then(X, Y, X, Y);
  FolOperator ops[] = {{require_is_list(state), 0, 1},
                       {require_to_list(state), 0, 1},
                       {require_list_length(state), 0, 1},
                       {require_list_singleton(state), 0, 1},
                       {require_list_concat(state), 0, 2},
                       {require_list_cons(state), 0, 2},
                       {require_list_snoc(state), 0, 2},
                       {require_natural(state), 0, 1},
                       {require_integer_add(state), 0, 2},
                       {require_integer_sub(state), 0, 2},
                       {require_graph_apply(state), 0, 2},
                       {require_function_graph(state), 2, 2},
                       {require_to_int(state), 0, 1},
                       {require_to_nat(state), 0, 1},
                       {require_natural_successor(state), 0, 1}};
  FolFold folds[15];
  fol_operators_begin(folds, 15, ops);
  bool boolean_fold=strstr(r->c->name,"-fold-")!=NULL;
  FolFold boolean_folds[9];
  if(boolean_fold){FolOperator ops[]={{require_natural_and_fold(state),2,2},
    {require_natural_recursion(state),2,2},{require_successor(state),0,1}};
    fol_operators_begin(boolean_folds,3,ops);
    fol_fold_function_data_begin(boolean_folds+3,require_natural_recursion(state));
    fol_fold_function_data_begin(boolean_folds+4,require_natural_and_fold(state));
    fol_fold_function_data_begin(boolean_folds+5,require_list_and_fold(state));
    fol_fold_begin(boolean_folds+6,require_function_image(state));
    fol_fold_function_data_begin(boolean_folds+7,require_natural_or_fold(state));
    fol_fold_function_data_begin(boolean_folds+8,require_list_or_fold(state));}
  FolFold map_fold;bool mapping=!strncmp(r->c->name,"list-map-",9)||!strcmp(r->c->name,"list-last-or-map");
  if(mapping){FolOperator op={require_list_map(state),2,2};fol_operators_begin(&map_fold,1,&op);}
  bool shortcut = !strncmp(r->c->name, "list-cons-", 10) ||
                  !strncmp(r->c->name, "list-snoc-", 10);
  FolFold shortcut_fold;
  if (shortcut)
    fol_unfold_begin(&shortcut_fold, !strncmp(r->c->name, "list-cons-", 10)
                                         ? require_list_cons(state)
                                         : require_list_snoc(state));
  FolFold cardinalFolds[2];bool cardinalInterface=!strcmp(r->c->name,"list-finite")||!strcmp(r->c->name,"list-image-finite")||!strcmp(r->c->name,"list-cardinality")||!strcmp(r->c->name,"list-image-cardinality")||!strcmp(r->c->name,"list-injective-range-count")||!strncmp(r->c->name,"finite-list-",12);
  if(cardinalInterface){fol_fold_begin(cardinalFolds,require_finite(state));fol_fold_begin(cardinalFolds+1,require_cardinality(state));}
  proof_profile_enter(r->c->name);
  Theorem t = proof_equation(derivation(r->c->name)()),
          d = opened(r->symbol, X, Y);
  t = chain(t, fol_equal(get_thm(t)->f, get_thm(d)->f));
  t = chain(t, proof_symm(d));
  proof_profile_leave();
  if(cardinalInterface){fol_fold_end(cardinalFolds+1);fol_fold_end(cardinalFolds);}
  if (shortcut)
    fol_fold_end(&shortcut_fold);
  if(mapping)fol_operators_end(&map_fold,1);
  if(boolean_fold){for(unsigned i=9;i-->3;)fol_fold_end(boolean_folds+i);fol_operators_end(boolean_folds,3);}
  fol_operators_end(folds, 15);
  state = previous;
  return t;
}
Theorem require_list_theorem(DefinitionState *s, const DefinitionChallenge *c) {
  theory_require(list_proof_available(c), "list proof not implemented");
  Request r = {s, c, definition_require(s, &c->recipe)};
  char key[160];
  int n = snprintf(key, sizeof(key), "theorem.lists.%s%s", c->name,
                   strrchr(c->recipe.key, '.'));
  theory_require(n > 0 && (size_t)n < sizeof(key), "list theorem key");
  return lemma_require(key, (ThmBody){boolean.True, r.symbol, X, Y}, build, &r);
}
Theorem list_truth(DefinitionState *s, const char *n, Symbol a, Symbol b) {
  DefinitionState *previous = state;
  state = s;
  Theorem t = truth(n, a, b);
  state = previous;
  return t;
}
Theorem list_equation(DefinitionState *s, const char *n, Symbol a, Symbol b) {
  DefinitionState *previous = state;
  state = s;
  Theorem t = eq_law(n, a, b);
  state = previous;
  return t;
}

Theorem list_function(DefinitionState *s,Symbol x,Theorem is_list) {
  DefinitionState *previous=state;state=s;
  Theorem t=logic_and_left(list_parts(x,is_list));state=previous;return t;
}
Theorem list_index_range(DefinitionState*s,Symbol word,Symbol index,Theorem valid,Theorem bound){
 ScratchMark mark=theory_scratch_mark();
 Theorem function=list_function(s,word,valid),domain=use_truth(list_truth(s,"list-length-valid",word,Y),valid);
 bound=fol_eq_rewrite_bounded(bound,fol_object_congruence(domain,set_in(ctx_lift(index),context.Bvar0)),NULL);
 Theorem result=use_truth(proof_equation(fun_apply_range(word,index)),bool_implications_conjoin(function,bound));
 FolFold raw[2];fol_unfold_begin(&raw[0],require_graph_apply(s));fol_unfold_begin(&raw[1],require_function_image(s));
 result=fol_align_conclusion(result,set_in(term(require_graph_apply(s),word,index),unary(require_function_image(s),word)));
 fol_fold_end(&raw[1]);fol_fold_end(&raw[0]);return theory_scratch_return(mark,result);
}
Theorem list_range_witness(DefinitionState*s,Symbol word,Symbol value,Theorem member,Symbol*index){
 ScratchMark mark=theory_scratch_mark();Symbol normal=unary(require_to_list(s),word),guard=get_thm(member)->x;
 Theorem function=list_function(s,normal,logic_from_truth(guard,list_truth(s,"to-list-valid",word,Y)));
 FolFold raw;fol_unfold_begin(&raw,require_function_image(s));
 Theorem origin=fun_range_witness(normal,value,function,member,index);fol_fold_end(&raw);
 fol_unfold_begin(&raw,require_list_length(s));
 Theorem bound=fol_align_conclusion(logic_and_left(origin),set_in(*index,unary(require_list_length(s),word)));fol_fold_end(&raw);
 fol_unfold_begin(&raw,require_graph_apply(s));
 Theorem entry=fol_align_conclusion(logic_and_right(origin),eq_value(value,term(require_graph_apply(s),normal,*index)));fol_fold_end(&raw);
 return theory_scratch_return(mark,bool_implications_conjoin(bound,entry));
}
Theorem list_from_function(DefinitionState *s,Symbol x,Theorem function,Theorem natural_domain) {
  DefinitionState *previous=state;state=s;
  Theorem t=make_list(x,function,natural_domain);state=previous;return t;
}

Theorem list_extensionality(DefinitionState *s,Symbol a,Symbol b,Theorem va,
    Theorem vb,Theorem lengths,Theorem (*values)(Symbol,Symbol,void *),void *data) {
  DefinitionState *previous=state;state=s;
  FolFold domain;fol_unfold_begin(&domain,require_function_domain(s));
  Theorem t=list_extensional(a,b,va,vb,lengths,values,data);
  fol_fold_end(&domain);state=previous;return t;
}

/* Zero length characterizes the normalized empty list. Extensionality has no
 * value obligations: every purported index lies in the empty domain. */
static Theorem zero_length_value(Symbol k,Symbol g,void*unused){
  (void)unused;
  Theorem member=logic_extract(g,set_in(k,len(norm(X))));
  Theorem length_view=proof_congruence(sets.In,proof_refl(k),eq_law("list-length-normalized",X,Y));
  member=logic_rewrite(match(member,get_thm(length_view)->out),length_view);
  Theorem size=logic_extract(g,eq_value(len(X),boolean.False));
  Theorem transport=arg(sets.In,size,k,true);
  member=logic_eq_rewrite(match(member,app(get_thm(transport)->y,equality_axioms.Eq).x),transport);
  member=match(member,set_in(k,boolean.False));
  Theorem no=chain(proof_diagonal_congruence(boolean.Not,set_empty(k)),bool_evaluate(neg(boolean.False)));
  Symbol target=eq_value(term(require_graph_apply(state),norm(X),k),term(require_graph_apply(state),boolean.False,k));
  return logic_contradiction(member,logic_from_truth(g,proof_symm(no)),target);
}
static Theorem zero_length_build(void*data){
  DefinitionState*previous=state;state=data;
  Symbol g=eq_value(len(X),boolean.False);
  Theorem va=logic_from_truth(g,truth("to-list-valid",X,Y)),vb=logic_from_truth(g,truth("list-empty",X,Y));
  Theorem lengths=equal_chain(under(g,eq_law("list-length-normalized",X,Y)),logic_assume(g));
  lengths=equal_chain(lengths,under(g,proof_symm(eq_law("list-length-empty",X,Y))));
  Theorem t=list_extensionality(state,norm(X),boolean.False,va,vb,lengths,zero_length_value,NULL);
  state=previous;return proof_equation(t);
}
Theorem list_empty_from_length(DefinitionState*s,Symbol x,Theorem zero_length){
  ScratchMark mark=theory_scratch_mark();
  Symbol length=require_list_length(s),normal=require_to_list(s);
  fol_prove_unary(length);fol_prove_unary(normal);
  Symbol formula=term(boolean.Impl,eq_value(unary(length,X),boolean.False),eq_value(unary(normal,X),boolean.False));
  Theorem rule=lemma_require("lemma.lists.zero-length.v1",(ThmBody){boolean.True,formula,X,Y},zero_length_build,s);
  rule=proof_equation(proof_template_instantiate(rule,x,Y));
  ThmBody r=app(get_thm(rule)->f,boolean.Impl);
  Theorem t=logic_apply(logic_from_truth(get_thm(zero_length)->x,rule),fol_align_conclusion(zero_length,r.x));
  return theory_scratch_return(mark,t);
}
static Theorem cons_image_build(void*data){
 DefinitionState*previous=state;state=data;
 Symbol image=require_function_image(state),single=require_list_singleton(state),c=require_list_cons(state),one=unary(single,X);
 Theorem fixed=use("to-list-identity",one,Y,logic_from_truth(boolean.True,truth("list-singleton-valid",X,Y)));
 Theorem oneImage=chain(proof_diagonal_congruence(image,exact(logic_close(fixed))),eq_law("list-singleton-image",X,Y));
 if(get_thm(oneImage)->f!=set_singleton(X))
  oneImage=chain(oneImage,proof_equation(theory_node(get_thm(oneImage)->f).definition));
 Theorem cd=opened(c,X,Y);ThmBody catBody=app(get_thm(cd)->f,require_list_concat(state));
 if(catBody.x!=one){
  Theorem alias=proof_equation(theory_node(catBody.x).definition);
  cd=chain(cd,proof_congruence(require_list_concat(state),alias,proof_refl(Y)));
 }
 Theorem t=proof_diagonal_congruence(image,cd);
 t=chain(t,eq_law("list-concat-image",one,Y));
 t=chain(t,proof_congruence(sets.Union2,oneImage,proof_refl(unary(image,norm(Y)))));
 state=previous;return t;
}
Theorem list_cons_image(DefinitionState*s,Symbol head,Symbol tail){
 Symbol image=require_function_image(s),c=require_list_cons(s),normal=require_to_list(s);
 (void)list_truth(s,"list-singleton-valid",X,Y);
 (void)list_truth(s,"to-list-identity",X,Y);
 (void)list_equation(s,"list-singleton-image",X,Y);
 (void)list_equation(s,"list-concat-image",X,Y);
 FolOperator ops[]={{image,0,1},{c,0,2},{normal,0,1},{require_list_singleton(s),0,1},{require_list_concat(s),0,2}};
 FolFold folds[5];fol_operators_begin(folds,5,ops);
 Symbol left=unary(image,term(c,X,Y)),right=set_union2(set_singleton(X),unary(image,unary(normal,Y)));
 Theorem t=lemma_require("lemma.lists.cons-image.v1",(ThmBody){left,right,X,Y},cons_image_build,s);
 t=proof_equation(proof_template_instantiate(t,head,tail));fol_operators_end(folds,5);return t;
}

static Theorem graph_snoc_build(void*data){
 DefinitionState*previous=state;state=data;
 Symbol graph=require_function_graph(state),succ=require_successor(state),next=require_natural_successor(state),n=X,body=Y,g=nat(n),sn=unary(succ,n),f=term(graph,n,body),larger=term(graph,sn,body),value=ctx_let(n,body);
 Theorem number=logic_assume(g),shape=use("list-graph-shape",n,body,number),length=logic_and_right(shape),normal=use("to-list-identity",f,Y,logic_and_left(shape));
 Theorem lengthnext=equal_chain(map(next,length),equal_chain(under(g,opened(next,n,n)),map(succ,use_truth(arithmetic("to-nat-identity",n,Y),number))));
 Theorem domain=equal_chain(logic_from_truth(g,proof_equation(fun_graph_domain(state,sn,body))),logic_eq_symmetry(lengthnext));
 Theorem rule=truth("list-snoc-characterization",term(boolean.Pair,f,value),larger);ThmBody prem=app(app(get_thm(rule)->f,boolean.Impl).x,boolean.And),rest=app(prem.y,boolean.And);Symbol q=app(rest.y,boolean.And).x,i=fol_witness(q,false),h=both(g,set_in(i,len(f)));
 Theorem im=fol_eq_rewrite_bounded(logic_and_right(logic_assume(h)),arg(sets.In,logic_weaken(h,length),i,true),NULL);
 Theorem sm=fol_rewrite_reverse(logic_or_intro(im,eq_value(i,n),false),exact(set_law("successor-membership",n,i)));
 Theorem left=graph_cons_value(sn,body,i,sm),right=equal_chain(arg(require_graph_apply(state),logic_weaken(h,normal),i,false),graph_cons_value(n,body,i,im));
 Theorem old=fol_all_intro(q,logic_curry(equal_chain(left,logic_eq_symmetry(right))));
 Theorem self=logic_from_truth(g,proof_equation(eq_reflexive(n))),nm=fol_rewrite_reverse(logic_or_intro(self,set_in(n,n),true),exact(set_law("successor-membership",n,n)));
 Theorem last=equal_chain(arg(require_graph_apply(state),length,larger,true),graph_cons_value(sn,body,n,nm));
 Theorem result=use_truth(rule,bool_implications_conjoin(logic_from_truth(g,proof_equation(fun_graph_function(state,sn,body))),bool_implications_conjoin(domain,bool_implications_conjoin(old,last))));
 state=previous;return proof_equation(result);
}
Theorem list_graph_snoc(DefinitionState*s,Symbol n,Symbol body){
 (void)list_truth(s,"list-graph-shape",X,Y);(void)list_truth(s,"to-list-identity",X,Y);(void)list_truth(s,"list-snoc-characterization",X,Y);
 Symbol graph=require_function_graph(s),succ=require_successor(s),snoc=require_list_snoc(s),nat=require_natural(s);
 FolOperator ops[]={{graph,2,2},{succ,0,1},{snoc,0,2},{nat,0,1},{require_list_length(s),0,1},{require_graph_apply(s),0,2},{require_to_list(s),0,1}};FolFold folds[7];fol_operators_begin(folds,7,ops);
 Symbol formula=term(boolean.Impl,unary(nat,X),eq_value(term(graph,unary(succ,X),Y),term(snoc,term(graph,X,Y),ctx_let(X,Y))));
 Theorem t=lemma_require("lemma.lists.graph-snoc.v1",(ThmBody){boolean.True,formula,X,Y},graph_snoc_build,s);
 t=proof_equation(proof_template_instantiate(t,n,body));fol_operators_end(folds,7);return t;
}

typedef struct { DefinitionState *s; bool right; } ConcatIndexRequest;
static Theorem concat_index_build(void *data){
  ConcatIndexRequest *v=data;DefinitionState *previous=state;state=v->s;
  Symbol a=boolean.P0,b=boolean.P1,n=len(a),m=len(b),g=set_in(Y,v->right?m:n);
  Theorem nn=length_nat(a,g),nm=length_nat(b,g),member=logic_assume(g),result;
  if(v->right)result=logic_and_left(logic_and_left(sum_right(n,m,Y,nn,nm,member)));
  else result=sum_left(n,Y,sum_partition(n,m,nn,nm),member);
  Symbol index=v->right?add(n,Y):Y;
  Theorem size=under(g,eq_law("list-concat-length",a,b));
  result=fol_eq_rewrite_bounded(result,arg(sets.In,logic_eq_symmetry(size),index,true),NULL);
  state=previous;return proof_equation(result);
}
Theorem list_concat_index(DefinitionState *s,Symbol a,Symbol b,Symbol index,
                          Theorem member,bool right){
  ScratchMark mark=theory_scratch_mark();
  (void)list_truth(s,"list-length-natural",X,Y);
  (void)list_equation(s,"list-concat-length",X,Y);
  (void)require_arithmetic_theorem(s,arithmetic_challenge("natural-add-interval"));
  Symbol length=require_list_length(s),concat=require_list_concat(s),plus=require_integer_add(s);
  FolOperator ops[]={{length,0,1},{concat,0,2},{plus,0,2},{require_to_list(s),0,1}};
  FolFold scopes[4];fol_operators_begin(scopes,4,ops);
  Symbol left=boolean.P0,other=boolean.P1,n=unary(length,left),m=unary(length,other),
    at=right?term(plus,n,Y):Y,inside=set_in(at,unary(length,term(concat,left,other))),
    formula=term(boolean.Impl,set_in(Y,right?m:n),inside);
  ConcatIndexRequest context={s,right};
  Theorem law=lemma_require(right?"lemma.lists.concat-index-right.v1":"lemma.lists.concat-index-left.v1",
    (ThmBody){boolean.True,formula,X,Y},concat_index_build,&context);
  law=proof_equation(proof_template_instantiate(law,term(boolean.Pair,a,b),index));
  ThmBody premise=app(get_thm(law)->f,boolean.Impl);
  Theorem result=logic_apply(logic_from_truth(get_thm(member)->x,law),fol_align_conclusion(member,premise.x));
  fol_operators_end(scopes,4);return theory_scratch_return(mark,result);
}
