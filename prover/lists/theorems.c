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
static Derivation derivation(const char *n) {
  if(!strcmp(n,"list-map-valid"))return map_valid;
  if(!strcmp(n,"list-map-length"))return map_length;
  if(!strcmp(n,"list-map-value"))return map_value;
  if(!strcmp(n,"list-map-singleton"))return map_singleton;
  if(!strcmp(n,"list-map-concat"))return map_concat;
  if(!strcmp(n,"list-map-cons"))return map_cons;
  if(!strcmp(n,"list-map-empty"))return map_empty;
  if(!strcmp(n,"list-cons-tail-value"))return cons_tail_value;
  if(!strcmp(n,"list-cons-equality"))return cons_equality;
  if(!strcmp(n,"list-concat-equality"))return concat_equality;
  if(!strcmp(n,"list-nonempty-decomposition"))return nonempty_decomposition;
  if(!strcmp(n,"list-tail-cons"))return tail_cons;
  if(!strcmp(n,"list-tail-empty"))return tail_empty;
  if(!strcmp(n,"list-tail-normalized"))return tail_normalized;
  if(!strcmp(n,"list-concat-image"))return concat_image;
  if(!strcmp(n,"finite-predicate-chain"))return finite_predicate_chain;
  if(!strcmp(n,"finite-sequence-constant"))return finite_sequence_constant;
  if(!strcmp(n,"list-index-induction"))return list_index_induction;
  if(!strcmp(n,"bounded-induction"))return bounded_induction;
  if(!strcmp(n,"list-finite"))return list_finite;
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
  const char *deps[12] = {0};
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
  if(!strcmp(name,"list-tail-cons")) {
    deps[0]="list-cons-length";deps[1]="list-cons-valid";deps[2]="to-list-identity";
    deps[3]="to-list-valid";deps[4]="list-concat-right-value";deps[5]="list-singleton-length";
    require_set_theory_theorem(state,set_theory_challenge("nat-successor-union"));
    require_arithmetic_theorem(state,arithmetic_challenge("to-nat-identity"));
    (void)fun_extensionality(X,Y);
  }
  if(!strcmp(name,"list-tail-empty"))deps[0]="list-length-empty";
  if(!strcmp(name,"list-tail-normalized")){deps[0]="list-length-normalized";deps[1]="to-list-idempotent";}

  if(!strcmp(name,"list-index-induction")){deps[0]="bounded-induction";deps[1]="list-length-natural";}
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
  FolFold map_fold;bool mapping=!strncmp(r->c->name,"list-map-",9);
  if(mapping){FolOperator op={require_list_map(state),2,2};fol_operators_begin(&map_fold,1,&op);}
  bool shortcut = !strncmp(r->c->name, "list-cons-", 10) ||
                  !strncmp(r->c->name, "list-snoc-", 10);
  FolFold shortcut_fold;
  if (shortcut)
    fol_unfold_begin(&shortcut_fold, !strncmp(r->c->name, "list-cons-", 10)
                                         ? require_list_cons(state)
                                         : require_list_snoc(state));
  FolFold cardinalFolds[2];bool cardinalInterface=!strcmp(r->c->name,"list-finite")||!strcmp(r->c->name,"list-image-finite")||!strcmp(r->c->name,"list-cardinality")||!strcmp(r->c->name,"list-image-cardinality")||!strncmp(r->c->name,"finite-list-",12);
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
