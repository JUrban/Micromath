#include "lists.h"
#include "arithmetic.h"
#include "functions.h"
#include "set-theory.h"
#include <string.h>
#define R(x) (&(DefinitionExpr){(x), NULL, NULL})
#define A(f, x, y) (&(DefinitionExpr){(f), (x), (y)})
#define U(f, x) A(f, x, NULL)
#define E(x) definition_expression(s, x)
#define B R(o.bvar)
#define L(x) U(o.lift, x)
#define AND(x, y) A(o.and, x, y)
#define EQ(x, y) A(o.eq, x, y)
#define IMP(x, y) A(o.impl, x, y)
#define IN(x, y) A(o.in, x, y)
#define PAIR(x, y) A(o.pair, x, y)
#define ITE(c, a, b) A(o.ite, c, PAIR(a, b))
#define V0 U(o.p0, R(X))
#define V1 U(o.p1, R(X))
#define ZERO R(o.zero)
#define ONE R(o.one)
typedef struct {
  Symbol and, eq, impl, in, pair, ite, p0, p1, zero, one, bvar, lift;
} Operations;
static Operations operations(DefinitionState *s) {
#define S(k) definition_symbol(s, k)
  return (Operations){S("bool.And"),  S("eq.Eq"),         S("bool.Impl"),
                      S("set.In"),    S("bool.Pair"),     S("ite.Ite"),
                      S("bool.P0"),   S("bool.P1"),       S("bool.False"),
                      S("bool.True"), S("context.Bvar0"), S("context.Lift")};
#undef S
}
#define GET(fn, name, arity, build)                                            \
  Symbol fn(DefinitionState *s) {                                              \
    static const DefinitionRecipe r = {                                        \
        "definition.lists." name ".v1", name, arity, 0, build, NULL};          \
    return definition_require(s, &r);                                          \
  }
static Symbol is_list(DefinitionState *s) {
  Operations o = operations(s);
  Symbol f = require_function(s), d = require_function_domain(s),
         n = require_natural(s);
  return E(AND(U(f, R(X)), U(n, U(d, R(X)))));
}
GET(require_is_list, "isList", 1, is_list)
static Symbol to_list(DefinitionState *s) {
  Operations o = operations(s);
  Symbol p = require_is_list(s);
  return E(ITE(U(p, R(X)), R(X), ZERO));
}
GET(require_to_list, "toList", 1, to_list)
static Symbol list_length(DefinitionState *s) {
  Symbol d = require_function_domain(s), t = require_to_list(s);
  return E(U(d, U(t, R(X))));
}
GET(require_list_length, "listLength", 1, list_length)
static Symbol list_singleton(DefinitionState *s) {
  Operations o = operations(s);
  Symbol single = definition_symbol(s, "set.Singleton");
  return E(U(single, PAIR(ZERO, R(X))));
}
GET(require_list_singleton, "list_singleton", 1, list_singleton)
static Symbol list_concat(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s), len = require_list_length(s),
         add = require_integer_add(s), sub = require_integer_sub(s),
         graph = require_function_graph(s), at = require_graph_apply(s);
  const DefinitionExpr *n = U(len, R(X)), *m = U(len, R(Y));
  return E(A(graph, A(add, n, m),
             ITE(IN(B, L(n)), A(at, L(U(t, R(X))), B),
                 A(at, L(U(t, R(Y))), A(sub, B, L(n))))));
}
GET(require_list_concat, "listConcat", 2, list_concat)
static Symbol list_cons(DefinitionState *s) {
  Symbol cat = require_list_concat(s), single = require_list_singleton(s);
  return E(A(cat, U(single, R(X)), R(Y)));
}
GET(require_list_cons, "listCons", 2, list_cons)
static Symbol list_snoc(DefinitionState *s) {
  Symbol cat = require_list_concat(s), single = require_list_singleton(s);
  return E(A(cat, R(X), U(single, R(Y))));
}
GET(require_list_snoc, "listSnoc", 2, list_snoc)
static Symbol empty(DefinitionState *s) {
  Operations o = operations(s);
  Symbol p = require_is_list(s);
  return E(U(p, ZERO));
}
static Symbol valid(DefinitionState *s) {
  Symbol p = require_is_list(s), t = require_to_list(s);
  return E(U(p, U(t, R(X))));
}
static Symbol identity(DefinitionState *s) {
  Operations o = operations(s);
  Symbol p = require_is_list(s), t = require_to_list(s);
  return E(IMP(U(p, R(X)), EQ(U(t, R(X)), R(X))));
}
static Symbol idempotent(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s);
  return E(EQ(U(t, U(t, R(X))), U(t, R(X))));
}
static Symbol length_natural(DefinitionState *s) {
  Symbol n = require_natural(s), len = require_list_length(s);
  return E(U(n, U(len, R(X))));
}
static Symbol length_normalized(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s), t = require_to_list(s);
  return E(EQ(U(len, U(t, R(X))), U(len, R(X))));
}
static Symbol length_empty(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s);
  return E(EQ(U(len, ZERO), ZERO));
}
static Symbol single_valid(DefinitionState *s) {
  Symbol p = require_is_list(s), single = require_list_singleton(s);
  return E(U(p, U(single, R(X))));
}
static Symbol single_length(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s), single = require_list_singleton(s);
  return E(EQ(U(len, U(single, R(X))), ONE));
}
static Symbol single_value(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), single = require_list_singleton(s);
  return E(EQ(A(at, U(single, R(X)), ZERO), R(X)));
}
static Symbol concat_valid(DefinitionState *s) {
  Symbol p = require_is_list(s), cat = require_list_concat(s);
  return E(U(p, R(cat)));
}
static Symbol concat_length(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s), cat = require_list_concat(s),
         add = require_integer_add(s);
  return E(EQ(U(len, R(cat)), A(add, U(len, R(X)), U(len, R(Y)))));
}
static Symbol concat_normalized(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s), cat = require_list_concat(s);
  return E(EQ(A(cat, U(t, R(X)), U(t, R(Y))), R(cat)));
}
static Symbol concat_value(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s), len = require_list_length(s),
         cat = require_list_concat(s), add = require_integer_add(s),
         sub = require_integer_sub(s), at = require_graph_apply(s);
  const DefinitionExpr *n = U(len, V0), *m = U(len, V1);
  return E(
      IMP(IN(R(Y), A(add, n, m)), EQ(A(at, A(cat, V0, V1), R(Y)),
                                     ITE(IN(R(Y), n), A(at, U(t, V0), R(Y)),
                                         A(at, U(t, V1), A(sub, R(Y), n))))));
}
static Symbol concat_left(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s), len = require_list_length(s),
         cat = require_list_concat(s), at = require_graph_apply(s);
  return E(IMP(IN(R(Y), U(len, V0)),
               EQ(A(at, A(cat, V0, V1), R(Y)), A(at, U(t, V0), R(Y)))));
}
static Symbol concat_right(DefinitionState *s) {
  Operations o = operations(s);
  Symbol t = require_to_list(s), len = require_list_length(s),
         cat = require_list_concat(s), at = require_graph_apply(s),
         add = require_integer_add(s);
  return E(IMP(IN(R(Y), U(len, V1)),
               EQ(A(at, A(cat, V0, V1), A(add, U(len, V0), R(Y))),
                  A(at, U(t, V1), R(Y)))));
}
static Symbol empty_left(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cat = require_list_concat(s), t = require_to_list(s);
  return E(EQ(A(cat, ZERO, R(X)), U(t, R(X))));
}
static Symbol empty_right(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cat = require_list_concat(s), t = require_to_list(s);
  return E(EQ(A(cat, R(X), ZERO), U(t, R(X))));
}
static Symbol assoc(DefinitionState *s) {
  Operations o = operations(s);
  Symbol cat = require_list_concat(s);
  return E(EQ(A(cat, A(cat, V0, V1), R(Y)), A(cat, V0, A(cat, V1, R(Y)))));
}
static Symbol cons_valid(DefinitionState *s) {
  Symbol p = require_is_list(s), c = require_list_cons(s);
  return E(U(p, R(c)));
}
static Symbol snoc_valid(DefinitionState *s) {
  Symbol p = require_is_list(s), c = require_list_snoc(s);
  return E(U(p, R(c)));
}
static Symbol cons_length(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s), c = require_list_cons(s),
         succ = require_natural_successor(s);
  return E(EQ(U(len, R(c)), U(succ, U(len, R(Y)))));
}
static Symbol snoc_length(DefinitionState *s) {
  Operations o = operations(s);
  Symbol len = require_list_length(s), c = require_list_snoc(s),
         succ = require_natural_successor(s);
  return E(EQ(U(len, R(c)), U(succ, U(len, R(X)))));
}
static Symbol cons_head(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), c = require_list_cons(s);
  return E(EQ(A(at, R(c), ZERO), R(X)));
}
static Symbol snoc_last(DefinitionState *s) {
  Operations o = operations(s);
  Symbol at = require_graph_apply(s), c = require_list_snoc(s),
         len = require_list_length(s);
  return E(EQ(A(at, R(c), U(len, R(X))), R(Y)));
}
#define CHALLENGE(name, desc, arity, body)                                     \
  {                                                                            \
    name, desc, { "challenge.lists." name ".v1", NULL, arity, 0, body, NULL }  \
  }
static const DefinitionChallenge challenges[] = {
    CHALLENGE("list-empty", "Zero is the empty list", 0, empty),
    CHALLENGE("to-list-valid", "Normalization always gives a list", 1, valid),
    CHALLENGE("to-list-identity", "Normalization fixes lists", 1, identity),
    CHALLENGE("to-list-idempotent", "List normalization is idempotent", 1,
              idempotent),
    CHALLENGE("list-length-natural", "List length is natural", 1,
              length_natural),
    CHALLENGE("list-length-normalized", "Normalization preserves length", 1,
              length_normalized),
    CHALLENGE("list-length-empty", "The empty list has length zero", 0,
              length_empty),
    CHALLENGE("list-singleton-valid", "A singleton list is a list", 1,
              single_valid),
    CHALLENGE("list-singleton-length", "A singleton list has length one", 1,
              single_length),
    CHALLENGE("list-singleton-value", "The singleton value is its input", 1,
              single_value),
    CHALLENGE("list-concat-valid", "Concatenation always returns a list", 2,
              concat_valid),
    CHALLENGE("list-concat-length", "Concatenation adds lengths", 2,
              concat_length),
    CHALLENGE("list-concat-normalized",
              "Concatenation ignores normalization of its inputs", 2,
              concat_normalized),
    CHALLENGE("list-concat-value",
              "Evaluation of concatenation at a valid index; X=(a,b)", 2,
              concat_value),
    CHALLENGE("list-concat-left-value", "Evaluation in the first list; X=(a,b)",
              2, concat_left),
    CHALLENGE("list-concat-right-value",
              "Evaluation in the translated second list; X=(a,b)", 2,
              concat_right),
    CHALLENGE("list-concat-empty-left",
              "Empty is a left identity up to normalization", 1, empty_left),
    CHALLENGE("list-concat-empty-right",
              "Empty is a right identity up to normalization", 1, empty_right),
    CHALLENGE("list-concat-assoc", "Concatenation is associative; X=(a,b)", 2,
              assoc),
    CHALLENGE("list-cons-valid", "Cons returns a list", 2, cons_valid),
    CHALLENGE("list-snoc-valid", "Snoc returns a list", 2, snoc_valid),
    CHALLENGE("list-cons-length", "Cons increments length", 2, cons_length),
    CHALLENGE("list-snoc-length", "Snoc increments length", 2, snoc_length),
    CHALLENGE("list-cons-head", "Cons places its input at zero", 2, cons_head),
    CHALLENGE("list-snoc-last", "Snoc places its input after the old list", 2,
              snoc_last)};
const DefinitionChallenge *list_challenges(size_t *n) {
  *n = sizeof(challenges) / sizeof(*challenges);
  return challenges;
}
const DefinitionChallenge *list_challenge(const char *name) {
  for (size_t i = 0; i < sizeof(challenges) / sizeof(*challenges); ++i)
    if (!strcmp(name, challenges[i].name))
      return challenges + i;
  return NULL;
}
