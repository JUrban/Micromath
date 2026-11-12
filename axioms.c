#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "axioms.h"
#include "axiom-declarations.h"

/* Mathematical declarations in cumulative fragment order. Construction and
 * admission bookkeeping live in axiom-declarations.c; no proving tools are
 * used here. Selecting a fragment determines which declarations are run,
 * independently of which programs link this file. */
/* Keep standalone construction deterministic. Never
 * put allocating calls in sibling arguments: C leaves their order unspecified.
 * Complete each left-hand side before constructing its right-hand side.
 * Within either side, construct subterms left to right, as in the Python demo.
 * A nested chain with only one allocating argument is sequenced inside-out. */
BoolAxioms boolean;
IteAxioms conditional;
EqualityAxioms equality_axioms;
ContextAxioms context;
QuantifierAxioms quantifiers;
SetAxioms sets;
UniverseAxioms universes;
static struct { Symbol function; Theorem law; } ctx_congruences[9];
static size_t ctx_congruence_count;

Theorem axioms_ctx_congruence(Symbol function) {
  for (size_t i = 0; i < ctx_congruence_count; ++i)
    if (ctx_congruences[i].function == function) return ctx_congruences[i].law;
  return 0;
}

static Symbol named_unary(const char *key, Symbol f, Symbol x) {
  return axiom_named_definition(key,f,x,x,false);
}

/* Boolean algebra and pairing. */

/* Stable Boolean/pairing prefix, shared by SAT and the full foundation. */
void axioms_declare_bool(void) {
  axiom_declarations_begin();
  ctx_congruence_count=0;
  BoolAxioms *b = &boolean;
  b->Not = axiom_named_opaque("bool.Not");
  b->And = axiom_named_opaque("bool.And");
  b->Pair = axiom_named_opaque("bool.Pair");
  b->P0 = axiom_named_opaque("bool.P0");
  b->P1 = axiom_named_opaque("bool.P1");

  b->involution = axiom_named_assume("axiom.bool.involution", X, b->Not, b->Not, b->Not);
  b->p0_unary = axiom_named_assume("axiom.bool.p0_unary", b->P0, b->P0, X, X);
  b->p1_unary = axiom_named_assume("axiom.bool.p1_unary", b->P1, b->P1, X, X);

  b->pair1 = axiom_named_assume("axiom.bool.pair1", X, b->P0, b->Pair, b->Pair);
  b->pair2 = axiom_named_assume("axiom.bool.pair2", Y, b->P1, b->Pair, b->Pair);

  b->False = axiom_named_definition("bool.False", b->And, b->Not, X, false);
  b->false_constant = 0; /* Derived by the prover, not reserved in the axioms. */
  b->false_no_x = axiom_named_assume("axiom.bool.false_no_x", b->False, b->False, Y, Y);

  b->True = named_unary("bool.True", b->Not, b->False);

  Symbol not_y = axiom_define_unary(b->Not, Y);
  Symbol both_not = axiom_define(b->And, b->Not, not_y);
  b->Or = named_unary("bool.Or", b->Not, both_not);
  b->Impl = axiom_named_definition("bool.Impl", b->Or, b->Not, Y, false);

  b->commutative = axiom_named_assume("axiom.bool.commutative", b->And, b->And, Y, X);
  b->identity = axiom_named_assume("axiom.bool.identity", X, b->And, X, b->True);
  Symbol xy = axiom_define(b->And, b->P0, b->P1);
  Symbol xy_z = axiom_define(b->And, xy, Y);
  b->associative = axiom_named_assume("axiom.bool.associative", xy_z, b->And, b->P0,
                                   axiom_define(b->And, b->P1, Y));

  Symbol y_or_z = axiom_define(b->Or, b->P1, Y);
  Symbol x_and_y_or_z = axiom_define(b->And, b->P0, y_or_z);
  Symbol xz = axiom_define(b->And, b->P0, Y);
  b->distributive = axiom_named_assume("axiom.bool.distributive", x_and_y_or_z, b->Or, xy, xz);
}

/* Bare contexts. */

/* Unary schema: f(X) * Y = f(X * Y).
 * Binary schema: X=pair(A,B), Y=Z; f(A,B)*Z = f(A*Z,B*Z). */
static void axiom_ctx_congruence(const char *key, Symbol f, bool unary) {
  Symbol value, first, second, composed;
  if (unary) {
    value = f; /* f(X,X) = f */
    composed = axiom_define(context.Comp, value, Y);
    first = second = context.Comp; /* X * Y */
  } else {
    value = axiom_define(f, boolean.P0, boolean.P1);
    composed = axiom_define(context.Comp, value, Y);
    first = axiom_define(context.Comp, boolean.P0, Y);
    second = axiom_define(context.Comp, boolean.P1, Y);
  }
  axiom_setup_require(ctx_congruence_count < sizeof(ctx_congruences) / sizeof(ctx_congruences[0]),
                 "context congruence capacity");
  Theorem law = axiom_named_assume(key, composed, f, first, second);
  ctx_congruences[ctx_congruence_count].function = f;
  ctx_congruences[ctx_congruence_count].law = law;
  ++ctx_congruence_count;
}

static void context_axioms_init(void) {
  context.Id = axiom_named_opaque("context.Id");
  context.Comp = axiom_named_opaque("context.Comp");
  context.id_constant = axiom_reserve(2);
  context.id_no_y = axiom_named_assume_at("axiom.context.id_no_y", context.Id, context.Id, X, X, context.id_constant);
  context.id_no_x = axiom_named_assume_at("axiom.context.id_no_x", context.Id, context.Id, Y, Y, context.id_constant + 1);

  context.left_identity = axiom_named_assume("axiom.context.left_identity", X, context.Comp, context.Id, X);
  context.right_identity = axiom_named_assume("axiom.context.right_identity", X, context.Comp, X, context.Id);
  Symbol ab_c = axiom_define(context.Comp, axiom_define(context.Comp, boolean.P0, boolean.P1), Y);
  context.associative = axiom_named_assume("axiom.context.associative", ab_c, context.Comp, boolean.P0,
                                        axiom_define(context.Comp, boolean.P1, Y));

  Symbol primitives[] = { boolean.Not, boolean.And, boolean.Pair, boolean.P0,
                          boolean.P1 };
  const char *keys[]={"axiom.context.not", "axiom.context.and", "axiom.context.pair", "axiom.context.p0", "axiom.context.p1"};
  for (size_t i = 0; i < sizeof(primitives) / sizeof(primitives[0]); ++i)
    axiom_ctx_congruence(keys[i], primitives[i], primitives[i] == boolean.Not ||
                         primitives[i] == boolean.P0 || primitives[i] == boolean.P1);

  context.Bvar0 = named_unary("context.Bvar0", boolean.P0, context.Id);
  context.Tail = named_unary("context.Tail", boolean.P1, context.Id);
  context.Lift = axiom_named_definition("context.Lift", context.Comp, X, context.Tail, false);

  context.Let = axiom_named_definition("context.Let", context.Comp, Y, axiom_define(boolean.Pair, X, context.Id), false);
}

/* Equality, conditionals and rounding. */

static void ite_axioms_init(void) {
  conditional.Ite = axiom_named_opaque("ite.Ite");

  /* Raw binary Ite selects projections of its payload. On an actual pair,
   * these are precisely I(true,a,b)=a and I(not(c),a,b)=I(c,b,a).
   * No pair(p0(z),p1(z))=z axiom is needed. */
  conditional.true_branch = axiom_named_assume("axiom.ite.true_branch", boolean.P0, conditional.Ite, boolean.True, X);
  Symbol negated = axiom_define(conditional.Ite, boolean.Not, Y);
  Symbol p1y = axiom_define_unary(boolean.P1, Y);
  Symbol swapped = axiom_define(boolean.Pair, p1y, axiom_define_unary(boolean.P0, Y));
  conditional.swap = axiom_named_assume("axiom.ite.swap", negated, conditional.Ite, X, swapped);

  /* X=pair(C,D), Y=pair(A,B): I(C and D,A,B)=I(C,I(D,A,B),B). */
  Symbol both = axiom_define(boolean.And, boolean.P0, boolean.P1);
  Symbol conjunction = axiom_define(conditional.Ite, both, Y);
  Symbol branches = axiom_define(boolean.Pair, axiom_define(conditional.Ite, boolean.P1, Y), p1y);
  conditional.and_condition = axiom_named_assume("axiom.ite.and_condition", conjunction, conditional.Ite, boolean.P0, branches);
  conditional.RoundBool = axiom_named_definition("ite.RoundBool", conditional.Ite, X,
                                  axiom_define(boolean.Pair, boolean.True, boolean.False), false);
}

static void context_ite_axiom_init(void) {
  /* X=pair(C,pair(A,B)), Y=body:
   * let(ite(C,A,B),body) = ite(C,let(A,body),let(B,body)). */
  Symbol selected = axiom_define(context.Let,
    axiom_define(conditional.Ite, boolean.P0, boolean.P1), Y);
  Symbol let_a = axiom_define(context.Let, axiom_define_unary(boolean.P0, boolean.P1), Y);
  Symbol let_b = axiom_define(context.Let, axiom_define_unary(boolean.P1, boolean.P1), Y);
  context.let_ite = axiom_named_assume("axiom.context.let_ite", selected, conditional.Ite,
                          boolean.P0, axiom_define(boolean.Pair, let_a, let_b));
  /* Deliberately no ite propagation for ctxComp: composition changes the
   * environment at which its left operand (and any condition there) runs. */
}

static void equality_axioms_init(void) {
  EqualityAxioms *e = &equality_axioms;
  e->Eq = axiom_named_opaque("eq.Eq");
  e->reflexive = axiom_named_assume("axiom.eq.reflexive", boolean.True, e->Eq, X, X);
  e->eliminate = axiom_named_assume("axiom.eq.eliminate", Y, conditional.Ite, e->Eq, boolean.Pair);
  e->proposition = axiom_named_assume("axiom.eq.proposition", e->Eq, conditional.RoundBool, e->Eq, e->Eq);
}

/* Quantifiers and choice. */

static void quantifier_axioms_init(void) {
  QuantifierAxioms *q = &quantifiers;
  q->Choice = axiom_named_opaque("quant.Choice");

  /* The witness equation is a definition, saving an opaque exists symbol
   * and its axiom: exists(F) = roundBool(let(choice(F),F)). */
  Symbol witness = axiom_define(context.Let, q->Choice, X);
  q->Exists = named_unary("quant.Exists", conditional.RoundBool, witness);
  Symbol negated_exists = axiom_define_unary(q->Exists, boolean.Not);
  q->All = named_unary("quant.All", boolean.Not, negated_exists);
  /* Binary forms bind both predicates in the same extended context.
   * These are compositions with And/Impl, not unary operations in X,Y. */
  q->ExistsAnd = named_unary("quant.ExistsAnd", q->Exists, boolean.And);
  q->AllImpl = named_unary("quant.AllImpl", q->All, boolean.Impl);

  /* X=witness, Y=predicate. The antecedent is explicitly rounded. */
  Symbol premise = axiom_define_unary(conditional.RoundBool, context.Let);
  q->introduction = axiom_named_assume("axiom.quant.introduction", boolean.True, boolean.Impl, premise, axiom_define_unary(q->Exists, Y));

  /* Choice binds one context component. Rebase the free environment while
   * preserving the bound head: (choice X) ** Y = choice(X ** (bvar0,ctxLift Y)). */
  Symbol composed = axiom_define(context.Comp, q->Choice, Y);
  Symbol lifted = axiom_define_unary(context.Lift, Y);
  Symbol env = axiom_define(boolean.Pair, context.Bvar0, lifted);
  Symbol body = axiom_define(context.Comp, X, env);
  q->choice_context = axiom_named_assume("axiom.quant.choice_context", composed, q->Choice, body, body);
  /* Choice observes only the rounded truth values of its predicate. */
  q->choice_round = axiom_named_assume("axiom.quant.choice_round", q->Choice, q->Choice,
                               conditional.RoundBool, conditional.RoundBool);
}

/* Finitary sets. */

static void set_axioms_init(void) {
  SetAxioms *s = &sets;
  s->In = axiom_named_opaque("set.In");
  s->Upair = axiom_named_opaque("set.Upair");
  s->Iunion = axiom_named_opaque("set.Iunion");
  s->Powerset = axiom_named_opaque("set.Powerset");
  s->in_proposition = axiom_named_assume("axiom.set.in_proposition", s->In, conditional.RoundBool, s->In, s->In);
  axiom_ctx_congruence("axiom.context.in", s->In, false);

  /* Free sets are lifted across the bound element's context. */
  /* Lift ignores Y; reconstruction derives and registers that equality. */
  Symbol lift_x = context.Lift;
  Symbol lift_y = axiom_define_unary(context.Lift, Y);
  Symbol in_x = axiom_define(s->In, context.Bvar0, lift_x);
  Symbol in_y = axiom_define(s->In, context.Bvar0, lift_y);
  s->Subset = axiom_named_definition("set.Subset", quantifiers.AllImpl, in_x, in_y, false);
  s->extensionality = axiom_named_assume("axiom.set.extensionality", equality_axioms.Eq,
                            boolean.And, s->Subset, axiom_define(s->Subset, Y, X));

  /* Constructors are characterized by membership and extensionality;
   * no context propagation is assumed for them. */
  /* X=pair(A,B), Y=element: membership in the unordered pair {A,B}. */
  Symbol pair_member = axiom_define(s->In, Y, axiom_define(s->Upair, boolean.P0, boolean.P1));
  Symbol equal_first = axiom_define(equality_axioms.Eq, Y, boolean.P0);
  Symbol equal_second = axiom_define(equality_axioms.Eq, Y, boolean.P1);
  s->upair_membership = axiom_named_assume("axiom.set.upair_membership", pair_member, boolean.Or, equal_first, equal_second);

  /* X=pair(I,F), Y=element. F is already a body in the extended context;
   * the element and I must be lifted, while the bound index is bvar0. */
  Symbol union_member = axiom_define(s->In, Y, axiom_define(s->Iunion, boolean.P0, boolean.P1));
  Symbol index_member = axiom_define(s->In, context.Bvar0, axiom_define_unary(context.Lift, boolean.P0));
  Symbol result_member = axiom_define(s->In, lift_y, boolean.P1);
  s->indexed_union = axiom_named_assume("axiom.set.indexed_union", union_member,
                           quantifiers.ExistsAnd, index_member, result_member);

  s->powerset_unary = axiom_named_assume("axiom.set.powerset_unary", s->Powerset, s->Powerset, X, X);
  s->powerset_membership = axiom_named_assume("axiom.set.powerset_membership", s->Subset, s->In, X, axiom_define_unary(s->Powerset, Y));
  s->empty = axiom_named_assume("axiom.set.empty", boolean.False, s->In, X, boolean.False);
  s->Singleton = axiom_named_definition("set.Singleton", s->Upair, X, X, false);
  s->truth = axiom_named_assume("axiom.set.truth", boolean.True, s->Singleton, boolean.False, boolean.False);

  /* Every nonempty A contains b with no member in common with A:
   * True = (!eq(A,False) -> exists(b. in(b,A) && disjoint(b,A))). */
  s->Disjoint = named_unary("set.Disjoint", boolean.Not, axiom_define(quantifiers.ExistsAnd, in_x, in_y));
  Symbol nonempty = axiom_define_unary(boolean.Not, axiom_define(equality_axioms.Eq, X, boolean.False));
  Symbol minimal = axiom_define(s->Disjoint, context.Bvar0, lift_x);
  s->regularity = axiom_named_assume("axiom.set.regularity", boolean.True, boolean.Impl, nonempty,
                        axiom_define(quantifiers.ExistsAnd, in_x, minimal));

  /* Transitive containment also gives the least transitive cover by
   * separation inside any cover. Neither existence statement needs infinity. */
  s->Bigunion = axiom_named_definition("set.Bigunion", s->Iunion, X, context.Bvar0, false);
  s->IsTransitiveSet = axiom_named_definition("set.IsTransitiveSet", s->Subset, s->Bigunion, X, false);
  Symbol covers = axiom_define(s->Subset, lift_x, context.Bvar0);
  Symbol transitive = axiom_define_unary(s->IsTransitiveSet, context.Bvar0);
  s->transitive_cover = axiom_named_assume("axiom.set.transitive_cover", boolean.True, quantifiers.ExistsAnd, covers, transitive);

  /* Auxiliary set operations, in the order used in Mathematics.md. */
  s->Image = axiom_named_definition("set.Image", s->Iunion, X, axiom_define_unary(s->Singleton, Y), false);
  s->Union2 = named_unary("set.Union2", s->Bigunion, s->Upair);

  s->Two = axiom_named_definition("set.Two", s->Upair, boolean.False, boolean.True, true);
  /* In iunion's outer binder a, Y must be lifted. In image's inner binder b,
   * the first coordinate is the lifted outer bvar0, and the second is b. */
  Symbol coordinates = axiom_define(boolean.Pair,
    axiom_define_unary(context.Lift, context.Bvar0), context.Bvar0);
  Symbol inner = axiom_define(s->Image, axiom_define_unary(context.Lift, Y), coordinates);
  s->CartProd = axiom_named_definition("set.CartProd", s->Iunion, X, inner, true);
}

/* Universes, with configurable strength. */

static Symbol app(Symbol f, Symbol x, Symbol y) { return axiom_define(f, x, y); }
static Symbol unary(Symbol f, Symbol x) { return axiom_define_unary(f, x); }
static Symbol in(Symbol x, Symbol y) { return app(sets.In, x, y); }
static Symbol both(Symbol x, Symbol y) { return app(boolean.And, x, y); }
static Theorem implies(const char *key, Symbol premise, Symbol conclusion) {
  return axiom_named_assume(key, boolean.True, boolean.Impl, premise, conclusion);
}

bool universe_spec_valid(const char *spec) {
  if (!spec || !*spec) return false;
  if (!strcmp(spec, "w") || !strcmp(spec, "V")) return true;
  for (const char *p = spec; *p; ++p) if (*p < '0' || *p > '9') return false;
  return true;
}

/* Decimal long division avoids a machine-integer bound on the axiom strength.
 * The output needs one application node per binary digit, not per universe. */
static Symbol finite_base(const char *spec) {
  while (*spec == '0') ++spec;
  if (!*spec) return boolean.False;
  size_t length = strlen(spec);
  axiom_setup_require(length <= (SIZE_MAX - 1) / 4, "universe numeral length");
  char *decimal = malloc(length + 1), *bits = malloc(4 * length);
  axiom_setup_require(decimal && bits, "universe numeral allocation");
  memcpy(decimal, spec, length + 1);
  size_t start = 0, count = 0;
  while (start < length) {
    unsigned carry = 0;
    for (size_t i = start; i < length; ++i) {
      unsigned digit = carry * 10 + (unsigned)(decimal[i] - '0');
      decimal[i] = (char)('0' + digit / 2);
      carry = digit % 2;
    }
    bits[count++] = (char)carry;
    while (start < length && decimal[start] == '0') ++start;
  }
  Symbol result = boolean.False;
  while (count) result = unary(bits[--count] ? universes.UBD1 : universes.UBD0, result);
  free(decimal); free(bits);
  return result;
}

void axioms_declare_universes(const char *spec) {
  axiom_setup_require(universe_spec_valid(spec), "universe count must be nonnegative decimal, w, or V");
  axiom_setup_require(sets.Iunion && !universes.RawUniv, "universes follow the full foundation exactly once");
  UniverseAxioms *u = &universes;
  u->RawUniv = axiom_named_opaque("universe.RawUniv");
  u->unary = axiom_named_assume("axiom.universe.unary", u->RawUniv, u->RawUniv, X, X);
  axiom_ctx_congruence("axiom.context.rawUniv", u->RawUniv, true);
  u->UBD0 = axiom_named_definition("universe.UBD0", sets.CartProd, sets.Two, X, true);
  Symbol marker = unary(sets.Singleton, app(boolean.Pair, sets.Two, boolean.False));
  u->UBD1 = axiom_named_definition("universe.UBD1", sets.Union2, u->UBD0, marker, true);

  if (!strcmp(spec, "V")) {
    u->IsUnivBase = axiom_named_definition("universe.IsUnivBase", X, boolean.True, boolean.True, true);
  } else if (!strcmp(spec, "w")) {
    Symbol zero_universe = unary(u->RawUniv, boolean.False);
    Symbol in_zero_universe = in(X, zero_universe);
    Symbol is_zero = app(equality_axioms.Eq, X, boolean.False);
    u->IsUnivBase = axiom_named_definition("universe.IsUnivBase", boolean.Or, is_zero, in_zero_universe, true);
  } else {
    u->BaseSet = finite_base(spec);
    u->IsUnivBase = axiom_named_definition("universe.IsUnivBase", sets.In, X, u->BaseSet, true);
  }

  u->transitive = axiom_named_assume("axiom.universe.transitive", boolean.True, sets.IsTransitiveSet, u->RawUniv, u->RawUniv);

  /* Three free values use X=pair(a,b), Y=base. Empty raw universes are
   * allowed outside the chosen base predicate. */
  Symbol universe = unary(u->RawUniv, Y);
  Symbol first_member = in(boolean.P0, universe);
  Symbol second_member = in(boolean.P1, universe);
  Symbol members = both(first_member, second_member);
  u->pair = implies("axiom.universe.pair", members, in(app(boolean.Pair, boolean.P0, boolean.P1), universe));
  u->upair = implies("axiom.universe.upair", members, in(app(sets.Upair, boolean.P0, boolean.P1), universe));

  /* Here X=base, Y=a. */
  Symbol member = in(Y, u->RawUniv);
  u->powerset = implies("axiom.universe.powerset", member, in(unary(sets.Powerset, Y), u->RawUniv));

  /* X=pair(I,F), Y=base; p1(X) is already a body in the extended context.
   * I in U and all(b in I. F(b) in U) -> iunion(I,F) in U.
   * Lift I and U across b, but evaluate the supplied body F there. */
  Symbol index = in(context.Bvar0, unary(context.Lift, boolean.P0));
  Symbol range = in(boolean.P1, unary(context.Lift, universe));
  Symbol family = app(quantifiers.AllImpl, index, range);
  Symbol family_in_universe = both(first_member, family);
  Symbol union_member = in(app(sets.Iunion, boolean.P0, boolean.P1), universe);
  u->iunion = implies("axiom.universe.iunion", family_in_universe, union_member);

  u->nonempty = implies("axiom.universe.nonempty", u->IsUnivBase,
    unary(boolean.Not, app(equality_axioms.Eq, u->RawUniv, boolean.False)));
  Symbol bases = both(u->IsUnivBase, unary(u->IsUnivBase, Y));
  Symbol equal_universes = app(equality_axioms.Eq, u->RawUniv, unary(u->RawUniv, Y));
  u->injective = implies("axiom.universe.injective", both(bases, equal_universes), equality_axioms.Eq);
}

/* Fragment selection. */

void axioms_declare_fragment(AxiomFragment fragment) {
  axiom_setup_require(fragment >= AXIOMS_BOOL && fragment <= AXIOMS_FINITARY,
                      "core axiom fragment");
  axioms_declare_bool();
  if (fragment == AXIOMS_BOOL) return;
  context_axioms_init();
  if (fragment == AXIOMS_CONTEXT) return;
  ite_axioms_init();
  axiom_ctx_congruence("axiom.context.ite", conditional.Ite, false);
  context_ite_axiom_init();
  equality_axioms_init();
  axiom_ctx_congruence("axiom.context.eq", equality_axioms.Eq, false);
  if (fragment == AXIOMS_EQUALITY) return;
  quantifier_axioms_init();
  if (fragment == AXIOMS_QUANTIFIERS) return;
  set_axioms_init();
}

void axioms_declare(void) { axioms_declare_fragment(AXIOMS_FINITARY); }
