#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "axioms.h"
#include "axiom-declarations.h"

/* Mathematical declarations in cumulative fragment order. Construction and
 * admission bookkeeping live in axiom-declarations.c; no proving tools are
 * used here. Selecting a fragment determines which declarations are run,
 * independently of which programs link this file. */
/* Symbol and theorem numbering is part of the dump/prover interface. Never
 * put allocating calls in sibling arguments: C leaves their order unspecified.
 * Explicit statements below preserve the established dump allocation order.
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

/* Boolean algebra and pairing. */

/* Stable Boolean/pairing prefix, shared by SAT and the full foundation. */
void axioms_declare_bool(void) {
  axiom_declarations_begin();
  BoolAxioms *b = &boolean;
  b->Not = axiom_opaque();
  b->And = axiom_opaque();
  b->Pair = axiom_opaque();
  b->P0 = axiom_opaque();
  b->P1 = axiom_opaque();

  b->involution = axiom_assume(X, b->Not, b->Not, b->Not);
  b->p0_unary = axiom_assume(b->P0, b->P0, X, X);
  b->p1_unary = axiom_assume(b->P1, b->P1, X, X);

  b->pair1 = axiom_assume(X, b->P0, b->Pair, b->Pair);
  b->pair2 = axiom_assume(Y, b->P1, b->Pair, b->Pair);

  b->False = axiom_define(b->And, b->Not, X);
  b->false_constant = axiom_reserve(2);
  /* First slot is filled by a kernel derivation in setup.c. */
  axiom_assume_at(b->False, b->False, Y, Y, b->false_constant + 1);

  b->True = axiom_define_unary(b->Not, b->False);

  Symbol not_y = axiom_define_unary(b->Not, Y);
  Symbol both_not = axiom_define(b->And, b->Not, not_y);
  b->Or = axiom_define_unary(b->Not, both_not);
  b->Impl = axiom_define(b->Or, b->Not, Y);
  Symbol either = axiom_define(b->Or, X, Y);
  b->Xor = axiom_define(b->And, either, axiom_define_unary(b->Not, b->And));
  b->Iff = axiom_define_unary(b->Not, b->Xor);

  b->commutative = axiom_assume(b->And, b->And, Y, X);
  b->identity = axiom_assume(X, b->And, X, b->True);
  Symbol xy = axiom_define(b->And, b->P0, b->P1);
  Symbol yz = axiom_define(b->And, b->P1, Y);
  Symbol xy_z = axiom_define(b->And, xy, Y);
  b->associative = axiom_assume(xy_z, b->And, b->P0, yz);

  Symbol y_or_z = axiom_define(b->Or, b->P1, Y);
  Symbol x_and_y_or_z = axiom_define(b->And, b->P0, y_or_z);
  Symbol xz = axiom_define(b->And, b->P0, Y);
  b->distributive = axiom_assume(x_and_y_or_z, b->Or, xy, xz);
}

/* Bare contexts. */

/* Unary schema: f(X) * Y = f(X * Y).
 * Binary schema: X=pair(A,B), Y=Z; f(A,B)*Z = f(A*Z,B*Z). */
static void axiom_ctx_congruence(Symbol f, bool unary) {
  Symbol value, first, second;
  if (unary) {
    value = f; /* f(X,X) = f */
    first = second = context.Comp; /* X * Y */
  } else {
    value = axiom_define(f, boolean.P0, boolean.P1);
    first = axiom_define(context.Comp, boolean.P0, Y);
    second = axiom_define(context.Comp, boolean.P1, Y);
  }
  axiom_setup_require(ctx_congruence_count < sizeof(ctx_congruences) / sizeof(ctx_congruences[0]),
                 "context congruence capacity");
  Theorem law = axiom_assume(axiom_define(context.Comp, value, Y), f, first, second);
  ctx_congruences[ctx_congruence_count].function = f;
  ctx_congruences[ctx_congruence_count].law = law;
  ++ctx_congruence_count;
}

static void context_axioms_init(void) {
  context.Id = axiom_opaque();
  context.Comp = axiom_opaque();
  context.id_constant = axiom_reserve(2);
  axiom_assume_at(context.Id, context.Id, X, X, context.id_constant);
  axiom_assume_at(context.Id, context.Id, Y, Y, context.id_constant + 1);

  context.left_identity = axiom_assume(X, context.Comp, context.Id, X);
  context.right_identity = axiom_assume(X, context.Comp, X, context.Id);
  Symbol ab = axiom_define(context.Comp, boolean.P0, boolean.P1);
  Symbol bc = axiom_define(context.Comp, boolean.P1, Y);
  context.associative = axiom_assume(axiom_define(context.Comp, ab, Y), context.Comp, boolean.P0, bc);

  Symbol primitives[] = { boolean.Not, boolean.And, boolean.Pair, boolean.P0,
                          boolean.P1 };
  for (size_t i = 0; i < sizeof(primitives) / sizeof(primitives[0]); ++i)
    axiom_ctx_congruence(primitives[i], primitives[i] == boolean.Not ||
                         primitives[i] == boolean.P0 || primitives[i] == boolean.P1);

  context.Bvar0 = axiom_define_unary(boolean.P0, context.Id);
  context.Tail = axiom_define_unary(boolean.P1, context.Id);
  context.Lift = axiom_define(context.Comp, X, context.Tail);
  context.Keep = axiom_define(boolean.Pair, context.Bvar0, context.Lift);

  context.Let = axiom_define(context.Comp, Y, axiom_define(boolean.Pair, X, context.Id));
}

/* Equality, conditionals and rounding. */

static void ite_axioms_init(void) {
  conditional.Ite = axiom_opaque();
  Symbol p0y = axiom_define_unary(boolean.P0, Y);
  Symbol p1y = axiom_define_unary(boolean.P1, Y);

  /* Raw binary Ite selects projections of its payload. On an actual pair,
   * these are precisely I(true,a,b)=a and I(not(c),a,b)=I(c,b,a).
   * No pair(p0(z),p1(z))=z axiom is needed. */
  conditional.true_branch = axiom_assume(boolean.P0, conditional.Ite, boolean.True, X);
  Symbol swapped = axiom_define(boolean.Pair, p1y, p0y);
  conditional.swap = axiom_assume(axiom_define(conditional.Ite, boolean.Not, Y), conditional.Ite, X, swapped);

  /* X=pair(C,D), Y=pair(A,B): I(C and D,A,B)=I(C,I(D,A,B),B). */
  Symbol both = axiom_define(boolean.And, boolean.P0, boolean.P1);
  Symbol nested = axiom_define(conditional.Ite, boolean.P1, Y);
  Symbol branches = axiom_define(boolean.Pair, nested, p1y);
  Symbol conjunction = axiom_define(conditional.Ite, both, Y);
  conditional.and_condition = axiom_assume(conjunction, conditional.Ite, boolean.P0, branches);
  conditional.RoundBool = axiom_define(conditional.Ite, X,
                                  axiom_define(boolean.Pair, boolean.True, boolean.False));
}

static void context_ite_axiom_init(void) {
  /* X=pair(C,pair(A,B)), Y=body:
   * let(ite(C,A,B),body) = ite(C,let(A,body),let(B,body)). */
  Symbol a = axiom_define_unary(boolean.P0, boolean.P1);
  Symbol b = axiom_define_unary(boolean.P1, boolean.P1);
  Symbol selected = axiom_define(conditional.Ite, boolean.P0, boolean.P1);
  Symbol let_b = axiom_define(context.Let, b, Y);
  Symbol let_a = axiom_define(context.Let, a, Y);
  Symbol branches = axiom_define(boolean.Pair, let_a, let_b);
  context.let_ite = axiom_assume(axiom_define(context.Let, selected, Y), conditional.Ite,
                          boolean.P0, branches);
  /* Deliberately no ite propagation for ctxComp: composition changes the
   * environment at which its left operand (and any condition there) runs. */
}

static void equality_axioms_init(void) {
  EqualityAxioms *e = &equality_axioms;
  e->Eq = axiom_opaque();
  e->reflexive = axiom_assume(boolean.True, e->Eq, X, X);
  e->eliminate = axiom_assume(Y, conditional.Ite, e->Eq, boolean.Pair);
  e->proposition = axiom_assume(e->Eq, conditional.RoundBool, e->Eq, e->Eq);
}

/* Quantifiers and choice. */

static void quantifier_axioms_init(void) {
  QuantifierAxioms *q = &quantifiers;
  q->Choice = axiom_opaque();

  /* The witness equation is a definition, saving an opaque exists symbol
   * and its axiom: exists(F) = roundBool(let(choice(F),F)). */
  Symbol witness = axiom_define(context.Let, q->Choice, X);
  q->Exists = axiom_define_unary(conditional.RoundBool, witness);
  Symbol negated_exists = axiom_define_unary(q->Exists, boolean.Not);
  q->All = axiom_define_unary(boolean.Not, negated_exists);
  /* Binary forms bind both predicates in the same extended context.
   * These are compositions with And/Impl, not unary operations in X,Y. */
  q->ExistsAnd = axiom_define_unary(q->Exists, boolean.And);
  q->AllImpl = axiom_define_unary(q->All, boolean.Impl);

  /* X=witness, Y=predicate. The antecedent is explicitly rounded. */
  Symbol premise = axiom_define_unary(conditional.RoundBool, context.Let);
  q->introduction = axiom_assume(boolean.True, boolean.Impl, premise, axiom_define_unary(q->Exists, Y));

  /* Choice binds one context component. Rebase the free environment while
   * preserving the bound head: (choice X) ** Y = choice(X ** (bvar0,ctxLift Y)). */
  Symbol lifted = axiom_define_unary(context.Lift, Y);
  Symbol env = axiom_define(boolean.Pair, context.Bvar0, lifted);
  Symbol body = axiom_define(context.Comp, X, env);
  Symbol composed = axiom_define(context.Comp, q->Choice, Y);
  q->choice_context = axiom_assume(composed, q->Choice, body, body);
  /* Choice observes only the rounded truth values of its predicate. */
  q->choice_round = axiom_assume(q->Choice, q->Choice,
                               conditional.RoundBool, conditional.RoundBool);
}

/* Finitary sets. */

static void set_axioms_init(void) {
  SetAxioms *s = &sets;
  s->In = axiom_opaque();
  s->Upair = axiom_opaque();
  s->Iunion = axiom_opaque();
  s->Powerset = axiom_opaque();
  s->in_proposition = axiom_assume(s->In, conditional.RoundBool, s->In, s->In);
  axiom_ctx_congruence(s->In, false);

  /* Free sets are lifted across the bound element's context. */
  Symbol lift_x = axiom_define_unary(context.Lift, X);
  Symbol lift_y = axiom_define_unary(context.Lift, Y);
  Symbol in_x = axiom_define(s->In, context.Bvar0, lift_x);
  Symbol in_y = axiom_define(s->In, context.Bvar0, lift_y);
  s->Subset = axiom_define(quantifiers.AllImpl, in_x, in_y);
  s->extensionality = axiom_assume(axiom_define(boolean.And, s->Subset, axiom_define(s->Subset, Y, X)),
                            equality_axioms.Eq, X, Y);

  /* Constructors are characterized by membership and extensionality;
   * no context propagation is assumed for them. */
  /* X=pair(A,B), Y=element: membership in the unordered pair {A,B}. */
  Symbol equal_second = axiom_define(equality_axioms.Eq, Y, boolean.P1);
  Symbol equal_first = axiom_define(equality_axioms.Eq, Y, boolean.P0);
  Symbol pair_member = axiom_define(s->In, Y, axiom_define(s->Upair, boolean.P0, boolean.P1));
  s->upair_membership = axiom_assume(pair_member, boolean.Or, equal_first, equal_second);

  /* X=pair(I,F), Y=element. F is already a body in the extended context;
   * the element and I must be lifted, while the bound index is bvar0. */
  Symbol index_member = axiom_define(s->In, context.Bvar0, axiom_define_unary(context.Lift, boolean.P0));
  Symbol result_member = axiom_define(s->In, lift_y, boolean.P1);
  s->indexed_union = axiom_assume(axiom_define(s->In, Y, axiom_define(s->Iunion, boolean.P0, boolean.P1)),
                           quantifiers.ExistsAnd, index_member, result_member);

  s->powerset_unary = axiom_assume(s->Powerset, s->Powerset, X, X);
  s->powerset_membership = axiom_assume(s->Subset, s->In, X, axiom_define_unary(s->Powerset, Y));
  s->empty = axiom_assume(boolean.False, s->In, X, boolean.False);
  s->truth = axiom_assume(boolean.True, s->Upair, boolean.False, boolean.False);

  /* Every nonempty A contains b with no member in common with A:
   * True = (!eq(A,False) -> exists(b. in(b,A) && disjoint(b,A))). */
  s->Disjoint = axiom_define_unary(boolean.Not, axiom_define(quantifiers.ExistsAnd, in_x, in_y));
  Symbol nonempty = axiom_define_unary(boolean.Not, axiom_define(equality_axioms.Eq, X, boolean.False));
  Symbol minimal = axiom_define(s->Disjoint, context.Bvar0, lift_x);
  s->regularity = axiom_assume(boolean.True, boolean.Impl, nonempty,
                        axiom_define(quantifiers.ExistsAnd, in_x, minimal));

  /* Transitive containment also gives the least transitive cover by
   * separation inside any cover. Neither existence statement needs infinity. */
  s->Bigunion = axiom_define(s->Iunion, X, context.Bvar0);
  s->IsTransitiveSet = axiom_define(s->Subset, s->Bigunion, X);
  Symbol covers = axiom_define(s->Subset, lift_x, context.Bvar0);
  Symbol transitive = axiom_define_unary(s->IsTransitiveSet, context.Bvar0);
  s->transitive_cover = axiom_assume(boolean.True, quantifiers.ExistsAnd, covers, transitive);

  /* Auxiliary set operations, in the order used in Mathematics.md. */
  s->Singleton = axiom_define(s->Upair, X, X);
  Symbol selected = axiom_define(conditional.Ite, Y,
    axiom_define(boolean.Pair, axiom_define_unary(s->Singleton, context.Bvar0), boolean.False));
  s->Select = axiom_define(s->Iunion, X, selected);
  s->Image = axiom_define(s->Iunion, X, axiom_define_unary(s->Singleton, Y));
  s->Union2 = axiom_define_unary(s->Bigunion, s->Upair);
  s->Intersect2 = axiom_define(s->Select, X, in_y);

  s->Two = axiom_fresh_definition(s->Upair, boolean.False, boolean.True);
  /* In iunion's outer binder a, Y must be lifted. In image's inner binder b,
   * the first coordinate is the lifted outer bvar0, and the second is b. */
  Symbol coordinates = axiom_define(boolean.Pair,
    axiom_define_unary(context.Lift, context.Bvar0), context.Bvar0);
  Symbol inner = axiom_define(s->Image, axiom_define_unary(context.Lift, Y), coordinates);
  s->CartProd = axiom_fresh_definition(s->Iunion, X, inner);
}

/* Universes, with configurable strength. */

static Symbol app(Symbol f, Symbol x, Symbol y) { return axiom_define(f, x, y); }
static Symbol unary(Symbol f, Symbol x) { return axiom_define_unary(f, x); }
static Symbol in(Symbol x, Symbol y) { return app(sets.In, x, y); }
static Symbol both(Symbol x, Symbol y) { return app(boolean.And, x, y); }
static Theorem implies(Symbol premise, Symbol conclusion) {
  return axiom_assume(boolean.True, boolean.Impl, premise, conclusion);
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
  u->RawUniv = axiom_opaque();
  u->unary = axiom_assume(u->RawUniv, u->RawUniv, X, X);
  axiom_ctx_congruence(u->RawUniv, true);
  u->UBD0 = axiom_fresh_definition(sets.CartProd, sets.Two, X);
  Symbol marker = unary(sets.Singleton, app(boolean.Pair, sets.Two, boolean.False));
  u->UBD1 = axiom_fresh_definition(sets.Union2, u->UBD0, marker);

  if (!strcmp(spec, "V")) {
    u->IsUnivBase = axiom_fresh_definition(X, boolean.True, boolean.True);
  } else if (!strcmp(spec, "w")) {
    Symbol zero_universe = unary(u->RawUniv, boolean.False);
    Symbol in_zero_universe = in(X, zero_universe);
    Symbol is_zero = app(equality_axioms.Eq, X, boolean.False);
    u->IsUnivBase = axiom_fresh_definition(boolean.Or, is_zero, in_zero_universe);
  } else {
    u->BaseSet = finite_base(spec);
    u->IsUnivBase = axiom_fresh_definition(sets.In, X, u->BaseSet);
  }

  /* Three free values use X=pair(a,b), Y=base. Empty raw universes are
   * allowed outside the chosen base predicate. */
  Symbol universe = unary(u->RawUniv, Y);
  Symbol second_member = in(boolean.P1, universe);
  Symbol first_member = in(boolean.P0, universe);
  Symbol members = both(first_member, second_member);
  u->pair = implies(members, in(app(boolean.Pair, boolean.P0, boolean.P1), universe));
  u->upair = implies(members, in(app(sets.Upair, boolean.P0, boolean.P1), universe));

  /* Here X=base, Y=a. */
  Symbol member = in(Y, u->RawUniv);
  u->powerset = implies(member, in(unary(sets.Powerset, Y), u->RawUniv));
  u->transitive = axiom_assume(boolean.True, sets.IsTransitiveSet, u->RawUniv, u->RawUniv);

  /* X=pair(I,F), Y=base; p1(X) is already a body in the extended context.
   * I in U and all(b in I. F(b) in U) -> iunion(I,F) in U.
   * Lift I and U across b, but evaluate the supplied body F there. */
  Symbol index = in(context.Bvar0, unary(context.Lift, boolean.P0));
  Symbol range = in(boolean.P1, unary(context.Lift, universe));
  Symbol family = app(quantifiers.AllImpl, index, range);
  Symbol union_member = in(app(sets.Iunion, boolean.P0, boolean.P1), universe);
  Symbol family_in_universe = both(first_member, family);
  u->iunion = implies(family_in_universe, union_member);

  u->nonempty = implies(u->IsUnivBase,
    unary(boolean.Not, app(equality_axioms.Eq, u->RawUniv, boolean.False)));
  Symbol bases = both(u->IsUnivBase, unary(u->IsUnivBase, Y));
  Symbol equal_universes = app(equality_axioms.Eq, u->RawUniv, unary(u->RawUniv, Y));
  u->injective = implies(both(bases, equal_universes), equality_axioms.Eq);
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
  axiom_ctx_congruence(conditional.Ite, false);
  context_ite_axiom_init();
  equality_axioms_init();
  axiom_ctx_congruence(equality_axioms.Eq, false);
  if (fragment == AXIOMS_EQUALITY) return;
  quantifier_axioms_init();
  if (fragment == AXIOMS_QUANTIFIERS) return;
  set_axioms_init();
}

void axioms_declare(void) { axioms_declare_fragment(AXIOMS_FINITARY); }
