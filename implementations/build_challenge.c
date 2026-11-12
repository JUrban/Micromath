// gcc build_challenge.c -o build_challenge -Wall

#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <endian.h>

void error(const char *msg) {
  fprintf(stderr, msg);
  exit(1);
}

///////////////////////////////////
//
//     Theorems & nodes

#define MAX_THMS 1000
#define UNDEFINED_SYMBOL UINT64_MAX

typedef uint64_t Symbol;
typedef struct { Symbol out, f, x, y; } ThmBody;

typedef uint64_t Symbol;
ThmBody thms[MAX_THMS];
int num_thms = 0;
int last_symbol = 1;

Symbol opaque_symbol() { return ++last_symbol; }

void add_thm(Symbol out, Symbol f, Symbol x, Symbol y) {
  if (num_thms >= MAX_THMS) error("Theorem limit exhausted");
  thms[num_thms] = (ThmBody){out, f, x, y};
  num_thms++;
}

Symbol app(Symbol f, Symbol x, Symbol y) {
  if (f == UNDEFINED_SYMBOL || x == UNDEFINED_SYMBOL || y == UNDEFINED_SYMBOL)
    error("Using a symbol which has not been defined yet");
  if (x == 0 && y == 1) return f;
  for (int i = 0; i < num_thms; i++)
    if (thms[i].f == f && thms[i].x == x && thms[i].y == y) return thms[i].out;
  Symbol out = opaque_symbol();
  add_thm(out, f, x, y);
  return out;
}
Symbol app1(Symbol f, Symbol x) {
  if (x == 0) return f;
  return app(f, x, x);
}

// kernel constants
Symbol X = 0;
Symbol Y = 1;

// special forms of axioms

// axiom decomposes RHS, and discards the definition
void axiom(Symbol lhs, Symbol rhs) {
  int i;
  if (num_thms && last_symbol > 1 && rhs == last_symbol && lhs != rhs) {
    // check that rhs is a constant defined only in the last theorem
    for (i = 0; i < num_thms; i++) {
      if (thms[i].f == rhs || thms[i].x == rhs || thms[i].y == rhs) break;
      if (i < num_thms-1 && thms[i].out == rhs) break;
      if (i == num_thms-1 && thms[i].out != rhs) break;
    }
    if (i == num_thms) {
      thms[num_thms-1].out = lhs;
      last_symbol--;
      return;
    }
  }
  add_thm(lhs, rhs, X, Y);
}

// `c` depends only on the first argument
void ax_unary(Symbol c) { add_thm(c, c, X, X); }
void ax_unary_Y(Symbol c) { add_thm(c, c, Y, Y); }
// `c` doesn't depend on its arguments
void ax_constant(Symbol c) {
  ax_unary(c);
  ax_unary_Y(c);
}

//     Theorems & nodes
//
///////////////////////////////////
//
//     Symbol declarations

#define DECLARE_UNARY(NAME) Symbol c_##NAME = UNDEFINED_SYMBOL; Symbol NAME(Symbol x){ return app1(c_##NAME, x); }
#define DECLARE_BINARY(NAME) Symbol c_##NAME = UNDEFINED_SYMBOL; Symbol NAME(Symbol x, Symbol y){ return app(c_##NAME,x,y); }

// Boolean declarations
DECLARE_UNARY(not);
DECLARE_BINARY(and);
DECLARE_BINARY(pair);
Symbol X0 = UNDEFINED_SYMBOL; Symbol p0(Symbol x) { return app1(X0, x); }
Symbol X1 = UNDEFINED_SYMBOL; Symbol p1(Symbol x) { return app1(X1, x); }
Symbol False = UNDEFINED_SYMBOL;
Symbol True = UNDEFINED_SYMBOL;
DECLARE_BINARY(or);
DECLARE_BINARY(impl);

// Context declarations
Symbol ctxId = UNDEFINED_SYMBOL;
DECLARE_BINARY(ctxComp);
Symbol bvar0 = UNDEFINED_SYMBOL;
Symbol ctxTail = UNDEFINED_SYMBOL;
DECLARE_UNARY(ctxLift);
DECLARE_BINARY(let);

// ite & equality declarations
DECLARE_BINARY(ite);
DECLARE_UNARY(roundBool);
DECLARE_BINARY(eq);

// quantifier declarations
DECLARE_UNARY(choice);
DECLARE_UNARY(exists);
DECLARE_UNARY(all);
DECLARE_BINARY(existsAnd);
DECLARE_BINARY(allImpl);

// set theory declarations
DECLARE_BINARY(mem);
DECLARE_BINARY(upair);
DECLARE_BINARY(iunion);
DECLARE_UNARY(powerset);
DECLARE_BINARY(subset);
DECLARE_BINARY(disjoint);
DECLARE_UNARY(bigunion);
DECLARE_UNARY(isTransitiveSet);
DECLARE_UNARY(singleton);
DECLARE_BINARY(image);
DECLARE_BINARY(union2);
Symbol two = UNDEFINED_SYMBOL;
DECLARE_BINARY(cartProd);

// Universes declarations
DECLARE_UNARY(rawUniv);
DECLARE_UNARY(UBD0);
DECLARE_UNARY(UBD1);
DECLARE_UNARY(isUnivBase);

// Challenge declarations
DECLARE_UNARY(relation);
DECLARE_UNARY(function);
DECLARE_UNARY(inverse);
DECLARE_UNARY(injectiveFun);
DECLARE_UNARY(domain);
DECLARE_UNARY(funImage);
Symbol challenge = UNDEFINED_SYMBOL;

//     Symbol declarations
//
///////////////////////////////////
//
//     Building axioms

void build_bool_axioms() {
  c_not = opaque_symbol();
  c_and = opaque_symbol();
  c_pair = opaque_symbol();
  X0 = opaque_symbol();
  X1 = opaque_symbol();
  axiom(X, not(not(X)));
  ax_unary(X0);
  ax_unary(X1);
  axiom(X, p0(pair(X,Y)));
  axiom(Y, p1(pair(X,Y)));
  False = and(not(X), X);
  ax_unary_Y(False);
  True = not(False);
  c_or = not(and(not(X), not(Y)));
  c_impl = or(not(X), Y);
  axiom(and(X,Y), and(Y,X)); // and commutativity
  axiom(X, and(X,True)); // and true
  Symbol and_X0_X1 = and(X0, X1);
  Symbol assoc_lhs = and(and_X0_X1, Y);
  axiom(assoc_lhs, and(X0, and(X1, Y))); // and associativity
  Symbol distr_lhs = and(X0, or(X1, Y));
  axiom(distr_lhs, or(and_X0_X1, and(X0, Y))); // and / or distributivity
}

// Context propagation for unary & binary first-order functions
void ax_ctx_propagation_1(Symbol c) {
  Symbol lhs = ctxComp(app1(c, X), Y);
  axiom(lhs, app1(c, ctxComp(X, Y)));
}
void ax_ctx_propagation_2(Symbol c) {
  Symbol lhs = ctxComp(app(c, X0, X1), Y);
  axiom(lhs, app(c, ctxComp(X0, Y), ctxComp(X1, Y)));
}

void build_context_axioms() {
  ctxId = opaque_symbol();
  c_ctxComp = opaque_symbol();
  ax_constant(ctxId);
  axiom(X, ctxComp(ctxId, X)); // ctx monoid unit-right
  axiom(X, ctxComp(X, ctxId)); // ctx monoid unit-right
  Symbol lhs = ctxComp(ctxComp(X0, X1), Y);
  axiom(lhs, ctxComp(X0, ctxComp(X1, Y))); // ctx monoid associativity
  ax_ctx_propagation_1(c_not);
  ax_ctx_propagation_2(c_and);
  ax_ctx_propagation_2(c_pair);
  ax_ctx_propagation_1(X0);
  ax_ctx_propagation_1(X1);
  bvar0 = p0(ctxId);
  ctxTail = p1(ctxId);
  c_ctxLift = ctxComp(X, ctxTail);
  c_let = ctxComp(Y, pair(X, ctxId));
}

Symbol bvar(unsigned int idx) {
  Symbol res = bvar0;
  for (unsigned int i = 0; i < idx; i++)
    res = ctxLift(res);
  return res;
}

void ax_prop(Symbol t) { // given term is a proposition / predicate
  axiom(t, roundBool(t));
}

void build_ite_axioms() {
  c_ite = opaque_symbol();
  Symbol lhs; // to break C non-determinism
  // Laws for boolean operations
  axiom(X0, ite(True, X)); // ite-true law
  lhs = ite(not(X), Y);
  Symbol p1_Y = p1(Y);
  Symbol p0_Y = p0(Y);
  axiom(lhs, ite(X, pair(p1_Y, p0_Y))); // ite-not law
  lhs = ite(and(X0, X1), Y);
  axiom(lhs, ite(X0, pair(ite(X1, Y), p1_Y)));  // ite-and law

  c_roundBool = ite(X, pair(True, False));
  ax_ctx_propagation_2(c_ite);
  // ite congruence law: Y(ite(C, (A,B))) = ite(C, Y(A), Y(B))
  lhs = let(ite(X0, X1),Y);
  Symbol option_true = let(p0(X1), Y);
  Symbol option_false = let(p1(X1), Y);
  axiom(lhs, ite(X0, pair(option_true, option_false)));
}

void build_equality_axioms() {
  c_eq = opaque_symbol();
  axiom(True, eq(X, X));  // reflexivity / introduction
  axiom(Y, ite(eq(X,Y), pair(X,Y))); // equality elimination
  ax_prop(c_eq);
  ax_ctx_propagation_2(c_eq);
}

void build_quantifier_axioms() {
  c_choice = opaque_symbol();
  c_exists = roundBool(let(choice(X), X));
  c_all = not(exists(not(X)));
  c_existsAnd = exists(and(X, Y));
  c_allImpl = all(impl(X, Y));
  Symbol roundBool_let = roundBool(let(X,Y));
  axiom(True, impl(roundBool_let, exists(Y))); // exists introduction
  Symbol lhs = ctxComp(choice(X), Y);
  axiom(lhs, choice(ctxComp(X, pair(bvar0, ctxLift(Y))))); // higher-order context propagation
  axiom(choice(X), choice(roundBool(X)));  // only depends on the truth value
}

void build_set_theory_axioms() {
  c_mem = opaque_symbol();
  c_upair = opaque_symbol();
  c_iunion = opaque_symbol();
  c_powerset = opaque_symbol();
  ax_prop(c_mem);
  ax_ctx_propagation_2(c_mem);
  Symbol b0_in_X = mem(bvar0, ctxLift(X));
  Symbol b0_in_Y = mem(bvar0, ctxLift(Y));
  c_subset = allImpl(b0_in_X, b0_in_Y); // subset definition
  axiom(eq(X,Y), and(subset(X,Y), subset(Y,X))); // set extensionality
  Symbol Y_in_upair = mem(Y, upair(X0, X1));
  Symbol Y_eq_X0 = eq(Y, X0);
  Symbol Y_eq_X1 = eq(Y, X1);
  axiom(Y_in_upair, or(Y_eq_X0, Y_eq_X1)); // upair definition
  Symbol Y_in_iunion = mem(Y, iunion(X0, X1));
  Symbol b0_in_X0 = mem(bvar0, ctxLift(X0));
  Symbol Y_in_X1_b0 = mem(ctxLift(Y), X1);
  axiom(Y_in_iunion, existsAnd(b0_in_X0, Y_in_X1_b0)); // iunion definition
  ax_unary(c_powerset);
  axiom(subset(X,Y), mem(X, powerset(Y))); // powerset definition
  axiom(False, mem(X, False)); // emptyset (= false) definition
  c_singleton = upair(X,X);
  axiom(True, singleton(False)); // true = 1 = {0}, convenience
  c_disjoint = not(existsAnd(b0_in_X, b0_in_Y));
  Symbol X_neq_false = not(eq(X, False));
  axiom(True, impl(X_neq_false, existsAnd(b0_in_X, disjoint(bvar0, ctxLift(X))))); // regularity
  c_bigunion = iunion(X, bvar0);
  c_isTransitiveSet = subset(bigunion(X), X);
  // every set is a subset of a transitive set, provable with infinity
  Symbol X_subset_b0 = subset(ctxLift(X), bvar0);
  axiom(True, existsAnd(X_subset_b0, isTransitiveSet(bvar0)));
  c_image = iunion(X, singleton(Y));
  c_union2 = bigunion(upair(X,Y));
  two = upair(False, True);
  // ctxLift(Y) is already built, no risk for non-determinism
  c_cartProd = iunion(X, image(ctxLift(Y), pair(bvar(1), bvar(0))));
}

Symbol univBase(int n) {
  if (n > 0 && n % 2 == 0) return UBD0(univBase(n / 2));
  else if (n % 2 == 1) return UBD1(univBase(n / 2));
  return False;
}

void build_universe_axioms() {
  c_rawUniv = opaque_symbol();
  ax_unary(c_rawUniv);
  ax_ctx_propagation_1(c_rawUniv);
  c_UBD0 = cartProd(two, X);
  c_UBD1 = union2(UBD0(X), singleton(pair(two, False)));
  c_isUnivBase = mem(X, univBase(999999));

  axiom(True, isTransitiveSet(rawUniv(X)));
  Symbol X0_in_univ_Y = mem(X0, rawUniv(Y));
  Symbol X1_in_univ_Y = mem(X1, rawUniv(Y));
  Symbol X0_X1_in_univ_Y = and(X0_in_univ_Y, X1_in_univ_Y);
  // rawUniv(Y) already constructed, no non-determinism
  axiom(True, impl(X0_X1_in_univ_Y, mem(pair(X0,X1), rawUniv(Y))));  // pair
  axiom(True, impl(X0_X1_in_univ_Y, mem(upair(X0,X1), rawUniv(Y)))); // upair
  Symbol Y_in_univ_X = mem(Y, rawUniv(X));
  axiom(True, impl(Y_in_univ_X, mem(powerset(Y), rawUniv(X)))); // powerset
  // closed undex iunion
  Symbol b0_in_X0 = mem(bvar0, ctxLift(X0));
  Symbol iunion_assump = and(X0_in_univ_Y, allImpl(b0_in_X0, mem(X1, ctxLift(rawUniv(Y)))));
  axiom(True, impl(iunion_assump, mem(iunion(X0, X1), rawUniv(Y))));

  // univBase gives nonempty different unverses
  axiom(True, impl(isUnivBase(X), not(eq(rawUniv(X), False))));
  Symbol X_Y_base = and(isUnivBase(X), isUnivBase(Y));
  axiom(True, impl(and(X_Y_base, eq(rawUniv(X), rawUniv(Y))), eq(X,Y)));
}

// the cantor berstein theorem
void build_challenge() {
  Symbol b_in_X = mem(bvar0, ctxLift(X));
  Symbol b_0 = p0(bvar0);
  Symbol b_1 = p1(bvar0);
  c_relation = allImpl(b_in_X, eq(bvar0, pair(b_0, b_1)));
  Symbol b_0_in_X = mem(b_0, ctxLift(X));
  Symbol b_1_in_X = mem(b_1, ctxLift(X));
  Symbol b_parts_in_X = and(b_0_in_X, b_1_in_X);
  Symbol b_0_fst = p0(b_0);
  Symbol fst_eq = eq(b_0_fst, p0(b_1));
  Symbol b_0_snd = p1(b_0);
  Symbol snd_eq = eq(b_0_snd, p1(b_1));
  c_function = and(relation(X), allImpl(b_parts_in_X, impl(fst_eq, snd_eq)));
  c_inverse = image(X, pair(b_1, b_0));
  c_injectiveFun = and(function(X), function(inverse(X)));
  c_domain = image(X, b_0);
  c_funImage = image(X, b_1);
  Symbol assump = and(injectiveFun(X), injectiveFun(Y));
  Symbol assump2 = subset(domain(X), funImage(Y));
  assump2 = and(assump2, subset(domain(Y), funImage(X)));
  assump = and(assump, assump2);
  Symbol conclusion = injectiveFun(bvar0);
  Symbol domain_b = domain(bvar0);
  Symbol conclusion2 = eq(domain_b, ctxLift(domain(X)));
  Symbol funImage_b = funImage(bvar0);
  conclusion2 = and(conclusion2, eq(funImage_b, ctxLift(domain(Y))));
  challenge = impl(assump, existsAnd(conclusion, conclusion2));
}

//     Building axioms
//
///////////////////////////////////
//
//     Dumping to a file

void dump_symbol(Symbol s, FILE *f) {
  if (s == UNDEFINED_SYMBOL) s = 0;
  s = htole64(s);
  if (!fwrite(&s, sizeof(Symbol), 1, f)) error("Write failed");
}
void dump_thmi(int thmi, FILE *f) {
  uint64_t x = htole64((uint64_t)thmi);
  if (!fwrite(&x, sizeof(uint64_t), 1, f)) error("Write failed");
}

void dump_challenge(FILE *f) {
  const unsigned char header[] = {'M','i','M','A','T','H',0,4};
  if(!fwrite(header,1,sizeof(header), f)) error("Write failed");
  dump_symbol(last_symbol, f);
  dump_thmi(num_thms, f);
  for (int thmi = 0; thmi < num_thms; thmi++) {
    dump_symbol(thms[thmi].out, f);
    dump_symbol(thms[thmi].f, f);
    dump_symbol(thms[thmi].x, f);
    dump_symbol(thms[thmi].y, f);
  }
  dump_symbol(True, f);
  dump_symbol(False, f);
  dump_symbol(challenge, f);
  dump_thmi(0, f);
}

int main() {
  build_bool_axioms();
  build_context_axioms();
  build_ite_axioms();
  build_equality_axioms();
  build_quantifier_axioms();
  build_set_theory_axioms();
  build_universe_axioms();
  build_challenge();

  const char *challenge_fname = "challenge.umd";
  FILE *bin_stream = fopen(challenge_fname, "w");
  if (!bin_stream) error("Failed to open challenge file for writing");
  dump_challenge(bin_stream);
  if (fclose(bin_stream) == EOF)
    error("Failed to finish writing challenge file");
  printf("Saved to: %s\n", challenge_fname);
}
