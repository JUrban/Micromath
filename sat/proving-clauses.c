#include "proving-clauses.h"
#include "prover/logic/bool.h"
#include "prover/core/recipes.h"

static Theorem associative(Symbol a, Symbol b, Symbol c) {
  return proof_equation(proof_instantiate3(boolean.associative, a, b, c));
}

/* (a & b) & b = a & b, and (a & b) & a = a & b. */
static Theorem absorb(Symbol a, Symbol b, bool right) {
  ScratchMark mark = theory_scratch_mark();
  Theorem result;
  if (right) {
    result = associative(a, b, b);
    result = proof_trans(result, proof_congruence(boolean.And, proof_refl(a), bool_and_idempotent(b)));
  } else {
    result = associative(a, b, a);
    Theorem commute = proof_equation(proof_instantiate(boolean.commutative, b, a));
    result = proof_trans(result, proof_congruence(boolean.And, proof_refl(a), commute));
    result = proof_trans(result, proof_symm(associative(a, a, b)));
    result = proof_trans(result, proof_congruence(boolean.And, bool_and_idempotent(a), proof_refl(b)));
  }
  return theory_scratch_return(mark, result);
}

/* Package the entire descent equality, independent of the CNF or clauses:
 * d = c & (a & b) implies the unconditional identity d = d & a (or d & b).
 * No implication is represented in the proof; d is just an abbreviation. */
static Theorem descend_derive(Symbol c, Symbol a, Symbol b, bool right) {
  ScratchMark mark = theory_scratch_mark();
  Symbol ab = term(boolean.And, a, b), d = term(boolean.And, c, ab), child = right ? b : a;
  Theorem result = associative(c, ab, child);
  result = proof_trans(result, proof_congruence(boolean.And, proof_refl(c), absorb(a, b, right)));
  result = proof_as_application(proof_symm(result), boolean.And, d, child);
  return theory_scratch_return(mark, result);
}
static Theorem descend_left(Symbol pair, Symbol b, Symbol unused) {
  (void)unused;
  Symbol c=unary(boolean.P0,pair),a=unary(boolean.P1,pair);
  return descend_derive(c,a,b,false);
}
static Theorem descend_right(Symbol pair, Symbol b, Symbol unused) {
  (void)unused;
  Symbol c=unary(boolean.P0,pair),a=unary(boolean.P1,pair);
  return descend_derive(c,a,b,true);
}
typedef struct { Theorem left,right,inner,outer; } Descent;
static Descent prepare_descent(void) {
  static const ProofRecipe left={"SAT conjunction descent left",.arity=2,.derive=descend_left};
  static const ProofRecipe right={"SAT conjunction descent right",.arity=2,.derive=descend_right};
  Descent d;
  d.left=proof_recipe_apply(&left,X,Y,Y);
  d.right=proof_recipe_apply(&right,X,Y,Y);
  ThmBody l=*get_thm(d.left),r=*get_thm(d.right);
  theory_require(l.out==r.out && l.x==l.out && r.x==r.out &&
    l.f==boolean.And && r.f==boolean.And && l.y==boolean.P1 && r.y==Y,
    "paired conjunction descent schemas");
  d.outer=theory_node(l.out).definition;
  d.inner=theory_node(get_thm(d.outer)->y).definition;
  return d;
}
static Theorem substitute(Theorem definition,Theorem a,Theorem b,Theorem out) {
  Theorem result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(definition,a,b,out,result),"conjunction descent substitution");
  return result;
}
/* Instantiate both schemas at (pair(cnf,A),B), sharing all their premises.
 * Only the last SUB1 differs: cnf=And(cnf,A) versus cnf=And(cnf,B). */
static Theorem descend_both(const Descent *d,Theorem parent,Theorem definition) {
  Theorem results=theory_scratch_reserve(2);
  ScratchMark mark=theory_scratch_mark();
  ThmBody node=*get_thm(definition);
  Symbol cnf=get_thm(parent)->out,pair=term(boolean.Pair,cnf,node.x);
  Theorem x=proof_app(X,pair,node.y),y=proof_app(Y,pair,node.y);
  Theorem first=pair==boolean.Pair ? boolean.pair1 : proof_app(boolean.P0,pair,pair);
  Theorem second=pair==boolean.Pair ? boolean.pair2 : proof_app(boolean.P1,pair,pair);
  Theorem c=substitute(boolean.p0_unary,x,x,first);
  Theorem a=substitute(boolean.p1_unary,x,x,second),b=y;
  Theorem inner=substitute(d->inner,a,b,definition);
  Theorem outer=substitute(d->outer,c,inner,parent);
  theory_require(rule_substitute1(d->left,outer,a,outer,results) &&
                 rule_substitute1(d->right,outer,b,outer,results+1),"conjunction children");
  theory_scratch_reset(mark);
  return results;
}

static void visit(const SatClauses *s, const Descent *d, Symbol node, size_t first, size_t count,
                  Theorem parent, Theorem *results) {
  if (count == 1) {
    theory_require(node == s->clauses[first], "SAT clause leaf");
    results[first] = theory_keep(parent);
    return;
  }
  ThmBody h = *get_thm(s->definitions[node]);
  theory_require(h.out == node && h.f == boolean.And, "SAT conjunction node");
  size_t left = count / 2 + count % 2;
  ScratchMark mark=theory_scratch_mark();
  Theorem children=descend_both(d,parent,s->definitions[node]);
  visit(s,d,h.x,first,left,children,results);
  visit(s,d,h.y,first+left,count-left,children+1,results);
  theory_scratch_reset(mark);
}

void sat_prove_clauses(const SatClauses *s, Theorem *results) {
  theory_require(s->conjunction == boolean.And, "SAT conjunction operator");
  if (!s->count) return;
  ScratchMark mark = theory_scratch_mark();
  Theorem root = proof_as_application(proof_symm(bool_and_idempotent(s->cnf)),
                                       boolean.And, s->cnf, s->cnf);
  if (s->count == 1) {
    Theorem alias = proof_equation(s->definitions[s->cnf]);
    root = proof_rewrite_arguments(root, proof_refl(s->cnf), alias);
    results[0] = theory_keep(root);
  } else {
    Descent d=prepare_descent();
    visit(s,&d,s->cnf,0,s->count,root,results);
  }
  theory_scratch_reset(mark);
}
