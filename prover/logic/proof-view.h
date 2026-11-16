#ifndef MICROMATH_PROOF_VIEW_H
#define MICROMATH_PROOF_VIEW_H
#include "guarded.h"

/* Optional checked views for new proof code. Views own no theorem slots and
 * have the lifetime of their underlying theorem. No normalization/search is
 * implicit in view constructors; only the explicit conversion does it. */
typedef struct { Theorem theorem; } ProofEquation;
typedef struct { Theorem theorem; } ProofFact;
typedef struct { Theorem theorem; } ProofGuarded;
typedef struct { Theorem theorem; } ProofGuardedEquality;

static inline ProofEquation proof_equation_view(Theorem t) {
  ThmBody h=*get_thm(t);
  if(h.x!=X || h.y!=Y)theory_diagnose_theorem("kernel equation view expects {left,right,X,Y}",t);
  theory_require(h.x==X && h.y==Y,"kernel equation view");
  return (ProofEquation){t};
}
static inline ProofFact proof_fact_view(Theorem t) {
  ThmBody h=*get_thm(t);proof_equation_view(t);
  if(h.out!=boolean.True)theory_diagnose_theorem("closed proposition view expects true on the left",t);
  theory_require(h.out==boolean.True,"closed proposition view");return (ProofFact){t};
}
static inline ProofGuarded proof_guarded_view(Theorem t) {
  ThmBody h=*get_thm(t);
  if(h.out!=boolean.True || h.f!=boolean.Impl)theory_diagnose_theorem("guarded view expects {true,implies,guard,claim}",t);
  theory_require(h.out==boolean.True && h.f==boolean.Impl,"guarded proposition view");
  return (ProofGuarded){t};
}
static inline ProofGuardedEquality proof_guarded_equality_view(Theorem t) {
  proof_guarded_view(t);Symbol claim=get_thm(t)->y;
  Theorem def=theory_node(claim).definition;
  bool ok=claim==equality_axioms.Eq || (def && get_thm(def)->f==equality_axioms.Eq);
  if(!ok)theory_diagnose_theorem("guarded equality view expects an eq claim",t);
  theory_require(ok,"guarded equality view");return (ProofGuardedEquality){t};
}
static inline ProofFact proof_fact_from_application(Theorem t) {
  return proof_fact_view(proof_equation(t));
}
static inline ProofEquation proof_equation_chain(ProofEquation a,ProofEquation b) {
  Symbol expected=get_thm(a.theorem)->f,actual=get_thm(b.theorem)->out;
  if(expected!=actual)theory_diagnose_terms("equation chain: middle term",expected,actual);
  theory_require(expected==actual,"equation chain endpoints");
  return proof_equation_view(proof_trans(a.theorem,b.theorem));
}
static inline ProofGuarded proof_guarded_from_fact(Symbol guard,ProofFact fact) {
  return proof_guarded_view(logic_from_truth(guard,fact.theorem));
}
static inline ProofGuarded proof_guarded_rewrite(ProofGuarded fact,ProofEquation equation) {
  return proof_guarded_view(logic_rewrite(fact.theorem,equation.theorem));
}
static inline ProofGuardedEquality proof_guarded_from_equation(Symbol guard,ProofEquation equation) {
  ProofFact fact=proof_fact_from_application(eq_introduce(equation.theorem));
  return proof_guarded_equality_view(proof_guarded_from_fact(guard,fact).theorem);
}
#endif
