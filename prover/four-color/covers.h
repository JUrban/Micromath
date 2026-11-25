#ifndef MICROMATH_FOUR_COLOR_COVER_PROVER_H
#define MICROMATH_FOUR_COLOR_COVER_PROVER_H
#include "definitions/four-color/covers.h"
extern "C" {
#include "prover/logic/boolean-prover.h"
}
namespace fourcolor {
/* No admissions. All host decisions are proposals for equations checked by
 * substitution and Boolean algebra. Results own their retained references. */
struct CoverProofs {
  CoverDefinitions& defs;
  std::map<Symbol,Theorem> expanded;
  std::map<std::pair<Symbol,Symbol>,Theorem> products;
  std::map<std::array<unsigned,3>,std::pair<unsigned,Theorem>> unions;
  std::map<std::pair<unsigned,Symbol>,std::pair<unsigned,Theorem>> normal;
  std::map<unsigned,Theorem> facts;
  Theorem all_true=0;
  Theorem units[3]{}, absorption[4]{};
  BooleanLemma *split_left=nullptr,*split_right=nullptr;
  std::map<unsigned,Theorem> exchange;
  std::map<std::pair<Symbol,Symbol>,Theorem> projections;
  uint64_t library_calls=0,normalize_calls=0,closure_calls=0;
  uint64_t requests=0,hits=0,union_requests=0,union_hits=0;
  explicit CoverProofs(CoverDefinitions&);
  ~CoverProofs();
  Theorem prove(unsigned cover);
  /* Preserve out=f(x,y), replacing out by the proved canonical matching sum. */
  Theorem canonical_application(unsigned pairs,Theorem application);
  /* Canonical inputs, native output: joined = Or(left,right). Borrowed fact. */
  Theorem canonical_union(unsigned pairs,Symbol left,Symbol right);
  Theorem prove_polynomial(unsigned pairs,Symbol sum,Symbol full=0);
  std::map<std::array<Symbol,3>,Theorem> polynomial_facts;
  /* Canonical matching sum = restricted Catalan recurrence. */
  Theorem selection(unsigned pairs,unsigned mask);
private:
  Theorem product(Symbol,Symbol);
  Theorem expand(Symbol);
  std::pair<unsigned,Theorem> unite(unsigned pairs,unsigned a,unsigned b);
  std::pair<unsigned,Theorem> normalize(unsigned pairs,Symbol);
};
}
#endif
