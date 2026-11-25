#ifndef MICROMATH_FOUR_COLOR_COVERS_H
#define MICROMATH_FOUR_COLOR_COVERS_H
#include <array>
#include <map>
#include <vector>
extern "C" {
#include "definitions/definition.h"
}
namespace fourcolor {
/* A positive polynomial over possible chords. Its Catalan recurrence is
 * N[a,b] = OR_{j=a+1,a+3,...} edge(a,j) & N[a+1,j] & N[j+1,b].
 * A mask restricts the allowed chords to equal membership bits at both ends.
 * Chords use triangular pair rows: edge(a,b)=p0(p1^(b-a-1)(p0(p1^a(X)))).
 * This stable layout also supports the parameterized interval interpreter.
 * No matching/coloring fact is supplied as an assumption. */
struct Matching { Symbol symbol;std::vector<std::pair<unsigned,unsigned>> chords; };
struct CoverTree {Symbol symbol;unsigned left=0,right=0;};
struct CoverSpace {
  unsigned ports;Symbol zero,one;
  std::vector<Matching> rows;
  std::vector<CoverTree> trees;
  std::map<std::pair<unsigned,unsigned>,unsigned> joins;
  std::map<Symbol,unsigned> leaves;
  std::map<std::array<unsigned,3>,Symbol> factors;
  std::map<unsigned,unsigned> masks;
  unsigned all=0;
};
struct Cover {unsigned pairs;std::vector<unsigned> masks;Symbol sum,body,closed;};
struct CoverDefinitions {
  DefinitionState *state;Symbol And,Or,Impl,zero,one,all,bvar,p0,p1;
  std::map<unsigned,CoverSpace> spaces;
  std::map<std::vector<unsigned>,unsigned> index;
  std::vector<Cover> covers;
  explicit CoverDefinitions(DefinitionState *);
  Symbol term(Symbol,Symbol,Symbol);
  Symbol conjunction(Symbol,Symbol);
  Symbol disjunction(Symbol,Symbol);
  CoverSpace& space(unsigned pairs);
  Symbol factor(CoverSpace&,unsigned mask,unsigned lo,unsigned hi);
  unsigned tree(CoverSpace&,unsigned left,unsigned right);
  unsigned mask(CoverSpace&,unsigned bits);
  unsigned request(unsigned pairs,std::vector<unsigned> masks);
private:
  Symbol edge(unsigned ports,unsigned a,unsigned b);
  std::vector<Matching> enumerate(unsigned ports,unsigned lo,unsigned hi);
  unsigned subtree(CoverSpace&,unsigned mask,unsigned lo,unsigned hi);
};
}
#endif
