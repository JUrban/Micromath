#ifndef MICROMATH_FOUR_COLOR_EXCLUSION_CATALOG_H
#define MICROMATH_FOUR_COLOR_EXCLUSION_CATALOG_H
#include <unordered_map>
extern "C" {
#include "definitions/definition.h"
}
namespace fourcolor {
/* Own actual kernel facts, indexed by the complete source term. Names and
 * catalog numbers are never evidence. A reflected source needs its own proved
 * fact, possibly obtained by checked reflection transport. */
class ExclusionCatalog {
 Symbol operation;
 std::unordered_map<Symbol,Theorem> facts;
public:
 explicit ExclusionCatalog(DefinitionState*);
 ~ExclusionCatalog();
 ExclusionCatalog(const ExclusionCatalog&)=delete;
 ExclusionCatalog&operator=(const ExclusionCatalog&)=delete;
 Symbol add(Theorem); // return the exact source node
 /* Balanced conjunction, sorted by source node; scratch result. Import splits
  * actual proved conjunctions once per distinct subtree, never trusts names. */
 Theorem summary() const;
 void load(Theorem);
 Theorem get(Symbol) const; // borrowed native True=Excluded(source,source)
 size_t size()const{return facts.size();}
 bool checkpoint(FILE*,bool writing);
 static Theorem resolve(void*,Symbol);
};
}
#endif
