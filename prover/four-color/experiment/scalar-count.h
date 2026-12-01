#ifndef MICROMATH_FOUR_COLOR_SCALAR_COUNT_PROOF_H
#define MICROMATH_FOUR_COLOR_SCALAR_COUNT_PROOF_H
#include "../cube-facts.h"
#include "structure-proof.h"
#include <functional>
namespace fourcolor {
struct ScalarCountLaws {
 Symbol add,upper,succ,nat,natural;
 Theorem bit,join,exclusive,norm_zero,norm_succ,add_zero,add_succ,commute,associate;
 Theorem normalized_natural,rounded_natural,sum_natural;
};
// Fixed mathematical interfaces, before reading instance input. No graph,
// concrete number table, group, or finite check is admitted here.
using ScalarCountAdmission=std::function<Theorem(Symbol,Symbol,Symbol,Symbol,const char*)>;
ScalarCountLaws declare_scalar_count_laws(DefinitionState*,ScalarCountAdmission);
// Consume a proved condition of a guarded native equation, returning its then branch.
Theorem scalar_select(Theorem equation,Theorem condition);
struct ScalarCountNode {Symbol sum,any;int left=-1,right=-1;unsigned occurrences=1;};
class ScalarCounts {
 struct Impl;std::unique_ptr<Impl> p;
public:
 ScalarCounts(ScalarCountLaws,CubeFacts&);~ScalarCounts();
 int bit(Symbol cube);
 int join(int,int); // addition of counts / disjunction of the underlying tests
 Symbol sum(int)const;
 ScalarCountNode node(int)const;
 unsigned width(int)const;
 Symbol number(unsigned);
 Symbol upper(Symbol,Symbol)const;
 void prepare();
 // Normalize a mutually exclusive group to its single Boolean indicator,
 // then bound by one. Uses only supplied cube conflicts and fixed interfaces.
 Theorem group(int);
 Theorem loose(int); // unconditional bound by the number of occurrences
 Theorem plus(unsigned,unsigned); // borrowed numeral addition fact
 Theorem normalize_number(unsigned); // borrowed normalization fact
 Theorem sum_types(Symbol left,Symbol right,unsigned left_bound,unsigned right_bound);
 // From upper(a,k), upper(b,l), return upper(add(a,b),k+l), normalized numeral.
 Theorem add(Theorem,Theorem,unsigned,unsigned);
 // Actual monoid equality, preserving every occurrence (including duplicates).
 // Returns sum(first)=sum(second), or fails if their normalized sums differ.
 Theorem rearrange(int first,int second);
};
}
#endif
