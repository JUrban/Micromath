#ifndef MICROMATH_FOUR_COLOR_GROUND_TABLE_RULES_H
#define MICROMATH_FOUR_COLOR_GROUND_TABLE_RULES_H
#include <functional>
extern "C" {
#include "symbols.h"
}
struct GroundTableSymbols {Symbol at,lt,add,sub,succ,norm,cons,len,concat,listnorm;};
// Fixed, input-independent statements shared by the structural evaluator and
// the numbered-table pilot. The caller either proves or explicitly admits them;
// this routine only constructs their expressions and never sets a theorem.
void ground_table_rules(const GroundTableSymbols&,
                        const std::function<void(const char*,Symbol,Symbol)>&,
                        bool right_concat=false);
void ground_table_write_rules(const GroundTableSymbols&,Symbol write,
                             const std::function<void(const char*,Symbol,Symbol)>&);
#endif
