#include "internal.h"
#include "structure.h"
#include "scalar-count.h"
static Symbol upper(DefinitionState*s){
 Operations o=operations(s);Symbol lt=four_color_structure_require(s,SC_LT);
 return E(NOT(A(lt,R(Y),R(X))));
}
GET(require_pattern_count_upper,"patternCountUpper",2,upper)
