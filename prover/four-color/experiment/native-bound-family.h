#ifndef MICROMATH_FOUR_COLOR_NATIVE_BOUND_FAMILY_H
#define MICROMATH_FOUR_COLOR_NATIVE_BOUND_FAMILY_H
#include "structure-proof.h"
extern "C" {
#include "definitions/four-color/local-bound.h"
}
// The standalone benchmarks and integrated consumers must select the same
// prepared algorithms. These families all inherit the local-bound namespace.
inline void native_bound_recipes(GroundCheckFamily&f){
 f.box_subset=LB_SUB;f.box_disjoint=LB_DIS;
 f.range_subset=PT_SUBSET;f.range_disjoint=PT_DISJOINT;
 f.index_count=LB_ID_COUNT;f.box_meet=LB_MEET;f.range_meet=PT_MEET;
 f.full_index_count=four_color_local_index_count_require;
}
#endif
