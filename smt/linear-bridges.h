#ifndef MICROMATH_LINEAR_BRIDGES_H
#define MICROMATH_LINEAR_BRIDGES_H
#include "lra-encoding.h"
typedef struct {
  void *data;Symbol add,mul,div,le,less;
  Theorem (*identity)(void *,Symbol);
  Theorem (*eq_order)(void *,Symbol,Symbol);
} LinearBridges;
void linear_prepare_bridges(const LinearBridges *);
#endif
