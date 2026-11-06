#include "lra-bridges.h"
#include "linear-bridges.h"
#include "prover/rationals/theorems.h"
typedef struct { DefinitionState *s;LraNormalizer *normal; } Bridge;
static Theorem identity(void *p,Symbol v) { return lra_rational_identity(((Bridge *)p)->normal,v); }
static Theorem order(void *p,Symbol a,Symbol b) { return rational_equation(((Bridge *)p)->s,"rat-eq-order",a,b); }
void lra_prepare_bridges(DefinitionState *s,LraNormalizer *normal) {
  Bridge b={s,normal};LinearBridges ops={&b,require_rational_add(s),require_rational_mul(s),require_rational_div(s),require_rational_le(s),require_rational_less(s),identity,order};
  linear_prepare_bridges(&ops);
}
