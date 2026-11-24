#include "internal.h"

static Symbol closed_real_minimum_build(DefinitionState *s,bool chosen) {
  Operations o=operations(s);Symbol closed=require_plane_closed(s),real=require_real(s),reals=require_real_set(s),le=require_real_le(s),least=require_real_least(s),minimum=require_real_set_minimum(s);
  const DefinitionExpr *lower=AI(IN(B,L(R(X))),A(le,L(R(Y)),B));
  const DefinitionExpr *given=AND(U(closed,R(X)),AND(SUBSET(R(X),R(reals)),AND(NOT(EQ(R(X),ZERO)),AND(U(real,R(Y)),lower))));
  return E(IMP(given,chosen?A(least,U(minimum,R(X)),R(X)):EX(A(least,B,L(R(X))))));
}
static Symbol closed_real_minimum_exists(DefinitionState *s){return closed_real_minimum_build(s,false);}
static Symbol closed_real_minimum(DefinitionState *s){return closed_real_minimum_build(s,true);}
JORDAN_LAW("closed-real-minimum-exists","A nonempty closed real set with a real lower bound has a least member",closed_real_minimum_exists);
JORDAN_LAW("closed-real-minimum","The selected minimum of a nonempty closed lower-bounded real set is attained",closed_real_minimum);

static Symbol compact_interval_minimum(DefinitionState *s) {
  Operations o=operations(s);Symbol compact=require_plane_compact(s),interval=require_real_interval(s),least=require_real_least(s),minimum=require_real_set_minimum(s);
  const DefinitionExpr *given=AND(U(compact,R(X)),AND(SUBSET(R(X),A(interval,P0(R(Y)),P1(R(Y)))),NOT(EQ(R(X),ZERO))));
  return E(IMP(given,A(least,U(minimum,R(X)),R(X))));
}
JORDAN_LAW("compact-interval-minimum","A nonempty compact subset of a closed real interval attains its selected minimum",compact_interval_minimum);
