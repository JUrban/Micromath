#include "internal.h"
#include "discharge.h"
#include "part-map.h"
static Symbol normalize(DefinitionState*s){Operations o=operations(s);Symbol valid=four_color_discharge_require(s,DR_VALID),list=require_to_list(s);return E(ITE(U(valid,R(X)),U(list,R(X)),ZERO));}
GET(require_to_discharge_part,"toDischargePart",1,normalize)
static Symbol fit(DefinitionState*s){Symbol norm=require_to_discharge_part(s),box=four_color_discharge_require(s,DR_BOX),fit=four_color_parts_require(s,PT_FIT);return E(A(fit,U(box,U(norm,R(X))),R(Y)));}
GET(require_discharge_part_fit,"dischargePartFit",2,fit)
static Symbol map_fit(DefinitionState*s,bool exact){Operations o=operations(s);Symbol norm=require_to_discharge_part(s),box=four_color_discharge_require(s,DR_BOX),fit=exact?require_part_map_exact_fit(s):require_part_map_fit(s),len=require_list_length(s);const DefinitionExpr*p=U(norm,R(X));return E(A(fit,U(box,p),PAIR(P0(R(Y)),PAIR(P1(R(Y)),U(len,p)))));}
static Symbol partial(DefinitionState*s){return map_fit(s,false);}
static Symbol exact(DefinitionState*s){return map_fit(s,true);}
GET(require_discharge_map_fit,"dischargeMapFit",2,partial)
GET(require_discharge_map_exact_fit,"dischargeMapExactFit",2,exact)
