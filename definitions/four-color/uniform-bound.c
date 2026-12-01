#include "internal.h"
#include "uniform-bound.h"
#include "presentation-root.h"
#include "structure.h"
#include "contracts.h"
#include "assembly.h"
#include "part-map.h"
#include "scalar-count.h"
#define G(i) four_color_uniform_bound_require(s,i)
static Symbol field(DefinitionState*s,Symbol v,unsigned i){Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");while(i--)v=definition_unary(s,p1,v);return definition_unary(s,p0,v);}
#define COMMON Operations o=operations(s);Symbol at=four_color_structure_require(s,SC_AT),lt=four_color_structure_require(s,SC_LT),add=four_color_structure_require(s,SC_ADD),sub=four_color_structure_require(s,SC_SUB),len=require_list_length(s),nat=require_to_nat(s);(void)o;(void)at;(void)lt;(void)add;(void)sub;(void)len;(void)nat
#define AT(a,b) A(at,a,b)
#define LEN(a) U(len,a)
#define NAT(a) U(nat,a)
#define LT(a,b) A(lt,a,b)
#define LE(a,b) NOT(LT(b,a))
#define DATA(v) Symbol lo=field(s,v,0),hi=field(s,v,1),bound=field(s,v,2),cases=field(s,v,3);(void)lo;(void)hi;(void)bound;(void)cases
static Symbol support_row(DefinitionState*s){COMMON;const DefinitionExpr*n=LEN(AT(P0(R(Y)),R(X)));return E(AND(LE(NAT(P0(P1(R(Y)))),n),LT(n,NAT(P1(P1(R(Y)))))));}
static Symbol support(DefinitionState*s){COMMON;DATA(X);Symbol base=require_discharge_base_rules(s),sym=G(DR_SYM),all=G(UB_SUPPORT_ALL);const DefinitionExpr*rules=U(sym,R(base));return E(A(all,LEN(rules),PAIR(rules,PAIR(R(lo),R(hi)))));}
static Symbol case_row(DefinitionState*s){COMMON;DATA(Y);Symbol c=E(AT(R(cases),R(X))),local=E(P0(R(c))),hub=field(s,local,0),part=field(s,local,1),cap=field(s,local,3),check=G(SB_CHECK),initial=G(UB_INITIAL_ALL);
 return E(AND(EQ(NAT(R(hub)),A(add,NAT(R(lo)),R(X))),AND(EQ(NAT(R(cap)),NAT(R(bound))),AND(A(initial,LEN(R(part)),R(part)),U(check,R(c))))));
}
static Symbol check(DefinitionState*s){COMMON;DATA(X);Symbol all=G(UB_CASE_ALL),support=G(UB_SUPPORT);return E(AND(LE(NAT(R(lo)),NAT(R(hi))),AND(EQ(LEN(R(cases)),A(sub,NAT(R(hi)),NAT(R(lo)))),AND(U(support,R(X)),A(all,LEN(R(cases)),R(X))))));}
static Symbol local_row(DefinitionState*s){COMMON;DATA(Y);Symbol result=G(SB_MAP_CONCLUSION);return E(U(result,AT(R(cases),R(X))));}
static Symbol premise(DefinitionState*s){COMMON;DATA(X);Symbol check=G(UB_CHECK),all=G(UB_LOCAL_ALL);return E(AND(U(check,R(X)),A(all,LEN(R(cases)),R(X))));}
static Symbol safe_row(DefinitionState*s){COMMON;DATA(Y);Symbol safe=G(GB_SAFE_ALL);const DefinitionExpr*matches=P1(AT(R(cases),R(X)));return E(A(safe,LEN(matches),matches));}
static Symbol instance(DefinitionState*s){COMMON;DATA(X);Symbol minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),out=require_map_discharge_outgoing(s);const DefinitionExpr*m=P0(R(Y)),*h=P1(R(Y));return E(IMP(AND(U(minimal,m),IN(h,U(darts,m))),LE(A(out,m,h),NAT(R(bound)))));}
static Symbol conclusion(DefinitionState*s){COMMON;DATA(X);Symbol safe=G(UB_SAFE_ALL),inst=G(UB_INSTANCE);return E(IMP(A(safe,LEN(R(cases)),R(X)),AI(ONE,A(inst,L(R(X)),B))));}
static Symbol number(DefinitionState*s,unsigned n){Symbol v=definition_symbol(s,"bool.False"),su=require_natural_successor(s);while(n--)v=definition_unary(s,su,v);return v;}
/* The unbounded degree range is a theorem, not another finite sample. */
static Symbol range(DefinitionState*s){Operations o=operations(s);Symbol five=number(s,5),twelve=number(s,12),outside=require_excluded_degree_outside(s);
 /* The final assembly consumes this exact node; no binder/numeral adapter. */
 return E(A(outside,R(five),R(twelve)));
}
static Symbol cap_premise(DefinitionState*s){COMMON;DATA(X);Symbol result=G(UB_CONCLUSION),five=number(s,5);return E(AND(U(result,R(X)),EQ(NAT(R(bound)),R(five))));}
static Symbol cap_conclusion(DefinitionState*s){COMMON;DATA(X);Symbol safe=G(UB_SAFE_ALL),range=G(UB_RANGE);return E(IMP(A(safe,LEN(R(cases)),R(X)),R(range)));}
static Symbol fold(DefinitionState*s,unsigned row){Operations o=operations(s);Symbol rec=require_natural_recursion(s),r=G(row);return E(A(rec,PAIR(ONE,R(X)),AND(P1(B),A(r,P0(B),L(R(Y))))));}
#define FOLD(fn,row) static Symbol fn(DefinitionState*s){return fold(s,row);}
FOLD(support_all,UB_SUPPORT_ROW) FOLD(case_all,UB_CASE_ROW) FOLD(local_all,UB_LOCAL_ROW) FOLD(safe_all,UB_SAFE_ROW)
static const DefinitionRecipe recipes[]={
#define D(name,arity,body) {"definition.fourcolor.uniformbound." name ".v1",name,arity,0,body,NULL}
 D("uniformSourceSupportRow",2,support_row),D("uniformSourceSupportAll",2,support_all),D("uniformSourceSupport",1,support),D("uniformSourceCaseRow",2,case_row),D("uniformSourceCaseAll",2,case_all),D("uniformSourceCheck",1,check),D("uniformSourceLocalRow",2,local_row),D("uniformSourceLocalAll",2,local_all),D("uniformSourcePremise",1,premise),D("uniformSourceSafeRow",2,safe_row),D("uniformSourceSafeAll",2,safe_all),D("uniformSourceInstance",2,instance),D("uniformSourceConclusion",1,conclusion),D("positiveChargeDegreeRange",0,range),D("uniformChargeCapPremise",1,cap_premise),D("uniformChargeCapConclusion",1,cap_conclusion)
};
Symbol four_color_uniform_bound_require(DefinitionState*s,unsigned i){if(i<SB_OPS)return four_color_source_bound_require(s,i);definitions_require(i<UB_OPS,"uniform bound operation");if(i>=UB_INITIAL_ROW)return four_color_presentation_root_require(s,i==UB_INITIAL_ROW?PR_ROW:PR_ALL);return definition_require(s,&recipes[i-SB_OPS]);}
const char*four_color_uniform_bound_name(unsigned i){if(i<SB_OPS)return four_color_source_bound_name(i);definitions_require(i<UB_OPS,"uniform bound name");if(i>=UB_INITIAL_ROW)return four_color_presentation_root_name(i==UB_INITIAL_ROW?PR_ROW:PR_ALL);return recipes[i-SB_OPS].name;}
bool four_color_uniform_bound_fold(unsigned i,unsigned*row,unsigned*mode){if(i<SB_OPS)return four_color_source_bound_fold(i,row,mode);switch(i){case UB_SUPPORT_ALL:case UB_CASE_ALL:case UB_LOCAL_ALL:case UB_SAFE_ALL:case UB_INITIAL_ALL:*row=i-1;*mode=0;return true;default:return false;}}

/* The outgoing cap ranges over all live darts, including every edge mate
 * of every dart on the face. The score itself is the native signed score. */
Symbol four_color_map_discharge_charge_cap_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol darts=require_map_darts(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
  out=require_map_discharge_outgoing(s),charge=require_map_discharge_charge(s),
  le=require_integer_le(s),minus=require_integer_sub(s),mul=require_integer_mul(s);
 Symbol five=number(s,5),sixty=number(s,60);
 const DefinitionExpr *n=U(card,A(orbit,R(X),R(Y))),*d=U(darts,R(X));
 const DefinitionExpr *cap=AI(IN(B,L(d)),A(le,A(out,L(R(X)),B),L(R(five))));
 return E(IMP(AND(IN(R(Y),d),cap),A(le,A(charge,R(X),R(Y)),A(minus,R(sixty),A(mul,R(five),n)))));
}

Symbol four_color_uniform_charge_range_body(DefinitionState *s){
 Operations o=operations(s);Symbol input=G(UB_CAP_PREMISE),output=G(UB_CAP_CONCLUSION);
 return E(IMP(U(input,R(X)),U(output,R(X))));
}

Symbol four_color_uniform_source_unsupported_body(DefinitionState *s){
 COMMON;DATA(X);
 Symbol minimal=require_map_minimal_counterexample(s),darts=require_map_darts(s),orbit=require_map_face_orbit(s),
  card=require_nat_cardinality(s),out=require_map_discharge_outgoing(s),support=G(UB_SUPPORT);
 const DefinitionExpr *map=P0(R(Y)),*dart=P1(R(Y)),*n=U(card,A(orbit,map,dart));
 const DefinitionExpr *inside=AND(LE(NAT(R(lo)),n),LT(n,NAT(R(hi))));
 return E(IMP(AND(AND(U(minimal,map),IN(dart,U(darts,map))),AND(U(support,R(X)),NOT(inside))),
   EQ(A(out,map,dart),ZERO)));
}

Symbol four_color_map_discharge_source_at_anchor_body(DefinitionState *s){
 Operations o=operations(s);
 Symbol valid=require_is_finite_map(s),minimal=require_map_minimal_counterexample(s),
  darts=require_map_darts(s),face=require_map_face(s),orbit=require_map_face_orbit(s),card=require_nat_cardinality(s),
  inverse=require_inverse(s),at=require_graph_apply(s),out=require_map_discharge_outgoing(s),
  source=G(DR_SOURCE),sym=G(DR_SYM),base=require_discharge_base_rules(s),table=G(LB_TABLE),
  obs=require_map_degree_observations(s),count=require_local_pattern_count(s),two=number(s,2);
 const DefinitionExpr *back=U(inverse,U(face,R(X))),*anchor=A(at,back,A(at,back,R(Y))),
  *n=U(card,A(orbit,R(X),R(Y))),*size=U(card,A(orbit,R(X),anchor));
 const DefinitionExpr *boxes=A(table,A(source,U(sym,R(base)),n),PAIR(n,R(two)));
 const DefinitionExpr *guard=AND(U(valid,R(X)),AND(U(minimal,R(X)),IN(R(Y),U(darts,R(X)))));
 return E(IMP(guard,AND(IN(anchor,U(darts,R(X))),AND(EQ(size,n),
   EQ(A(out,R(X),R(Y)),A(count,boxes,A(obs,R(X),PAIR(anchor,n))))))));
}

Symbol four_color_uniform_source_case_index_body(DefinitionState *s){
 COMMON;DATA(X);Symbol check=G(UB_CHECK),natural=require_natural(s);
 const DefinitionExpr *lower=NAT(R(lo)),*upper=NAT(R(hi)),*index=A(sub,R(Y),lower);
 const DefinitionExpr *inside=AND(LE(lower,R(Y)),LT(R(Y),upper));
 const DefinitionExpr *guard=AND(U(check,R(X)),AND(U(natural,R(Y)),inside));
 return E(IMP(guard,AND(IN(index,LEN(R(cases))),EQ(A(add,lower,index),R(Y)))));
}

Symbol four_color_uniform_source_coverage_body(DefinitionState *s){
 Operations o=operations(s);Symbol input=G(UB_PREMISE),output=G(UB_CONCLUSION);
 return E(IMP(U(input,R(X)),U(output,R(X))));
}
