#include "ground-table-rules.h"
extern "C" {
#include "prover/logic/eq.h"
}
void ground_table_write_rules(const GroundTableSymbols&o,Symbol write,
 const std::function<void(const char*,Symbol,Symbol)>&emit){
 auto a=[](Symbol f,Symbol x,Symbol y){return term(f,x,y);};
 auto u=[&](Symbol f,Symbol x){return a(f,x,x);};
 auto p=[&](Symbol x,Symbol y){return a(boolean.Pair,x,y);};
 Symbol z=boolean.False,l=u(boolean.P0,X),r=u(boolean.P1,X),i=u(boolean.P0,Y),v=u(boolean.P1,Y);
 emit("write-empty",a(write,z,Y),z);
 emit("write-head",a(write,a(o.cons,l,r),p(z,Y)),a(o.cons,Y,r));
 emit("write-tail",a(write,a(o.cons,l,r),p(u(o.succ,i),v)),a(o.cons,l,a(write,r,Y)));
 Symbol size=u(o.len,l),offset=a(o.sub,i,size),condition=a(o.lt,u(o.norm,i),size);
 Symbol left=a(o.concat,a(write,l,Y),r),right=a(o.concat,l,a(write,r,p(offset,v)));
 emit("write-concat",a(write,a(o.concat,l,r),Y),a(conditional.Ite,condition,p(left,right)));
}
void ground_table_rules(const GroundTableSymbols&o,
 const std::function<void(const char*,Symbol,Symbol)>&emit,bool right_concat){
 auto app=[](Symbol f,Symbol a,Symbol b){return term(f,a,b);};
 auto u=[&](Symbol f,Symbol a){return app(f,a,a);};
 auto eq=[&](Symbol a,Symbol b){return app(equality_axioms.Eq,a,b);};
 auto select=[&](Symbol a,Symbol b,Symbol c){Symbol p=app(boolean.Pair,b,c);return app(conditional.Ite,a,p);};
 Symbol z=boolean.False,t=boolean.True,sx=u(o.succ,X),sy=u(o.succ,Y),nx=u(o.norm,X),ny=u(o.norm,Y);
 emit("nat-normal-zero",u(o.norm,z),z);emit("nat-normal-successor",u(o.norm,sx),sx);
 emit("eq-zero-successor",eq(z,sx),z);emit("eq-successor-zero",eq(sx,z),z);
 emit("eq-successors",eq(sx,sy),eq(nx,ny));
 emit("eq-true-false",eq(t,z),z);emit("eq-false-true",eq(z,t),z);
 emit("lt-zero-zero",app(o.lt,z,z),z);emit("lt-zero-successor",app(o.lt,z,sx),t);
 emit("lt-successor-zero",app(o.lt,sx,z),z);emit("lt-successors",app(o.lt,sx,sy),app(o.lt,nx,ny));
 emit("add-zero",app(o.add,z,Y),ny);emit("add-successor",app(o.add,sx,Y),u(o.succ,app(o.add,nx,Y)));
 emit("subtract-zero",app(o.sub,X,z),nx);emit("subtract-from-zero",app(o.sub,z,sy),z);
 emit("subtract-successors",app(o.sub,sx,sy),app(o.sub,nx,ny));
 emit("length-concat",u(o.len,app(o.concat,X,Y)),app(o.add,u(o.len,X),u(o.len,Y)));
 Symbol left=u(boolean.P0,X),right=u(boolean.P1,X),leftlen=u(o.len,left);
 emit("at-concat",app(o.at,app(o.concat,left,right),Y),select(app(o.lt,ny,leftlen),app(o.at,left,ny),app(o.at,right,app(o.sub,ny,leftlen))));
 emit("length-empty",u(o.len,z),z);emit("length-cons",u(o.len,app(o.cons,X,Y)),u(o.succ,u(o.len,Y)));
 emit("at-empty",app(o.at,z,Y),z);emit("at-head",app(o.at,app(o.cons,X,Y),z),X);
 emit("at-tail",app(o.at,app(o.cons,left,right),sy),app(o.at,right,ny));
 if(right_concat)emit("at-concat-right",app(o.at,app(o.concat,left,right),app(o.add,leftlen,Y)),app(o.at,right,Y));
}
