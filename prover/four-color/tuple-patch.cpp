#include "tuple-patch.h"
extern "C" {
#include "prover/logic/bool.h"
}
namespace fourcolor {
namespace {
Theorem sub2(Theorem law,Theorem a,Theorem b,Theorem value){
 Theorem t=theory_scratch_reserve(1);
 theory_require(rule_substitute2(law,a,b,value,t),"tuple circuit composition");return t;
}
}
Theorem TuplePatchProof::save(Symbol f,Symbol x,Symbol y,Theorem t){
 ThmBody h=*get_thm(t);
 theory_require(h.f==f&&h.x==x&&h.y==y,"tuple circuit exact endpoint");
 auto key=std::array<Symbol,3>{f,x,y};
 auto it=facts.find(key);if(it!=facts.end())return it->second;
 Theorem kept=theory_retain(t);facts.emplace(key,kept);return kept;
}
Theorem TuplePatchProof::apply(Symbol f,Symbol x,Symbol y){
 auto it=facts.find({f,x,y});if(it!=facts.end())return it->second;
 ScratchMark mark=theory_scratch_mark();Theorem t;
 if(f<=Y){t=theory_scratch_reserve(1);
  theory_require(f==X?rule_proj1(x,y,t):rule_proj2(x,y,t),"tuple argument");
 }else if(f==boolean.Pair)t=theory_define(f,x,y);
 else if(f==boolean.P0||f==boolean.P1){
  if(x!=y){
   Theorem same=apply(f,x,x),first=apply(X,x,y);
   t=sub2(f==boolean.P0?boolean.p0_unary:boolean.p1_unary,first,first,same);
  }else{
   Theorem d=x==boolean.Pair?proof_refl(boolean.Pair):theory_node(x).definition;
   if(!d||get_thm(d)->f!=boolean.Pair){
    // A symbolic tree parameter remains a projection expression; no pair
    // eta or structural assumption is made about the parameter's value.
    t=proof_app(f,x,y);
   }else{
    ThmBody h=*get_thm(d);Theorem leaf=apply(f==boolean.P0?X:Y,h.x,h.y);
    t=theory_scratch_reserve(1);
    theory_require(rule_substitute1(f==boolean.P0?boolean.pair1:boolean.pair2,d,d,leaf,t),"tuple pair projection");
   }
  }
 }else{
  Theorem d=theory_node(f).definition;
  theory_require(d!=0,"tuple circuit definition");ThmBody h=*get_thm(d);
  Theorem a=apply(h.x,x,y),b=h.x==h.y?a:apply(h.y,x,y);
  Symbol u=get_thm(a)->out,v=get_thm(b)->out;
  Theorem result=apply(h.f,u,v);t=sub2(d,a,b,result);
 }
 Theorem result=save(f,x,y,t);theory_scratch_reset(mark);return result;
}
void TuplePatchProof::clear(){for(auto [k,t]:facts){(void)k;theory_release(t);}facts.clear();}
TuplePatchProof::~TuplePatchProof(){clear();}
}
