#include "bit-tuple.h"
namespace fourcolor {
namespace {
Symbol pack(DefinitionState* s,Symbol pair,const std::vector<Symbol>& a,size_t lo,size_t hi) {
    if(lo==hi)return definition_symbol(s,"bool.False");
    if(hi-lo==1)return a[lo];
    size_t mid=lo+(hi-lo+1)/2;
    Symbol l=pack(s,pair,a,lo,mid),r=pack(s,pair,a,mid,hi);
    return definition_term(s,pair,l,r);
}
void project(DefinitionState* s,Symbol p0,Symbol p1,Symbol round,Symbol root,
             size_t n,bool rounded,std::vector<Symbol>& out) {
    if(!n)return;
    if(n==1){out.push_back(rounded?definition_unary(s,round,root):root);return;}
    Symbol l=definition_unary(s,p0,root),r=definition_unary(s,p1,root);
    size_t mid=(n+1)/2;
    project(s,p0,p1,round,l,mid,rounded,out);
    project(s,p0,p1,round,r,n-mid,rounded,out);
}
}
Symbol bit_tuple(DefinitionState* s,const std::vector<Symbol>& a) {
    return pack(s,definition_symbol(s,"bool.Pair"),a,0,a.size());
}
std::vector<Symbol> bit_tuple_projections(DefinitionState* s,Symbol root,size_t n,bool rounded) {
    std::vector<Symbol> out;out.reserve(n);
    Symbol p0=definition_symbol(s,"bool.P0"),p1=definition_symbol(s,"bool.P1");
    Symbol round=rounded?definition_symbol(s,"ite.RoundBool"):Symbol(X);
    project(s,p0,p1,round,root,n,rounded,out);return out;
}
}
