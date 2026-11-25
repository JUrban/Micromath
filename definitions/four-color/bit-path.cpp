/* The list-valued descriptors need the finitary library. Keep that dependency
 * separate from the pair/projection-only bit-tuple module. */
#include "bit-tuple.h"
extern "C" {
#include "definitions/lists.h"
}
namespace fourcolor {
namespace {
void paths(DefinitionState*s,Symbol cons,Symbol zero,Symbol one,size_t n,
           std::vector<unsigned>&prefix,std::vector<Symbol>&result){
    if(!n)return;
    if(n==1){Symbol list=zero;for(size_t i=prefix.size();i-->0;){
        list=definition_term(s,cons,prefix[i]?one:zero,list);}
        result.push_back(list);return;}
    size_t mid=(n+1)/2;prefix.push_back(0);paths(s,cons,zero,one,mid,prefix,result);
    prefix.back()=1;paths(s,cons,zero,one,n-mid,prefix,result);prefix.pop_back();
}
}
std::vector<Symbol> bit_tuple_paths(DefinitionState*s,size_t count){
    Symbol cons=require_list_cons(s),zero=definition_symbol(s,"bool.False"),one=definition_symbol(s,"bool.True");
    std::vector<unsigned> prefix;std::vector<Symbol> result;result.reserve(count);
    paths(s,cons,zero,one,count,prefix,result);return result;
}
}
