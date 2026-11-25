#include "bit-tuple.h"
extern "C" {
#include "prover/logic/bool.h"
#include "prover/logic/ite.h"
}
namespace fourcolor {
namespace {
Theorem compose(Theorem definition,Theorem a,Theorem b,Theorem value) {
    Theorem result=theory_scratch_reserve(1);
    theory_require(rule_substitute2(definition,a,b,value,result),"bit tuple readback composition");
    return result;
}
struct Reader {
    DefinitionState* s;bool rounded;BitTupleReadback result;
    Theorem walk(Symbol selected,Theorem parent,const std::vector<Symbol>& leaves,size_t lo,size_t hi) {
        Symbol value=get_thm(parent)->out;
        if(hi-lo==1){
            theory_require(value==leaves[lo],"bit tuple leaf readback");
            if(rounded){
                Symbol node=definition_unary(s,conditional.RoundBool,selected);
                // At X the unary convention reuses RoundBool itself.
                Theorem d=node==conditional.RoundBool?theory_node(node).unary:theory_node(node).definition;
                Theorem a=proof_app(conditional.RoundBool,value,value);
                parent=compose(d,parent,parent,a);
            }
            result.leaves.push_back(parent);return parent;
        }
        theory_require(hi>lo,"nonempty tuple branch");
        ++result.branches;
        ThmBody pair=value==boolean.Pair?ThmBody{value,value,X,Y}:*get_thm(theory_node(value).definition);
        theory_require(pair.f==boolean.Pair,"bit tuple branch is a pair");
        Symbol l=definition_unary(s,boolean.P0,selected),r=definition_unary(s,boolean.P1,selected);
        auto child=[&](Symbol node,Symbol op){
            Theorem d=node==op?theory_node(op).unary:theory_node(node).definition;
            Theorem a=proof_app(op,value,value);
            return compose(d,parent,parent,a);
        };
        Theorem lp=child(l,boolean.P0),rp=child(r,boolean.P1);
        size_t mid=lo+(hi-lo+1)/2;
        Theorem left=walk(l,lp,leaves,lo,mid),right=walk(r,rp,leaves,mid,hi);
        // Assemble the consumer equation without re-reading any path.
        ThmBody a=*get_thm(left),b=*get_thm(right);
        Symbol source=definition_term(s,boolean.Pair,a.f,b.f);
        Theorem target=proof_app(boolean.Pair,a.out,b.out);
        Theorem d=source==boolean.Pair?proof_refl(boolean.Pair):theory_node(source).definition;
        return compose(d,left,right,target);
    }
};
}
BitTupleReadback bit_tuple_readback(DefinitionState* s,const std::vector<Symbol>& leaves,bool rounded,bool application) {
    Reader r{s,rounded,{}};
    Symbol root=bit_tuple(s,leaves);
    if(leaves.empty()){
        r.result.packed=application?proof_app(boolean.False,root,Y):proof_refl(boolean.False);
        return r.result;
    }
    r.result.leaves.reserve(leaves.size());
    Theorem start=application?proof_app(X,root,Y):proof_refl(root);
    r.result.packed=r.walk(application?Symbol(X):root,start,leaves,0,leaves.size());
    return r.result;
}
}
