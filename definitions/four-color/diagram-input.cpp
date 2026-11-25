#include "diagram-input.h"
#include "bit-tuple.h"
extern "C" {
#include "decoded.h"
}
#include <functional>
namespace fourcolor {
DiagramInputBody DiagramInput::build(ExtensionCode& code,const std::vector<Symbol>& leaves,Symbol graph) const {
    DiagramInputBody result;
    auto& bits=result.bits;auto& atoms=result.atoms;auto& clauses=result.clauses;
    auto& proper=result.proper;auto& bad=result.bad;
    DefinitionState* s=code.state;
    auto sym=[&](const char* key){return definition_symbol(s,key);};
    const Symbol And=sym("bool.And"),Or=sym("bool.Or"),
        Not=sym("bool.Not"),bad_op=require_diagram_code_bad(s);
    auto app=[&](Symbol f,Symbol a,Symbol b){return definition_term(s,f,a,b);};
    auto unary=[&](Symbol f,Symbol a){return definition_unary(s,f,a);};
    std::function<Symbol(const std::vector<Symbol>&,size_t,size_t)> conjunction;
    conjunction=[&](const std::vector<Symbol>& a,size_t lo,size_t hi)->Symbol{
        if(lo==hi)return sym("bool.True");
        if(hi-lo==1)return a[lo];
        size_t mid=(lo+hi)/2;Symbol l=conjunction(a,lo,mid),r=conjunction(a,mid,hi);
        return app(And,l,r);
    };
    // Straight-line program shared by the binder, selected witness and
    // arbitrary packed inputs. Evaluation equations belong to the prover.
    bits.resize(vertices);atoms.resize(vertices);clauses.clear();
    for(unsigned v=0;v<vertices;++v){bits[v]={leaves[2*v],leaves[2*v+1]};
        for(unsigned c=0;c<4;++c){Symbol a=c&1?bits[v][0]:unary(Not,bits[v][0]);
            Symbol b=c&2?bits[v][1]:unary(Not,bits[v][1]);atoms[v][c]=app(And,a,b);}}
    auto literal=[&](int64_t x){
        definitions_require(x!=0&&x!=INT64_MIN,"diagram literal range");
        uint64_t i=x<0?uint64_t(-x):uint64_t(x);
        definitions_require(i<=4*uint64_t(vertices),"diagram literal vertex");
        Symbol a=atoms[(i-1)/4][(i-1)%4];return x<0?unary(Not,a):a;
    };
    for(const auto& row:input){definitions_require(!row.empty(),"diagram input clause");
        Symbol value=literal(row.back());
        for(size_t i=row.size()-1;i-->0;){Symbol l=literal(row[i]);value=app(Or,l,value);}
        clauses.push_back(value);
    }
    proper=conjunction(clauses,0,clauses.size());
    Symbol boundary=code.boundary_bits(bits,ring),occurrence=app(bad_op,graph,boundary);
    bad=app(And,occurrence,proper);
    return result;
}
DiagramInput::DiagramInput(ExtensionCode& code,unsigned nv,const std::vector<unsigned>& order,
                          const std::vector<std::vector<int64_t>>& clauses)
    :graph_code(code.graph),vertices(nv),ring(order),input(clauses) {
    definitions_require(vertices>0&&vertices<=100,"diagram input vertices");
    DefinitionState* s=code.state;
    auto sym=[&](const char* key){return definition_symbol(s,key);};
    Symbol lifted=definition_unary(s,sym("context.Lift"),code.graph);
    auto bound=bit_tuple_projections(s,sym("context.Bvar0"),2*vertices,true);
    predicate=build(code,bound,lifted).bad;
    witness=definition_unary(s,sym("quant.Choice"),predicate);
    Symbol exists=definition_unary(s,sym("quant.Exists"),predicate);
    excluded=definition_unary(s,sym("bool.Not"),exists);
    static_cast<DiagramInputBody&>(*this)=at(code,witness);
}
DiagramInputBody DiagramInput::at(ExtensionCode& code,Symbol root) const {
    auto bits=bit_tuple_projections(code.state,root,2*vertices,true);
    return build(code,bits,code.graph);
}
DiagramInputBody DiagramInput::from_bits(ExtensionCode& code,const std::vector<Symbol>& leaves) const {
    definitions_require(leaves.size()==2*vertices,"diagram compiler bit count");
    std::vector<Symbol> bits;bits.reserve(leaves.size());
    Symbol round=definition_symbol(code.state,"ite.RoundBool");
    for(Symbol leaf:leaves)bits.push_back(definition_unary(code.state,round,leaf));
    return build(code,bits,code.graph);
}
}
