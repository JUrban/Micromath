#include "input-compiler.h"
#include "diagram-input.h"
#include "bit-tuple.h"
#include <map>
extern "C" {
#include "definitions/four-color/decoded.h"
#include "prover/logic/fol.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
}
namespace fourcolor {
namespace {
Theorem sub2(Theorem d,Theorem a,Theorem b,Theorem value) {
    Theorem r=theory_scratch_reserve(1);
    theory_require(rule_substitute2(d,a,b,value,r),"input compiler composition");return r;
}
struct Application {
    Symbol root;
    std::map<Symbol,Theorem> memo;
    size_t nodes=0;
    Theorem apply(Symbol f) {
        auto it=memo.find(f);if(it!=memo.end())return it->second;
        ++nodes;TheoryNode node=theory_node(f);Theorem value;
        if(f<=Y||node.constant||!node.definition)value=proof_app(f,root,Y);
        else {
            ThmBody h=*get_thm(node.definition);
            Theorem a=apply(h.x),b=h.x==h.y?a:apply(h.y);
            Theorem v=proof_app(h.f,get_thm(a)->out,get_thm(b)->out);
            value=sub2(node.definition,a,b,v);
        }
        memo.emplace(f,value);return value;
    }
};
Theorem compose_rule(Symbol op,Symbol a,Symbol b,Symbol env) {
    unsigned mask;
    Theorem law=fol_fold_signature(op,&mask)?fol_fold_context(op,a,b,env):ctx_congruence(op,a,b,env);
    return proof_as_application(proof_symm(law),context.Comp,term(op,a,b),env);
}
Theorem compose_template(Symbol op) {
    ProofRecipe recipe{};recipe.name="4ct input pointwise composition.v1";
    recipe.arity=3;recipe.library=true;recipe.derive_for=compose_rule;recipe.parameter=op;
    return proof_recipe_library_template(&recipe);
}
// All nodes in the input program are pointwise Boolean operations, apart
// from bvar0 and the ONE lifted graph value. Use prepared native application
// laws, giving their instantiator the already proved child applications.
// Nothing inside the graph descriptor or diagramCodeBad is traversed here.
struct Body {
    Symbol environment,lifted;
    std::map<Symbol,Theorem> memo,rules;
    Theorem apply(Symbol node) {
        auto old=memo.find(node);if(old!=memo.end())return old->second;
        Theorem result;
        if(node==context.Bvar0||node==lifted||node==boolean.True||node==boolean.False){
            result=fol_compose(node,environment);
            result=proof_as_application(proof_symm(result),context.Comp,node,environment);
        }else {
            Theorem d=theory_node(node).definition;
            theory_require(d,"defined input program node");ThmBody h=*get_thm(d);
            auto rule=rules.find(h.f);
            theory_require(rule!=rules.end(),"input program uses prepared pointwise operation");
            Theorem facts[2]={apply(h.x),0};facts[1]=h.x==h.y?facts[0]:apply(h.y);
            Symbol arguments=term(boolean.Pair,h.x,h.y);
            result=proof_application_instantiate_facts(rule->second,arguments,environment,2,facts);
        }
        ThmBody h=*get_thm(result);
        theory_require(h.f==context.Comp&&h.x==node&&h.y==environment,"native input body composition");
        memo.emplace(node,result);return result;
    }
};
}
Theorem diagram_input_evaluate(DefinitionState* state,const DiagramInput& input,Symbol root,
                               Symbol expected,DiagramSelectionCost* cost) {
    ScratchMark mark=theory_scratch_mark();uint64_t start=record_proof_input_steps();
    DiagramSelectionCost measured;
    Symbol bad=require_diagram_code_bad(state);
    FolFold fold;fol_fold_begin(&fold,bad);(void)fol_fold_context(bad,X,Y,context.Id);
    FolFold round;fol_fold_begin(&round,conditional.RoundBool);
    (void)fol_fold_context(conditional.RoundBool,X,X,context.Id);
    Body evaluator{ctx_extend(root),ctx_lift(input.graph_code),{}, {}};
    for(Symbol op:{boolean.And,boolean.Or,boolean.Not,boolean.Pair,boolean.P0,boolean.P1,
                   conditional.RoundBool,bad})evaluator.rules.emplace(op,compose_template(op));
    measured.preparation=record_proof_input_steps()-start;start=record_proof_input_steps();
    Theorem value=evaluator.apply(input.predicate);
    value=proof_trans(proof_expand(context.Let,root,input.predicate),proof_equation_symm(value));
    value=proof_trans(value,fol_equal(get_thm(value)->f,expected));
    fol_fold_end(&round);fol_fold_end(&fold);
    measured.evaluation=record_proof_input_steps()-start;
    if(cost)*cost=measured;
    return theory_scratch_return(mark,value);
}
DiagramInputCompiler::DiagramInputCompiler(ExtensionCode& c,const DiagramInput& i):code(c),input(i) {
    ScratchMark mark=theory_scratch_mark();
    auto body=input.at(code,X);DiagramSelectionCost measured;
    value_template=theory_retain(diagram_input_evaluate(code.state,input,X,body.bad,&measured));
    cost.context=measured.preparation;cost.body=measured.evaluation;
    theory_scratch_reset(mark);
}
DiagramInputCompiler::~DiagramInputCompiler(){theory_release(value_template);}
Theorem DiagramInputCompiler::pack(const std::vector<Symbol>& bits) {
    ScratchMark mark=theory_scratch_mark();
    // Validate length and determine the exact consumer expression FIRST.
    auto target=input.from_bits(code,bits);
    Symbol root=bit_tuple(code.state,bits);
    uint64_t start=record_proof_input_steps();
    auto readback=bit_tuple_readback(code.state,bits,true,true);
    cost.readback+=record_proof_input_steps()-start;start=record_proof_input_steps();
    Application apply{root,{},0};
    for(Theorem t:readback.leaves){ThmBody h=*get_thm(t);
        theory_require(h.x==root&&h.y==Y,"compiler native projection facts");
        apply.memo.emplace(h.f,t);
    }
    ThmBody h=*get_thm(value_template);
    Theorem left=apply.apply(h.out),right=apply.apply(h.f);
    Theorem x=apply.apply(X),y=apply.apply(Y),instance=theory_scratch_reserve(1);
    theory_require(rule_substitute1(value_template,x,y,left,instance),"input compiler template instance");
    Theorem answer=theory_scratch_reserve(1),scratch=theory_scratch_reserve(2);
    unique_out(instance,right,answer,scratch);
    h=*get_thm(answer);
    theory_require(h.out==ctx_let(root,input.predicate)&&h.f==target.bad&&h.x==X&&h.y==Y,
                   "exact packed input compiler result");
    cost.substitution+=record_proof_input_steps()-start;cost.applied_nodes+=apply.nodes;
    return theory_scratch_return(mark,answer);
}
}
