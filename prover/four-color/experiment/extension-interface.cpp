#include "shared-interfaces.h"
#include "extension-interface.h"
#include "application-frame.h"
#include "../bit-path.h"
#include <functional>
#include <algorithm>
#include <map>
#include <set>
#include <cstdlib>
#include <sstream>
extern "C" {
#include "prover/core/record.h"
#include "definitions/lists.h"
#include "definitions/four-color/interpreters.h"
#include "definitions/four-color/decoded.h"
#include "prover/logic/fol.h"
#include "prover/core/recipes.h"
#include "prover/logic/boolean-prover.h"
#include "prover/four-color/interpreter-laws.h"
#include "prover/four-color/support-coloring.h"
#include "prover/four-color/palette.h"
}
namespace fourcolor {
namespace {
struct Schema {
    mutable Theorem theorem=0;unsigned arity=0;bool rawTop=false;unsigned freezePrefix=0;bool shortCircuit=false;
    unsigned ordinary=0;FourColorInterpreter kind=FC_INTERPRETER_PATH;unsigned parameter=0;
    Symbol lhs=0,rhs=0,argument=0,head=0,tail=0;
};
Symbol out(Theorem t){return get_thm(t)->out;}
Theorem keep(Theorem t){return theory_retain(t);}
Theorem sub1(Theorem m,Theorem a,Theorem b,Theorem v){Theorem t=theory_scratch_reserve(1);theory_require(rule_substitute1(m,a,b,v,t),"extension template instance");return t;}
Theorem sub2(Theorem m,Theorem a,Theorem b,Theorem v){Theorem t=theory_scratch_reserve(1);theory_require(rule_substitute2(m,a,b,v,t),"extension application composition");return t;}
}
struct ExtensionInterface::Impl {
    ExtensionCode& code;Symbol boundary,occurrence,select,edge,checks,has[4],color[4],collision;
    Symbol expected=0,proper=0;Theorem result=0;DiagramAdmission admit;
    Schema selectLaw[3],checkLaw[4],hasLaw[4][3],collisionLaw[2],sound;
    bool declared=false,observers=false;unsigned raw=0;
    FourColorScans* scans=nullptr;Symbol tail=0,seeds=0,goodExpected=0,goodOp=0,goodView=0,seedOp=0,residualOp=0;
    Symbol compat[4]{},observer[24][4]{};Schema compatLaw[4][2],observerLaw[24][4][2],goodLaw,seedLaw[4],observeLaw[24];
    Theorem observed[24]{};
    std::map<std::array<Symbol,2>,Theorem> goodApplications;
    std::map<std::pair<Theorem,Symbol>,Schema> partial;
    std::set<Symbol> atomic;
    std::map<std::array<Symbol,4>,Theorem> applications;
    std::map<std::array<Symbol,3>,Theorem> units;
    std::map<Symbol,Theorem> closedValues;
    size_t closedValueLimit=32768;
    uint64_t witnessRequests=0,witnessSemanticCalls=0,witnessValueCalls=0;
    uint64_t closedRequests=0,closedHits=0,compiledApplications=0,compilePreparation=0,compileSpecialization=0;
    std::vector<Symbol> vocabulary;
    std::map<Symbol,std::pair<FourColorInterpreter,unsigned>> empty_operations;
    std::vector<Theorem> ordinary_interfaces;
    bool profile=std::getenv("MM4CT_PROFILE_GOODNESS")!=nullptr;
    bool sharingProfile=std::getenv("MM4CT_PROFILE_EXTENSION_SHARING")!=nullptr;
    uint64_t profileOwner=0,crossApplications=0,crossOwnCalls=0,profileUntracked=0;
    std::map<std::string,std::array<uint64_t,2>> crossCosts;
    // Equal compiled outputs do NOT permit reusing their different input
    // equations. This only measures candidates for a proved mask factorization.
    std::set<Symbol> compatibilityOutputs;
    uint64_t compatibilityCalls=0,compatibilityOwn=0,compatibilityDuplicateOwn=0;
    bool compileWitness=!(std::getenv("MM4CT_WITNESS_COMPILE")&&std::string(std::getenv("MM4CT_WITNESS_COMPILE"))=="0");
    uint64_t accounted=0,rebasing_calls=0,freezing_calls=0;
    uint64_t semantic_preparation_calls=0,semantic_interface_calls=0;
    std::map<std::string,std::array<uint64_t,2>> costs;
    std::string cost_label(Symbol op){
        if(op==select)return "bit lookup";
        if(op==checks)return "interior checks";
        if(op==collision)return "collision";
        if(op==seedOp)return "seeds";
        if(op==goodOp)return "goodness";
        for(unsigned c=0;c<4;++c){if(op==compat[c])return "compatibility";if(op==has[c])return "neighbor colors";if(op==color[c])return "color";}
        if(op==edge)return "edge";
        if(op==boolean.And||op==boolean.Or||op==boolean.Not)return "boolean";
        for(auto& palette:observer)for(Symbol f:palette)if(f==op)return "observation";
        return "ordinary";
    }
    explicit Impl(ExtensionCode& c,Symbol b,DiagramAdmission admission):code(c),boundary(b),admit(admission){
        if(sharingProfile){profile=true;profileOwner=++shared_interfaces.extension_profile_owner;}
        if(const char* setting=std::getenv("MM4CT_WITNESS_VALUE_CACHE")){
            char* end;errno=0;unsigned long long limit=std::strtoull(setting,&end,10);
            theory_require(!errno&&*setting&&*setting!='-'&&!*end&&limit<=32768,"witness Boolean cache limit (0..32768)");
            closedValueLimit=static_cast<size_t>(limit);
        }
        residualOp=defined(require_diagram_code_good(code.state));occurrence=defined(require_diagram_code_bad(code.state));select=defined(require_diagram_bit_at(code.state));checks=defined(require_diagram_interior_check(code.state));collision=defined(require_diagram_boundary_collision(code.state));
        for(unsigned c=0;c<4;++c){has[c]=defined(require_diagram_neighbor_color(code.state,c));Symbol l=t(select,p0(X),Y),h=t(select,p1(X),Y);color[c]=And(c&1?l:Not(l),c&2?h:Not(h));}
        Symbol a=p0(X),b0=p1(X),l=equal(t(select,p0(a),Y),t(select,p0(b0),Y)),h=equal(t(select,p1(a),Y),t(select,p1(b0),Y));edge=Not(And(l,h));
        empty_operations[checks]={FC_INTERPRETER_CHECK,0};
        empty_operations[collision]={FC_INTERPRETER_COLLISION,0};
        for(unsigned c=0;c<4;++c)empty_operations[has[c]]={FC_INTERPRETER_NEIGHBOR,c};
    }
    Symbol t(Symbol f,Symbol a,Symbol b){return term(f,a,b);}
    Symbol p0(Symbol a){return unary(boolean.P0,a);}Symbol p1(Symbol a){return unary(boolean.P1,a);}
    Symbol pair(Symbol a,Symbol b){return t(boolean.Pair,a,b);}Symbol cell(Symbol a,Symbol b){return t(code.cons,a,b);}
    Symbol Not(Symbol a){return unary(boolean.Not,a);}Symbol And(Symbol a,Symbol b){return t(boolean.And,a,b);}Symbol Or(Symbol a,Symbol b){return t(boolean.Or,a,b);}
    Symbol equal(Symbol a,Symbol b){return Or(And(a,b),And(Not(a),Not(b)));}
    Symbol defined(Symbol s){vocabulary.push_back(s);atomic.insert(s);return s;}
    Schema schema(unsigned n,const char* label,const std::function<std::pair<Symbol,Symbol>(const std::vector<Symbol>&)>& build,bool direct=false,unsigned ordinary=0){
        std::vector<Symbol> vars;Symbol v=X;for(unsigned i=2;i<n;++i){vars.push_back(p0(v));v=p1(v);}vars.push_back(v);if(n>1)vars.push_back(Y);
        auto [l,r]=build(vars);Symbol node=direct?r:l;auto def=theory_node(node).definition;ThmBody h=def?*get_thm(def):ThmBody{node,node,X,Y};
        if(ordinary){Schema s;s.arity=n;s.ordinary=ordinary;s.lhs=l;s.rhs=r;return s;}
        if(!direct){
            auto empty=empty_operations.find(h.f);
            if(h.x==boolean.False&&empty!=empty_operations.end()){
                Schema s; s.arity=n;s.ordinary=1;s.kind=empty->second.first;s.parameter=empty->second.second;
                s.lhs=l;s.rhs=r;s.argument=h.y;return s;
            }
            ThmBody word{};
            if(empty!=empty_operations.end()&&
               (h.f==checks||h.f==seedOp)&&binary(h.x,code.cons,word)&&word.y==boolean.False){
                Schema s;s.arity=n;s.ordinary=3;s.kind=empty->second.first;s.parameter=empty->second.second;
                s.lhs=l;s.rhs=r;s.argument=h.y;s.head=word.x;return s;
            }
            if(empty!=empty_operations.end()&&
               (h.f==checks||h.f==seedOp||h.f==collision||empty->second.first==FC_INTERPRETER_NEIGHBOR)&&binary(h.x,code.cons,word)){
                Schema s;s.arity=n;s.ordinary=4;s.kind=empty->second.first;s.parameter=empty->second.second;
                s.lhs=l;s.rhs=r;s.argument=h.y;s.head=word.x;s.tail=word.y;return s;
            }
            if(empty!=empty_operations.end()&&
               (empty->second.first==FC_INTERPRETER_COMPATIBILITY||empty->second.first==FC_INTERPRETER_OBSERVATION)&&binary(h.x,code.cons,word)){
                Schema s;s.arity=n;s.ordinary=6;s.kind=empty->second.first;s.parameter=empty->second.second;
                s.lhs=l;s.rhs=r;s.argument=h.y;s.head=word.x;s.tail=word.y;return s;
            }
            if(empty!=empty_operations.end()&&(h.f==checks||h.f==seedOp||empty->second.first==FC_INTERPRETER_NEIGHBOR)&&binary(h.x,code.concat,word)){
                Schema s;s.arity=n;s.ordinary=5;s.kind=empty->second.first;s.parameter=empty->second.second;
                s.lhs=l;s.rhs=r;s.argument=h.y;s.head=word.x;s.tail=word.y;return s;
            }
            if(goodOp&&h.f==goodOp){Schema s;s.arity=n;s.ordinary=2;s.lhs=l;s.rhs=r;return s;}
        }
        return {admit(direct?l:r,h.f,h.x,h.y,label),n};
    }
    void ensure(const Schema&s){
        if(s.theorem)return;
        for(unsigned i=0;i<3;++i)if(&s==&selectLaw[i]){s.theorem=four_color_path_native(code.state,i);return;}
        theory_require(s.ordinary!=0,"available interpreter proof");
        if(s.ordinary==8){
            Symbol carrier=p0(X),bits=p0(p1(X)),extra=p0(p1(p1(X))),trace=p1(p1(p1(X)));
            Theorem law=four_color_observation_exclusion(code.state,s.parameter);
            law=proof_equation(proof_template_instantiate(proof_equation(law),p0(carrier),args3(bits,extra,trace)));
            ThmBody root=*get_thm(theory_node(s.rhs).definition);
            ThmBody rest=*get_thm(theory_node(root.y).definition);
            Symbol inner=And(root.x,rest.x),atoms[]={root.x,rest.x,rest.y};
            // One shared adapter per palette; the compiled applications keep
            // their existing native False = G && (observer && residual) shape.
            law=proof_trans(law,fol_equal(get_thm(law)->f,inner));
            Theorem rearrange=boolean_equation(s.rhs,And(inner,rest.y),3,atoms);
            rearrange=proof_trans(rearrange,proof_congruence(boolean.And,proof_symm(law),proof_refl(rest.y)));
            rearrange=proof_trans(rearrange,boolean_equation(And(boolean.False,rest.y),boolean.False,1,&rest.y));
            s.theorem=keep(proof_as_application(proof_symm(rearrange),root.f,root.x,root.y));
            ordinary_interfaces.push_back(s.theorem);return;
        }
        if(s.ordinary==7){
            Symbol graph=p0(X),inside=p0(p1(X)),border=p1(p1(X));
            Theorem law=four_color_extension_exclusion(code.state);
            law=proof_equation(proof_template_instantiate(law,graph,pair(inside,border)));
            Symbol atoms[]={t(checks,p0(graph),inside),t(occurrence,graph,border),t(collision,p0(p1(graph)),pair(inside,border)),Y};
            Theorem weaken=boolean_tautology(t(boolean.Impl,get_thm(law)->f,s.rhs),4,atoms);
            law=proof_equation(bool_apply_implication(proof_as_application(weaken,boolean.Impl,get_thm(law)->f,s.rhs),law));
            ThmBody h=*get_thm(theory_node(s.rhs).definition);
            s.theorem=keep(proof_as_application(law,h.f,h.x,h.y));
            ordinary_interfaces.push_back(s.theorem);return;
        }
        Theorem semantic=0;
        if(s.ordinary==2){
            uint64_t before=record_proof_input_steps();
            semantic=four_color_model_semantic(code.state);
            semantic_preparation_calls+=record_proof_input_steps()-before;
        }
        Theorem law=s.ordinary==1?four_color_interpreter_empty(code.state,s.kind,s.parameter):
            s.ordinary==3?four_color_interpreter_singleton(code.state,s.kind,s.parameter):
            s.ordinary==4?four_color_interpreter_cons(code.state,s.kind,s.parameter):
            s.ordinary==5?four_color_interpreter_concat(code.state,s.kind,s.parameter):
            s.ordinary==6?(s.kind==FC_INTERPRETER_COMPATIBILITY?
                four_color_interpreter_compatibility_cons(code.state,s.parameter):
                four_color_observation_cons(code.state,s.parameter>>2,s.parameter&3)):
            four_color_model_definition(code.state);
        if(s.ordinary==2){
            // Semantic goodness = checked seeds OR semantic goodness. This
            // equation is proved from seed soundness, not its definition.
            uint64_t before=record_proof_input_steps();
            semantic=proof_equation(proof_template_instantiate(semantic,pair(boolean.P0,boolean.P1),Y));
            law=proof_trans(proof_symm(semantic),law);
            semantic_interface_calls+=record_proof_input_steps()-before;
        }
        if(s.ordinary==1)law=proof_equation(proof_template_instantiate(law,X,s.argument));
        if(s.ordinary==3)law=proof_equation(proof_template_instantiate(law,s.head,s.argument));
        if(s.ordinary==4||s.ordinary==5||s.ordinary==6)law=proof_equation(proof_template_instantiate(law,pair(s.head,s.tail),s.argument));
        law=proof_trans(fol_equal(s.lhs,get_thm(law)->out),law);
        if(s.ordinary==4&&s.kind==FC_INTERPRETER_COLLISION){
            Symbol row=require_diagram_collision_row(code.state);
            ThmBody d=*get_thm(theory_node(get_thm(law)->f).definition);
            Theorem definition=theory_node(row).definition;ThmBody rd=*get_thm(definition);
            Theorem a=proof_template_substitute(rd.x,s.head,s.argument),b=proof_template_substitute(rd.y,s.head,s.argument);
            Theorem expanded=proof_equation_symm(sub2(definition,a,b,proof_app(rd.f,out(a),out(b))));
            Symbol rowValue=boolean.False;
            for(unsigned c=4;c-->0;)rowValue=Or(And(t(has[c],p1(s.head),p0(s.argument)),t(color[c],p0(s.head),p1(s.argument))),rowValue);
            FolFold colors[4];for(unsigned c=0;c<4;++c)fol_unfold_begin(&colors[c],require_diagram_color_test(code.state,c));
            expanded=proof_trans(expanded,fol_equal(get_thm(expanded)->f,rowValue));
            for(unsigned c=4;c-->0;)fol_fold_end(&colors[c]);
            law=proof_trans(law,proof_congruence(boolean.Or,expanded,proof_refl(d.y)));
            std::vector<Symbol> atoms;
            std::function<void(Symbol)> leaves=[&](Symbol v){ThmBody h{};if(binary(v,boolean.Or,h)){leaves(h.x);leaves(h.y);}else if(v!=boolean.False)atoms.push_back(v);};
            leaves(get_thm(law)->f);
            law=proof_trans(law,boolean_equation(get_thm(law)->f,s.rhs,atoms.size(),atoms.data()));
        }
        law=proof_trans(law,fol_equal(get_thm(law)->f,s.rhs));
        ThmBody h=*get_thm(theory_node(s.lhs).definition);
        s.theorem=keep(proof_as_application(proof_symm(law),h.f,h.x,h.y));
        ordinary_interfaces.push_back(s.theorem);
    }
    Symbol pack(const std::vector<Symbol>& args){if(args.empty()){theory_require(false,"nonempty extension arguments");return boolean.False;}Symbol p=args.back();for(size_t i=args.size()-1;i-->0;)p=pair(args[i],p);return p;}
    bool binary(Symbol n,Symbol op,ThmBody& h){auto def=theory_node(n).definition;if(!def)return false;h=*get_thm(def);return h.f==op;}
    Theorem apply(Symbol f,Symbol x,Symbol y,ApplicationFrame& memo){
        auto old=memo.terms.find(f);if(old!=memo.terms.end())return old->second;
        TheoryNode n=theory_node(f);Theorem result;
        if(f<=Y||n.constant)result=memo.ordinary(f,x,y);
        else if(atomic.count(f)||!n.definition)result=eval(f,x,y);
        else {ThmBody h=*get_thm(n.definition);Theorem a=apply(h.x,x,y,memo),b=h.x==h.y?a:apply(h.y,x,y,memo);Theorem value=eval(h.f,out(a),out(b));result=sub2(n.definition,a,b,value);}
        memo.terms[f]=result;return result;
    }
    // Compile a closed path/row prefix once, leaving only runtime arguments.
    // These are ordinary specializations of the existing global theorem.
    // Short-circuit compatibility only using a proved false weight.
    Theorem instance(const Schema& s,const std::vector<Symbol>& args){
        ensure(s);
        theory_require(args.size()==s.arity,"extension schema arity");
        theory_require(s.freezePrefix<s.arity,"extension static prefix arity");
        bool closedPrefix=s.freezePrefix!=0;
        for(unsigned i=0;i<s.freezePrefix;++i)closedPrefix&=theory_node(args[i]).constant!=0;
        if(closedPrefix){
            std::vector<Symbol> fixed(args.begin(),args.begin()+s.freezePrefix);
            auto key=std::make_pair(s.theorem,pack(fixed));auto it=partial.find(key);
            if(it==partial.end()){
                uint64_t before=record_proof_input_steps();
                ScratchMark mark=theory_scratch_mark();std::vector<Symbol> vars;Symbol v=X;
                unsigned remaining=s.arity-s.freezePrefix;
                theory_require(remaining>0,"nonempty extension runtime arguments");
                for(unsigned i=2;i<remaining;++i){vars.push_back(p0(v));v=p1(v);}vars.push_back(v);
                if(remaining>1)vars.push_back(Y);
                std::vector<Symbol> inputs=fixed;inputs.insert(inputs.end(),vars.begin(),vars.end()-1);
                Theorem t=proof_application_instantiate_facts(s.theorem,pack(inputs),vars.back(),0,nullptr);
                it=partial.emplace(key,Schema{keep(t),s.arity-s.freezePrefix,s.rawTop,0,s.shortCircuit}).first;theory_scratch_reset(mark);
                freezing_calls+=record_proof_input_steps()-before;
            }
            return instance(it->second,std::vector<Symbol>(args.begin()+s.freezePrefix,args.end()));
        }
        Symbol x=args.size()==1?args[0]:pack(std::vector<Symbol>(args.begin(),args.end()-1)),y=args.size()==1?Symbol(Y):args.back();ThmBody h=*get_thm(s.theorem);
        ApplicationFrame memo;Theorem a=apply(h.x,x,y,memo),b=apply(h.y,x,y,memo),v;
        if(s.ordinary==2){
            // Only evaluate the seed arm. The semantic arm can be the same
            // node as goodOp itself: expanding it would recursively ask for
            // this same interpretation, rather than leaving the predicate
            // folded as intended.
            Theorem d=theory_node(h.out).definition;ThmBody z=*get_thm(d);
            theory_require(z.f==boolean.Or,"semantic seed interpretation disjunction");
            Theorem l=apply(z.x,x,y,memo);
            Theorem gd=theory_node(z.y).definition;
            theory_require(gd!=0,"semantic interpretation residual definition");
            ThmBody gh=*get_thm(gd);
            theory_require(gh.f==residualOp,"semantic interpretation residual head");
            Theorem ga=memo.ordinary(gh.x,x,y),gb=memo.ordinary(gh.y,x,y);
            Theorem r=sub2(gd,ga,gb,memo.ordinary(gh.f,out(ga),out(gb)));
            v=sub2(d,l,r,eval(boolean.Or,out(l),out(r)));
        }else if(s.rawTop||s.shortCircuit){Theorem d=theory_node(h.out).definition;ThmBody z=*get_thm(d);Theorem l=apply(z.x,x,y,memo);
            Theorem r=s.shortCircuit&&out(l)==boolean.False?memo.ordinary(z.y,x,y):apply(z.y,x,y,memo);
            Theorem value=s.rawTop?memo.ordinary(z.f,out(l),out(r)):eval(z.f,out(l),out(r));v=sub2(d,l,r,value);}
        else v=apply(h.out,x,y,memo);
        return sub1(s.theorem,a,b,v);
    }
    Theorem eval(Symbol op,Symbol a,Symbol b){
        auto key=std::array<Symbol,4>{op,a,b,raw};auto old=applications.find(key);if(old!=applications.end())return old->second;
        uint64_t before=profile?record_proof_input_steps():0,children=accounted;
        ScratchMark mark=theory_scratch_mark();Theorem result=0;ThmBody node{};
        bool witnessOperation=op==checks;
        for(Symbol f:has)witnessOperation|=op==f;
        // Compile a fixed graph operation with a free coloring once. Its
        // semantic expression is then specialized directly, avoiding another
        // traversal through the graph/list interpreter for every witness.
        if(compileWitness&&witnessOperation&&b!=X&&theory_node(a).constant&&theory_node(b).constant){
            uint64_t start=record_proof_input_steps();++compiledApplications;
            Theorem generic=eval(op,a,X);ThmBody h=*get_thm(generic);
            compilePreparation+=record_proof_input_steps()-start;start=record_proof_input_steps();
            ApplicationFrame memo;
            if(op==checks)++raw; // Preserve the exact unevaluated edge checks.
            Theorem value=apply(h.out,b,Y,memo);
            if(op==checks)--raw;
            result=sub1(generic,memo.ordinary(a,b,Y),memo.ordinary(X,b,Y),value);
            compileSpecialization+=record_proof_input_steps()-start;
        }
        if(!result&&op==select){
            if(a==boolean.False)result=instance(selectLaw[0],{b});
            else {theory_require(binary(a,code.cons,node)&&(node.x==boolean.False||node.x==boolean.True),"binary diagram path");result=instance(selectLaw[node.x==boolean.True?2:1],{node.y,b});}
        }else if(!result&&op==checks){
            if(a==boolean.False)result=instance(checkLaw[0],{b});
            else if(binary(a,code.cons,node))result=node.y==boolean.False?instance(checkLaw[3],{node.x,b}):instance(checkLaw[1],{node.x,node.y,b});
            else {theory_require(binary(a,code.concat,node),"interior edge tree");result=instance(checkLaw[2],{node.x,node.y,b});}
        }else if(!result&&op==collision){
            if(a==boolean.False)result=instance(collisionLaw[0],{b});
            else {theory_require(binary(a,code.cons,node),"boundary groups list");Symbol tail=node.y;ThmBody g{};theory_require(binary(node.x,boolean.Pair,g),"boundary group record");result=instance(collisionLaw[1],{g.x,g.y,tail,b});}
        }else if(!result)for(unsigned c=0;c<4;++c)if(op==has[c]){
            if(a==boolean.False)result=instance(hasLaw[c][0],{b});
            else if(binary(a,code.cons,node))result=instance(hasLaw[c][1],{node.x,node.y,b});
            else {theory_require(binary(a,code.concat,node),"neighbor tree");result=instance(hasLaw[c][2],{node.x,node.y,b});}
        }
        if(!result&&observers)result=eval_observer(op,a,b);
        if(!result&&(op==edge||op==color[0]||op==color[1]||op==color[2]||op==color[3])){
            if(op==edge)++raw;
            ThmBody h=*get_thm(theory_node(op).definition);ApplicationFrame memo;
            Theorem x=apply(h.x,a,b,memo),y=h.x==h.y?x:apply(h.y,a,b,memo);Theorem v=eval(h.f,out(x),out(y));result=sub2(theory_node(op).definition,x,y,v);
            if(op==edge)--raw;
        }
        if(!result&&!raw&&(op==boolean.And||op==boolean.Or)){
            unsigned side=a==boolean.False||a==boolean.True?0:1;Symbol fixed=side?b:a,arg=side?a:b;
            if(fixed==boolean.False||fixed==boolean.True){
                auto key=std::array<Symbol,3>{op,side,fixed};Theorem& law=units[key];
                if(!law){Symbol l=side?Symbol(X):fixed,r=side?fixed:Symbol(X),dest=op==boolean.And?(fixed==boolean.False?fixed:Symbol(X)):(fixed==boolean.True?fixed:Symbol(X));Symbol atoms[]={X};law=keep(proof_as_application(boolean_equation(dest,t(op,l,r),1,atoms),op,l,r));}
                ThmBody h=*get_thm(law);Theorem x=proof_app(h.x,arg,Y),y=h.x==h.y?x:proof_app(h.y,arg,Y),v=h.out==h.x?x:proof_app(h.out,arg,Y);result=sub1(law,x,y,v);
            }
        }
        if(!result&&!raw&&op==boolean.Not&&(a==boolean.False||a==boolean.True)&&a==b){
            Symbol dest=a==boolean.False?boolean.True:boolean.False;
            result=proof_as_application(boolean_equation(dest,t(op,a,b),0,nullptr),op,a,b);
        }
        if(!result)result=proof_app(op,a,b);
        ThmBody h=*get_thm(result);if(h.f!=op||h.x!=a||h.y!=b){theory_diagnose_theorem("native result",result);theory_diagnose_terms("native wanted",term(op,a,b),term(h.f,h.x,h.y));}
        theory_require(h.f==op&&h.x==a&&h.y==b,"extension native endpoints");
        result=keep(result);applications[key]=result;theory_scratch_reset(mark);
        if(profile){uint64_t own=record_proof_input_steps()-before-(accounted-children);auto& row=costs[cost_label(op)];++row[0];row[1]+=own;accounted+=own;
            if(sharingProfile){
                if(cost_label(op)=="compatibility"){
                    ++compatibilityCalls;compatibilityOwn+=own;
                    if(!compatibilityOutputs.insert(h.out).second)compatibilityDuplicateOwn+=own;
                }
                auto& seen=shared_interfaces.extension_profile_seen;auto found=seen.find(key);
                if(found!=seen.end()&&found->second!=profileOwner){
                    ++crossApplications;crossOwnCalls+=own;
                    auto& repeated=crossCosts[cost_label(op)];++repeated[0];repeated[1]+=own;
                }else if(found==seen.end()){
                    if(seen.size()<262144)seen.emplace(key,profileOwner);else ++profileUntracked;
                }
            }
        }
        return result;
    }
    Theorem closed_value(Symbol expression){
        ++closedRequests;auto old=closedValues.find(expression);if(old!=closedValues.end()){++closedHits;return old->second;}
        ScratchMark mark=theory_scratch_mark();Theorem result;
        if(expression==boolean.True||expression==boolean.False)result=proof_refl(expression);
        else{
            Theorem definition=theory_node(expression).definition;
            theory_require(definition!=0,"closed witness Boolean definition");
            ThmBody h=*get_thm(definition);
            theory_require(h.f==boolean.And||h.f==boolean.Or||h.f==boolean.Not,"closed witness Boolean operation");
            Theorem a=closed_value(h.x),b=h.x==h.y?a:closed_value(h.y);
            result=sub2(definition,a,b,eval(h.f,out(a),out(b)));
        }
        ThmBody h=*get_thm(result);
        theory_require((h.out==boolean.True||h.out==boolean.False)&&h.f==expression&&h.x==X&&h.y==Y,"closed witness value endpoints");
        // A graph-local bounded DAG cache. Stop retaining when full; all
        // uncached results still have their caller's ordinary scratch lifetime.
        if(closedValues.size()<closedValueLimit){result=keep(result);closedValues.emplace(expression,result);theory_scratch_reset(mark);return result;}
        return theory_scratch_return(mark,result);
    }
    void activate(){
        if(observers){fol_prove_unary(tail);fol_prove_unary(four_color_scan_empty(scans));for(unsigned c=0;c<3;++c)fol_prove_unary(four_color_scan_selector(scans,c));}
        for(Symbol f:vocabulary)proof_recipes_add_constructor(f);
        for(Symbol f:{boolean.Not,boolean.And,boolean.Or,boolean.Impl,boolean.Pair,boolean.P0,boolean.P1,code.cons,code.concat,edge,color[0],color[1],color[2],color[3]}){
            atomic.insert(f);
            proof_recipes_add_constructor(f);
        }
    }
    void declare(){
        if(declared)return;
        declared=true;
        prepare_bit_path_definitions(code.state);BitPathLemmas paths{};
        selectLaw[0]={paths.empty,1};selectLaw[1]={paths.left,2};selectLaw[2]={paths.right,2};
        checkLaw[0]=schema(1,"extension checks empty (global)",[&](auto a){return std::make_pair(t(checks,boolean.False,a[0]),boolean.True);});
        checkLaw[1]=schema(3,"extension checks cons (global)",[&](auto a){return std::make_pair(t(checks,cell(a[0],a[1]),a[2]),And(t(edge,a[0],a[2]),t(checks,a[1],a[2])));});
        checkLaw[3]=schema(2,"extension checks singleton (global)",[&](auto a){return std::make_pair(t(checks,cell(a[0],boolean.False),a[1]),t(edge,a[0],a[1]));});
        checkLaw[2]=schema(3,"extension checks concat (global)",[&](auto a){return std::make_pair(t(checks,t(code.concat,a[0],a[1]),a[2]),And(t(checks,a[0],a[2]),t(checks,a[1],a[2])));});
        for(unsigned c=0;c<4;++c){
            hasLaw[c][0]=schema(1,"extension neighbors empty (global)",[&,c](auto a){return std::make_pair(t(has[c],boolean.False,a[0]),boolean.False);});
            hasLaw[c][1]=schema(3,"extension neighbors cons (global)",[&,c](auto a){return std::make_pair(t(has[c],cell(a[0],a[1]),a[2]),Or(t(color[c],a[0],a[2]),t(has[c],a[1],a[2])));});
            hasLaw[c][2]=schema(3,"extension neighbors concat (global)",[&,c](auto a){return std::make_pair(t(has[c],t(code.concat,a[0],a[1]),a[2]),Or(t(has[c],a[0],a[2]),t(has[c],a[1],a[2])));});
        }
        collisionLaw[0]=schema(1,"extension collision empty (global)",[&](auto a){return std::make_pair(t(collision,boolean.False,a[0]),boolean.False);});
        collisionLaw[1]=schema(4,"extension collision group (global)",[&](auto a){Symbol result=t(collision,a[2],a[3]);
            for(unsigned c=4;c-->0;){Symbol present=t(has[c],a[1],p0(a[3])),boundary=t(color[c],a[0],p1(a[3]));result=Or(And(present,boundary),result);}
            return std::make_pair(t(collision,cell(pair(a[0],a[1]),a[2]),a[3]),result);});
        // Compile fixed paths and graph rows once, leaving the coloring in X.
        // Repeated colorings then use unary native templates rather than
        // repeatedly projecting the same closed row from an argument tuple.
        if(!std::getenv("MM4CT_RUNTIME_SHAPES")){
            selectLaw[1].freezePrefix=selectLaw[2].freezePrefix=1;
            checkLaw[1].freezePrefix=checkLaw[2].freezePrefix=2;
            checkLaw[3].freezePrefix=1;
            for(auto& laws:hasLaw)laws[1].freezePrefix=laws[2].freezePrefix=2;
            collisionLaw[1].freezePrefix=3;
        }
        sound=schema(4,"extension exclusion for arbitrary diagram and coloring (global)",[&](auto a){Symbol checked=t(checks,p0(a[0]),a[1]),conflict=t(collision,p0(p1(a[0])),pair(a[1],a[2]));
            Symbol bad=And(t(occurrence,a[0],a[2]),a[3]);Symbol conclusion=t(boolean.Impl,bad,conflict);
            return std::make_pair(boolean.True,t(boolean.Impl,checked,conclusion));},true,7);
    }
    // These are interpreters of finite graph/seed data, not a per-graph axiom
    // factory. The recursive equations below are uniform in every data field.
    // Keep native scan outputs folded when specializing their trace argument.
    Symbol args3(Symbol a,Symbol b,Symbol c){return pair(a,pair(b,c));}
    // The exclusion theorem is uniform over a genuinely nonempty boundary.
    // Its carrier stores (head,tail) where the model normally stores the list.
    // Instantiation reconstructs that list with cons, so nonemptiness is part
    // of the mathematical statement, not a host assertion or length scan.
    Symbol nonempty_observation_model(Symbol carrier){
        Symbol g=p0(carrier),split=p0(p1(g));
        return pair(pair(p0(g),pair(cell(p0(split),p1(split)),p1(p1(g)))),p1(carrier));
    }
    Symbol cases(const std::array<Symbol,3>& a){return Or(a[0],Or(a[1],a[2]));}
    Symbol trace_case(unsigned e,Symbol child,Symbol trace){return And(t(four_color_scan_selector(scans,e),trace,trace),child);}
    void declare_observers(FourColorScans* sc){
        scans=sc;tail=require_list_tail(code.state);observers=true;declare();
        atomic.insert(tail);atomic.insert(four_color_scan_empty(sc));
        for(unsigned c=0;c<3;++c)atomic.insert(four_color_scan_selector(sc,c));
        seedOp=defined(require_diagram_seed_evaluation(code.state));
        // Keep the existing (graph,seeds) carrier, but give every seed,
        // Kempe and observation interface the same semantic predicate.
        // Seeds occur only in its proved computational interpretation.
        goodOp=defined(t(residualOp,p0(X),Y));
        empty_operations[seedOp]={FC_INTERPRETER_SEED,0};
        for(unsigned c=0;c<4;++c)compat[c]=defined(require_diagram_seed_compatibility(code.state,c));
        for(unsigned c=0;c<4;++c)empty_operations[compat[c]]={FC_INTERPRETER_COMPATIBILITY,c};
        std::array<unsigned,4> colors{0,1,2,3};unsigned index=0;
        do {unsigned packed=0;for(unsigned c=0;c<4;++c)packed|=colors[c]<<(2*c);
            for(unsigned c=0;c<4;++c){observer[index][c]=defined(require_diagram_observation(code.state,packed,c));
                empty_operations[observer[index][c]]={FC_INTERPRETER_OBSERVATION,(packed<<2)|c};}
            ++index;
        }while(std::next_permutation(colors.begin(),colors.end()));
        for(unsigned c=0;c<4;++c){
            compatLaw[c][0]=schema(2,"observation compatibility empty (global)",[&,c](auto a){return std::make_pair(t(compat[c],boolean.False,pair(a[0],a[1])),c?boolean.False:t(four_color_scan_empty(sc),a[1],a[1]));});
            compatLaw[c][1]=schema(4,"observation compatibility group (global)",[&,c](auto a){
                Symbol tr=a[3],next=t(tail,tr,tr);std::array<Symbol,3> branches;
                for(unsigned e=0;e<3;++e)branches[e]=trace_case(e,t(compat[c^(e+1)],a[1],pair(a[2],next)),tr);
                Symbol weight=Not(t(has[c],p1(a[0]),a[2]));
                return std::make_pair(t(compat[c],cell(a[0],a[1]),pair(a[2],tr)),And(weight,cases(branches)));});
            compatLaw[c][1].freezePrefix=std::getenv("MM4CT_COMPAT_HEAD_ONLY")?1:2;
            compatLaw[c][1].shortCircuit=true;
        }
        seedLaw[0]=schema(3,"observation seeds empty (global)",[&](auto a){return std::make_pair(t(seedOp,boolean.False,args3(a[0],a[1],a[2])),boolean.False);});
        // Runtime is (graph,(unused,trace)), kept uniform with scan runtimes.
        seedLaw[1]=schema(3,"observation seeds cons (global)",[&](auto a){Symbol g=p0(a[2]),tr=p1(p1(a[2]));
            Symbol check=t(checks,p0(g),a[0]),cp=t(compat[0],p0(p1(g)),pair(a[0],tr));
            return std::make_pair(t(seedOp,cell(a[0],a[1]),a[2]),Or(And(check,cp),t(seedOp,a[1],a[2])));});
        seedLaw[2]=schema(3,"observation seeds concat (global)",[&](auto a){return std::make_pair(t(seedOp,t(code.concat,a[0],a[1]),a[2]),Or(t(seedOp,a[0],a[2]),t(seedOp,a[1],a[2])));});
        seedLaw[3]=schema(2,"observation seeds singleton (global)",[&](auto a){Symbol g=p0(a[1]),tr=p1(p1(a[1]));
            return std::make_pair(t(seedOp,cell(a[0],boolean.False),a[1]),And(t(checks,p0(g),a[0]),t(compat[0],p0(p1(g)),pair(a[0],tr))));});
        seedLaw[3].rawTop=true;
        goodLaw=schema(3,"observation goodness interpretation (global)",[&](auto a){return std::make_pair(t(goodOp,pair(a[0],a[1]),a[2]),Or(t(seedOp,a[1],args3(a[0],boolean.False,a[2])),t(residualOp,a[0],a[2])));});
        goodView=t(goodOp,X,p0(Y));
        std::array<unsigned,4> palette{0,1,2,3};unsigned p=0;
        do{
            for(unsigned c=0;c<4;++c){
                observerLaw[p][c][0]=schema(3,"observation boundary empty (global)",[&,p,c](auto a){return std::make_pair(t(observer[p][c],boolean.False,args3(a[0],a[1],a[2])),c?boolean.False:t(four_color_scan_empty(sc),a[2],a[2]));});
                observerLaw[p][c][1]=schema(5,"observation boundary group (global)",[&,p,c](auto a){Symbol tr=a[4],next=t(tail,tr,tr);std::array<Symbol,3> branches;
                    for(unsigned e=0;e<3;++e)branches[e]=trace_case(e,t(observer[p][c^(e+1)],a[1],args3(a[2],a[3],next)),tr);
                    Symbol weight=And(a[3],t(color[palette[c]],p0(a[0]),a[2]));
                    return std::make_pair(t(observer[p][c],cell(a[0],a[1]),args3(a[2],a[3],tr)),And(weight,cases(branches)));});
                observerLaw[p][c][1].rawTop=true;
            }
            observeLaw[p]=schema(5,"observation exclusion for nonempty diagram boundary (global)",[&,p](auto a){Symbol model=nonempty_observation_model(a[0]),g=p0(model),bad=And(t(occurrence,g,a[1]),a[2]);
                Symbol scan=t(observer[p][0],p0(p1(g)),args3(a[1],bad,a[3]));
                return std::make_pair(boolean.False,And(t(goodOp,model,a[3]),And(scan,a[4])));},true,8);
            observeLaw[p].parameter=palette[0]|(palette[1]<<2)|(palette[2]<<4)|(palette[3]<<6);
            ++p;
        }while(std::next_permutation(palette.begin(),palette.end()));
    }
    Theorem eval_observer(Symbol op,Symbol a,Symbol b){
        ThmBody h{};
        if(op==goodOp){theory_require(binary(a,boolean.Pair,h),"goodness graph/seed model");return instance(goodLaw,{h.x,h.y,b});}
        if(op==seedOp){
            if(a==boolean.False){theory_require(binary(b,boolean.Pair,h),"seed runtime");Symbol g=h.x;ThmBody k{};theory_require(binary(h.y,boolean.Pair,k),"seed runtime tail");return instance(seedLaw[0],{g,k.x,k.y});}
            if(binary(a,code.cons,h))return h.y==boolean.False?instance(seedLaw[3],{h.x,b}):instance(seedLaw[1],{h.x,h.y,b});
            theory_require(binary(a,code.concat,h),"seed code tree");return instance(seedLaw[2],{h.x,h.y,b});
        }
        int c=-1,p=-1;for(unsigned i=0;i<4;++i)if(op==compat[i])c=i;
        for(unsigned j=0;j<24;++j)for(unsigned i=0;i<4;++i)if(op==observer[j][i]){c=i;p=j;}
        if(c<0)return 0;
        theory_require(binary(b,boolean.Pair,h),"scan runtime");Symbol data=h.x,tr=h.y,guard=0;
        if(p>=0){theory_require(binary(tr,boolean.Pair,h),"observer runtime tail");guard=h.x;tr=h.y;}
        if(tr!=X){
            Symbol canon=p<0?pair(data,X):args3(data,guard,X);Theorem base=eval(op,a,canon);
            proof_recipes_add_constructor(out(base));
            uint64_t before=record_proof_input_steps();
            Theorem result=proof_application_instantiate_facts(base,tr,tr,0,nullptr);
            rebasing_calls+=record_proof_input_steps()-before;return result;
        }
        if(a==boolean.False)return p<0?instance(compatLaw[c][0],{data,tr}):instance(observerLaw[p][c][0],{data,guard,tr});
        theory_require(binary(a,code.cons,h),"scan groups list");
        return p<0?instance(compatLaw[c][1],{h.x,h.y,data,tr}):instance(observerLaw[p][c][1],{h.x,h.y,data,guard,tr});
    }

};
ExtensionInterface::ExtensionInterface(ExtensionCode& c,Symbol b,DiagramAdmission a):impl(new Impl(c,b,a)){}
ExtensionInterface::~ExtensionInterface(){for(Theorem t:impl->ordinary_interfaces)theory_release(t);for(auto [k,t]:impl->applications){(void)k;theory_release(t);}for(auto [k,t]:impl->closedValues){(void)k;theory_release(t);}for(auto [k,t]:impl->units){(void)k;theory_release(t);}for(auto [k,s]:impl->partial){(void)k;theory_release(s.theorem);}for(auto [k,t]:impl->goodApplications){(void)k;theory_release(t);}for(Theorem t:impl->observed)if(t)theory_release(t);if(impl->result)theory_release(impl->result);delete impl;}
Symbol ExtensionInterface::occurrence()const{return term(impl->occurrence,impl->code.graph,impl->boundary);}
void ExtensionInterface::prepare(Symbol check,Symbol conflict,Symbol proper,Symbol bad){
    auto& p=*impl;theory_require(!p.expected,"extension prepared once");p.proper=proper;
    Symbol conclusion=term(boolean.Impl,bad,conflict);p.expected=term(boolean.Impl,check,conclusion);p.declare();
}
Theorem ExtensionInterface::prove(){
    auto& p=*impl;if(p.result)return p.result;theory_require(p.expected,"extension interface prepared");
    uint64_t start=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();
    p.activate();
    Theorem raw=p.instance(p.sound,{p.code.graph,X,p.boundary,p.proper});ThmBody h=*get_thm(raw);
    Symbol actual=term(h.f,h.x,h.y);if(h.out!=boolean.True||actual!=p.expected)theory_diagnose_terms("extension compiled formula",p.expected,actual);
    theory_require(h.out==boolean.True&&actual==p.expected,"compiled extension matches exact graph SAT interface");
    p.result=keep(proof_equation(raw));calls=record_proof_input_steps()-start;theory_scratch_reset(mark);return p.result;
}
Symbol ExtensionInterface::residual()const{return term(impl->residualOp,impl->code.graph,X);}
Theorem ExtensionInterface::witness_check(Symbol coloring,Symbol predicate){
    auto& p=*impl;theory_require(p.declared&&!p.raw,"witness interface prepared");
    ScratchMark mark=theory_scratch_mark();uint64_t start=record_proof_input_steps();++p.witnessRequests;p.activate();
    ThmBody graph=*get_thm(theory_node(p.code.graph).definition);
    theory_require(graph.f==boolean.Pair,"witness graph record");
    Theorem interpreted=p.eval(p.checks,graph.x,coloring);
    theory_require(out(interpreted)==predicate,"witness predicate matches semantic checks");
    p.witnessSemanticCalls+=record_proof_input_steps()-start;start=record_proof_input_steps();
    Theorem result=p.closed_value(predicate);p.witnessValueCalls+=record_proof_input_steps()-start;
    return theory_scratch_return(mark,result);
}
std::string ExtensionInterface::witness_report()const{
    auto& p=*impl;std::ostringstream s;
    s<<"{\"requests\":"<<p.witnessRequests<<",\"semantic_calls\":"<<p.witnessSemanticCalls
     <<",\"value_calls\":"<<p.witnessValueCalls<<",\"boolean_requests\":"<<p.closedRequests
     <<",\"boolean_hits\":"<<p.closedHits<<",\"boolean_entries\":"<<p.closedValues.size()<<",\"boolean_limit\":"<<p.closedValueLimit
     <<",\"compiled_applications\":"<<p.compiledApplications<<",\"compile_preparation_calls\":"<<p.compilePreparation
     <<",\"compile_specialization_calls\":"<<p.compileSpecialization
     <<",\"semantic_preparation_calls\":"<<p.semantic_preparation_calls
     <<",\"semantic_interface_calls\":"<<p.semantic_interface_calls
     <<",\"sharing_profile\":"<<(p.sharingProfile?"true":"false")
     <<",\"cross_graph_applications\":"<<p.crossApplications
     <<",\"cross_graph_own_calls\":"<<p.crossOwnCalls
     <<",\"compatibility_applications\":"<<p.compatibilityCalls
     <<",\"compatibility_distinct_outputs\":"<<p.compatibilityOutputs.size()
     <<",\"compatibility_own_calls\":"<<p.compatibilityOwn
     <<",\"compatibility_duplicate_output_own_calls\":"<<p.compatibilityDuplicateOwn
     <<",\"sharing_profile_entries\":"<<shared_interfaces.extension_profile_seen.size()
     <<",\"sharing_profile_untracked\":"<<p.profileUntracked<<",\"cross_graph_costs\":{";
    bool first=true;for(auto& [label,row]:p.crossCosts){if(!first)s<<',';first=false;s<<'"'<<label<<"\":["<<row[0]<<','<<row[1]<<']';}
    s<<"}}";return s.str();
}
void ExtensionInterface::prepare_observations(FourColorScans* scans,Symbol seeds,Symbol good,Symbol proper){
    auto& p=*impl;p.seeds=seeds;p.goodExpected=good;p.proper=proper;p.declare_observers(scans);
}
Theorem ExtensionInterface::observation(unsigned palette,Symbol expected_filter){
    auto& p=*impl;theory_require(palette<24&&p.observers,"observation interface prepared");
    if(p.observed[palette])return p.observed[palette];
    uint64_t before=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();p.activate();
    ThmBody graph{},rest{},groups{};
    theory_require(p.binary(p.code.graph,boolean.Pair,graph)&&p.binary(graph.y,boolean.Pair,rest)&&
                   p.binary(rest.x,p.code.cons,groups),"observation exclusion requires a nonempty boundary constructor");
    Symbol splitGraph=p.pair(graph.x,p.pair(p.pair(groups.x,groups.y),rest.y));
    Symbol carrier=p.pair(splitGraph,p.seeds);Theorem raw=p.instance(p.observeLaw[palette],{carrier,p.boundary,p.proper,X,Y});
    ThmBody h=*get_thm(raw);Symbol expectedGood=p.goodExpected;
    if(h.x!=expectedGood)theory_diagnose_terms("observation compiled goodness",p.goodExpected,h.x);
    if(h.y!=expected_filter){
        Symbol a=expected_filter,b=h.y;
        for(unsigned depth=0;depth<6&&a!=b;++depth){theory_diagnose_terms("observation compiled filter",a,b);
            auto da=theory_node(a).definition,db=theory_node(b).definition;if(!da||!db)break;
            ThmBody aa=*get_thm(da),bb=*get_thm(db);if(aa.f!=bb.f){a=aa.f;b=bb.f;}else if(aa.x!=bb.x){a=aa.x;b=bb.x;}else{a=aa.y;b=bb.y;}}
    }
    theory_require(h.out==boolean.False&&h.f==boolean.And&&h.x==expectedGood&&h.y==expected_filter,"compiled observation exact endpoints");
    fol_prove_unary(p.goodExpected);
    Theorem diagonal=theory_lookup_definition(p.goodExpected,X,X);
    if(diagonal){Theorem equal=proof_symm(proof_equation(diagonal));raw=proof_rewrite_arguments(raw,equal,proof_refl(expected_filter));}
    p.observed[palette]=keep(raw);observation_calls+=record_proof_input_steps()-before;theory_scratch_reset(mark);return p.observed[palette];
}
Symbol ExtensionInterface::model()const{return term(boolean.Pair,impl->code.graph,impl->seeds);}
Symbol ExtensionInterface::goodness_operation()const{return impl->goodView;}
BitPathLemmas ExtensionInterface::path_lemmas()const{
    theory_require(impl->declared,"extension path prefix already declared");
    for(const auto& law:impl->selectLaw)impl->ensure(law);
    return {impl->selectLaw[0].theorem,impl->selectLaw[1].theorem,impl->selectLaw[2].theorem};
}
Theorem ExtensionInterface::goodness(Symbol trace,Symbol second){
    auto& p=*impl;auto key=std::array<Symbol,2>{trace,second};auto found=p.goodApplications.find(key);if(found!=p.goodApplications.end())return found->second;
    // Compile the model/view bridge once at (X,Y). Later traces only
    // instantiate that native application, rather than unpacking the view
    // and reconstructing the same bridge for every predecessor.
    if(trace!=X||second!=Y){
        Theorem law=goodness(X,Y);ThmBody h=*get_thm(law);
        uint64_t before=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();
        Theorem a=proof_app(h.x,trace,second),b=proof_app(h.y,trace,second);
        Theorem v=proof_app(h.out,trace,second);
        Theorem result=keep(sub1(law,a,b,v));
        p.goodApplications[key]=result;goodness_calls+=record_proof_input_steps()-before;
        theory_scratch_reset(mark);return result;
    }
    uint64_t before=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();p.activate();Symbol m=model();
    Theorem base=p.eval(p.goodOp,m,X);
    if(out(base)!=p.goodExpected)theory_diagnose_terms("compiled goodness",p.goodExpected,out(base));
    theory_require(out(base)==p.goodExpected,"compiled generic goodness endpoint");
    Theorem g=sub1(base,proof_app(m,trace,second),proof_app(X,trace,second),proof_app(p.goodExpected,trace,second));
    Symbol arg=p.pair(trace,second);Theorem d=theory_node(p.goodView).definition;ThmBody h=*get_thm(d);
    Theorem result=keep(sub2(d,proof_template_substitute(h.x,m,arg),proof_template_substitute(h.y,m,arg),g));
    uint64_t calls=record_proof_input_steps()-before;
    p.goodApplications[key]=result;goodness_calls+=calls;goodness_preparation_calls+=calls;
    if(p.profile){for(const auto& [label,row]:p.costs)fprintf(stderr,"Goodness profile: %s count=%llu own=%llu\n",label.c_str(),(unsigned long long)row[0],(unsigned long long)row[1]);fprintf(stderr,"Goodness subcosts: rebase=%llu freeze=%llu\n",(unsigned long long)p.rebasing_calls,(unsigned long long)p.freezing_calls);}
    theory_scratch_reset(mark);return result;
}
size_t ExtensionInterface::cached_applications()const{return impl->applications.size();}
}
