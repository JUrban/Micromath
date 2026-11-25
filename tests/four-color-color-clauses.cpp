#include "definitions/four-color/diagram-input.h"
#include "definitions/four-color/bit-tuple.h"
#include <chrono>
#include <iostream>
#include <string>
extern "C" {
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/finitary.h"
#include "prover/four-color/color-bits.h"
#include "prover/core/setup.h"
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "prover/core/lemma-store.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
#include "prover/logic/guarded.h"
#include "axiom-declarations.h"
#include "snapshot.h"
}
int main(int argc,char**argv) {
    if(argc<3||argc>4){std::cerr<<"Usage: color-clauses PREFIX VERTICES [--wrong-sign|--onehot]\n";return 2;}
    std::string mode=argc==4?argv[3]:"";bool corrupt=mode=="--wrong-sign",onehot=mode=="--onehot";
    theory_require(mode.empty()||corrupt||onehot,"clause test mode");
    unsigned n=std::stoul(argv[2]);theory_require(n>=4&&n<=100,"clause test size");
    theory_require(init(),"kernel init");axioms_init();TheoremMetadata metadata{};
    size_t count;const AxiomIdentifier*ids=axiom_identifiers(&count);
    for(size_t i=0;i<count;++i)if(!ids[i].theorem)
        theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
    prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
    lemma_store_begin(&metadata,false);proof_recipes_begin_standard(256,true);
    std::vector<Symbol> values=fourcolor::bit_tuple_projections(s,Y,n,false),bits;
    // Inputs depend on both variables, include repeated terms, and are not
    // assumed to be colors. Every clause must use the same totalized codec.
    for(unsigned v=0;v<n;++v){values[v]=term(boolean.Pair,X,values[v]);
        if(v&&v%3==0)values[v]=values[0];
        bits.push_back(unary(require_color_low(s),values[v]));
        bits.push_back(unary(require_color_high(s),values[v]));}
    std::vector<std::pair<unsigned,unsigned>> edges;std::vector<std::vector<int64_t>> rows;
    for(unsigned v=1;v<n;++v){edges.push_back({v-1,v});
        for(unsigned c=0;c<4;++c){int64_t a=4*(v-1)+c+1,b=4*v+c+1;
            rows.push_back({-a,-b});rows.push_back({-a,b});rows.push_back({a,-b});}}
    edges.push_back({0,3});
    if(onehot){rows.clear();for(unsigned v=0;v<n;++v){
        int64_t base=4*v+1;rows.push_back({base,base+1,base+2,base+3});
        for(unsigned i=0;i<4;++i)for(unsigned j=i+1;j<4;++j)rows.push_back({-(base+i),-(base+j)});
    }}
    fourcolor::ExtensionCode code(s,n,{0,1,2,3},edges);
    fourcolor::DiagramInput input(code,n,{0,1,2,3},rows);auto body=input.from_bits(code,bits);
    Symbol challenge=boolean.True,normal=require_to_four_color(s);
    if(onehot){for(Symbol clause:body.clauses)challenge=term(boolean.And,challenge,clause);}
    else for(unsigned v=1;v<n;++v){Symbol a=unary(normal,values[v-1]),b=unary(normal,values[v]);
        Symbol equal=eq_value(a,b),different=unary(boolean.Not,equal);
        for(unsigned c=0;c<4;++c)for(unsigned j=0;j<3;++j){
            size_t index=12*(v-1)+3*c+j;Symbol claim=body.clauses[index];
            if(corrupt&&index==0)claim=unary(boolean.Not,claim);
            Symbol implication=term(boolean.Impl,j?equal:different,claim);
            challenge=term(boolean.And,challenge,implication);}}
    theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);
    theorem_metadata_set_role(&metadata,"challenge",challenge);std::string prefix=argv[1];
    FILE*f=fopen((prefix+".umd").c_str(),"wb");theory_require(f,"open challenge");
    bool ok=dump_theorem_snapshot_metadata(f,&metadata);int closed=fclose(f);theory_require(ok&&!closed,"write challenge");
    f=fopen((prefix+".ump").c_str(),"wb");theory_require(f&&record_proof_begin(f),"start proof");
    auto start=std::chrono::steady_clock::now();FourColorClauseLemmas lemmas{};Theorem onehot_rows[7];
    if(onehot)four_color_onehot_prepare(s,onehot_rows);else lemmas=four_color_clauses_prepare(s);
    uint64_t preparation=record_proof_input_steps();Theorem result=proof_refl(boolean.True);
    uint64_t instances=0,assembly=0;
    if(onehot){for(Symbol value:values)for(Theorem schema:onehot_rows){
        auto before=record_proof_input_steps();Theorem t=four_color_clauses_instance(schema,value,value);
        instances+=record_proof_input_steps()-before;before=record_proof_input_steps();
        result=proof_trans(proof_symm(bool_and_idempotent(boolean.True)),proof_congruence(boolean.And,result,proof_equation(t)));
        assembly+=record_proof_input_steps()-before;
    }}else for(unsigned v=1;v<n;++v){
        for(unsigned c=0;c<4;++c){Theorem schemas[3]={lemmas.edge[c],lemmas.contract[c][0],lemmas.contract[c][1]};
            for(Theorem schema:schemas){
                auto before=record_proof_input_steps();
                Theorem t=four_color_clauses_instance(schema,values[v-1],values[v]);
                instances+=record_proof_input_steps()-before;before=record_proof_input_steps();
                Theorem together=proof_congruence(boolean.And,result,proof_equation(t));
                result=proof_trans(proof_symm(bool_and_idempotent(boolean.True)),together);
                assembly+=record_proof_input_steps()-before;
            }}
    }
    ThmBody h=*get_thm(result);theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"exact input clauses");
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    theory_require(record_proof_end(),"end proof");long bytes=ftell(f);theory_require(!fclose(f),"close proof");
    std::cout<<"{\"vertices\":"<<n<<",\"clauses\":"<<rows.size()<<",\"preparation\":"<<preparation
        <<",\"instances\":"<<instances<<",\"assembly\":"<<assembly
        <<",\"generated\":"<<record_proof_input_steps()<<",\"exported\":"<<record_proof_steps()
        <<",\"bytes\":"<<bytes<<",\"seconds\":"<<seconds<<",\"theorem_slots\":"<<get_thm_used_space()<<"}\n";
}
