#include "prover/four-color/input-compiler.h"
#include "definitions/four-color/bit-tuple.h"
#include <chrono>
#include <iostream>
#include <string>
extern "C" {
#include "prover/core/setup.h"
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "prover/core/lemma-store.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include "axiom-declarations.h"
#include "snapshot.h"
}
int main(int argc,char**argv){
    if(argc<3||argc>4){std::cerr<<"Usage: four-color-input-compiler PREFIX VERTICES [--empty-clauses|--short-bits|--wrong-leaf]\n";return 2;}
    std::string mode=argc==4?argv[3]:"";
    theory_require(mode.empty()||mode=="--empty-clauses"||mode=="--short-bits"||mode=="--wrong-leaf","compiler test mode");
    unsigned nv=std::stoul(argv[2]);theory_require(nv>=4&&nv<=100,"compiler test size");
    theory_require(init(),"initialize kernel");axioms_init();
    TheoremMetadata metadata{};size_t n;const AxiomIdentifier*ids=axiom_identifiers(&n);
    for(size_t i=0;i<n;++i)if(!ids[i].theorem)
        theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
    prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
    lemma_store_begin(&metadata,false);proof_recipes_begin_standard(256,true);
    std::vector<unsigned> ring={2,3,0,1};
    std::vector<std::pair<unsigned,unsigned>> edges={{0,1},{1,2},{2,3},{0,3}};
    for(unsigned v=4;v<nv;++v)edges.push_back({v,v-1});
    fourcolor::ExtensionCode code(s,nv,ring,edges);
    std::vector<std::vector<int64_t>> clauses;
    for(unsigned v=0;v<nv;++v){int64_t a=4*v+1;clauses.push_back({a,a+1,a+2,a+3});}
    for(auto [a,b]:edges)for(unsigned c=0;c<4;++c)
        clauses.push_back({-int64_t(4*a+c+1),-int64_t(4*b+c+1)});
    // Long clauses exercise shared DAG substitution, as well as both signs.
    for(unsigned v=1;v<nv;++v){std::vector<int64_t> row={-int64_t(4*v+3)};
        for(unsigned u=0;u<v;++u)row.push_back(4*u+2);
        clauses.push_back(row);}
    if(mode=="--empty-clauses")clauses.clear();
    fourcolor::DiagramInput input(code,nv,ring,clauses);
    std::vector<Symbol> bits[2];Symbol claims[2];
    for(unsigned k=0;k<2;++k){
        // Arbitrary inputs depend on both free variables and need not be
        // rounded. The second assignment deliberately repeats every leaf.
        bits[k]=fourcolor::bit_tuple_projections(s,k?Symbol(Y):Symbol(X),2*nv,false);
        if(k)for(Symbol& b:bits[k])b=boolean.Pair;
        Symbol tuple=fourcolor::bit_tuple(s,bits[k]);auto target=input.from_bits(code,bits[k]);
        claims[k]=term(equality_axioms.Eq,ctx_let(tuple,input.predicate),target.bad);
    }
    Symbol challenge=term(boolean.And,claims[0],claims[1]);
    theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);
    theorem_metadata_set_role(&metadata,"challenge",challenge);
    std::string prefix=argv[1];FILE*f=fopen((prefix+".umd").c_str(),"wb");theory_require(f,"open compiler dump");
    bool ok=dump_theorem_snapshot_metadata(f,&metadata);int closed=fclose(f);theory_require(ok&&!closed,"write compiler dump");
    f=fopen((prefix+".ump").c_str(),"wb");theory_require(f&&record_proof_begin(f),"start compiler proof");
    auto start=std::chrono::steady_clock::now();
    fourcolor::DiagramInputCompiler compiler(code,input);Theorem facts[2];
    if(mode=="--short-bits")bits[0].pop_back();
    if(mode=="--wrong-leaf")bits[0][0]=boolean.False;
    for(unsigned k=0;k<2;++k)facts[k]=proof_equation(eq_introduce(compiler.pack(bits[k])));
    Theorem truth=proof_symm(bool_and_idempotent(boolean.True));
    Theorem both=proof_congruence(boolean.And,facts[0],facts[1]);
    Theorem result=proof_trans(truth,both);ThmBody h=*get_thm(result);
    theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"compiler challenge");
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    theory_require(record_proof_end(),"finish compiler proof");long bytes=ftell(f);theory_require(!fclose(f),"close compiler proof");
    auto c=compiler.cost;
    std::cout<<"{\"vertices\":"<<nv<<",\"clauses\":"<<clauses.size()<<",\"context\":"<<c.context
        <<",\"body\":"<<c.body<<",\"readback\":"<<c.readback<<",\"substitution\":"<<c.substitution
        <<",\"applied_nodes\":"<<c.applied_nodes<<",\"generated\":"<<record_proof_input_steps()
        <<",\"exported\":"<<record_proof_steps()<<",\"bytes\":"<<bytes<<",\"seconds\":"<<seconds
        <<",\"theorem_slots\":"<<get_thm_used_space()<<"}\n";
}
