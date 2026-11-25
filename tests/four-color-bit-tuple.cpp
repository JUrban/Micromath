#include "prover/four-color/bit-tuple.h"
#include <chrono>
#include <iostream>
#include <string>
extern "C" {
#include "prover/core/setup.h"
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
#include "prover/logic/eq.h"
#include "axiom-declarations.h"
#include "snapshot.h"
}
int main(int argc,char**argv){
    if(argc!=4){std::cerr<<"Usage: four-color-bit-tuple PREFIX COUNT raw|rounded\n";return 2;}
    size_t count=std::stoul(argv[2]);bool rounded=std::string(argv[3])=="rounded";
    theory_require(count<=4096&&(rounded||std::string(argv[3])=="raw"),"tuple test options");
    theory_require(init(),"initialize kernel");axioms_init();
    TheoremMetadata metadata{};size_t n;const AxiomIdentifier*ids=axiom_identifiers(&n);
    for(size_t i=0;i<n;++i)if(!ids[i].theorem)
        theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
    prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
    proof_recipes_begin_standard(256,false);
    // Include arbitrary functions, duplicate leaves, pair-valued leaves, and
    // constants. No freshness, pair eta, or roundedness premise is available.
    const Symbol samples[]={X,Y,boolean.Pair,boolean.P0,boolean.Not,X,boolean.False,boolean.True};
    std::vector<Symbol> leaves,expected;
    for(size_t i=0;i<count;++i){Symbol a=samples[i%8];leaves.push_back(a);
        expected.push_back(rounded?definition_unary(s,conditional.RoundBool,a):a);}
    Symbol root=fourcolor::bit_tuple(s,leaves);
    auto projections=fourcolor::bit_tuple_projections(s,root,count,rounded);
    Symbol actual=fourcolor::bit_tuple(s,projections),want=fourcolor::bit_tuple(s,expected);
    Symbol challenge=term(equality_axioms.Eq,want,actual);
    theorem_metadata_set_role(&metadata,"true",boolean.True);
    theorem_metadata_set_role(&metadata,"false",boolean.False);
    theorem_metadata_set_role(&metadata,"challenge",challenge);
    std::string prefix=argv[1];FILE*f=fopen((prefix+".umd").c_str(),"wb");
    theory_require(f,"open tuple dump");bool ok=dump_theorem_snapshot_metadata(f,&metadata);
    int closed=fclose(f);theory_require(ok&&!closed,"write tuple dump");
    f=fopen((prefix+".ump").c_str(),"wb");theory_require(f&&record_proof_begin(f),"start tuple proof");
    auto start=std::chrono::steady_clock::now();
    auto readback=fourcolor::bit_tuple_readback(s,leaves,rounded);
    uint64_t readback_calls=record_proof_input_steps();
    theory_require(readback.leaves.size()==count,"tuple leaf count");
    for(size_t i=0;i<count;++i){ThmBody h=*get_thm(readback.leaves[i]);
        theory_require(h.out==expected[i]&&h.f==projections[i]&&h.x==X&&h.y==Y,"exact tuple leaf equation");}
    ThmBody h=*get_thm(readback.packed);
    theory_require(h.out==want&&h.f==actual&&h.x==X&&h.y==Y,"exact packed tuple equation");
    Theorem t=proof_equation(eq_introduce(readback.packed));h=*get_thm(t);
    theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"tuple challenge");
    double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    theory_require(record_proof_end(),"finish tuple proof");long bytes=ftell(f);
    theory_require(!fclose(f),"close tuple proof");
    std::cout<<"{\"leaves\":"<<count<<",\"branches\":"<<readback.branches
        <<",\"readback_calls\":"<<readback_calls<<",\"generated\":"<<record_proof_input_steps()
        <<",\"exported\":"<<record_proof_steps()<<",\"bytes\":"<<bytes
        <<",\"seconds\":"<<seconds<<"}\n";
}
