#include "prover/four-color/experiment/structure-proof.h"
#include "prover/four-color/semantic-input.h"
#include "prover/four-color/candidate-input.h"
#include "prover/four-color/experiment/bit-path-laws.h"
#include "prover/four-color/experiment/boundary-input-laws.h"
#include "definitions/four-color/diagram-input.h"
#include <chrono>
#include <iostream>
#include <map>
#include <fstream>
#include <sstream>
#include <sys/resource.h>
extern "C" {
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/set-theory.h"
#include "prover/four-color/color-bits.h"
#include "prover/core/setup.h"
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/logic/guarded.h"
#include "axiom-declarations.h"
#include "snapshot.h"
}
static bool recording;
static unsigned boundary_admissions;
static std::ostringstream boundary_inventory;
static Theorem admit_boundary(Symbol out,Symbol f,Symbol x,Symbol y,const char*name){
 theory_require(!recording,"fixed boundary prefix before recording");Theorem t=theory_reserve(1);
 theory_require(_set_thm(out,f,x,y,t),"fixed boundary law");
 boundary_inventory<<name<<' '<<out<<' '<<f<<' '<<x<<' '<<y<<'\n';++boundary_admissions;return t;
}
int main(int argc,char**argv){try{
 if(argc<3||argc>4){std::cerr<<"Usage: semantic-input INPUT PREFIX [--wrong-prefix|--both-data|--candidate|--candidate-both-data]\n";return 2;}
 std::string mode=argc==4?argv[3]:"";bool corrupt=mode=="--wrong-prefix";
 bool candidate=mode=="--candidate"||mode=="--candidate-both-data";
 theory_require(mode.empty()||corrupt||mode=="--both-data"||candidate,"semantic input mode");
 theory_require(init(),"initialize kernel");axioms_init();TheoremMetadata metadata{};size_t n;
 const AxiomIdentifier*ids=axiom_identifiers(&n);
 for(size_t i=0;i<n;++i)if(!ids[i].theorem)theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
 prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
 proof_recipes_begin_standard(8192,false);std::string prefix=argv[2];
 fourcolor::BoundaryLemmas boundary_laws{};
 if(candidate){auto paths=fourcolor::declare_bit_path_laws(s,admit_boundary);
  boundary_laws=fourcolor::declare_boundary_input_laws(s,paths,admit_boundary);
  std::ofstream inventory(prefix+".boundary-assumptions");inventory<<boundary_inventory.str();theory_require(bool(inventory),"write boundary inventory");}
 auto*p=structure_prepare(s,metadata,argv[1],prefix,true,true,0,0,"","",true,false,false,true,true);
 auto data=structure_color_input(p);auto palette_data=structure_palette_input(p);
 Symbol colors=Y;if(mode=="--both-data"||mode=="--candidate-both-data")colors=term(boolean.Pair,X,Y);
 Symbol at=require_graph_apply(s),coloring=require_graph_contract_coloring(s);
 Symbol graph_guard=term(coloring,term(boolean.Pair,data.graph,data.contract_set),colors);
 Symbol palette_guard=term(require_palette_normal(s),palette_data.order,colors),guard=term(boolean.And,graph_guard,palette_guard);
 std::vector<Symbol> values,bits;for(Symbol name:data.names){Symbol value=term(at,colors,name);values.push_back(value);
  bits.push_back(unary(require_color_low(s),value));bits.push_back(unary(require_color_high(s),value));}
 auto atom=[](unsigned v,unsigned c)->int64_t{return 4*v+c+1;};
 auto contracted=[&](unsigned a,unsigned b){for(auto[u,v]:data.contracts)if((a==u&&b==v)||(a==v&&b==u))return true;return false;};
 std::vector<std::vector<int64_t>> clauses;
 for(unsigned v=0;v<values.size();++v){clauses.push_back({atom(v,0),atom(v,1),atom(v,2),atom(v,3)});
  for(unsigned a=0;a<4;++a)for(unsigned b=a+1;b<4;++b)clauses.push_back({-atom(v,a),-atom(v,b)});}
 for(auto[a,b]:data.edges)if(!contracted(a,b))for(unsigned c=0;c<4;++c)clauses.push_back({-atom(a,c),-atom(b,c)});
 for(auto[a,b]:data.contracts)for(unsigned c=0;c<4;++c){clauses.push_back({-atom(a,c),atom(b,c)});clauses.push_back({atom(a,c),-atom(b,c)});}
 const auto&order=palette_data.indices;
 for(unsigned i=0;i<order.size();++i)for(unsigned c=1;c<4;++c){std::vector<int64_t> clause{-atom(order[i],c)};
  for(unsigned j=0;j<i;++j)clause.push_back(atom(order[j],c-1));
  clauses.push_back(clause);}
 if(corrupt)clauses.back().pop_back();
 fourcolor::ExtensionCode code(s,values.size(),data.ring,data.edges);
 fourcolor::DiagramInput input(code,values.size(),data.ring,clauses);auto body=input.from_bits(code,bits);
 Symbol challenge=term(boolean.Impl,guard,body.proper);
 if(candidate){Symbol args=term(boolean.Pair,code.graph,term(boolean.Pair,data.contract_set,palette_data.order));
  challenge=term(boolean.Impl,term(require_diagram_color_candidate(s),args,colors),unary(quantifiers.Exists,input.predicate));}
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",challenge);
 FILE*f=fopen((prefix+".umd").c_str(),"wb");theory_require(f,"open dump");bool ok=dump_theorem_snapshot_metadata(f,&metadata);int closed=fclose(f);theory_require(ok&&!closed,"write dump");
 f=fopen((prefix+".ump").c_str(),"wb");theory_require(f&&record_proof_begin(f),"start proof");
 recording=true;
 auto start=std::chrono::steady_clock::now();proof_cache_begin(65536);proof_cache_identities(65536);
 Theorem structure=structure_prove(p);uint64_t structural=record_proof_input_steps();proof_recipes_enable_mathematical(true);
 fourcolor::SemanticInputStats cost;
 fourcolor::CandidateInputCost candidate_cost;Theorem result;
 if(candidate){result=fourcolor::compile_candidate_input(s,p,code,input,colors,boundary_laws,&candidate_cost);cost=candidate_cost.clauses;}
 else result=fourcolor::compile_semantic_input(s,p,colors,body,&cost);
 result=proof_equation(result);
 ThmBody h=*get_thm(result);theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"exact semantic input challenge");
 double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 theory_require(record_proof_end(),"finish proof");long bytes=ftell(f);theory_require(!fclose(f),"close proof");
 struct rusage usage{};theory_require(!getrusage(RUSAGE_SELF,&usage),"measure generator memory");
 std::cout<<"{\"vertices\":"<<values.size()<<",\"clauses\":"<<clauses.size()<<",\"admissions\":"<<(structure_admission_count(p)+boundary_admissions)
  <<",\"structural\":"<<structural<<",\"preparation\":"<<cost.preparation<<",\"onehot_calls\":"<<cost.onehot<<",\"edge_calls\":"<<cost.edges
  <<",\"palette_preparation\":"<<cost.palette_preparation<<",\"palette_calls\":"<<cost.palette<<",\"assembly\":"<<cost.assembly
  <<",\"boundary\":"<<candidate_cost.boundary<<",\"input_context\":"<<candidate_cost.context<<",\"packing\":"<<candidate_cost.packing<<",\"closure\":"<<candidate_cost.closure
  <<",\"generated\":"<<record_proof_input_steps()<<",\"exported\":"<<record_proof_steps()<<",\"bytes\":"<<bytes
  <<",\"seconds\":"<<seconds<<",\"slots\":"<<get_thm_used_space()<<",\"peak_rss_kib\":"<<usage.ru_maxrss<<"}\n";
 theory_release(structure);structure_destroy(p);return 0;
}catch(const std::exception&e){std::cerr<<"semantic-input: "<<e.what()<<'\n';return 1;}}
