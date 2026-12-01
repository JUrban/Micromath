#include "prover/four-color/experiment/structure-proof.h"
#include "prover/four-color/semantic-input.h"
#include "prover/four-color/candidate-input.h"
#include "prover/four-color/bit-path.h"
#include "prover/four-color/experiment/boundary-input-laws.h"
#include "definitions/four-color/diagram-input.h"
#include <chrono>
#include <iostream>
#include <map>
#include <sys/resource.h>
extern "C" {
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/lists.h"
#include "definitions/set-theory.h"
#include "prover/four-color/internal.h"
#include "prover/four-color/color-bits.h"
#include "prover/core/setup.h"
#include "prover/core/library.h"
#include "prover/core/lemma-store.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "prover/logic/guarded.h"
#include "prover/sets/graphs.h"
#include "axiom-declarations.h"
#include "snapshot.h"
}

static void save_challenge(TheoremMetadata& metadata,const std::string& prefix,Symbol challenge){
 theorem_metadata_set_role(&metadata,"true",boolean.True);
 theorem_metadata_set_role(&metadata,"false",boolean.False);
 theorem_metadata_set_role(&metadata,"challenge",challenge);
 FILE*f=fopen((prefix+".umd").c_str(),"wb");theory_require(f,"open dump");
 bool ok=dump_theorem_snapshot_metadata(f,&metadata);int closed=fclose(f);
 theory_require(ok&&!closed,"write dump");
}

static void m6_samples(DefinitionState*s,TheoremMetadata& metadata,const std::string& prefix){
 Symbol zero=boolean.False,truth=boolean.True,vertices=set_singleton(zero);
 Symbol cons=require_list_cons(s),order=term(cons,zero,term(cons,zero,term(cons,zero,zero)));
 Symbol basis=term(boolean.Pair,vertices,order),apply=require_graph_apply(s);
 Symbol normalize=require_palette_order_coloring(s),normal=require_palette_normal(s);
 Symbol coloring[2],body[2],digit[2]={zero,four_color_digit(s,3)},claims[2],colorRead[2],palette[2];
 for(unsigned i=0;i<2;++i){
  body[i]=ctx_lift(digit[i]);
  coloring[i]=fun_graph(s,vertices,body[i]);
  colorRead[i]=eq_value(term(apply,coloring[i],zero),digit[i]);
  palette[i]=term(normal,order,term(normalize,basis,coloring[i]));
  claims[i]=both(colorRead[i],palette[i]);
 }
 const char *reductionName="map-contract-coloring-under-bound";
 const DefinitionChallenge *reduction=four_color_finitary_challenge(reductionName);
 Symbol statement=definition_require(s,&reduction->recipe),mapBound=term(boolean.Pair,X,Y);
 Symbol terminal=term(statement,mapBound,zero);
 Symbol challenge=both(both(claims[0],claims[1]),terminal);
 save_challenge(metadata,prefix,challenge);
 FILE*f=fopen((prefix+".ump").c_str(),"wb");
 theory_require(f&&record_proof_begin(f),"start palette proof");
 lemma_store_begin(&metadata,false);proof_cache_begin(65536);proof_cache_identities(65536);
 proof_recipes_enable_mathematical(true);
 Theorem checked[2];
 for(unsigned i=0;i<2;++i){
  Theorem member=logic_from_truth(truth,proof_equation_symm(set_singleton_contains(zero)));
  Theorem value=logic_from_truth(truth,proof_equation(fun_graph_value(s,vertices,body[i],zero)));
  Theorem read=logic_apply(value,member);
  read=logic_eq_transitive(read,logic_from_truth(truth,proof_equation(eq_introduce(fol_value(zero,body[i])))));
  read=fol_align_conclusion(read,colorRead[i]);
  Theorem theorem=four_color_finitary_fact(s,"palette-order-coloring-normal",basis,coloring[i]);
  Theorem normalized=logic_and_left(logic_and_right(logic_from_truth(truth,theorem)));
  checked[i]=bool_implications_conjoin(read,fol_align_conclusion(normalized,palette[i]));
 }
 Theorem empty=four_color_finitary_fact(s,reductionName,mapBound,zero);
 empty=fol_rewrite_reverse(logic_from_truth(truth,empty),opened(statement,mapBound,zero));
 Theorem result=logic_close(bool_implications_conjoin(bool_implications_conjoin(checked[0],checked[1]),empty));
 theory_require(get_thm(result)->f==challenge,"palette and empty reduction sample conclusions");
 theory_require(record_proof_end()&&!fclose(f),"export M6 samples");
}

int main(int argc,char**argv){try{
 if(argc<3||argc>4){std::cerr<<"Usage: semantic-input INPUT PREFIX [--wrong-prefix|--both-data|--candidate|--candidate-both-data|--m6-samples]\n";return 2;}
 std::string mode=argc==4?argv[3]:"";bool corrupt=mode=="--wrong-prefix";
 bool candidate=mode=="--candidate"||mode=="--candidate-both-data";
 bool samples=mode=="--m6-samples";
 theory_require(mode.empty()||corrupt||mode=="--both-data"||candidate||samples,"semantic input mode");
 theory_require(init(),"initialize kernel");axioms_init();TheoremMetadata metadata{};size_t n;
 const AxiomIdentifier*ids=axiom_identifiers(&n);
 for(size_t i=0;i<n;++i)if(!ids[i].theorem)theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
 prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
 proof_recipes_begin_standard(8192,false);std::string prefix=argv[2];
 if(samples){m6_samples(s,metadata,prefix);return 0;}
 if(candidate)fourcolor::prepare_bit_path_definitions(s);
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
 save_challenge(metadata,prefix,challenge);
 FILE*f=fopen((prefix+".ump").c_str(),"wb");theory_require(f&&record_proof_begin(f),"start proof");
 if(!lemma_store_active())lemma_store_begin(&metadata,false);
 auto start=std::chrono::steady_clock::now();proof_cache_begin(65536);proof_cache_identities(65536);
 Theorem structure=structure_prove(p);uint64_t structural=record_proof_input_steps();proof_recipes_enable_mathematical(true);
 fourcolor::SemanticInputStats cost;
 fourcolor::CandidateInputCost candidate_cost;Theorem result;
 if(candidate){auto laws=fourcolor::require_boundary_input_laws(s,{});
  result=fourcolor::compile_candidate_input(s,p,code,input,colors,laws,&candidate_cost);cost=candidate_cost.clauses;}
 else result=fourcolor::compile_semantic_input(s,p,colors,body,&cost);
 result=proof_equation(result);
 ThmBody h=*get_thm(result);theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"exact semantic input challenge");
 double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 theory_require(record_proof_end(),"finish proof");long bytes=ftell(f);theory_require(!fclose(f),"close proof");
 struct rusage usage{};theory_require(!getrusage(RUSAGE_SELF,&usage),"measure generator memory");
 std::cout<<"{\"vertices\":"<<values.size()<<",\"clauses\":"<<clauses.size()<<",\"admissions\":"<<structure_admission_count(p)
  <<",\"structural\":"<<structural<<",\"preparation\":"<<cost.preparation<<",\"onehot_calls\":"<<cost.onehot<<",\"edge_calls\":"<<cost.edges
  <<",\"palette_preparation\":"<<cost.palette_preparation<<",\"palette_calls\":"<<cost.palette<<",\"assembly\":"<<cost.assembly
  <<",\"boundary\":"<<candidate_cost.boundary<<",\"input_context\":"<<candidate_cost.context<<",\"packing\":"<<candidate_cost.packing<<",\"closure\":"<<candidate_cost.closure
  <<",\"generated\":"<<record_proof_input_steps()<<",\"exported\":"<<record_proof_steps()<<",\"bytes\":"<<bytes
  <<",\"seconds\":"<<seconds<<",\"slots\":"<<get_thm_used_space()<<",\"peak_rss_kib\":"<<usage.ru_maxrss<<"}\n";
 theory_release(structure);structure_destroy(p);return 0;
}catch(const std::exception&e){std::cerr<<"semantic-input: "<<e.what()<<'\n';return 1;}}
