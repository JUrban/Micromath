#include "prover/four-color/experiment/structure-proof.h"
#include <algorithm>
#include <chrono>
#include <iostream>
extern "C" {
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/functions.h"
#include "definitions/graphs.h"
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
int main(int argc,char**argv){try{
 if(argc<3||argc>4){std::cerr<<"Usage: semantic-edges INPUT PREFIX [--not-an-edge|--reverse-edges]\n";return 2;}
 std::string mode=argc==4?argv[3]:"";bool corrupt=mode=="--not-an-edge";
 theory_require(mode.empty()||corrupt||mode=="--reverse-edges","semantic edge test mode");
 theory_require(init(),"initialize kernel");axioms_init();TheoremMetadata metadata{};size_t n;
 const AxiomIdentifier*ids=axiom_identifiers(&n);
 for(size_t i=0;i<n;++i)if(!ids[i].theorem)theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
 prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
 proof_recipes_begin_standard(8192,false);std::string prefix=argv[2];
 auto*p=structure_prepare(s,metadata,argv[1],prefix,true,true,0,0,"","",true,false,false,true);
 auto data=structure_color_input(p);Symbol at=require_graph_apply(s),coloring=require_graph_contract_coloring(s);
 if(mode=="--reverse-edges")for(auto&[a,b]:data.edges)std::swap(a,b);
 Symbol guard=term(coloring,term(boolean.Pair,data.graph,data.contract_set),Y);
 std::vector<Symbol> values;for(Symbol name:data.names)values.push_back(term(at,Y,name));
 struct Row{unsigned a,b,c,direction;bool contract;};std::vector<Row> rows;
 Symbol clauses=boolean.True;
 for(auto[a,b]:data.edges){bool contracted=false;
  for(auto[u,v]:data.contracts)contracted|=(a==u&&b==v)||(a==v&&b==u);
  for(unsigned c=0;c<4;++c)for(unsigned dir=0;dir<(contracted?2u:1u);++dir){
   Symbol left=four_color_atom(s,values[a],c),right=four_color_atom(s,values[b],c);
   if(!dir)left=unary(boolean.Not,left);
   if(!contracted||dir)right=unary(boolean.Not,right);
   Symbol clause=term(boolean.Or,left,right);clauses=term(boolean.And,clauses,clause);
   rows.push_back({a,b,c,dir,contracted});}}
 Symbol challenge=term(boolean.Impl,guard,clauses);
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",challenge);
 FILE*f=fopen((prefix+".umd").c_str(),"wb");theory_require(f,"open dump");bool ok=dump_theorem_snapshot_metadata(f,&metadata);int closed=fclose(f);theory_require(ok&&!closed,"write dump");
 f=fopen((prefix+".ump").c_str(),"wb");theory_require(f&&record_proof_begin(f),"start proof");
 auto start=std::chrono::steady_clock::now();proof_cache_begin(65536);proof_cache_identities(65536);
 std::cerr<<"semantic-edges: checking structure\n";
 Theorem structure=structure_prove(p);uint64_t structural=record_proof_input_steps();
 proof_recipes_enable_mathematical(true);
 std::cerr<<"semantic-edges: preparing clause templates\n";
 auto lemmas=four_color_clauses_prepare(s);uint64_t preparation=record_proof_input_steps()-structural;
 std::cerr<<"semantic-edges: checking edge queries\n";
 if(corrupt)structure_color_edge(p,0,0,Y);
 Theorem result=logic_from_truth(guard,proof_refl(boolean.True));unsigned previous=~0u,previous_b=~0u;Theorem edge=0;
 uint64_t edge_calls=0,clause_calls=0;
 for(const auto&row:rows){auto before=record_proof_input_steps();
  if(previous!=row.a||previous_b!=row.b){edge=structure_color_edge(p,row.a,row.b,Y);previous=row.a;previous_b=row.b;}
  edge_calls+=record_proof_input_steps()-before;before=record_proof_input_steps();
  Theorem schema=row.contract?lemmas.contract[row.c][row.direction]:lemmas.edge[row.c];
  Theorem t=four_color_clauses_instance(schema,values[row.a],values[row.b]);
  t=bool_implication_transitive(edge,t);result=bool_implications_conjoin(result,t);
  clause_calls+=record_proof_input_steps()-before;
 }
 result=proof_equation(result);ThmBody h=*get_thm(result);
 theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"semantic clause challenge");
 double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 theory_require(record_proof_end(),"finish proof");long bytes=ftell(f);theory_require(!fclose(f),"close proof");
 std::cout<<"{\"vertices\":"<<data.names.size()<<",\"edges\":"<<data.edges.size()<<",\"clauses\":"<<rows.size()
  <<",\"admissions\":"<<structure_admission_count(p)<<",\"structural\":"<<structural<<",\"preparation\":"<<preparation
  <<",\"edge_calls\":"<<edge_calls<<",\"clause_calls\":"<<clause_calls<<",\"generated\":"<<record_proof_input_steps()
  <<",\"exported\":"<<record_proof_steps()<<",\"bytes\":"<<bytes<<",\"seconds\":"<<seconds<<",\"slots\":"<<get_thm_used_space()<<"}\n";
 theory_release(structure);structure_destroy(p);return 0;
}catch(const std::exception&e){std::cerr<<"semantic-edges: "<<e.what()<<'\n';return 1;}}
