#include "bit-path.h"
#include <map>
extern "C" {
#include "definitions/four-color/interpreters.h"
#include "definitions/lists.h"
#include "interpreter-laws.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/constants.h"
#include "prover/logic/bool.h"
}
namespace fourcolor {
void prepare_bit_path_definitions(DefinitionState*s){require_diagram_bit_at(s);require_list_cons(s);}
BitPathLemmas require_bit_path_laws(DefinitionState*s){
 Theorem empty=four_color_path_native(s,0),left=four_color_path_native(s,1),right=four_color_path_native(s,2);
 return {empty,left,right};
}

struct BitPathCompiler::Impl {
 DefinitionState*s;Symbol at,cons;BitPathLemmas laws;BitPathCost counters;
 std::map<Symbol,Theorem> compiled;
 Impl(DefinitionState*state,BitPathLemmas input):s(state),laws(input){
  at=require_diagram_bit_at(s);cons=require_list_cons(s);
  if(!laws.empty&&!laws.left&&!laws.right)laws=require_bit_path_laws(s);
  for(Theorem t:{laws.empty,laws.left,laws.right}){
   theory_require(t&&get_thm(t)->f==at,"native diagram path theorem");
  }
 }
 ~Impl(){for(auto[path,t]:compiled)if(path!=boolean.False)theory_release(t);}
 Theorem compile(Symbol path){
  auto found=compiled.find(path);if(found!=compiled.end())return found->second;
  ScratchMark scratch=theory_scratch_mark();Theorem result;
  if(path==boolean.False)result=laws.empty;
  else {
   Theorem d=theory_node(path).definition;theory_require(d,"defined diagram path");ThmBody h=*get_thm(d);
   theory_require(h.f==cons&&(h.x==boolean.False||h.x==boolean.True),"binary diagram path");
   Theorem tail=compile(h.y);
   // A path is closed finite data. Retain its two constant equations once;
   // later graph substitutions must not traverse the whole cons word again.
   theory_require(proof_constant_definition(path),"closed diagram path");
   Symbol projection=unary(h.x==boolean.False?boolean.P0:boolean.P1,X);
   Theorem child=proof_application_instantiate_facts(tail,projection,Y,0,nullptr);
   result=proof_application_instantiate_facts(h.x==boolean.False?laws.left:laws.right,h.y,X,1,&child);
  }
  ThmBody h=*get_thm(result);theory_require(h.f==at&&h.x==path&&h.y==X,"compiled diagram path equation");
  if(path!=boolean.False)result=theory_retain(result);
  compiled[path]=result;++counters.paths;
  theory_scratch_reset(scratch);return result;
 }
 std::vector<Theorem> read(const std::vector<Symbol>&paths,const std::vector<Symbol>&leaves){
  theory_require(paths.size()==leaves.size(),"diagram path/readback size");
  ProofConstructorScope vocabulary;proof_constructors_begin(&vocabulary);
  proof_recipes_add_constructor(at);proof_recipes_add_constructor(cons);
  auto before=record_proof_input_steps();std::vector<Theorem> schemas;schemas.reserve(paths.size());
  for(Symbol path:paths)schemas.push_back(compile(path));
  counters.preparation+=record_proof_input_steps()-before;before=record_proof_input_steps();
  auto values=bit_tuple_readback(s,leaves,false,true);Symbol root=bit_tuple(s,leaves);
  counters.readback+=record_proof_input_steps()-before;before=record_proof_input_steps();
  std::vector<Theorem> results;results.reserve(paths.size());
  Theorem argument=proof_app(X,root,Y);
  for(size_t i=0;i<paths.size();++i){
   theory_require(get_thm(schemas[i])->out==get_thm(values.leaves[i])->f,"diagram path matches tuple projection");
   // The reader already proved the WHOLE selector application. Consume it
   // directly as SUB1's output equality, rather than traversing the selector
   // expression in a generic template interpreter just to find that fact.
   Theorem path=proof_app(paths[i],root,Y),t=theory_scratch_reserve(1);
   theory_require(rule_substitute1(schemas[i],path,argument,values.leaves[i],t),"diagram path direct readback");
   ThmBody h=*get_thm(t);theory_require(h.out==leaves[i]&&h.f==at&&h.x==paths[i]&&h.y==root,"diagram path native readback");
   results.push_back(t);
  }
  counters.instances+=record_proof_input_steps()-before;proof_constructors_end(&vocabulary);return results;
 }
};
BitPathCompiler::BitPathCompiler(DefinitionState*s,BitPathLemmas laws):p(new Impl(s,laws)){}
BitPathCompiler::~BitPathCompiler()=default;
std::vector<Theorem>BitPathCompiler::read(const std::vector<Symbol>&paths,const std::vector<Symbol>&leaves){return p->read(paths,leaves);}
BitPathCost BitPathCompiler::cost()const{return p->counters;}
}
