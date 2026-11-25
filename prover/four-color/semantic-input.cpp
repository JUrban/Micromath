#include "semantic-input.h"
#include "palette-compiler.h"
extern "C" {
#include "color-bits.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/set-theory.h"
#include "prover/core/setup.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
#include "prover/logic/guarded.h"
}
namespace fourcolor {
static Theorem conjoin(const std::vector<Theorem>&rows,size_t first,size_t last){
 if(last-first==1)return rows[first];
 size_t middle=first+(last-first)/2;
 Theorem a=conjoin(rows,first,middle),b=conjoin(rows,middle,last);return bool_implications_conjoin(a,b);
}
Theorem compile_semantic_input(DefinitionState*s,StructureProof*p,Symbol colors,
                              const DiagramInputBody&target,SemanticInputStats*stats){
 ScratchMark scratch=theory_scratch_mark();ProofConstructorScope vocabulary;proof_constructors_begin(&vocabulary);
 SemanticInputStats cost;auto before=record_proof_input_steps();
 auto data=structure_color_input(p);auto order=structure_palette_input(p);
 Symbol graph_guard=term(require_graph_contract_coloring(s),term(boolean.Pair,data.graph,data.contract_set),colors);
 Symbol palette_guard=term(require_palette_normal(s),order.order,colors),guard=term(boolean.And,graph_guard,palette_guard);
 std::vector<Symbol> values;for(Symbol name:data.names)values.push_back(term(require_graph_apply(s),colors,name));
 auto contracted=[&](unsigned a,unsigned b){for(auto[u,v]:data.contracts)if((a==u&&b==v)||(a==v&&b==u))return true;return false;};
 auto lemmas=four_color_clauses_prepare(s);Theorem onehot[7];four_color_onehot_prepare(s,onehot);
 cost.preparation=record_proof_input_steps()-before;
 before=record_proof_input_steps();
 std::vector<Theorem> rows;Theorem premise=logic_assume(guard),graph=logic_and_left(premise),palette=logic_and_right(premise);
 cost.assembly+=record_proof_input_steps()-before;
 before=record_proof_input_steps();
 for(Symbol value:values)for(Theorem row:onehot)rows.push_back(logic_from_truth(guard,proof_equation(four_color_clauses_instance(row,value,value))));
 cost.onehot=record_proof_input_steps()-before;before=record_proof_input_steps();
 for(auto[a,b]:data.edges)if(!contracted(a,b)){Theorem edge=bool_implication_transitive(graph,structure_color_edge(p,a,b,colors));
  for(unsigned c=0;c<4;++c)rows.push_back(bool_implication_transitive(edge,four_color_clauses_instance(lemmas.edge[c],values[a],values[b])));}
 for(auto[a,b]:data.contracts){Theorem edge=bool_implication_transitive(graph,structure_color_edge(p,a,b,colors));
  for(unsigned c=0;c<4;++c)for(unsigned dir=0;dir<2;++dir)rows.push_back(bool_implication_transitive(edge,four_color_clauses_instance(lemmas.contract[c][dir],values[a],values[b])));}
 cost.edges=record_proof_input_steps()-before;
 {PaletteCompiler compiler(s,p,colors);cost.palette_preparation=compiler.preparation();cost.palette=compiler.applications();cost.palette_compilation=compiler.compilation();
  before=record_proof_input_steps();
  for(Theorem row:compiler.clauses())rows.push_back(bool_implication_transitive(palette,row));
  cost.assembly+=record_proof_input_steps()-before;
 }
 theory_require(rows.size()==target.clauses.size()&&!rows.empty(),"semantic input clause count");
 for(size_t i=0;i<rows.size();++i){ThmBody h=*get_thm(rows[i]);
  if(h.y!=target.clauses[i])theory_diagnose_terms("semantic clause",h.y,target.clauses[i]);
  theory_require(h.out==boolean.True&&h.f==boolean.Impl&&h.x==guard&&h.y==target.clauses[i],"exact semantic input clause");}
 before=record_proof_input_steps();Theorem result=conjoin(rows,0,rows.size());cost.assembly+=record_proof_input_steps()-before;
 ThmBody h=*get_thm(result);
 theory_require(h.out==boolean.True&&h.f==boolean.Impl&&h.x==guard&&h.y==target.proper,"exact semantic input conjunction");
 proof_constructors_end(&vocabulary);if(stats)*stats=cost;
 return theory_scratch_return(scratch,result);
}
}
