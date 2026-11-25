#include "boundary-input.h"
extern "C" {
#include "internal.h"
#include "definitions/four-color/boundary-input.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/decoded.h"
#include "definitions/four-color/interpreters.h"
#include "definitions/set-theory.h"
#include "definitions/lists.h"
#include "prover/core/constants.h"
#include "prover/core/record.h"
}
namespace fourcolor {
struct BoundaryInputCompiler::Impl {
 DefinitionState*s;BoundaryLemmas laws;BitPathCompiler reader;
 Symbol check,row,cons,at,apply,low,high;Theorem row_template=0,transport_template=0;
 Impl(DefinitionState*state,BoundaryLemmas input):s(state),laws(input),reader(state,input.paths){
  check=require_boundary_color_check(s);row=require_boundary_color_row(s);cons=require_list_cons(s);at=require_diagram_bit_at(s);
  apply=require_graph_apply(s);low=require_color_low(s);high=require_color_high(s);
 }
 ~Impl(){if(transport_template)theory_release(transport_template);}
 BoundaryInputProof compile(Symbol code,Symbol colors){
  ScratchMark scratch=theory_scratch_mark();ProofConstructorScope vocabulary;proof_constructors_begin(&vocabulary);
  BoundaryInputProof out{};auto before=record_proof_input_steps();
  for(Symbol op:{check,row,at,apply,low,high,cons,conditional.RoundBool,require_diagram_code_bad(s),require_semantic_boundary_bad(s)})proof_recipes_add_constructor(op);
  theory_require(proof_constant_definition(code),"closed boundary graph code");
  // Preserve the definition's native And head. At generic X/Y, its body
  // interns to row itself; an equation between those symbols would be a
  // reflexivity theorem and lose the expansion needed by the consumer.
  if(!row_template)row_template=theory_node(row).definition;
  if(!transport_template)transport_template=theory_retain(proof_trans(laws.transport,opened(require_boundary_color_transport(s),X,Y)));
  out.preparation=record_proof_input_steps()-before;
  ThmBody whole=view(code,boolean.Pair),right=view(whole.y,boolean.Pair);Symbol groups=right.x;
  std::vector<Symbol> cells,heads,descriptors,paths,bits;
  for(Symbol node=groups;node!=boolean.False;){ThmBody cell=view(node,cons),group=view(cell.x,boolean.Pair),descriptor=view(group.x,boolean.Pair);
   cells.push_back(node);heads.push_back(cell.x);descriptors.push_back(group.x);paths.push_back(descriptor.x);paths.push_back(descriptor.y);
   Symbol vertex=term(boolean.Pair,boolean.True,group.x),value=term(apply,colors,vertex);
   Symbol lo=unary(conditional.RoundBool,unary(low,value)),hi=unary(conditional.RoundBool,unary(high,value));bits.push_back(lo);bits.push_back(hi);node=cell.y;
  }
  out.bits=bit_tuple(s,bits);Symbol runtime=term(boolean.Pair,colors,out.bits);
  BitPathCost initial=reader.cost();auto reads=reader.read(paths,bits);out.paths=reader.cost();
  out.paths.preparation-=initial.preparation;out.paths.readback-=initial.readback;out.paths.instances-=initial.instances;out.paths.paths-=initial.paths;
  before=record_proof_input_steps();std::vector<Theorem> row_truths;
  for(size_t i=0;i<descriptors.size();++i){Theorem facts[2]={reads[2*i],reads[2*i+1]};
   Theorem t=proof_equation(proof_application_instantiate_facts(row_template,descriptors[i],runtime,2,facts));
   Theorem a=proof_equation(eq_reflexive(bits[2*i])),b=proof_equation(eq_reflexive(bits[2*i+1]));
   Theorem truth=proof_trans(proof_symm(bool_and_idempotent(boolean.True)),proof_congruence(boolean.And,a,b));
   t=proof_trans(truth,proof_symm(t));row_truths.push_back(proof_as_application(t,row,descriptors[i],runtime));
  }
  out.rows=record_proof_input_steps()-before;before=record_proof_input_steps();
  Theorem result=proof_application_instantiate_facts(laws.empty,runtime,Y,0,nullptr);
  Theorem tt=proof_as_application(proof_symm(bool_and_idempotent(boolean.True)),boolean.And,boolean.True,boolean.True);
  for(size_t i=cells.size();i-->0;){ThmBody cell=view(cells[i],cons);Symbol args=term(boolean.Pair,heads[i],cell.y);
   Theorem facts[3]={row_truths[i],result,tt};
   result=proof_application_instantiate_facts(laws.cons,args,runtime,3,facts);
  }
  out.agreement=result;
  Theorem transport=proof_template_instantiate_facts(transport_template,code,runtime,1,&result);
  ThmBody imp=view(get_thm(transport)->f,boolean.Impl);
  theory_require(imp.x==boolean.True,"checked boundary agreement");
  transport=bool_apply_implication(proof_as_application(transport,boolean.Impl,imp.x,imp.y),proof_refl(boolean.True));
  ThmBody equal=view(get_thm(proof_equation(transport))->f,equality_axioms.Eq);
  out.bad=eq_eliminate(proof_as_application(transport,equality_axioms.Eq,equal.x,equal.y));
  out.assembly=record_proof_input_steps()-before;
  proof_constructors_end(&vocabulary);Theorem keep[]={out.agreement,out.bad};theory_scratch_return_many(scratch,2,keep);return out;
 }
};
BoundaryInputCompiler::BoundaryInputCompiler(DefinitionState*s,BoundaryLemmas laws):p(new Impl(s,laws)){}
BoundaryInputCompiler::~BoundaryInputCompiler()=default;
BoundaryInputProof BoundaryInputCompiler::compile(Symbol code,Symbol colors){return p->compile(code,colors);}
}
