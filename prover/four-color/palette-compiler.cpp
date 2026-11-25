#include "palette-compiler.h"
#include "experiment/shared-interfaces.h"
#include <array>
#include <map>
extern "C" {
#include "internal.h"
#include "color-bits.h"
#include "definitions/four-color/color-bits.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/four-color/semantic-input.h"
#include "definitions/four-color/structure.h"
#include "definitions/set-theory.h"
#include "definitions/lists.h"
#include "definitions/arithmetic.h"
#include "prover/core/record.h"
#include "prover/logic/boolean-prover.h"
}
namespace fourcolor {
struct PaletteCompiler::Impl {
 DefinitionState*s;StructureProof*structure;Symbol colors,order,interval,at,nat,len,lt,succ,apply,color;
 Theorem step,transport,disjunction,unit,codecs[4],clamps[4];
 std::map<std::array<unsigned,3>,Theorem> intervals;
 std::map<std::array<unsigned,3>,Theorem> generic_intervals;
 std::map<std::pair<Symbol,unsigned>,Theorem> observations;
 std::vector<Theorem> owned,rows;
 uint64_t prep=0,calls=0;
 PaletteCompilationStats compilation;
 bool compile=!std::getenv("MM4CT_PALETTE_COMPILE")||std::string(std::getenv("MM4CT_PALETTE_COMPILE"))!="0";
 Theorem keep(Theorem t){t=theory_retain(t);owned.push_back(t);return t;}
 Theorem query(Symbol f,Symbol a,Symbol b){return structure_color_query(structure,f,a,b);}
 Symbol number(unsigned n){return structure_color_number(structure,n);}
 Symbol pair(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
 Theorem observe(Symbol value,unsigned c){
  auto key=std::make_pair(value,c);auto found=observations.find(key);
  if(found!=observations.end())return found->second;
  Theorem t=proof_template_instantiate(codecs[c],value,value);
  t=keep(proof_as_application(t,equality_axioms.Eq,unary(color,value),four_color_digit(s,c)));
  observations[key]=t;return t;
 }
 Theorem range(unsigned lo,unsigned hi,unsigned c,bool generic=false){
  theory_require(lo<=hi&&hi<=100&&c<3,"bounded palette prefix");
  // Only complete prefixes survive between graphs. Their intermediate
  // intervals are used once while deriving a prefix, then released.
  bool cacheable=!generic||lo==0;
  auto& cache=generic?generic_intervals:intervals;
  std::array<unsigned,3> key{lo,hi,c};auto found=cache.find(key);if(found!=cache.end())return found->second;
  ScratchMark scratch=theory_scratch_mark();Symbol l=number(lo),h=number(hi),d=four_color_digit(s,c);
  Symbol input_order=generic?Symbol(X):order,input_colors=generic?Symbol(Y):colors;
  Symbol x=pair(input_order,pair(l,h)),y=pair(input_colors,d);
  std::array<Symbol,3> shared_key{interval,x,y};
  if(generic&&lo==0&&shared_interfaces.enabled){
   auto hit=shared_interfaces.palette_intervals.find(shared_key);
   if(hit!=shared_interfaces.palette_intervals.end()){
    ThmBody v=*get_thm(hit->second);
    theory_require(v.f==interval&&v.x==x&&v.y==y,"shared palette native inputs");
    ++compilation.shared_hits;
    Theorem t=keep(hit->second);cache[key]=t;theory_scratch_reset(scratch);return t;
   }
  }
  theory_require(generic||!compile,"palette prefix batch prepared");
  std::vector<Theorem> facts{query(nat,l,l),query(nat,h,h),query(lt,l,h),clamps[c]};
  if(lo<hi){
   Theorem child=range(lo+1,hi,c,generic),read=generic?proof_app(at,input_order,l):query(at,input_order,l);
   Symbol value=term(apply,input_colors,get_thm(read)->out);
   Theorem codec=observe(value,c);
   facts.push_back(child);facts.push_back(read);facts.push_back(codec);
   facts.push_back(query(succ,l,l));
  }
  Theorem t=proof_template_instantiate_facts(step,x,y,facts.size(),facts.data());
  ThmBody select=view(get_thm(t)->f,conditional.Ite),branches=view(select.y,boolean.Pair);
  theory_require(select.x==(lo<hi?boolean.True:boolean.False),"palette interval checked comparison");
  t=proof_trans(t,lo<hi?ite_true(branches.x,branches.y):ite_false(branches.x,branches.y));
  if(lo+1==hi){ThmBody sum=view(get_thm(t)->f,boolean.Or);t=proof_trans(t,bool_or_false(sum.x));}
  t=proof_as_application(proof_symm(t),interval,x,y);
  if(!cacheable)return theory_scratch_return(scratch,t);
  t=keep(t);cache[key]=t;
  if(generic){++compilation.builds;if(shared_interfaces.enabled)shared_interfaces.palette_intervals.emplace(shared_key,theory_retain(t));}
  theory_scratch_reset(scratch);return t;
 }
 void prepare_prefixes(unsigned n){
  if(!compile)return;
  ScratchMark scratch=theory_scratch_mark();uint64_t before=record_proof_input_steps();
  std::vector<Theorem> templates,reads;
  for(unsigned i=0;i<n;++i)for(unsigned c=0;c<3;++c)templates.push_back(range(0,i,c,true));
  compilation.preparation+=record_proof_input_steps()-before;before=record_proof_input_steps();
  for(unsigned i=0;i+1<n;++i)reads.push_back(query(at,order,number(i)));
  std::vector<Theorem> results(templates.size());
  // Every prefix uses the same substitution. Share the checked reads and
  // color observations across the complete batch instead of reconstructing
  // the same literal once per containing prefix.
  proof_applications_instantiate_facts(templates.size(),templates.data(),order,colors,
                                      reads.size(),reads.data(),results.data());
  for(unsigned i=0;i<n;++i)for(unsigned c=0;c<3;++c){
   Theorem t=results[3*i+c];ThmBody v=*get_thm(t);
   Symbol x=pair(order,pair(number(0),number(i))),y=pair(colors,four_color_digit(s,c));
   theory_require(v.f==interval&&v.x==x&&v.y==y,"compiled palette native inputs");
   intervals[{0,i,c}]=keep(t);
  }
  compilation.applications+=record_proof_input_steps()-before;compilation.instances=templates.size();
  theory_scratch_reset(scratch);
 }
 Impl(DefinitionState*state,StructureProof*p,Symbol f):s(state),structure(p),colors(f){
  auto before=record_proof_input_steps();ScratchMark scratch=theory_scratch_mark();
  ProofConstructorScope vocabulary;proof_constructors_begin(&vocabulary);
  auto input=structure_palette_input(p);order=input.order;
  interval=require_palette_interval(s);at=four_color_structure_require(s,SC_AT);lt=four_color_structure_require(s,SC_LT);
  nat=require_to_nat(s);len=require_list_length(s);succ=require_natural_successor(s);apply=require_graph_apply(s);color=require_to_four_color(s);
  for(Symbol op:{interval,at,lt,nat,len,succ,apply,color,require_palette_normal(s),require_color_low(s),require_color_high(s),conditional.RoundBool})proof_recipes_add_constructor(op);
  four_color_codec_prepare(s,codecs);four_color_clamp_prepare(s,clamps);
  step=proof_trans(input.interval_step,opened(require_palette_interval_step(s),X,Y));
  transport=proof_trans(input.transport,opened(require_palette_interval_rule(s),X,Y));
  Symbol atoms[2]={X,Y},nx=unary(boolean.Not,X);
  disjunction=boolean_equation(term(boolean.Impl,X,Y),term(boolean.Or,nx,Y),2,atoms);
  unit=boolean_equation(term(boolean.Impl,X,boolean.False),nx,1,atoms);
  // Keep the native RHS operator: Or(Not(X),Y) is also the defining node
  // of Impl, so a canonical symbol equation would fold it straight back.
  disjunction=proof_as_application(disjunction,boolean.Or,nx,Y);
  unit=proof_as_application(unit,boolean.Not,X,X);
  prep=record_proof_input_steps()-before;before=record_proof_input_steps();
  prepare_prefixes(input.indices.size());
  Theorem length=query(len,order,order);Symbol size=get_thm(length)->out;
  for(unsigned i=0;i<input.indices.size();++i){
   ScratchMark local=theory_scratch_mark();Symbol index=number(i),x=pair(order,index);
   Theorem read=query(at,order,index);Symbol value=term(apply,colors,get_thm(read)->out);
   std::vector<Theorem> facts{length,read,query(nat,index,index),query(lt,index,size)};
   for(unsigned c=0;c<3;++c)facts.push_back(range(0,i,c));
   for(unsigned c=1;c<4;++c)facts.push_back(observe(value,c));
   Theorem t=proof_template_instantiate_facts(transport,x,colors,facts.size(),facts.data());
   ThmBody premise=view(get_thm(t)->f,boolean.Impl);
   theory_require(premise.x==boolean.True,"palette prefix checked bound");
   t=bool_apply_implication(proof_as_application(t,boolean.Impl,premise.x,premise.y),proof_refl(boolean.True));
   ThmBody implication=view(get_thm(proof_equation(t))->f,boolean.Impl);
   t=proof_as_application(t,boolean.Impl,implication.x,implication.y);
   Theorem tail=logic_and_right(t),pieces[3]={logic_and_left(t),logic_and_left(tail),logic_and_right(tail)};
   for(Theorem row:pieces){ThmBody r=view(get_thm(row)->y,boolean.Impl);
    Theorem alias=proof_equation(proof_application_instantiate_facts(i?disjunction:unit,r.x,r.y,0,nullptr));
    rows.push_back(keep(logic_rewrite(row,alias)));
   }
   theory_scratch_reset(local);
  }
  calls=record_proof_input_steps()-before;
  proof_constructors_end(&vocabulary);theory_scratch_reset(scratch);
 }
 ~Impl(){for(Theorem t:owned)theory_release(t);}
};
PaletteCompiler::PaletteCompiler(DefinitionState*s,StructureProof*p,Symbol colors):p(new Impl(s,p,colors)){}
PaletteCompiler::~PaletteCompiler()=default;
const std::vector<Theorem>&PaletteCompiler::clauses()const{return p->rows;}
uint64_t PaletteCompiler::preparation()const{return p->prep;}
uint64_t PaletteCompiler::applications()const{return p->calls;}
PaletteCompilationStats PaletteCompiler::compilation()const{return p->compilation;}
}
