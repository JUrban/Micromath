#include "scalar-bound-proof.h"
#include "scalar-count.h"
#include <algorithm>
#include <map>
#include <numeric>
#include <stdexcept>
#include <cstdio>
#include <cstdlib>
extern "C" {
#include "definitions/four-color/scalar-count.h"
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/structure.h"
#include "definitions/lists.h"
#include "definitions/arithmetic.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/logic/ite.h"
}
namespace {
Symbol A(Symbol f,Symbol x,Symbol y){return term(f,x,y);}
Symbol P(Symbol x,Symbol y){return A(boolean.Pair,x,y);}
Symbol P0(Symbol x){return unary(boolean.P0,x);}
Symbol P1(Symbol x){return unary(boolean.P1,x);}
Symbol R(Symbol x){return unary(conditional.RoundBool,x);}
struct Syntax {
 Symbol cons,cat,total,fit,witness,apart,upper,local,add;
 explicit Syntax(DefinitionState*s):cons(require_list_cons(s)),cat(require_list_concat(s)),
 total(require_local_pattern_count(s)),fit(four_color_parts_require(s,PT_FIT)),
 witness(require_local_pattern_witness(s)),apart(require_local_pattern_apart(s)),
 upper(require_pattern_count_upper(s)),local(require_local_count_upper(s)),add(four_color_structure_require(s,SC_ADD)){}
 Symbol count(Symbol t,Symbol obs){return A(total,t,obs);}
 Symbol pattern(Symbol box,Symbol obs){return A(fit,box,obs);}
};
// Host search proposes a partition, never a proof. It only sees the checked
// witnesses' proposed indices; every selected pair is verified below.
std::vector<std::vector<unsigned>> partition(const std::vector<std::vector<int>>&apart,unsigned k){
 const unsigned n=apart.size();if(!n||!k||n>128||k>16||n<k)return {};
 std::vector<int> colors(n,-1);unsigned visits=0;
 auto search=[&](auto&&self,unsigned used,unsigned assigned)->bool{
  if(++visits>100000)return false;
  if(assigned==n)return true;
  unsigned v=0,bestSat=0,bestDegree=0;bool found=false;
  for(unsigned i=0;i<n;++i)if(colors[i]<0){unsigned mask=0,degree=0;
   for(unsigned j=0;j<n;++j)if(i!=j&&apart[i][j]<0){++degree;if(colors[j]>=0)mask|=1u<<colors[j];}
   unsigned sat=__builtin_popcount(mask);
   if(!found||sat>bestSat||(sat==bestSat&&degree>bestDegree)){v=i;bestSat=sat;bestDegree=degree;found=true;}}
  for(unsigned c=0;c<std::min(k,used+1);++c){bool ok=true;
   for(unsigned j=0;j<n;++j)if(colors[j]==int(c)&&apart[v][j]<0){ok=false;break;}
   if(ok){colors[v]=c;if(self(self,std::max(used,c+1),assigned+1))return true;colors[v]=-1;}}
  return false;
 };
 if(!search(search,0,0))return {};
 std::vector<std::vector<unsigned>> result;
 for(unsigned i=0;i<n;++i){if(result.size()<=unsigned(colors[i]))result.resize(colors[i]+1);result[colors[i]].push_back(i);}
 // Exact requested number avoids a separate weakening/number comparison.
 while(result.size()<k){auto i=std::find_if(result.begin(),result.end(),[](const auto&g){return g.size()>1;});
  unsigned v=i->back();i->pop_back();result.push_back({v});}
 return result;
}
}
std::vector<std::vector<unsigned>> scalar_count_partition(const std::vector<std::vector<int>>&apart,unsigned k){return partition(apart,k);}
std::vector<GroundEquation> scalar_bound_equations(DefinitionState*s){
 std::vector<GroundEquation> laws;
 fourcolor::declare_scalar_count_laws(s,[&](Symbol out,Symbol f,Symbol x,Symbol y,const char*name){
  laws.push_back({name,out,A(f,x,y)});return Theorem(0);});
 Syntax z(s);Symbol zero=boolean.False,a=P0(X),b=P1(X);
 auto law=[&](const char*name,Symbol left,Symbol right){laws.push_back({name,left,right});};
 law("scalar-table-empty",z.count(zero,Y),zero);
 law("scalar-table-singleton",z.count(A(z.cons,X,zero),Y),R(z.pattern(X,Y)));
 law("scalar-table-cons",z.count(A(z.cons,a,b),Y),A(z.add,R(z.pattern(a,Y)),z.count(b,Y)));
 law("scalar-table-cat",z.count(A(z.cat,a,b),Y),A(z.add,z.count(a,Y),z.count(b,Y)));
 law("scalar-table-cat-empty-left",z.count(A(z.cat,zero,X),Y),z.count(X,Y));
 law("scalar-table-cat-empty-right",z.count(A(z.cat,X,zero),Y),z.count(X,Y));
 if(std::getenv("MM4CT_SIGNED_COUNTS")){
  Symbol miss=require_local_pattern_miss_count(s),mixed=require_local_mixed_pattern_count(s);
  auto m=[&](Symbol table){return A(miss,table,Y);};
  auto bit=[&](Symbol box){return R(unary(boolean.Not,z.pattern(box,Y)));};
  law("scalar-miss-empty",m(zero),zero);
  law("scalar-miss-singleton",m(A(z.cons,X,zero)),bit(X));
  law("scalar-miss-cons",m(A(z.cons,a,b)),A(z.add,bit(a),m(b)));
  law("scalar-miss-cat",m(A(z.cat,a,b)),A(z.add,m(a),m(b)));
  law("scalar-miss-cat-empty-left",m(A(z.cat,zero,X)),m(X));
  law("scalar-miss-cat-empty-right",m(A(z.cat,X,zero)),m(X));
  law("scalar-mixed-no-target",A(mixed,P(zero,X),Y),m(X));
 }
 Symbol boxes=P0(X),index=P1(X),condition=A(z.apart,boxes,index);
 Symbol both=A(boolean.And,z.pattern(P0(boxes),Y),z.pattern(P1(boxes),Y));
 law("scalar-pattern-apart",both,A(conditional.Ite,condition,P(zero,both)));
 Symbol table=P0(Y),bound=P1(Y),observation=A(z.witness,table,bound);
 Symbol claim=A(z.local,X,Y),test=A(z.upper,z.count(table,observation),bound);
 law("scalar-count-close",claim,A(conditional.Ite,test,P(boolean.True,claim)));
 return laws;
}
fourcolor::ScalarCountLaws scalar_count_load_laws(StructureProof*p){
 DefinitionState*s=ground_check_definitions(p);
 auto law=[&](const char*name){return ground_check_symbolic_law(p,name);};
 return fourcolor::declare_scalar_count_laws(s,[&](Symbol,Symbol f,Symbol,Symbol,const char*name){
  Theorem t=law(name);ThmBody h=*get_thm(t);
  theory_require(h.x==X&&h.y==Y,"symbolic schema is an equation");
  if(h.f==f)return t;
  // Unary metadata can become available during library preparation. Unfold
  // the ACTUAL declared application, preserving any pre-metadata diagonal
  // node. Its checked substitutions normalize it at concrete arguments.
  Theorem d=theory_node(h.f).definition;theory_require(d,"symbolic application definition");
  ThmBody body=*get_thm(d);theory_require(body.f==f,"scalar schema operation");
  return proof_as_application(t,f,body.x,body.y);});
}
ScalarCountTableView scalar_count_table_view(StructureProof*p,fourcolor::ScalarCounts&count,Symbol table,Symbol observation,bool missing){
 Syntax z(ground_check_definitions(p));
 if(missing)z.total=require_local_pattern_miss_count(ground_check_definitions(p));
 auto law=[&](const char*name){std::string key=name;if(missing)key.replace(0,13,"scalar-miss-");return ground_check_symbolic_law(p,key.c_str());};
 std::map<Symbol,ScalarCountTableView>views;
 auto view=[&](auto&&self,Symbol t)->ScalarCountTableView{
  if(t==boolean.False){Theorem eq=proof_symm(proof_template_instantiate(law("scalar-table-empty"),X,observation));
   return {-1,proof_as_application(eq,z.total,t,observation)};}
  ThmBody h=*get_thm(theory_node(t).definition);
  theory_require(h.f==z.cons||h.f==z.cat,"scalar table constructors");
  auto hit=views.find(t);if(hit!=views.end())return hit->second;
  ScalarCountTableView v{};const char*name;Symbol packed;std::vector<Theorem>facts;
  if(h.f==z.cons){Symbol pattern=z.pattern(h.x,observation);if(missing)pattern=unary(boolean.Not,pattern);int bit=count.bit(pattern);
   if(h.y==boolean.False){name="scalar-table-singleton";packed=h.x;v.node=bit;}
   else{auto tail=self(self,h.y);name="scalar-table-cons";packed=P(h.x,h.y);v.node=count.join(bit,tail.node);facts.push_back(tail.equation);}
  }else if(h.x==boolean.False||h.y==boolean.False){Symbol other=h.x==boolean.False?h.y:h.x;auto rest=self(self,other);
   name=h.x==boolean.False?"scalar-table-cat-empty-left":"scalar-table-cat-empty-right";packed=other;v.node=rest.node;facts.push_back(rest.equation);
  }else{auto l=self(self,h.x),r=self(self,h.y);name="scalar-table-cat";packed=P(h.x,h.y);facts={l.equation,r.equation};
   v.node=count.join(l.node,r.node);}
  v.equation=proof_symm(proof_template_instantiate_facts(law(name),packed,observation,facts.size(),facts.data()));
  ThmBody e=*get_thm(v.equation);theory_require(e.out==(v.node<0?boolean.False:count.sum(v.node))&&e.f==z.count(t,observation)&&e.x==X&&e.y==Y,"scalar table count endpoints");
  v.equation=proof_as_application(v.equation,z.total,t,observation);views[t]=v;return v;
 };
 return view(view,table);
}
Theorem scalar_bound_prove(StructureProof*p,Symbol state,Symbol table,unsigned limit,
 const std::function<int(Symbol,Symbol)>&separating){
 const auto rows=ground_check_list(p,table);unsigned n=rows.size();
 if(!n||!limit||n>128||limit>16||n<limit)return 0;
 std::vector<std::vector<int>> indices(n,std::vector<int>(n,-1));
 for(unsigned i=0;i<n;++i)for(unsigned j=0;j<i;++j)indices[i][j]=indices[j][i]=separating(rows[i],rows[j]);
 auto groups=partition(indices,limit);if(groups.empty())return 0;
 uint64_t begin=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();
 auto trace=[&](const char*stage){if(std::getenv("MM4CT_SCALAR_TRACE"))std::fprintf(stderr,"scalar %s at %llu\n",stage,(unsigned long long)record_proof_input_steps());};
 trace("schemas");
 DefinitionState*s=ground_check_definitions(p);Syntax z(s);
 auto law=[&](const char*name){return ground_check_symbolic_law(p,name);};
 auto math=scalar_count_load_laws(p);
 Theorem result=0;
 {
 fourcolor::CubeFacts cubes;fourcolor::ScalarCounts count(math,cubes);
 trace("boolean preparation");cubes.prepare();trace("count preparation");count.prepare();ProofConstructorScope scope{};proof_constructors_begin(&scope);
 for(Symbol f:{z.fit,z.total,z.witness,z.apart,z.cons,z.cat,z.local})proof_recipes_add_constructor(f);
 Symbol number=count.number(limit),observation=A(z.witness,table,number);
 std::vector<Symbol>patterns;std::vector<int>bits;
 for(Symbol row:rows){Symbol pat=z.pattern(row,observation);patterns.push_back(pat);bits.push_back(count.bit(pat));}
 uint64_t start=record_proof_input_steps();ground_check_note_cost(p,"scalar-preparation",start-begin);
 trace("coordinate conflicts");
 for(const auto&group:groups)for(unsigned i=0;i<group.size();++i)for(unsigned j=0;j<i;++j){
  unsigned ai=group[i],bi=group[j];Symbol boxes=P(rows[ai],rows[bi]);
  Symbol index=ground_check_number(p,indices[ai][bi]);
  Theorem apart=ground_check_apply(p,z.apart,boxes,index);ThmBody ah=*get_thm(apart);
  theory_require(ah.out==boolean.True,"scalar separating coordinate rejected");
  Symbol both=A(boolean.And,patterns[ai],patterns[bi]);
  Theorem select=proof_as_application(proof_symm(ite_true(boolean.False,both)),conditional.Ite,boolean.True,P(boolean.False,both));
  Theorem facts[]={apart,select};
  Theorem eq=proof_template_instantiate_facts(law("scalar-pattern-apart"),P(boxes,index),observation,2,facts);
  cubes.import_conflict(proof_as_application(proof_symm(eq),boolean.And,patterns[ai],patterns[bi]));
 }
 ground_check_note_cost(p,"scalar-coordinate-conflicts",record_proof_input_steps()-start);start=record_proof_input_steps();
 trace("group bounds");
 auto combine=[&](auto&&self,const std::vector<int>&v,size_t lo,size_t hi)->int{
  if(hi-lo==1)return v[lo];
  size_t mid=lo+(hi-lo)/2;int l=self(self,v,lo,mid),r=self(self,v,mid,hi);return count.join(l,r);};
 std::vector<int>group_nodes;std::vector<Theorem>bounds;
 for(const auto&group:groups){std::vector<int>v;for(unsigned i:group)v.push_back(bits[i]);int node=combine(combine,v,0,v.size());group_nodes.push_back(node);bounds.push_back(count.group(node));}
 auto sum_bound=[&](auto&&self,size_t lo,size_t hi)->Theorem{if(hi-lo==1)return bounds[lo];size_t mid=lo+(hi-lo)/2;
  Theorem l=self(self,lo,mid),r=self(self,mid,hi);return count.add(l,r,unsigned(mid-lo),unsigned(hi-mid));};
 Theorem grouped=sum_bound(sum_bound,0,groups.size());int grouped_node=combine(combine,group_nodes,0,group_nodes.size());
 ground_check_note_cost(p,"scalar-counting",record_proof_input_steps()-start);start=record_proof_input_steps();
 trace("table count");
 // Traverse the actual table's constructors, preserving duplicates and its
 // exact addition shape. Each entry contributes one indicator, no scans of
 // observations and no ground evaluation of the counting definition.
 auto original=scalar_count_table_view(p,count,table,observation);
 trace("permutation");
 Theorem perm=count.rearrange(grouped_node,original.node);
 Theorem upper=proof_rewrite_arguments(grouped,perm,proof_refl(number));
 upper=proof_rewrite_arguments(upper,proof_equation(original.equation),proof_refl(number));
 ground_check_note_cost(p,"scalar-table-and-permutation",record_proof_input_steps()-start);start=record_proof_input_steps();
 trace("quantified closure");
 Symbol packed=P(table,number),claim=A(z.local,state,packed);
 Theorem select=proof_as_application(proof_symm(ite_true(boolean.True,claim)),conditional.Ite,boolean.True,P(boolean.True,claim));
 Theorem facts[]={upper,select};
 Theorem eq=proof_template_instantiate_facts(law("scalar-count-close"),state,packed,2,facts);
 result=ground_check_publish(p,proof_as_application(proof_symm(eq),z.local,state,packed));
 ground_check_note_cost(p,"scalar-quantified-closure",record_proof_input_steps()-start);
 proof_constructors_end(&scope);
 }
 theory_scratch_reset(mark);return result;
}
