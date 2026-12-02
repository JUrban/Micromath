#include "guarded-scalar.h"
#include "scalar-bound-proof.h"
#include "predicate-guards.h"
#include <map>
#include <set>
#include <tuple>
#include <cstdlib>
#include <algorithm>
extern "C" {
#include "definitions/four-color/scalar-count.h"
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/structure.h"
#include "definitions/lists.h"
#include "definitions/arithmetic.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/lemma-store.h"
#include "prover/core/constants.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/ite.h"
}
namespace {
Symbol A(Symbol f,Symbol x,Symbol y){return term(f,x,y);}
Symbol P(Symbol x,Symbol y){return A(boolean.Pair,x,y);}
Symbol P0(Symbol x){return unary(boolean.P0,x);}
Symbol P1(Symbol x){return unary(boolean.P1,x);}
Symbol B(Symbol x,Symbol y){return A(boolean.And,x,y);}
Symbol O(Symbol x,Symbol y){return A(boolean.Or,x,y);}
Symbol N(Symbol x){return unary(boolean.Not,x);}
Symbol R(Symbol x){return unary(conditional.RoundBool,x);}
struct Symbols {
 Symbol allows,upper,total,fit,witness,local,add,cons,cat,meet,len,lt,apart,excluded,listed,empty,banned,cover;
 explicit Symbols(DefinitionState*s):allows(require_local_state_allows(s)),upper(require_pattern_count_upper(s)),
 total(require_local_pattern_count(s)),fit(four_color_parts_require(s,PT_FIT)),witness(require_local_guarded_pattern_witness(s)),
 local(require_local_count_upper(s)),add(four_color_structure_require(s,SC_ADD)),cons(require_list_cons(s)),cat(require_list_concat(s)),
 meet(four_color_local_bound_require(s,LB_MEET)),len(require_list_length(s)),lt(four_color_structure_require(s,SC_LT)),
 apart(require_local_pattern_apart(s)),excluded(require_local_pattern_excluded(s)),listed(require_local_pattern_listed(s)),
 empty(require_local_state_empty_at(s)),banned(require_local_state_excluded_at(s)),cover(require_local_box_cover(s)){}
};
Theorem boolean_schema(const char*key,Symbol left,Symbol right,const std::vector<Symbol>&atoms){
 struct Request{Symbol l,r;const std::vector<Symbol>*atoms;}q{left,right,&atoms};
 auto build=+[](void*data){auto&q=*static_cast<Request*>(data);return boolean_equation(q.l,q.r,q.atoms->size(),q.atoms->data());};
 Theorem t=lemma_store_active()?lemma_require(key,{left,right,X,Y},build,&q):build(&q);
 return theory_retain(t);
}
}
std::vector<Symbol> guarded_scalar_ground_roots(DefinitionState*s){Symbols z(s);return {z.apart,z.excluded,z.listed,z.empty,z.banned};}
std::vector<GroundEquation> guarded_scalar_equations(DefinitionState*s){
 Symbols z(s);std::vector<GroundEquation>out;
 auto law=[&](const char*n,Symbol a,Symbol b){out.push_back({n,a,b});};
 auto when=[&](const char*n,Symbol a,Symbol b,Symbol condition){law(n,a,A(conditional.Ite,condition,P(b,a)));};
 Symbol g=P0(X),sa=P0(P1(X)),sb=P1(P1(X)),k=P0(Y),l=P1(Y);
 Symbol left=B(B(g,A(z.upper,sa,k)),A(z.upper,sb,l));
 Symbol natural=require_natural(s);
 auto N=[&](Symbol x){return unary(natural,x);};
 Symbol types=B(B(N(sa),N(sb)),B(N(k),N(l)));
 when("guard-count-add",left,B(left,A(z.upper,A(z.add,sa,sb),A(z.add,k,l))),types);
 Symbol weak=B(g,A(z.upper,P1(X),k));
 Symbol weak_types=B(B(N(P1(X)),N(boolean.False)),B(N(k),N(l)));
 when("guard-count-weaken",weak,B(weak,A(z.upper,P1(X),A(z.add,k,l))),weak_types);
 // Pointwise geometry: ground witness predicates do all finite checking.
 Symbol state=P0(X),target=P0(P1(X)),index=P1(P1(X));
 Symbol guard=A(z.allows,state,Y),pattern=A(z.fit,target,Y);
 Symbol zeroBound=A(z.upper,R(pattern),boolean.False);
 auto zero=[&](const char*name,Symbol condition){Symbol premise=B(guard,condition);law(name,premise,B(premise,zeroBound));};
 zero("guard-pattern-apart",A(z.apart,P(P0(state),target),index));
 zero("guard-pattern-excluded",A(z.excluded,state,P(target,index)));
 zero("guard-pattern-listed",A(z.listed,state,P(target,index)));
 Symbol st=P0(X),j=P1(X),ga=A(z.allows,st,Y);
 when("guard-state-empty",ga,boolean.False,A(z.empty,st,j));
 when("guard-state-excluded",ga,boolean.False,A(z.banned,st,j));
 Symbol parent=P0(X),pivot=P1(X),box=P0(parent),ex=P1(parent);
 Symbol yes=P(A(z.meet,box,pivot),ex),no=P(box,A(z.cons,pivot,ex));
 when("guard-target-cover",A(z.allows,parent,Y),O(A(z.allows,yes,Y),A(z.allows,no,Y)),
  N(A(z.lt,unary(z.len,box),unary(z.len,pivot))));
 Symbol sides=P1(X);yes=P(P0(sides),ex);no=P(P1(sides),ex);
 when("guard-coordinate-cover",A(z.allows,parent,Y),O(A(z.allows,yes,Y),A(z.allows,no,Y)),A(z.cover,box,sides));
 Symbol table=P0(Y),bound=P1(Y),fixed=unary(require_to_nat(s),bound);
 Symbol obs=A(z.witness,X,Y);
 law("guard-count-close",A(z.local,X,Y),A(boolean.Impl,A(z.allows,X,obs),A(z.upper,A(z.total,table,obs),fixed)));
 if(std::getenv("UM4CT_SIGNED_COUNTS")){
  Symbol mixed=require_local_mixed_pattern_count(s),local=require_local_mixed_count_upper(s);
  Symbol witness=A(require_local_mixed_pattern_witness(s),X,Y);
  law("guard-mixed-close",A(local,X,Y),A(boolean.Impl,A(z.allows,X,witness),A(z.upper,A(mixed,table,witness),bound)));
 }
 if(std::getenv("UM4CT_SEPARATION_TREES")){
  Symbol within=require_local_range_within(s),at=four_color_structure_require(s,SC_AT);
  Symbol has=four_color_parts_require(s,PT_CONTAINS),apart=four_color_parts_require(s,PT_DISJOINT);
  Symbol box=P0(X),constraint=P1(X),i=P0(constraint),range=P1(constraint);
  Symbol pattern=A(z.fit,box,Y),literal=A(has,range,A(at,Y,i));
  Symbol premise=B(pattern,A(within,box,constraint));
  law("scalar-pattern-band",premise,B(premise,literal));
  when("scalar-bands-apart",B(A(has,P0(X),Y),A(has,P1(X),Y)),boolean.False,A(apart,P0(X),P1(X)));
 }
 if(std::getenv("UM4CT_PREDICATE_GUARDS")){auto v=predicate_guard_equations(s);out.insert(out.end(),v.begin(),v.end());}
 return out;
}
struct GuardedScalar::Impl {
 StructureProof*p;Symbols z;fourcolor::CubeFacts cubes;fourcolor::ScalarCounts count;
 Symbol table,root,obs,num,sources,table_data;unsigned limit;int tree;
 std::set<Symbol>missing_patterns;
 std::function<bool(Symbol,Symbol)>source_fits;
 std::unique_ptr<PredicateGuards>predicates;
 Theorem table_sum=0,lift=0,refine=0,distribute=0,child[2]{},implication=0,imprefl=0,falseand=0;
 Theorem zero_rules[3]{};
 Theorem refine_application=0;
 // A constructor can reject an unsupported table layout after opening this
 // scope. Close it before the count/cube members unwind, even in that case.
 struct ConstructorScope {
  ProofConstructorScope scope{};bool active=false;
  void open(){proof_constructors_begin(&scope);active=true;}
  ~ConstructorScope(){if(active)proof_constructors_end(&scope);}
 } scope;
 struct Bound{unsigned n;Theorem fact;};
 struct SumRecipe{Theorem rule,left,right;Symbol a,b,result;};
 std::map<std::tuple<int,unsigned,unsigned>,SumRecipe>sum_recipes;
 std::map<std::pair<Symbol,Symbol>,Theorem>sum_arguments;
 std::map<Symbol,Theorem>sum_invariants;
 std::map<std::pair<Symbol,int>,Bound>bounds;
 std::map<std::pair<Symbol,int>,unsigned>possible;
 std::map<int,unsigned>capacities;
 std::map<int,Theorem>unconditional;
 std::vector<int>group_nodes;
 std::map<int,Theorem>group_deficits;
 std::set<int>exclusive;
 std::map<Symbol,Symbol>parents;
 std::map<Symbol,Theorem>refinements,solved,covers;
 std::map<std::pair<Symbol,Symbol>,Theorem>ancestry;
 std::map<Symbol,Symbol>boxes; // pattern -> actual box
 std::vector<Theorem>owned;
 Theorem band_union=0,band_cross=0,band_leaf=0;
 std::map<std::tuple<int,unsigned,Symbol>,Theorem>band_support;
 bool parametric=std::getenv("UM4CT_PARAMETRIC_COUNTS");
 std::function<int(Symbol,Symbol)> separating_coordinate;
 struct Cut {int left,right;unsigned index,position;};
 std::map<int,Cut> deferred_cuts;
 std::set<int> prepared_groups;
 unsigned geometry_depth=0;
 Theorem own(Theorem t){t=theory_retain(t);owned.push_back(t);return t;}
 Symbol guard(Symbol state){return predicates?predicates->guard(state):A(z.allows,state,obs);}
 Symbol up(int node,unsigned n){return count.upper(count.sum(node),count.number(n));}
 unsigned capacity(int node){auto i=capacities.find(node);return i==capacities.end()?count.width(node):i->second;}
 Theorem schema(const char*name){return ground_check_symbolic_law(p,name);}
 Theorem templ(const char*name,Symbol x,Symbol y,const std::vector<Theorem>&facts={}){
  return proof_template_instantiate_facts(schema(name),x,y,facts.size(),facts.data());
 }
 Theorem select(const char*name,Symbol x,Symbol y,Symbol result,Symbol original,std::vector<Theorem>facts){
  facts.push_back(proof_as_application(proof_symm(ite_true(result,original)),conditional.Ite,boolean.True,P(result,original)));
  return proof_symm(templ(name,x,y,facts)); // result = original
 }
 Impl(StructureProof*p,Symbol table,Symbol root,unsigned limit,const std::function<int(Symbol,Symbol)>&separating,const PredicateSupport&support,const PatternRanges&ranges,Symbol sources,const std::function<bool(Symbol,Symbol)>&source_fits):p(p),z(ground_check_definitions(p)),count(scalar_count_load_laws(p),cubes),table(table),root(root),sources(sources),table_data(sources?P(table,sources):table),limit(limit),source_fits(source_fits){
  separating_coordinate=separating;
  if(sources){
   theory_require(std::getenv("UM4CT_SIGNED_COUNTS")&&std::getenv("UM4CT_PREDICATE_GUARDS")&&bool(source_fits),"signed count interface options");
   auto*s=ground_check_definitions(p);z.total=require_local_mixed_pattern_count(s);
   z.local=require_local_mixed_count_upper(s);z.witness=require_local_mixed_pattern_witness(s);parametric=true;
  }
  uint64_t start=record_proof_input_steps();cubes.prepare();count.prepare();scope.open();
  for(Symbol f:{z.allows,z.upper,z.total,z.fit,z.witness,z.local,z.cons,z.cat,z.meet,z.apart,z.excluded,z.listed,z.empty,z.banned,z.cover})proof_recipes_add_constructor(f);
  if(sources)for(Symbol f:{require_local_pattern_count(ground_check_definitions(p)),require_local_pattern_miss_count(ground_check_definitions(p))})proof_recipes_add_constructor(f);
  num=count.number(limit);obs=parametric?Symbol(Y):A(z.witness,root,P(table_data,num));
  if(std::getenv("UM4CT_PREDICATE_GUARDS"))predicates.reset(new PredicateGuards(p,root,obs,separating,support));
  Symbol a=P0(X),b=P1(X);std::vector<Symbol>atoms{a,b,Y};
  lift=boolean_schema("lemma.fourcolor.guard.lift.v1",X,B(X,boolean.True),{X});
  refine=boolean_schema("lemma.fourcolor.guard.refine.v1",B(a,B(b,Y)),B(B(a,b),Y),atoms);
  refine_application=own(proof_as_application(refine,boolean.And,B(a,b),Y));
  distribute=boolean_schema("lemma.fourcolor.guard.cover.v1",B(O(a,b),Y),O(B(a,Y),B(b,Y)),atoms);
  if(!predicates){
   child[0]=boolean_schema("lemma.fourcolor.guard.child0.v1",a,B(a,O(a,b)),{a,b});
   child[1]=boolean_schema("lemma.fourcolor.guard.child1.v1",b,B(b,O(a,b)),{a,b});
  }
  implication=boolean_schema("lemma.fourcolor.guard.implication.v1",A(boolean.Impl,X,B(X,Y)),A(boolean.Impl,X,Y),{X,Y});
  imprefl=boolean_schema("lemma.fourcolor.guard.imprefl.v1",boolean.True,A(boolean.Impl,X,X),{X});
  falseand=boolean_schema("lemma.fourcolor.guard.false.v1",boolean.False,B(boolean.False,X),{X});
  unsigned zi=0;if(!predicates)for(const char*name:{"guard-pattern-apart","guard-pattern-listed","guard-pattern-excluded"}){
   Theorem eq=schema(name);ThmBody h=*get_thm(eq),rhs=*get_thm(theory_node(h.f).definition);
   theory_require(rhs.f==boolean.And,"guarded zero schema shape");
   zero_rules[zi++]=own(proof_as_application(eq,boolean.And,rhs.x,rhs.y));
  }
  ground_check_note_cost(p,"guard-scalar-preparation",record_proof_input_steps()-start);start=record_proof_input_steps();
  auto rows=ground_check_list(p,table);theory_require(sources||!rows.empty(),"guarded scalar nonempty table");
  std::vector<int>bits;std::vector<Symbol>active;
  for(Symbol box:rows){Symbol pattern=A(z.fit,box,obs);boxes[pattern]=box;
   bits.push_back(count.bit(pattern));active.push_back(box);}
  auto balanced=[&](auto&&self,const std::vector<int>&v,size_t lo,size_t hi)->int{if(hi-lo==1)return v[lo];size_t mid=lo+(hi-lo)/2;int a=self(self,v,lo,mid),b=self(self,v,mid,hi),r=count.join(a,b);capacities[r]=capacity(a)+capacity(b);return r;};
  // A disjoint family contributes at most one, independently of the guard.
  // This changes the proof's counting units, not the input target table or
  // its multiplicities. Duplicate targets can never share a group.
  std::vector<std::vector<int>>apart;
  std::vector<std::vector<unsigned>>groups;
  unsigned source_width=sources?ground_check_list(p,sources).size():0;
  unsigned target_limit=limit>=source_width?limit-source_width:0;
  if(!active.empty()&&active.size()<=128&&target_limit<=16){
   apart.assign(active.size(),std::vector<int>(active.size(),-1));
   for(unsigned i=0;i<active.size();++i)for(unsigned j=0;j<i;++j)apart[i][j]=apart[j][i]=separating(active[i],active[j]);
   for(unsigned k=std::max(1u,target_limit);k<=std::min(16u,unsigned(active.size()));++k){groups=scalar_count_partition(apart,k);if(!groups.empty())break;}
  }
  if(!groups.empty()){
   std::vector<int>grouped;
   for(const auto&group:groups){std::vector<int>v;
    int node;
    if(std::getenv("UM4CT_SEPARATION_TREES"))node=separated_group(group,active,bits,ranges,separating);
    else{
    for(unsigned i=0;i<group.size();++i){unsigned ai=group[i];v.push_back(bits[ai]);
     for(unsigned j=0;!parametric&&j<i;++j){unsigned bi=group[j];Symbol pair=P(active[ai],active[bi]),index=ground_check_number(p,apart[ai][bi]);
      Theorem witness=ground_check_apply(p,z.apart,pair,index);theory_require(get_thm(witness)->out==boolean.True,"exclusive group coordinate");
      Symbol a=A(z.fit,active[ai],obs),b=A(z.fit,active[bi],obs),both=B(a,b);
      Theorem eq=select("scalar-pattern-apart",P(pair,index),obs,boolean.False,both,{witness});
      Theorem fact=proof_as_application(eq,boolean.And,a,b);cubes.import_conflict(fact);
     }
    }
    node=balanced(balanced,v,0,v.size());
    }
    auto mark=[&](auto&&self,int n)->void{capacities[n]=1;exclusive.insert(n);auto q=count.node(n);if(q.left>=0){self(self,q.left);self(self,q.right);}};
    mark(mark,node);grouped.push_back(node);
   }
   bits=std::move(grouped);
   group_nodes=bits;
  }
  ground_check_note_cost(p,"guard-scalar-exclusive-groups",record_proof_input_steps()-start);start=record_proof_input_steps();
  if(sources){for(Symbol box:ground_check_list(p,sources)){
   Symbol pattern=N(A(z.fit,box,obs));boxes[pattern]=box;missing_patterns.insert(pattern);
   int bit=count.bit(pattern);bits.push_back(bit);if(!group_nodes.empty())group_nodes.push_back(bit);
  }}
  theory_require(!bits.empty(),"mixed count requires a nonempty table");
  tree=balanced(balanced,bits,0,bits.size());
  if(parametric)table_sum=own(parametric_table());
  else{
   auto view=scalar_count_table_view(p,count,table,obs);
   Theorem permutation=count.rearrange(tree,view.node);
   table_sum=own(proof_trans(permutation,proof_equation(view.equation)));
  }
  ground_check_note_cost(p,"guard-scalar-table-sum",record_proof_input_steps()-start);
 }
 // All count formulas keep the SAME free observation Y through the proof.
 // Only finish() plugs in a counterexample witness. Thus this table equation
 // is literally reusable at another root; no observation transport is needed.
 Theorem parametric_table(){
  ThmBody expected{count.sum(tree),z.total,table_data,Y};
  Theorem t=ground_check_model_fact(p,expected);
  if(t){ground_check_note_cost(p,"parametric-table-reuse",0);return proof_equation(t);}
  uint64_t start=record_proof_input_steps();
  ScalarCountTableView view;
  if(sources){
   auto negative=scalar_count_table_view(p,count,sources,Y,true);
   if(ground_check_list(p,table).empty()){
    view.node=negative.node;
    view.equation=proof_as_application(proof_symm(templ("scalar-mixed-no-target",sources,Y,{negative.equation})),z.total,table_data,Y);
   }else{
    auto positive=scalar_count_table_view(p,count,table,Y);
    view.node=count.join(positive.node,negative.node);
    Theorem facts[]={positive.equation,negative.equation};
    Theorem expanded=proof_application_instantiate_facts(theory_node(z.total).definition,table_data,Y,2,facts);
    view.equation=proof_as_application(proof_symm(proof_equation(expanded)),z.total,table_data,Y);
   }
  }else view=scalar_count_table_view(p,count,table,Y);
  Theorem permutation=count.rearrange(tree,view.node);
  t=proof_as_application(proof_trans(permutation,proof_equation(view.equation)),z.total,table_data,Y);
  ground_check_remember_model_fact(p,t);
  ground_check_note_cost(p,"parametric-table-preparation",record_proof_input_steps()-start);
  return proof_equation(t);
 }
 // A cut certifies two entire families, not all pairs of their members.
 // The host proposes the cut; every leaf band is checked against the actual
 // box using localRangeWithin. Unsupported geometric partitions use the
 // original pairwise certificates, never an unchecked separation claim.
 Theorem support_band(int node,unsigned i,Symbol range){
  auto key=std::make_tuple(node,i,range);auto hit=band_support.find(key);
  if(hit!=band_support.end())return hit->second;
  auto*s=ground_check_definitions(p);auto n=count.node(node);
  Symbol at=four_color_structure_require(s,SC_AT),has=four_color_parts_require(s,PT_CONTAINS);
  Symbol index=ground_check_number(p,i),literal=A(has,range,A(at,obs,index));
  Theorem t;
  if(n.left<0){
   uint64_t start=record_proof_input_steps();
   Symbol box=boxes.at(n.any),constraint=P(index,range);
   Theorem witness=ground_check_apply(p,require_local_range_within(s),box,constraint);
   ground_check_note_cost(p,"group-band-witness",record_proof_input_steps()-start);
   theory_require(get_thm(witness)->out==boolean.True,"separation tree leaf band");
   if(!band_leaf){Theorem rule=schema("scalar-pattern-band");ThmBody rhs=*get_thm(theory_node(get_thm(rule)->f).definition);
    band_leaf=own(proof_as_application(rule,boolean.And,rhs.x,rhs.y));}
   Theorem identity=proof_as_application(proof_template_instantiate(lift,n.any,Y),boolean.And,n.any,boolean.True);
   Theorem facts[]={witness,identity,theory_node(n.any).definition,theory_node(literal).definition};
   t=proof_application_instantiate_facts(band_leaf,P(box,constraint),obs,4,facts);
   ground_check_note_cost(p,"group-band-leaf",record_proof_input_steps()-start);
  }else{
   if(!band_union){Symbol a=P0(X),b=P1(X);
    uint64_t start=record_proof_input_steps();
    band_union=boolean_schema("lemma.fourcolor.band.union.v1",O(B(a,Y),B(b,Y)),B(O(a,b),Y),{a,b,Y});
    owned.push_back(band_union);
    ground_check_note_cost(p,"group-band-preparation",record_proof_input_steps()-start);
   }
   Theorem facts[]={support_band(n.left,i,range),support_band(n.right,i,range)};
   uint64_t start=record_proof_input_steps();
   t=proof_template_instantiate_facts(band_union,P(count.node(n.left).any,count.node(n.right).any),literal,2,facts);
   ground_check_note_cost(p,"group-band-union",record_proof_input_steps()-start);
  }
  ThmBody h=*get_thm(t);
  if(h.f!=boolean.And||h.x!=n.any||h.y!=literal)t=proof_as_application(t,boolean.And,n.any,literal);
  theory_require(get_thm(t)->out==n.any,"separation tree support endpoint");
  return band_support[key]=own(t);
 }
 int separated_group(const std::vector<unsigned>&group,const std::vector<Symbol>&active,const std::vector<int>&bits,
                     const PatternRanges&ranges,const std::function<int(Symbol,Symbol)>&separating){
  if(group.size()==1)return bits[group[0]];
  std::map<unsigned,std::vector<std::pair<unsigned,unsigned>>> data;
  size_t width=0;for(unsigned i:group){data[i]=ranges(active[i]);width=std::max(width,data[i].size());}
  auto at=[&](unsigned i,size_t c){return c<data[i].size()?data[i][c]:std::make_pair(0u,0u);};
  std::vector<unsigned>left,right;unsigned coord=0,cut=0;size_t balance=group.size();
  // A pair already has a direct one-coordinate certificate. Introducing two
  // support implications for it is strictly more work. Small terminal blocks
  // retain that interface; cuts compress only larger cross products.
  for(size_t c=0;group.size()>3&&c<width;++c){auto order=group;
   std::stable_sort(order.begin(),order.end(),[&](unsigned a,unsigned b){return at(a,c)<at(b,c);});
   unsigned hi=0;
   for(size_t k=1;k<order.size();++k){auto r=at(order[k-1],c);if(!r.second)break;
    hi=std::max(hi,r.second);size_t b=std::max(k,order.size()-k);
    if(hi<=at(order[k],c).first&&b<balance){balance=b;coord=c;cut=hi;
     left.assign(order.begin(),order.begin()+k);right.assign(order.begin()+k,order.end());}
   }
  }
  if(left.empty()){
   uint64_t start=record_proof_input_steps();
   for(size_t i=0;!parametric&&i<group.size();++i)for(size_t j=0;j<i;++j){unsigned a=group[i],b=group[j];int k=separating(active[a],active[b]);
    theory_require(k>=0,"pairwise group separation witness");
    Symbol boxes=P(active[a],active[b]),index=ground_check_number(p,k);
    Theorem witness=ground_check_apply(p,z.apart,boxes,index);theory_require(get_thm(witness)->out==boolean.True,"pairwise group separation");
    Symbol x=count.node(bits[a]).any,y=count.node(bits[b]).any;
    Theorem eq=select("scalar-pattern-apart",P(boxes,index),obs,boolean.False,B(x,y),{witness});
    cubes.import_conflict(proof_as_application(eq,boolean.And,x,y));
   }
   auto build=[&](auto&&self,size_t lo,size_t hi)->int{if(hi-lo==1)return bits[group[lo]];
    size_t mid=(lo+hi)/2;int a=self(self,lo,mid),b=self(self,mid,hi);return count.join(a,b);};
   int result=build(build,0,group.size());
   ground_check_note_cost(p,"group-separation-pairwise",record_proof_input_steps()-start);return result;
  }
  int l=separated_group(left,active,bits,ranges,separating),r=separated_group(right,active,bits,ranges,separating);
  if(parametric){int result=count.join(l,r);deferred_cuts.emplace(result,Cut{l,r,coord,cut});return result;}
  return prove_separated_cut(l,r,coord,cut);
 }
 int prove_separated_cut(int l,int r,unsigned coord,unsigned cut,int result=-1){
  uint64_t start=record_proof_input_steps();
  Symbol a=count.node(l).any,b=count.node(r).any,index=ground_check_number(p,coord),end=ground_check_number(p,cut);
  if(parametric){Theorem hit=ground_check_model_fact(p,{boolean.False,boolean.And,a,b});
   if(hit){cubes.import_conflict(hit);ground_check_note_cost(p,"parametric-cut-reuse",0);return result;}}
  Symbol low=P(boolean.False,end),high=P(end,boolean.False);
  Theorem la=support_band(l,coord,low),rb=support_band(r,coord,high);
  auto*s=ground_check_definitions(p);Symbol has=four_color_parts_require(s,PT_CONTAINS),apart=four_color_parts_require(s,PT_DISJOINT);
  Symbol value=A(four_color_structure_require(s,SC_AT),obs,index),u=A(has,low,value),v=A(has,high,value);
  Theorem witness=ground_check_apply(p,apart,low,high);theory_require(get_thm(witness)->out==boolean.True,"separation tree cut");
  Theorem disjoint=select("scalar-bands-apart",P(low,high),value,boolean.False,B(u,v),{witness});
  disjoint=proof_as_application(disjoint,boolean.And,u,v);
  if(!band_cross){Symbol a=P0(X),u=P1(X),b=P0(Y),v=P1(Y);
   uint64_t start=record_proof_input_steps();
   band_cross=boolean_schema("lemma.fourcolor.band.cross.v1",B(B(a,u),B(b,v)),B(B(a,b),B(u,v)),{a,u,b,v});
   owned.push_back(band_cross);
   ground_check_note_cost(p,"group-band-preparation",record_proof_input_steps()-start);
  }
  Theorem zero=proof_as_application(proof_symm(bool_and_false(B(a,b))),boolean.And,B(a,b),boolean.False);
  Theorem facts[]={la,rb,disjoint,zero};
  Theorem eq=proof_template_instantiate_facts(band_cross,P(a,u),P(b,v),4,facts);
  Theorem native=proof_as_application(proof_symm(eq),boolean.And,a,b);
  theory_require(get_thm(native)->out==boolean.False,"band cross endpoint");
  cubes.import_conflict(native);
  if(parametric)ground_check_remember_model_fact(p,native);
  if(result<0)result=count.join(l,r);
  ground_check_note_cost(p,"group-separation-cut",record_proof_input_steps()-start);return result;
 }
 // Host partitioning creates only a plan. Discharge its geometry only when
 // a count bound consumes it, and reuse the actual free-observation theorem.
 void prepare_group(int node){
  if(count.node(node).left<0||prepared_groups.count(node))return;
  uint64_t start=record_proof_input_steps();bool outer=!geometry_depth++;
  auto cut=deferred_cuts.find(node);
  if(cut!=deferred_cuts.end()){
   const auto c=cut->second;prepare_group(c.left);prepare_group(c.right);
   prove_separated_cut(c.left,c.right,c.index,c.position,node);
  }else{
   std::vector<Symbol>leaves;
   auto visit=[&](auto&&self,int n)->void{auto h=count.node(n);if(h.left<0)leaves.push_back(h.any);
    else{self(self,h.left);self(self,h.right);}};visit(visit,node);
   for(size_t i=0;i<leaves.size();++i)for(size_t j=0;j<i;++j){Symbol a=leaves[i],b=leaves[j];
    Theorem fact=ground_check_model_fact(p,{boolean.False,boolean.And,a,b});
    if(!fact){Symbol left=boxes.at(a),right=boxes.at(b);int k=separating_coordinate(left,right);
     theory_require(k>=0,"deferred group separation index");
     Symbol pair=P(left,right),index=ground_check_number(p,k);
     Theorem witness=ground_check_apply(p,z.apart,pair,index);
     theory_require(get_thm(witness)->out==boolean.True,"deferred group coordinate proof");
     Theorem eq=select("scalar-pattern-apart",P(pair,index),obs,boolean.False,B(a,b),{witness});
     fact=proof_as_application(eq,boolean.And,a,b);ground_check_remember_model_fact(p,fact);
    }else ground_check_note_cost(p,"parametric-conflict-reuse",0);
    cubes.import_conflict(fact);
   }
  }
  prepared_groups.insert(node);
  --geometry_depth;
  if(outer)ground_check_note_cost(p,"parametric-group-geometry",record_proof_input_steps()-start);
 }
 ~Impl(){for(Theorem t:owned)theory_release(t);for(Theorem t:{lift,refine,distribute,child[0],child[1],implication,imprefl,falseand})if(t)theory_release(t);}
 Theorem native(Theorem eq,Symbol g,Symbol property){
  Theorem t=proof_as_application(eq,boolean.And,g,property);ThmBody h=*get_thm(t);
  theory_require(h.out==g,"guarded scalar absorption endpoint");return t;
 }
 Theorem lift_fact(Symbol g,Theorem fact){ThmBody h=*get_thm(fact);theory_require(h.out==boolean.True,"unconditional count bound");
  return proof_rewrite_arguments(proof_as_application(proof_template_instantiate(lift,g,Y),boolean.And,g,boolean.True),proof_refl(g),proof_equation(fact));
 }
 Theorem zero(Symbol state,Symbol target,unsigned kind,unsigned index){
  if(predicates)return predicates->zero(state,target,kind,index);
  uint64_t start=record_proof_input_steps();Symbol g=guard(state),pattern=A(z.fit,target,obs),idx=ground_check_number(p,index);
  Symbol input=kind==0?P(ground_check_pair_item(p,state,false),target):state;
  Symbol arg=kind==0?idx:P(target,idx);Symbol op=kind==0?z.apart:kind==1?z.listed:z.excluded;
  uint64_t test_start=record_proof_input_steps();
  Theorem witness=ground_check_apply(p,op,input,arg);theory_require(get_thm(witness)->out==boolean.True,"guarded zero witness");
  uint64_t test_cost=record_proof_input_steps()-test_start;
  ground_check_note_cost(p,kind==0?"guard-scalar-zero-coordinate":kind==1?"guard-scalar-zero-listed":"guard-scalar-zero-intersection",test_cost);
  Symbol property=count.upper(R(pattern),count.number(0));
  Theorem identity=proof_as_application(proof_template_instantiate(lift,g,Y),boolean.And,g,boolean.True);
  // Existing term definitions are already native application facts. Supply
  // them directly; do not reconstruct/transport these same nodes again.
  Theorem facts[]={witness,identity,theory_node(g).definition,theory_node(pattern).definition,
                   theory_node(R(pattern)).definition,theory_node(property).definition};
  for(Theorem t:facts)theory_require(t,"guarded zero application fact");
  Theorem t=proof_application_instantiate_facts(zero_rules[kind],P(state,P(target,idx)),obs,6,facts);
  ThmBody h=*get_thm(t);theory_require(h.out==g&&h.f==boolean.And&&h.x==g&&h.y==property,"native guarded zero endpoint");
  ground_check_note_cost(p,"guard-scalar-zero-adapter",record_proof_input_steps()-start-test_cost);
  ground_check_note_cost(p,"guard-scalar-zero-witness",record_proof_input_steps()-start);return t;
 }
 void impossible(Symbol state,bool excluded,unsigned index){
  uint64_t start=record_proof_input_steps();Symbol g=guard(state),idx=ground_check_number(p,index);
  if(predicates){
   Theorem zero=predicates->impossible(state,excluded,index);
   Theorem value=proof_as_application(proof_template_instantiate(falseand,up(tree,limit),Y),boolean.And,boolean.False,up(tree,limit));
   value=proof_rewrite_arguments(value,zero,proof_refl(up(tree,limit)));
   solved[state]=own(native(proof_trans(proof_symm(zero),proof_equation(value)),g,up(tree,limit)));
   ground_check_note_cost(p,"guard-scalar-impossible",record_proof_input_steps()-start);return;
  }
  Theorem witness=ground_check_apply(p,excluded?z.banned:z.empty,state,idx);
  theory_require(get_thm(witness)->out==boolean.True,"guarded impossible-state witness");
  Theorem zero=select(excluded?"guard-state-excluded":"guard-state-empty",P(state,idx),obs,boolean.False,g,{witness});
  Theorem value=proof_as_application(proof_template_instantiate(falseand,up(tree,limit),Y),boolean.And,boolean.False,up(tree,limit));
  value=proof_rewrite_arguments(value,zero,proof_refl(up(tree,limit)));
  solved[state]=own(native(proof_trans(proof_symm(zero),proof_equation(value)),g,up(tree,limit)));
  ground_check_note_cost(p,"guard-scalar-impossible",record_proof_input_steps()-start);
 }
 void partition(Symbol state,Symbol yes,Symbol no,Theorem cover){
  Symbol g=guard(state),a=guard(yes),b=guard(no);ThmBody h=*get_thm(cover);
  theory_require(h.out==g&&h.f==boolean.Or&&h.x==a&&h.y==b,"guard cover endpoints");
  covers[state]=own(cover);unsigned i=0;
  for(Symbol st:{yes,no}){
   if(predicates){if(st!=state&&!parents.count(st))parents[st]=state;continue;}
   Theorem eq=proof_template_instantiate_facts(child[i++],P(a,b),Y,1,&cover);
   if(st!=state&&!parents.count(st)){parents[st]=state;refinements[st]=own(native(eq,guard(st),g));}
  }
 }
 void target_split(Symbol state,Symbol target,Symbol yes,Symbol no){
  if(predicates){partition(state,yes,no,predicates->split(state,target,yes,no));return;}
  uint64_t start=record_proof_input_steps();Symbol box=ground_check_pair_item(p,state,false);
  Theorem la=ground_check_apply(p,z.len,box,box),lb=ground_check_apply(p,z.len,target,target);
  Symbol av=get_thm(la)->out,bv=get_thm(lb)->out;Theorem lt=ground_check_apply(p,z.lt,av,bv);
  theory_require(get_thm(lt)->out==boolean.False,"guard target length");
  Theorem nt=proof_as_application(proof_symm(bool_evaluate(N(boolean.False))),boolean.Not,boolean.False,boolean.False);
  Symbol g=guard(state),joined=O(guard(yes),guard(no));
  Theorem eq=select("guard-target-cover",P(state,target),obs,joined,g,{la,lb,lt,nt});
  partition(state,yes,no,proof_as_application(proof_symm(eq),boolean.Or,guard(yes),guard(no)));
  ground_check_note_cost(p,"guard-scalar-split",record_proof_input_steps()-start);
 }
 void coordinate_split(Symbol state,Symbol yes,Symbol no,Theorem cover){
  if(predicates){partition(state,yes,no,predicates->coordinate(state,yes,no,cover));return;}
  uint64_t start=record_proof_input_steps();Symbol sides=P(ground_check_pair_item(p,yes,false),ground_check_pair_item(p,no,false));
  Symbol g=guard(state),joined=O(guard(yes),guard(no));
  Theorem eq=select("guard-coordinate-cover",P(state,sides),obs,joined,g,{cover});
  partition(state,yes,no,proof_as_application(proof_symm(eq),boolean.Or,guard(yes),guard(no)));
  ground_check_note_cost(p,"guard-scalar-split",record_proof_input_steps()-start);
 }
 unsigned potential(Symbol state,int node,const std::function<bool(Symbol,Symbol)>&impossible){
  auto key=std::make_pair(state,node);auto hit=possible.find(key);if(hit!=possible.end())return hit->second;
  auto n=count.node(node);unsigned k=n.left<0?!(missing_patterns.count(n.any)?source_fits(state,boxes.at(n.any)):impossible(state,boxes.at(n.any))):potential(state,n.left,impossible)+potential(state,n.right,impossible);
  k=std::min(k,capacity(node));possible[key]=k;return k;
 }
 Theorem global_bound(int node){
  auto old=unconditional.find(node);if(old!=unconditional.end())return old->second;
  ThmBody expected{boolean.True,z.upper,count.sum(node),count.number(capacity(node))};
  if(parametric){Theorem hit=ground_check_model_fact(p,expected);
   if(hit){ground_check_note_cost(p,"parametric-count-bound-reuse",0);return unconditional[node]=own(hit);}}
  Theorem t;auto n=count.node(node);
  if(exclusive.count(node)){if(parametric)prepare_group(node);t=count.group(node);}
  else if(capacity(node)==count.width(node))t=count.loose(node);
  else{Theorem a=global_bound(n.left),b=global_bound(n.right);t=count.add(a,b,capacity(n.left),capacity(n.right));}
  if(parametric)ground_check_remember_model_fact(p,t);
  return unconditional[node]=own(t);
 }
 Theorem refinement(Symbol state,Symbol ancestor){
  if(predicates)return predicates->refinement(state,ancestor);
  if(parents.at(state)==ancestor)return refinements.at(state);
  auto key=std::make_pair(state,ancestor);auto hit=ancestry.find(key);if(hit!=ancestry.end())return hit->second;
  Symbol parent=parents.at(state);Theorem prior=refinement(parent,ancestor);
  Theorem facts[]={refinements.at(state),prior};
  Theorem t=transport(facts[0],facts[1]);
  return ancestry[key]=own(t);
 }
 Theorem transport(Theorem narrower,Theorem property){
  // Consume g = g && parent and parent = parent && u directly in the
  // associativity application. No intermediate equation or closed-u recipe.
  ThmBody a=*get_thm(narrower),b=*get_thm(property);
  theory_require(a.f==boolean.And&&a.out==a.x&&b.f==boolean.And&&b.out==b.x&&a.y==b.out,"guard transport premises");
  Symbol g=a.out,parent=b.out,u=b.y;
  uint64_t start=record_proof_input_steps();
  Theorem facts[]={narrower,property};
  Theorem result=proof_application_instantiate_facts(refine_application,P(g,parent),u,2,facts);
  ThmBody h=*get_thm(result);theory_require(h.out==g&&h.f==boolean.And&&h.x==g&&h.y==u,"native guard transport");
  ground_check_note_cost(p,"guard-scalar-transport-application",record_proof_input_steps()-start);
  return result;
 }
 Theorem sum_bound(Symbol g,int node,Bound a,Bound b){
  auto n=count.node(node);auto key=std::make_tuple(node,a.n,b.n);auto hit=sum_recipes.find(key);
  if(hit==sum_recipes.end()){
   uint64_t start=record_proof_input_steps();
   Symbol ra=up(n.left,a.n),rb=up(n.right,b.n),result=up(node,a.n+b.n);
   if(!parametric)theory_require(proof_constant_definition(ra)&&proof_constant_definition(rb)&&proof_constant_definition(result),"closed count predicates");
   // Specialize the arithmetic once, leaving only the guard variable X.
   // The runtime then consumes the two native child facts directly: two
   // compositions and one elimination, plus projection/constant instances.
   Symbol left=B(X,ra),both=B(left,rb);
   Symbol sum_left=count.sum(n.left),sum_right=count.sum(n.right);
   Theorem types=count.sum_types(sum_left,sum_right,a.n,b.n);
   Theorem eq=templ("guard-count-add",P(X,P(sum_left,sum_right)),P(count.number(a.n),count.number(b.n)));
   eq=fourcolor::scalar_select(eq,types);
   Theorem arithmetic=count.plus(a.n,b.n);
   eq=proof_template_instantiate_facts(eq,X,Y,1,&arithmetic);
   SumRecipe r{own(proof_as_application(eq,boolean.And,both,result)),theory_node(left).definition,theory_node(both).definition,ra,rb,result};
   hit=sum_recipes.emplace(key,r).first;
   ground_check_note_cost(p,"guard-scalar-sum-preparation",record_proof_input_steps()-start);
  }
  uint64_t start=record_proof_input_steps(),preparation=0;const SumRecipe r=hit->second;
  // A child's count predicate is its parent's input. Share these actual
  // substitution facts (and the guard projection) throughout this root;
  // no cache survives the compiler or depends on released scratch slots.
  auto argument=[&](Symbol f){auto key=std::make_pair(g,f);auto old=sum_arguments.find(key);
   if(old!=sum_arguments.end())return old->second;
   if(parametric&&f!=X&&!proof_constant_definition(f)){
    auto cached=sum_invariants.find(f);Theorem invariant;
    if(cached!=sum_invariants.end())invariant=cached->second;
    else{uint64_t begin=record_proof_input_steps();invariant=ground_check_model_fact(p,{f,f,Y,Y});
     if(!invariant){invariant=proof_template_substitute(f,Y,Y);ThmBody h=*get_thm(invariant);
      theory_require(h.out==f&&h.f==f&&h.x==Y&&h.y==Y,"count predicate observation-only");
      ground_check_remember_model_fact(p,invariant);}
     sum_invariants[f]=own(invariant);
     uint64_t calls=record_proof_input_steps()-begin;preparation+=calls;
     ground_check_note_cost(p,"parametric-count-invariance-preparation",calls);}
    auto projection_key=std::make_pair(g,Symbol(Y));auto ph=sum_arguments.find(projection_key);
    Theorem projection=ph==sum_arguments.end()?sum_arguments[projection_key]=own(proof_app(Y,g,Y)):ph->second;
    Theorem t=theory_scratch_reserve(1);
    theory_require(rule_substitute2(invariant,projection,projection,invariant,t),"count predicate invariant application");
    return sum_arguments[key]=own(t);
   }
   return sum_arguments[key]=own(proof_app(f,g,Y));};
  Theorem x=argument(X),ra=argument(r.a),rb=argument(r.b),rc=argument(r.result);
  Theorem out=theory_scratch_reserve(3);
  theory_require(rule_substitute2(r.left,x,ra,a.fact,out)&&rule_substitute2(r.right,out,rb,b.fact,out+1)&&
                 rule_substitute1(r.rule,out+1,rc,out+1,out+2),"native guarded sum application");
  ground_check_note_cost(p,"guard-scalar-sum-application",record_proof_input_steps()-start-preparation);
  return out+2;
 }
 Bound bound(Symbol state,int node,const std::function<bool(Symbol,Symbol)>&impossible,const std::function<Theorem(Symbol,Symbol)>&zero){
  auto key=std::make_pair(state,node);auto hit=bounds.find(key);if(hit!=bounds.end())return hit->second;
  ScratchMark mark=theory_scratch_mark();unsigned k=potential(state,node,impossible);Symbol g=guard(state);Theorem t=0;
  // Prove a needed subtree at the earliest guard giving the same bound.
  // Intermediate search states need no count proof of their own. Hoisting
  // here shares precisely the evidence consumed by later closed leaves.
  Symbol ancestor=state;
  if(k<capacity(node))for(auto parent=parents.find(state);parent!=parents.end();parent=parents.find(parent->second)){
   if(potential(parent->second,node,impossible)!=k)break;
   ancestor=parent->second;
  }
  if(ancestor!=state){
    Bound previous=bound(ancestor,node,impossible,zero);
    uint64_t start=record_proof_input_steps();
    Theorem facts[]={refinement(state,ancestor),previous.fact};
    t=transport(facts[0],facts[1]);
    ground_check_note_cost(p,"guard-scalar-inherit",record_proof_input_steps()-start);
  }
  if(!t&&k==capacity(node)){uint64_t start=record_proof_input_steps();t=lift_fact(g,global_bound(node));
   ground_check_note_cost(p,"guard-scalar-default",record_proof_input_steps()-start);}
  if(!t){auto n=count.node(node);
   if(n.left<0)t=missing_patterns.count(n.any)?predicates->source_zero(state,boxes.at(n.any)):zero(state,boxes.at(n.any));
   else{Bound a=bound(state,n.left,impossible,zero),b=bound(state,n.right,impossible,zero);
    uint64_t start=record_proof_input_steps();
    t=sum_bound(g,node,a,b);
    ground_check_note_cost(p,"guard-scalar-sum",record_proof_input_steps()-start);
   }
  }
  ThmBody h=*get_thm(t);theory_require(h.out==g&&h.f==boolean.And&&h.x==g&&h.y==up(node,k),"guarded subtree bound endpoints");
  Bound result{k,own(t)};bounds[key]=result;theory_scratch_reset(mark);return result;
 }
 Theorem group_deficit(int group){
  auto hit=group_deficits.find(group);if(hit!=group_deficits.end())return hit->second;
  Symbol missing=up(group,0);
  if(parametric){Theorem hit=ground_check_model_fact(p,{missing,boolean.And,missing,up(tree,limit)});
   if(hit){ground_check_note_cost(p,"parametric-group-deficit-reuse",0);return group_deficits[group]=own(hit);}}
  uint64_t start=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();
  Symbol g=up(group,0);std::set<int>path;
  auto find=[&](auto&&self,int n)->bool{
   if(n==group){path.insert(n);return true;}
   if(exclusive.count(n))return false;
   auto h=count.node(n);if(h.left<0)return false;
   bool yes=self(self,h.left)||self(self,h.right);if(yes)path.insert(n);return yes;
  };
  theory_require(find(find,tree)&&capacity(tree)==limit+1,"one-group deficit path");
  auto derive=[&](auto&&self,int n)->Bound{
   if(n==group)return {0,proof_as_application(proof_symm(bool_and_idempotent(g)),boolean.And,g,g)};
   if(!path.count(n))return {capacity(n),lift_fact(g,global_bound(n))};
   auto h=count.node(n);Bound a=self(self,h.left),b=self(self,h.right);
   return {a.n+b.n,sum_bound(g,n,a,b)};
  };
  Bound result=derive(derive,tree);theory_require(result.n==limit,"group deficit count");
  Theorem t=own(result.fact);group_deficits[group]=t;
  if(parametric)ground_check_remember_model_fact(p,t);
  theory_scratch_reset(mark);
  ground_check_note_cost(p,"guard-scalar-group-deficit-preparation",record_proof_input_steps()-start);return t;
 }
 bool tally(Symbol state,const std::function<bool(Symbol,Symbol)>&impossible,const std::function<Theorem(Symbol,Symbol)>&zero,const std::function<unsigned(Symbol,Symbol)>&zero_weight){
  if(solved.count(state))return true;
  if(potential(state,tree,impossible)>limit)return false;
  uint64_t start=record_proof_input_steps();
  if(!std::getenv("UM4CT_FULL_GROUP_SUMS")&&capacity(tree)==limit+1&&group_nodes.size()>1){
   // One missing exclusive group suffices. Derive its contribution only;
   // all other groups' bounds and arithmetic are in a reusable implication.
   auto weight=[&](auto&&self,int node)->unsigned{
    if(bounds.count({state,node}))return 0;
    auto n=count.node(node);return n.left<0?(missing_patterns.count(n.any)?100:zero_weight(state,boxes.at(n.any))):self(self,n.left)+self(self,n.right);
   };
   int best=-1;unsigned best_weight=0;
   for(int n:group_nodes)if(!potential(state,n,impossible)){
    unsigned work=weight(weight,n);
    if(best<0||work<best_weight){best=n;best_weight=work;}
   }
   theory_require(best>=0,"group deficit witness");
   Theorem implication=group_deficit(best);Bound missing=bound(state,best,impossible,zero);
   uint64_t application_start=record_proof_input_steps();
   solved[state]=own(transport(missing.fact,implication));
   ground_check_note_cost(p,"guard-scalar-group-deficit-application",record_proof_input_steps()-application_start);
   ground_check_note_cost(p,"guard-scalar-tally",record_proof_input_steps()-start);return true;
  }
  Bound result=bound(state,tree,impossible,zero);
  if(result.n<=limit){Theorem t=result.fact;
   if(result.n!=limit){uint64_t start=record_proof_input_steps();
    unsigned gap=limit-result.n;Symbol sum=count.sum(tree);
    Theorem types=count.sum_types(sum,boolean.False,result.n,gap);
    Theorem eq=templ("guard-count-weaken",P(guard(state),sum),P(count.number(result.n),count.number(gap)));
    eq=fourcolor::scalar_select(eq,types);
    Theorem facts[]={t,count.plus(result.n,gap)};
    eq=proof_template_instantiate_facts(eq,X,Y,2,facts);
    t=native(eq,guard(state),up(tree,limit));
    ground_check_note_cost(p,"guard-scalar-weaken",record_proof_input_steps()-start);}
   solved[state]=own(t);
  }
  ground_check_note_cost(p,"guard-scalar-tally",record_proof_input_steps()-start);return solved.count(state);
 }
 void merge(Symbol state,Symbol yes,Symbol no){
  uint64_t start=record_proof_input_steps();Theorem facts[]={covers.at(state),solved.at(yes),solved.at(no)};
  Theorem eq=proof_template_instantiate_facts(distribute,P(guard(yes),guard(no)),up(tree,limit),3,facts);
  solved[state]=own(native(proof_symm(eq),guard(state),up(tree,limit)));
  ground_check_note_cost(p,"guard-scalar-merge",record_proof_input_steps()-start);
 }
 Theorem finish(){
  uint64_t start=record_proof_input_steps();Symbol g=guard(root),value=count.upper(A(z.total,table_data,obs),num);
  Theorem countEq=proof_congruence(z.upper,table_sum,proof_refl(num));
  Theorem assumption=proof_rewrite_arguments(solved.at(root),proof_refl(g),countEq);
  Theorem self=proof_as_application(proof_template_instantiate(imprefl,g,Y),boolean.Impl,g,g);
  Theorem facts[]={assumption,self};
  Theorem yes=proof_template_instantiate_facts(implication,g,value,2,facts);
  yes=proof_as_application(yes,boolean.Impl,g,value);
  if(parametric){uint64_t begin=record_proof_input_steps();
   yes=proof_application_instantiate_facts(yes,X,A(z.witness,root,P(table_data,num)),0,nullptr);
   ground_check_note_cost(p,"parametric-count-close",record_proof_input_steps()-begin);}
  std::vector<Theorem> closure_facts{yes};
  if(!sources)closure_facts.push_back(count.normalize_number(limit));
  Theorem eq=templ(sources?"guard-mixed-close":"guard-count-close",root,P(table_data,num),closure_facts);
  Theorem result=ground_check_publish(p,proof_as_application(proof_symm(eq),z.local,root,P(table_data,num)));
  ground_check_note_cost(p,"guard-scalar-closure",record_proof_input_steps()-start);return result;
 }
};
GuardedScalar::GuardedScalar(StructureProof*p,Symbol t,Symbol r,unsigned n,const std::function<int(Symbol,Symbol)>&s,const PredicateSupport&support,const PatternRanges&ranges,Symbol sources,const std::function<bool(Symbol,Symbol)>&fits):p(new Impl(p,t,r,n,s,support,ranges,sources,fits)){}
GuardedScalar::~GuardedScalar()=default;
Theorem GuardedScalar::zero(Symbol s,Symbol t,unsigned k,unsigned i){return p->zero(s,t,k,i);}
void GuardedScalar::impossible(Symbol s,bool e,unsigned i){p->impossible(s,e,i);}
void GuardedScalar::target_split(Symbol s,Symbol t,Symbol y,Symbol n){p->target_split(s,t,y,n);}
void GuardedScalar::coordinate_split(Symbol s,Symbol y,Symbol n,Theorem c){p->coordinate_split(s,y,n,c);}
bool GuardedScalar::tally(Symbol s,const std::function<bool(Symbol,Symbol)>&i,const std::function<Theorem(Symbol,Symbol)>&z,const std::function<unsigned(Symbol,Symbol)>&w){return p->tally(s,i,z,w);}
void GuardedScalar::merge(Symbol s,Symbol y,Symbol n){p->merge(s,y,n);}
Theorem GuardedScalar::finish(){return p->finish();}
