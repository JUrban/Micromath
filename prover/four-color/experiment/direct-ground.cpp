#include "direct-ground.h"
#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <unordered_map>
extern "C" {
#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/logic/ite.h"
#include "prover/logic/eq.h"
#include "prover/logic/bool.h"
#include "prover/logic/fol.h"
}
namespace {
void need(bool b,const char*m){if(!b)throw std::runtime_error(m);}
Symbol out(Theorem t){return get_thm(t)->out;}
}
struct DirectGround::Impl {
 DirectGroundConfig c;
 std::map<Symbol,unsigned>&numbers;std::set<Symbol>&values;
 std::map<Symbol,std::pair<Symbol,Symbol>>&lists;
 std::map<Symbol,std::pair<Symbol,Symbol>>&joins;
 std::function<Symbol(unsigned)> number;std::function<Theorem(Symbol)> constant;
 struct Program {Theorem original=0,body=0;Symbol condition=0,gate=0,yes=0,no=0,kind=0,factor=0;bool prepared=false,normalized_membership=false;};
 struct Rule {Theorem source=0,law=0;Symbol lhs=0,op=0,x=0,y=0;};
 std::map<Symbol,Program> programs;std::set<Symbol> compiled_primitives;
 std::vector<Symbol> prepared_symbols;TheoryRoots* prepared_roots=nullptr;
 std::map<Symbol,unsigned> dependencies;std::map<Symbol,Theorem> invariants;
 std::map<std::pair<Symbol,unsigned>,Theorem> axis_laws;
 std::map<std::string,Rule> rules;
 std::map<Symbol,std::array<Theorem,2>> selectors;
 struct KeyHash {
  static uint64_t mix(uint64_t x) noexcept {x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);return x^(x>>31);}
  size_t operator()(const std::array<Symbol,3>&k) const noexcept {return mix(mix(mix(k[0])^k[1])^k[2]);}
 };
 // Equality checks all three symbols; hash collisions never identify facts.
 // Hash iteration is never used to generate proofs.
 std::unordered_map<std::array<Symbol,3>,Theorem,KeyHash> cache;
 std::map<Symbol,std::vector<std::array<Symbol,3>>> external_keys;
 size_t element_cache_count=0,box_cache_count=0,index_cache_count=0,meet_cache_count=0;
 // Journal only after a checkpoint: evaluators never trimmed need no journal.
 // Overflow falls back to a full scan instead of growing temporary memory.
 std::vector<std::array<Symbol,3>> trim_added;
 std::set<Symbol> trim_policy;
 std::array<bool,4> trim_limits{};
 bool trim_ready=false,trim_overflow=false;
 size_t next_collection=0;
 bool box_query(Symbol f)const{return (c.box_subset&&f==c.box_subset)||(c.box_disjoint&&f==c.box_disjoint);}
 bool index_query(Symbol f)const{
  if(c.prefix_counts.count(f))return true;
  return c.index_full_count&&f&&(f==c.index_full_count||f==c.natural_keys||
    f==c.full_count||f==c.absent||f==c.numeric_sorted||
    f==c.sorted_summary[NS_SUMMARY]||f==c.numeric_range[NR_RANGE]);
 }
 void cache_added(Symbol f,Symbol a,Symbol b){
  if(f==c.at)++element_cache_count;
  if(box_query(f))++box_cache_count;
  if(index_query(f))++index_cache_count;
  if(c.box_meet&&f==c.box_meet)++meet_cache_count;
  if(trim_ready&&!trim_overflow){
   if(trim_added.size()==262144){trim_added.clear();trim_overflow=true;}
   else trim_added.push_back({f,a,b});
  }
 }
 std::vector<Theorem> owned;
 std::map<std::pair<bool,Symbol>,Theorem> shared_head_rules;
 struct NumericSpan { bool valid=false;unsigned size=0,lo=0,hi=0;bool sorted=false,ordered=false; };
 std::map<Symbol,NumericSpan> numeric_spans;
 std::unordered_map<std::array<Symbol,3>,int,KeyHash> sorted_positions;
 bool symbolic_count=false,symbolic_inter=false;
 uint64_t ordered_intersections=0,ordered_cuts=0;
 struct Key {int kind=-1;std::vector<int64_t> code;};
 struct OrderedSpan {int kind=-1;unsigned size=0;Symbol lo=0,hi=0;bool strict=false,ordered=false;};
 std::map<Symbol,Key> keys;
 std::map<Symbol,OrderedSpan> ordered_spans;
 struct SortedView {Symbol view=0,data=0;Theorem count=0,left=0,right=0,rearrangement=0;};
 std::map<Symbol,SortedView> sorted_views;
 struct Occurrences {bool complete=false;std::unordered_map<Symbol,unsigned> indices;};
 std::map<Symbol,Occurrences> occurrences;
 std::map<Symbol,int> table_sizes;
 std::map<unsigned,Symbol> table_shapes;
 std::map<std::pair<unsigned,unsigned>,Theorem> table_accessors,table_members;
 std::map<unsigned,Theorem> table_length_laws;
 struct MemberPath {Symbol view,value;Theorem law;};
 std::map<std::pair<std::string,Symbol>,MemberPath> member_paths;
 std::map<Symbol,Symbol> table_data;
 // Keep one concrete table/view equation, not every queried element. Cached
 // generic accessors already own their theorems independently of run().
 std::set<std::array<Symbol,3>> complete_table_views;
 struct BulkShape {Symbol code=0,reader=0,values=0,view=0;Theorem read=0,value=0,list=0,range=0,root=0;};
 std::map<unsigned,BulkShape> bulk_shapes;
 std::map<std::array<Symbol,3>,BulkShape> bulk_fragments;
 std::array<Theorem,4> bulk_leaf_laws{},bulk_fork_laws{};
 std::map<Symbol,std::array<Theorem,2>> reader_children;
 unsigned preparing_lookup=0;
 std::vector<Symbol> shifts;
 std::vector<Theorem> shift_normal;
 std::map<std::pair<Symbol,unsigned>,Theorem> shift_equations,shift_applications;
 std::map<Symbol,bool> universal_tails;
 std::map<std::pair<Symbol,Symbol>,Theorem> universal_offset_laws;
 Theorem bools[2][2]{},neg[2]{};
 DirectGroundStats counts;bool started=false;unsigned active=0;
 unsigned list_recipe_depth=0;
 struct ListRecipeScope {unsigned&depth;ListRecipeScope(unsigned&n):depth(n){++depth;}~ListRecipeScope(){--depth;}};
 using RouteKey=std::array<Symbol,4>;
 std::map<RouteKey,std::array<uint64_t,5>> routing_counts;
 std::map<Symbol,std::array<uint64_t,2>> consumer_counts;
 std::map<std::string,uint64_t> lookup_phases;
 void lookup_phase(const char*phase,unsigned n,uint64_t calls){
  if(c.profile_routing)++lookup_phases[std::string(phase)+"\t"+std::to_string(n)+"\t"+std::to_string(calls)];
 }
 std::map<Symbol,std::string> table_origins;
 std::set<Symbol> origin_seen;
 struct ConcreteView {Symbol table;unsigned length;uint64_t calls;};
 std::vector<ConcreteView> concrete_views;
 void tag_input(Symbol v,const std::string&label){
  if(!c.profile_routing||!origin_seen.insert(v).second)return;
  if(joins.count(v)){table_origins.emplace(v,label);auto p=joins.at(v);tag_input(p.first,label);tag_input(p.second,label);}
  else if(lists.count(v)){table_origins.emplace(v,label);auto p=lists.at(v);tag_input(p.first,label);tag_input(p.second,label);}
  else{auto d=theory_node(v).definition;if(d){ThmBody h=*get_thm(d);if(h.f==boolean.Pair){tag_input(h.x,label);tag_input(h.y,label);}}}
 }
 struct Frame {Symbol owner;uint64_t begin,children,eq_work;size_t eq_frame;Symbol consumer;RouteKey route;};
 std::vector<Frame> frames;std::map<std::string,std::array<uint64_t,3>> profile_counts,equality_counts,query_counts;
 unsigned query_depth=0;
 Impl(const DirectGroundConfig&cfg,std::map<Symbol,unsigned>&ns,std::set<Symbol>&vs,
  std::map<Symbol,std::pair<Symbol,Symbol>>&ls,std::map<Symbol,std::pair<Symbol,Symbol>>&js,
  std::function<Symbol(unsigned)> num,std::function<Theorem(Symbol)> con):
  c(cfg),numbers(ns),values(vs),lists(ls),joins(js),number(num),constant(con){
  for(auto&[name,t]:c.equations){
   // Only computational equations; implication/soundness interfaces remain
   // explicit consumers outside this evaluator.
   ThmBody b=c.deferred_equations.count(t)?c.deferred_equations.at(t):*get_thm(t);if(b.x!=X||b.y!=Y)continue;
   // f(X,Y) is the symbol f itself. Do not inspect f's mathematical body
   // when the rule directly gives an equation for a semantic consumer.
   if(c.external.count(b.out)||c.query_operations.count(b.out)){rules[name]={t,0,b.out,b.out,X,Y};continue;}
   if(name.rfind("ordered-",0)==0&&name.find("count-")!=std::string::npos){rules[name]={t,0,b.out,c.full_count,X,Y};continue;}
   if(name.rfind("ordered-",0)==0&&name.find("inter-zero")!=std::string::npos){rules[name]={t,0,b.out,c.ordered[OT_INTERSECTION],X,Y};continue;}
   if(name=="projected-group-count"||name=="projected-edge-count"){rules[name]={t,0,b.out,c.ordered[name=="projected-group-count"?OT_GROUP_COUNT:OT_EDGE_COUNT],X,Y};continue;}
   if(name=="index-count-normalized"){rules[name]={t,0,b.out,c.index_full_count,X,Y};continue;}
   if(name=="numeric-range-count-zero"||name=="numeric-range-count-full"){rules[name]={t,0,b.out,c.full_count,X,Y};continue;}
   if(name=="numeric-sorted-summary"){rules[name]={t,0,b.out,c.numeric_sorted,X,X};continue;}
   if(name=="numeric-range-from-sorted"){rules[name]={t,0,b.out,c.numeric_range[NR_RANGE],X,X};continue;}
   auto d=theory_node(b.out).definition;if(!d)continue;
   ThmBody h=*get_thm(d);
   bool useful=name!="bulk-readback"&&name.rfind("summary-query-",0)!=0&&name.find("soundness")==std::string::npos&&name.find("transport")==std::string::npos;
   if(!useful||(!primitive(h.f)&&!c.query_operations.count(h.f)))continue;
   rules[name]={t,0,b.out,h.f,h.x,h.y};
  }
  for(Symbol f:c.roots)compile(f);
  if(c.full_count)compile(c.full_count);
  if(c.index_full_count)compile(c.index_full_count);
  for(Symbol f:c.ordered)if(f)compile(f);
  for(auto& row:c.order_summary)for(Symbol f:row)if(f)compile(f);

  for(unsigned i:{OT_BIT_LESS,OT_INTERSECTION,OT_GROUP_COUNT,OT_EDGE_COUNT})if(c.ordered[i]){
   ThmBody h=*get_thm(theory_node(c.ordered[i]).definition);compile(h.x);compile(h.y);
  }
  if(c.index_full_count){
   ThmBody h=*get_thm(theory_node(c.index_full_count).definition);compile(h.x);compile(h.y);
  }
  // Only reachable recurrence bodies are computational recipes. Other family
  // folds may describe semantic conclusions with quantifiers, not finite checks.
  // A prepared evaluator may wait while SAT replay collects unrelated
  // definitions. Its planned gates do not have proved owning facts yet.
  for(const auto&[f,p]:programs)
   for(Symbol v:{f,p.condition,p.gate,p.yes,p.no,p.kind,p.factor})prepared_symbols.push_back(v);
  for(const auto&[name,r]:rules){(void)name;for(Symbol v:{r.lhs,r.op,r.x,r.y})prepared_symbols.push_back(v);}
  prepared_roots=theory_roots(prepared_symbols.data(),prepared_symbols.size());
 }
 bool primitive(Symbol f)const{
  bool ordered_primitive=f&&(f==c.ordered[OT_BIT_LESS]||f==c.ordered[OT_INTERSECTION]||f==c.ordered[OT_GROUP_KEYS]||f==c.ordered[OT_EDGE_KEYS]||f==c.ordered[OT_GROUP_COUNT]||f==c.ordered[OT_EDGE_COUNT]);
  for(unsigned k=1;k<OK_KINDS;++k)ordered_primitive|=f&&f==c.order_summary[k][OS_SUMMARY];
  return ordered_primitive||(f&&(f==c.count_same||f==c.indexed_view[IV_COVER]||f==c.indexed_view[IV_VALUES]))||(f&&(f==c.natural_keys||f==c.index_full_count))||(f&&f==c.absent)||(f&&f==c.sorted_summary[NS_SUMMARY])||(f&&f==c.numeric_sorted)||(f&&f==c.numeric_range[NR_RANGE])||(f&&std::find(c.bulk.begin(),c.bulk.end()-1,f)!=c.bulk.end()-1)||c.external.count(f)||f<=Y||f==boolean.Pair||f==boolean.P0||f==boolean.P1||
   f==boolean.And||f==boolean.Or||f==boolean.Not||f==conditional.Ite||f==equality_axioms.Eq||
   f==c.succ||f==c.norm||f==c.cons||f==c.len||f==c.concat||f==c.listnorm||
   f==c.at||f==c.lt||f==c.add||f==c.sub||(c.full_count&&f==c.full_count)||c.folds.count(f)||
   (c.box_subset&&(f==c.box_subset||f==c.box_disjoint))||(c.box_meet&&f==c.box_meet);
 }
 void compile(Symbol f){
  if(c.query_operations.count(f)&&compiled_primitives.insert(f).second)
   for(auto&[name,r]:rules)if(r.op==f){
    (void)name;compile(c.deferred_equations.count(r.source)?c.deferred_equations.at(r.source).f:get_thm(r.source)->f);compile(r.x);compile(r.y);
   }
  if(primitive(f)){
   if(compiled_primitives.insert(f).second)for(auto&[name,r]:rules)if(r.op==f){
    (void)name;compile(c.deferred_equations.count(r.source)?c.deferred_equations.at(r.source).f:get_thm(r.source)->f);compile(r.x);compile(r.y);
   }
   if((c.absent&&f==c.absent)||(c.box_subset&&(f==c.box_subset||f==c.box_disjoint))||(c.box_meet&&f==c.box_meet))compile_body(f);
   return;
  }
  compile_body(f);
 }
 // Substitution-independent does not mean evaluated. Library preparation can
 // prove constants for closed expressions such as length(catalog); those still
 // need evaluation. Only constructor data may take the constant fast path.
 bool data_value(Symbol f){
  if(values.count(f))return true;
  // Compiled expressions were already classified before their bodies were
  // traversed. In particular, do not rescan long open constructor spines on
  // every application. Explicitly registered literal values still win above.
  if(programs.count(f))return false;
  if(f<=Y)return false;
  auto d=theory_node(f).definition;if(!d)return false;
  ThmBody h=*get_thm(d);
  if(h.f!=boolean.Pair&&h.f!=c.cons&&h.f!=c.concat&&h.f!=c.succ)return false;
  if(!data_value(h.x)||!data_value(h.y))return false;
  if(h.f==c.succ&&!numbers.count(h.x))return false;
  if(h.f==c.cons)lists[f]={h.x,h.y};
  if(h.f==c.concat)joins[f]={h.x,h.y};
  if(h.f==c.succ)numbers[f]=numbers.at(h.x)+1;
  values.insert(f);return true;
 }
 void compile_body(Symbol f){
  if(programs.count(f)||data_value(f))return;
  Theorem d=theory_node(f).definition;need(d,("direct compiler: undefined operator "+std::to_string(f)).c_str());
  ThmBody h=*get_thm(d);Program pr;pr.body=d;programs[f]=pr;
  auto factor=c.factorizations.find(f);
  if(factor!=c.factorizations.end()){
   pr.factor=factor->second;programs[f]=pr;
   ThmBody replacement=*get_thm(theory_node(pr.factor).definition);
   compile(replacement.f);compile(replacement.x);compile(replacement.y);return;
  }
  // Fold only the exact prefix-count/zero expression. The conversion is
  // proved once below, before any graph data are read.
  if(c.absent&&f!=c.absent&&h.f==equality_axioms.Eq&&h.y==boolean.False){
   auto cd=theory_node(h.x).definition;
   if(cd){ThmBody count=*get_thm(cd);
    bool normalized=c.normalized_index_counts&&c.index_full_count&&count.f==c.index_prefix_count;
    if(count.f==c.prefix_count||normalized){
     auto pd=theory_node(count.y).definition,ld=theory_node(count.x).definition;
     if(pd&&ld){ThmBody pair=*get_thm(pd),length=*get_thm(ld);
      if(pair.f==boolean.Pair&&length.f==c.len&&length.x==pair.x&&length.y==pair.x){
       pr.original=d;pr.kind=c.absent;pr.normalized_membership=normalized;
       pr.condition=normalized?term(c.natural_keys,pair.x,pair.x):pair.x;
       pr.yes=normalized?term(c.norm,pair.y,pair.y):pair.y;programs[f]=pr;
       compile(c.absent);compile(pr.condition);compile(pr.yes);compile(h.x);compile(h.y);return;
      }
     }
    }
   }
  }
  if(h.f==boolean.And||h.f==boolean.Or||h.f==conditional.Ite){
   pr.condition=h.x;pr.kind=h.f;
   if(h.f==conditional.Ite&&h.y==boolean.Pair){pr.yes=X;pr.no=Y;}
   else if(h.f==conditional.Ite){auto pd=theory_node(h.y).definition;need(pd,"direct compiler: branch pair");ThmBody b=*get_thm(pd);need(b.f==boolean.Pair,"direct compiler: branch constructor");pr.yes=b.x;pr.no=b.y;}
   else {pr.yes=h.f==boolean.And?h.y:boolean.True;pr.no=h.f==boolean.And?boolean.False:h.y;}
   Symbol y0=term(boolean.P0,Y,Y),y1=term(boolean.P1,Y,Y);
   Symbol yes=term(pr.yes,y0,y1),no=term(pr.no,y0,y1);
   pr.gate=h.f==conditional.Ite?ite(X,yes,no):term(h.f,X,h.f==boolean.And?yes:no);
   programs[f]=pr;compile(pr.condition);compile(pr.yes);compile(pr.no);
  }else {compile(h.f);compile(h.x);compile(h.y);}
 }
 unsigned depends(Symbol f){
  auto it=dependencies.find(f);if(it!=dependencies.end())return it->second;
  unsigned mask;
  if(f==X)mask=1;else if(f==Y)mask=2;else if(theory_node(f).constant)mask=0;
  else if(primitive(f))mask=theory_node(f).unary?1:3;
  else {ThmBody h=*get_thm(theory_node(f).definition);mask=depends(h.x)|depends(h.y);}
  dependencies[f]=mask;return mask;
 }
 Theorem invariant(Symbol f,unsigned axis){
  if(theory_node(f).constant)return theory_node(f).constant+(axis==2);
  if(f==X||f==Y)return proof_app(f,axis==1?X:Y,axis==1?X:Y);
  auto key=std::make_pair(f,axis);auto hit=axis_laws.find(key);if(hit!=axis_laws.end())return hit->second;
  if(axis==1&&theory_node(f).unary)return theory_node(f).unary;
  ThmBody h=*get_thm(theory_node(f).definition);
  Theorem a=invariant(h.x,axis),b=h.x==h.y?a:invariant(h.y,axis),t=theory_scratch_reserve(1);
  need(rule_substitute2(theory_node(f).definition,a,b,theory_node(f).definition,t),"direct invariant recipe");
  return axis_laws[key]=own(t);
 }
 Theorem own(Theorem t){Theorem r=theory_retain(t);owned.push_back(r);return r;}
 void start(const Theorem bs[2][2],const Theorem ns[2]){
  need(!started,"direct backend already started");
  for(const auto&[slot,want]:c.deferred_equations){
   ThmBody actual=*get_thm(slot);
   need(actual.out==want.out&&actual.f==want.f&&actual.x==want.x&&actual.y==want.y,"deferred schema has no matching kernel proof");
  }
  started=true;uint64_t begin=record_proof_input_steps();
  for(unsigned i=0;i<2;++i){Symbol v=i?boolean.True:boolean.False;neg[i]=own(proof_as_application(proof_symm(ns[i]),boolean.Not,v,v));for(unsigned j=0;j<2;++j)bools[i][j]=own(proof_as_application(proof_symm(bs[i][j]),i?boolean.Or:boolean.And,j?boolean.True:boolean.False,X));}
  for(auto&[name,r]:rules)if(compiled_primitives.count(r.op)){
   Theorem equation=proof_symm(r.source);Symbol endpoint=get_thm(equation)->f;
   if(endpoint!=term(r.op,r.x,r.y)){
    // A schema can predate preparation of a unary law. Its explicit f(X,X)
    // node is then an alias of the bare f used by native applications. Prove
    // that single definition conversion here, never during concrete replay.
    Theorem definition=theory_node(endpoint).definition;
    need(definition!=0,"direct schema endpoint has no definition");
    ThmBody d=*get_thm(definition);
    need(d.f==r.op&&d.x==r.x&&d.y==r.y,"direct schema endpoint differs from its application");
    equation=proof_trans(equation,proof_equation(definition));
   }
   r.law=own(proof_as_application(equation,r.op,r.x,r.y));
  }
  prepare_programs();
  if(c.verify_list_recipes&&c.box_meet){
   // Compare the constructor recipes with the original indexed definition,
   // including empty operands, padding, truncation and empty intervals.
   std::vector<Symbol> words{boolean.False};Symbol word=boolean.False;
   for(auto bounds:std::array<std::pair<unsigned,unsigned>,3>{{{0,0},{2,5},{7,4}}}){
    Symbol cell=out(run(boolean.Pair,number(bounds.first),number(bounds.second)));
    word=out(run(c.cons,cell,word));words.push_back(word);
   }
   for(Symbol a:words)for(Symbol b:words)(void)run(c.box_meet,a,b);
  }
  if(c.verify_list_recipes&&c.index_full_count){
   // Includes duplicate and unordered keys, absent keys inside/outside the
   // range, proper prefixes and zero-padded reads beyond the list length.
   for(const std::vector<unsigned>&items:std::vector<std::vector<unsigned>>{
       {},{0},{4,2,4},{0,1,2,3,4,5,6,7},{7,0,6,1,5,2,4,3}}){
    std::vector<Symbol> entries;for(unsigned item:items)entries.push_back(number(item));
    Symbol word=balanced_list(entries,0,entries.size());
    for(unsigned n=0;n<=items.size()+2;++n)for(unsigned q:{0u,2u,4u,8u}){
     Symbol data=out(run(boolean.Pair,word,number(q)));
     Theorem result=run(c.index_prefix_count,number(n),data);
     unsigned expected=0;for(unsigned i=0;i<n;++i)expected+=(i<items.size()?items[i]:0)==q;
     need(out(result)==number(expected),"normalized index count diagnostic");
    }
   }
  }
  counts.preparation=record_proof_input_steps()-begin;counts.programs=programs.size();
 }
 // Gate packing must not depend on which unrelated composite projections
 // have entered the global recipe vocabulary. Preserve just these branches;
 // reduce their argument projections with native kernel applications.
 Theorem gate_substitute(const Program&p,Symbol root,Symbol x,Symbol y,Symbol unfold=0){
  std::map<std::array<Symbol,4>,Theorem> memo;
  std::function<Theorem(Symbol,Symbol,Symbol,bool)> visit;
  visit=[&](Symbol f,Symbol a,Symbol b,bool op)->Theorem{
   auto key=std::array<Symbol,4>{f,a,b,Symbol(op)};auto hit=memo.find(key);if(hit!=memo.end())return hit->second;
   Theorem result;
   if(f<=Y||(op&&(f==p.condition||f==p.yes||f==p.no))||(primitive(f)&&f!=unfold)||theory_node(f).constant)
    result=proof_app(f,a,b);
   else{
    auto d=theory_node(f).definition;need(d,"gate expression definition");ThmBody h=*get_thm(d);
    Theorem l=visit(h.x,a,b,false),r=h.x==h.y?l:visit(h.y,a,b,false);
    Theorem v=visit(h.f,out(l),out(r),true);result=sub2(d,l,r,v);
   }
   memo[key]=result;return result;
  };
  return visit(root,x,y,false);
 }
 void prepare_programs(){
  for(auto&[f,p]:programs)if(p.factor&&!p.prepared){
   ThmBody h=*get_thm(theory_node(p.factor).definition);Program empty;
   Theorem fact=gate_substitute(empty,h.f,h.x,h.y);
   ThmBody got=*get_thm(fact);
   if(got.out!=f&&c.factorization_equal){
    Theorem bridge=c.factorization_equal(f,got.out);
    ThmBody eq=*get_thm(bridge);
    need(eq.out==f&&eq.f==got.out&&eq.x==X&&eq.y==Y,"exact factorization bridge");
    fact=proof_as_application(proof_trans(bridge,proof_equation(fact)),h.f,h.x,h.y);
    got=*get_thm(fact);
   }
   need(got.out==f&&got.f==h.f&&got.x==h.x&&got.y==h.y,
        "factored program must prove the exact original expression");
   p.body=own(fact);p.prepared=true;
  }
  for(auto&[f,p]:programs)if(c.absent&&p.kind==c.absent&&!p.prepared){
   p.prepared=true;ThmBody h=*get_thm(theory_node(c.absent).definition);
   if(p.normalized_membership){
    // Foundation preparation may have established unary laws after compile().
    // Reuse the now-canonical application nodes, rather than an earlier f(X,X)
    // alias. The equality assembled below checks this change of syntax.
    ThmBody equation=*get_thm(p.original),count=*get_thm(theory_node(equation.x).definition),
      pair=*get_thm(theory_node(count.y).definition);
    p.condition=term(c.natural_keys,pair.x,pair.x);p.yes=term(c.norm,pair.y,pair.y);
    compile(p.condition);compile(p.yes);
   }
   Program empty;
   Theorem a=gate_substitute(empty,h.x,p.condition,p.yes,p.normalized_membership?0:c.full_count),b=gate_substitute(empty,h.y,p.condition,p.yes);
   Theorem result=proof_app(h.f,out(a),out(b));
   Theorem converted=sub2(theory_node(c.absent).definition,a,b,result);
   if(p.normalized_membership){
    // Compile the count/map bridge through equality once for this formula.
    // Concrete rows then ask only for absence, not an unnecessary exact count.
    ThmBody equation=*get_thm(p.original),count=*get_thm(theory_node(equation.x).definition),
      pair=*get_thm(theory_node(count.y).definition);
    Theorem wrapper=gate_substitute(empty,c.index_full_count,pair.x,pair.y,c.index_full_count);
    Theorem law=rules.at("index-count-normalized").law;ThmBody bridge=*get_thm(law);
    Theorem mapped=gate_substitute(empty,bridge.out,pair.x,pair.y),
      first=proof_app(X,pair.x,pair.y),second=proof_app(Y,pair.x,pair.y);
    Theorem mapping=proof_equation_symm(sub1(law,first,second,mapped));
    Theorem counted=proof_trans(proof_equation(wrapper),mapping);
    Theorem equality=proof_congruence(equality_axioms.Eq,counted,proof_refl(boolean.False));
    converted=proof_as_application(proof_trans(equality,proof_equation(converted)),c.absent,p.condition,p.yes);
   }
   need(out(converted)==f,"membership fold endpoint");p.body=own(converted);
  }
  // Branch operators stay folded during one-time recipe preparation.
  // They include anonymous selectors/Boolean expressions. Do not leak them
  // into later symbolic theorem compilation: that can shadow its formal
  // subterms and change the meaning of template substitution.
  ProofConstructorScope gate_vocabulary;proof_constructors_begin(&gate_vocabulary);
  for(auto&[f,p]:programs)if(p.gate&&!p.prepared){(void)f;for(Symbol g:{p.condition,p.yes,p.no})proof_recipes_add_constructor(g);}
  for(auto&[f,p]:programs)if(p.gate&&!p.prepared){
   p.prepared=true;Theorem dec=gate_substitute(p,p.gate,p.condition,boolean.Pair);
   need(out(dec)==f,("direct compiler: gate decomposition mismatch "+std::to_string(f)+" != "+std::to_string(out(dec))).c_str());p.body=own(dec);
   if(selectors.count(p.gate))continue;
   std::array<Theorem,2> sel{};
   for(unsigned i=0;i<2;++i){
    if(c.direct_booleans&&((p.kind==boolean.And&&i)||(p.kind==boolean.Or&&!i)))continue;
    Symbol v=i?boolean.True:boolean.False;
    Theorem inst=gate_substitute(p,p.gate,v,boolean.Pair),chosen;
    if(p.kind==conditional.Ite)chosen=i?ite_true(p.yes,p.no):ite_false(p.yes,p.no);
    else chosen=proof_equation_symm(proof_application_instantiate_facts(bools[p.kind==boolean.Or][i],p.kind==boolean.And?p.yes:p.no,Y,0,nullptr));
    Theorem eq=proof_trans(proof_symm(chosen),proof_equation(inst));
    sel[i]=own(proof_as_application(eq,p.gate,v,boolean.Pair));
   }
   selectors[p.gate]=sel;
  }
  for(auto&[f,p]:programs){(void)p;unsigned mask=depends(f);if((mask==1||mask==2)&&!invariants.count(f))invariants[f]=invariant(f,mask);}
  proof_constructors_end(&gate_vocabulary);
 }
 Theorem sub1(Theorem main,Theorem a,Theorem b,Theorem result){Theorem t=theory_scratch_reserve(1);need(rule_substitute1(main,a,b,result,t),"direct recipe substitution1");++counts.applications;return t;}
 Theorem sub2(Theorem main,Theorem a,Theorem b,Theorem result){Theorem t=theory_scratch_reserve(1);need(rule_substitute2(main,a,b,result,t),"direct recipe substitution2");++counts.compositions;return t;}
 Theorem use_law(Theorem t,Symbol x,Symbol y){ThmBody h=*get_thm(t);Theorem a=run(h.x,x,y),b=h.x==h.y?a:run(h.y,x,y),r=run(h.out,x,y);return sub1(t,a,b,r);}
 Theorem use(const std::string&name,Symbol x=X,Symbol y=Y){auto r=rules.find(name);need(r!=rules.end()&&r->second.law,("direct missing prepared rule: "+name).c_str());return use_law(r->second.law,x,y);}
 bool universal_tail(Symbol v){
  if(v==boolean.False)return true;
  auto hit=universal_tails.find(v);if(hit!=universal_tails.end())return hit->second;
  auto cell=lists.find(v);bool result=false;
  if(cell!=lists.end()){
   auto d=theory_node(cell->second.first).definition;
   if(d){ThmBody h=*get_thm(d);result=h.f==boolean.Pair&&h.x==boolean.False&&h.y==boolean.False&&universal_tail(cell->second.second);}
  }
  return universal_tails[v]=result;
 }
 Theorem universal_offset(Symbol f,Symbol tail){
  auto key=std::make_pair(f,tail);auto hit=universal_offset_laws.find(key);
  if(hit!=universal_offset_laws.end())return hit->second;
  Theorem law;
  if(tail==boolean.False){
   law=proof_as_application(proof_symm(rules.at("box-offset-empty").source),f,X,tail);
  }else{
   Symbol rest=lists.at(tail).second;Theorem prior=universal_offset(f,rest);
   // Keep the source/index pair symbolic. The theorem is consequently reused
   // at every index and every state, including states in other branches.
   Theorem source=rules.at("box-offset-any").source;
   Symbol rhs_symbol=get_thm(source)->f;
   Theorem instance=proof_equation(proof_instantiate(source,X,rest));
   Theorem rhs_instance=proof_equation_symm(proof_substitute(rhs_symbol,X,rest));
   Theorem step=proof_trans(instance,rhs_instance);
   ThmBody rhs=*get_thm(theory_node(get_thm(step)->f).definition);
   need(rhs.f==f&&rhs.y==rest,"universal offset step shape");
   Theorem value=proof_equation(proof_instantiate(prior,rhs.x,Y));
   law=proof_as_application(proof_trans(value,proof_symm(step)),f,X,tail);
  }
  ThmBody h=*get_thm(law);need(h.out==boolean.True&&h.f==f&&h.x==X&&h.y==tail,"universal offset law");
  return universal_offset_laws[key]=own(law);
 }
 Theorem unconstrained_offset(Symbol f,Symbol a,Symbol b){
  if(!universal_tail(b))return 0;
  uint64_t begin=record_proof_input_steps();Theorem law=universal_offset(f,b);
  counts.preparation+=record_proof_input_steps()-begin;
  return use_law(law,a,Y);
 }
 // These host maps propose a view. Every application below checks it using
 // kernel definitions, projections and the fixed list equations.
 int table_size(Symbol t){
  auto found=table_sizes.find(t);if(found!=table_sizes.end())return found->second;
  int n=-1;
  if(t==boolean.False)n=0;
  else if(lists.count(t)&&lists.at(t).second==boolean.False)n=1;
  else if(joins.count(t)){
   auto [l,r]=joins.at(t);int a=table_size(l),b=table_size(r);
   if(a>0&&b>0&&a==(a+b)/2)n=a+b;
  }
  return table_sizes[t]=n;
 }
 void register_shape(Symbol s){
  ThmBody h=*get_thm(theory_node(s).definition);
  if(h.f==c.cons){need(h.y==boolean.False,"shape singleton");lists[s]={h.x,h.y};return;}
  need(h.f==c.concat,"shape concatenation");joins[s]={h.x,h.y};
  register_shape(h.x);register_shape(h.y);
 }
 Symbol table_shape(unsigned n){
  auto it=table_shapes.find(n);if(it!=table_shapes.end())return it->second;
  uint64_t start=record_proof_input_steps();Symbol s=c.table_view(n);register_shape(s);tag_input(s,"generic-shape");
  table_shapes[n]=s;lookup_phase("shape",n,record_proof_input_steps()-start);counts.lookup_preparation+=record_proof_input_steps()-start;return s;
 }
 Theorem table_accessor(unsigned n,unsigned i){
  auto key=std::make_pair(n,i);auto it=table_accessors.find(key);if(it!=table_accessors.end())return it->second;
  if(c.bulk_lookups&&n>=c.bulk_min_size){
   bulk_shape(n);auto found=table_accessors.find(key);need(found!=table_accessors.end(),"bulk accessor absent");return found->second;
  }
  Symbol shape=table_shape(n);uint64_t start=record_proof_input_steps();
  Symbol index=number(i);constant(index);
  ++preparing_lookup;Theorem law=own(run(c.at,shape,index));--preparing_lookup;
  table_accessors[key]=law;lookup_phase("numeric-accessor",n,record_proof_input_steps()-start);counts.lookup_preparation+=record_proof_input_steps()-start;return law;
 }
 Theorem save_application(Symbol f,Symbol a,Symbol b,Theorem t){
  ThmBody h=*get_thm(t);need(h.f==f&&h.x==a&&h.y==b,"table application endpoint");
  Theorem saved=theory_retain(t);auto previous=cache.find({f,a,b});if(previous!=cache.end())theory_release(previous->second);
  else cache_added(f,a,b);
  cache[{f,a,b}]=saved;return saved;
 }
 Theorem path_application(Symbol path,Symbol root){
  auto it=cache.find({path,root,X});if(it!=cache.end())return it->second;
  if(path==X)return run(X,root,X);
  Theorem parent;Symbol projection;Theorem definition;
  if(path==boolean.P0||path==boolean.P1){
   parent=run(X,root,X);projection=path;definition=theory_node(path).unary;
  }else{
   definition=theory_node(path).definition;ThmBody h=*get_thm(definition);
   need((h.f==boolean.P0||h.f==boolean.P1)&&h.x==h.y,"table accessor projection path");
   projection=h.f;parent=path_application(h.x,root);
  }
  Symbol p=out(parent);Theorem local=run(projection,p,p);
  return save_application(path,root,X,sub2(definition,parent,parent,local));
 }
 Symbol pair_data(Symbol t){
  auto it=table_data.find(t);if(it!=table_data.end())return it->second;
  Symbol data;
  if(lists.count(t)){need(lists.at(t).second==boolean.False,"table data singleton");data=lists.at(t).first;}
  else{auto [l,r]=joins.at(t);Symbol a=pair_data(l),b=pair_data(r);data=term(boolean.Pair,a,b);}
  table_data[t]=data;return data;
 }
 Theorem shape_application(Symbol shape,Symbol root,Symbol actual){
  auto it=cache.find({shape,root,X});if(it!=cache.end()){need(out(it->second)==actual,"cached table view");return it->second;}
  // Only the selected branch is a list expression; an off-path sibling
  // is a raw projection and must not be inspected as a list.
  Theorem definition=theory_node(shape).definition;
  if(shape==X||shape==boolean.P0||shape==boolean.P1||
     (definition&&(get_thm(definition)->f==boolean.P0||get_thm(definition)->f==boolean.P1))){
   Theorem value=path_application(shape,root);need(out(value)==actual,"sparse view parameter");return value;
  }
  need(definition,"table view definition");ThmBody h=*get_thm(definition);
  Theorem a,b;
  if(h.f==c.cons){
   need(lists.count(actual),"view actual singleton");auto v=lists.at(actual);
   a=path_application(h.x,root);need(out(a)==v.first,"view leaf mismatch");b=run(boolean.False,root,X);
  }else{
   need(h.f==c.concat&&joins.count(actual),"view actual concatenation");auto v=joins.at(actual);
   a=shape_application(h.x,root,v.first);b=shape_application(h.y,root,v.second);
  }
  Theorem literal=theory_node(actual).definition;ThmBody d=*get_thm(literal);
  need(d.f==h.f&&d.x==out(a)&&d.y==out(b),"view constructor mismatch");
  return save_application(shape,root,X,sub2(definition,a,b,literal));
 }
 MemberPath member_path(const std::string&bits,Symbol path=X){
  auto key=std::make_pair(bits,path);auto hit=member_paths.find(key);if(hit!=member_paths.end())return hit->second;
  MemberPath r;
  if(bits.empty()){
   r.view=out(run(c.cons,path,boolean.False));r.value=path;r.law=own(use("list-present-head",path,boolean.False));
  }else{
   bool right=bits[0]=='1';Symbol lp=term(boolean.P0,path,path),rp=term(boolean.P1,path,path);
   auto child=member_path(bits.substr(1),right?rp:lp);
   Symbol left=right?lp:child.view,other=right?child.view:rp;
   r.view=out(run(c.concat,left,other));r.value=child.value;
   Symbol packed=out(run(boolean.Pair,left,other));
   r.law=own(use(right?"list-absent-concat-right":"list-absent-concat-left",packed,r.value));
  }
  save_application(c.absent,r.view,r.value,r.law);
  return member_paths[key]=r;
 }
 Symbol member_data(Symbol table,unsigned i,std::string&bits){
  if(lists.count(table)){auto p=lists.at(table);need(!i&&p.second==boolean.False,"membership leaf");return p.first;}
  auto p=joins.at(table);unsigned n=table_size(p.first);bool right=i>=n;bits+=right?'1':'0';
  Symbol child=member_data(right?p.second:p.first,right?i-n:i,bits);
  return right?term(boolean.Pair,p.first,child):term(boolean.Pair,child,p.second);
 }
 Theorem table_membership(Symbol table,unsigned n,unsigned i){
  // Reuse an already constructed full view, but never construct one merely
  // for containment. Otherwise build only the path to the selected element.
  auto td=table_data.find(table);auto accessor=table_accessors.find({n,i});
  if(td!=table_data.end()&&accessor!=table_accessors.end()){
   ThmBody h=*get_thm(accessor->second);auto view=cache.find({h.x,td->second,X});
   if(view!=cache.end()){
    Theorem view_fact=view->second;
    auto key=std::make_pair(n,i);auto found=table_members.find(key);Theorem law;
    if(found!=table_members.end())law=found->second;
    else{
     if(!lists.count(h.x)&&!joins.count(h.x))register_shape(h.x);
     uint64_t before=record_proof_input_steps();
     law=own(use("list-present-at",h.x,number(i)));table_members[key]=law;
     counts.membership_preparation+=record_proof_input_steps()-before;
    }
    ThmBody member=*get_thm(law);Theorem value=path_application(member.y,td->second);
    return sub1(law,view_fact,value,run(boolean.False,td->second,X));
   }
  }
  std::string bits;Symbol root=member_data(table,i,bits);uint64_t before=record_proof_input_steps();auto recipe=member_path(bits);
  counts.membership_preparation+=record_proof_input_steps()-before;
  Theorem view=shape_application(recipe.view,root,table),value=path_application(recipe.value,root);
  Theorem result=run(boolean.False,root,X);return sub1(recipe.law,view,value,result);
 }
 Theorem concrete_table_view(Symbol table,Symbol shape,unsigned n,Symbol& root){
  uint64_t start=record_proof_input_steps();
  root=pair_data(table);
  bool fresh=!cache.count({shape,root,X});Theorem view=shape_application(shape,root,table);
  complete_table_views.insert({shape,root,X});
  lookup_phase(fresh?"concrete-view-new":"concrete-view-reuse",n,record_proof_input_steps()-start);
  counts.table_view_calls+=record_proof_input_steps()-start;if(fresh){
   ++counts.table_views;if(c.profile_routing)concrete_views.push_back({table,n,record_proof_input_steps()-start});
  }
  return view;
 }
 Theorem table_length(Symbol table,unsigned n){
  uint64_t before=record_proof_input_steps();
  auto found=table_length_laws.find(n);Theorem law;
  if(found!=table_length_laws.end())law=found->second;
  else{
   Symbol shape=table_shape(n);
   before=record_proof_input_steps();
   ++preparing_lookup;law=own(run(c.len,shape,shape));--preparing_lookup;
   need(out(law)==number(n),"generic table length");table_length_laws[n]=law;
   lookup_phase("length-preparation",n,record_proof_input_steps()-before);
   counts.lookup_preparation+=record_proof_input_steps()-before;
  }
  ThmBody h=*get_thm(law);Symbol root;
  Theorem view=concrete_table_view(table,h.x,n,root);
  before=record_proof_input_steps();Theorem value=run(h.out,root,X);
  Theorem result=sub1(law,view,view,value);
  lookup_phase("length-application",n,record_proof_input_steps()-before);
  return result;
 }
 Theorem table_lookup(Symbol table,unsigned n,unsigned i){
  Theorem law=table_accessor(n,i);ThmBody h=*get_thm(law);
  Symbol root;Theorem view=concrete_table_view(table,h.x,n,root);
  uint64_t start=record_proof_input_steps();Theorem index=run(h.y,root,X);
  Theorem value=path_application(h.out,root);
  Theorem result=sub1(law,view,index,value);
  lookup_phase("apply",n,record_proof_input_steps()-start);
  counts.table_lookup_calls+=record_proof_input_steps()-start;++counts.table_lookups;return result;
 }
 // One complete readback theorem per key shape, no size/index adapters.
 void prepare_bulk(){
  if(bulk_leaf_laws[0])return;
  Symbol x0=term(boolean.P0,X,X),x1=term(boolean.P1,X,X);
  Symbol lf=term(c.bulk[BT_LEAF],X,X),fork=term(c.bulk[BT_FORK],x0,x1);
  unsigned ops[]={BT_VALUES,BT_LIST,BT_RANGE,BT_READ};
  for(unsigned j=0;j<4;++j){unsigned op=ops[j];
   auto name=[&](bool leaf){return op==BT_READ?std::string(leaf?"bulk-read-leaf":"bulk-read-fork"):std::string(leaf?"bulk-leaf-":"bulk-fork-")+std::to_string(op);};
   Theorem le=c.equations.at(name(true)),fe=c.equations.at(name(false));

   bulk_leaf_laws[j]=own(proof_as_application(proof_symm(le),c.bulk[op],lf,op==BT_READ?Symbol(Y):lf));
   bulk_fork_laws[j]=own(proof_as_application(proof_symm(fe),c.bulk[op],op==BT_READ?fork:c.bulk[BT_FORK],op==BT_READ?Symbol(Y):c.bulk[BT_FORK]));
  }
 }
 // Small structural instantiator: all intermediates remain native application
 // facts. It deliberately does not evaluate table accesses or unfold mathematics.
 std::array<Theorem,4> bulk_fold(const std::array<Theorem,4>&laws,Symbol x,Symbol y,const std::vector<Theorem>&facts,bool leaf){
  std::map<std::array<Symbol,3>,Theorem> known;
  for(Theorem t:facts){ThmBody h=*get_thm(t);known[{h.f,h.x,h.y}]=t;}
  std::function<Theorem(Symbol,Symbol,Symbol)> eval;
  eval=[&](Symbol f,Symbol a,Symbol b)->Theorem{
   std::array<Symbol,3> key={f,a,b};auto hit=known.find(key);if(hit!=known.end())return hit->second;
   Theorem result;
   if(f<=Y||f==boolean.P0||f==boolean.P1||theory_node(f).constant)result=run(f,a,b);
   else if(f==boolean.Pair||f==c.cons||f==c.concat||f==c.at||f==c.bulk[BT_LEAF]||f==c.bulk[BT_FORK])result=proof_app(f,a,b);
   else if(f==equality_axioms.Eq||f==boolean.And||f==c.succ||f==c.norm)result=run(f,a,b);
   else if(auto diagonal=known.find({f,a,a});diagonal!=known.end()&&theory_node(f).unary){
    // A folded unary child can appear bare in a fork expression evaluated at
    // both children. Transport the checked diagonal result to that application.
    Theorem projection=run(X,a,b);
    result=sub2(theory_node(f).unary,projection,projection,diagonal->second);
   }
   else{
    need(f!=c.bulk[BT_RANGE]&&f!=c.bulk[BT_LIST]&&f!=c.bulk[BT_VALUES]&&f!=c.bulk[BT_READ],"bulk compiler missing child fact");
    Theorem def=theory_node(f).definition;need(def,"bulk compiler undefined expression");ThmBody h=*get_thm(def);
    Theorem l=eval(h.x,a,b),r=h.x==h.y?l:eval(h.y,a,b);
    Theorem app=eval(h.f,out(l),out(r));result=sub2(def,l,r,app);
   }
   ThmBody h=*get_thm(result);need(h.f==f&&h.x==a&&h.y==b,"bulk compiler application endpoint");
   known[key]=result;return result;
  };
  std::array<Theorem,4> result;
  for(unsigned i=0;i<4;++i){ThmBody h=*get_thm(laws[i]);
   Symbol px=x,py=y;if(!leaf&&i<3){ThmBody d=*get_thm(theory_node(x).definition);px=d.x;py=d.y;}
   Theorem a=eval(h.x,px,py),b=h.x==h.y?a:eval(h.y,px,py),v=eval(h.out,px,py);
   result[i]=sub1(laws[i],a,b,v);ThmBody r=*get_thm(result[i]);known[{r.f,r.x,r.y}]=result[i];
  }
  return result;
 }
 BulkShape build_bulk(unsigned first,unsigned n,Symbol path){
  std::array<Symbol,3> key={first,n,path};auto cached=bulk_fragments.find(key);if(cached!=bulk_fragments.end())return cached->second;
  BulkShape z;std::vector<Theorem> facts;Symbol packed;bool leaf=n==1;
  if(leaf){
   Symbol key=number(first);packed=term(boolean.Pair,key,path);z.code=term(c.bulk[BT_LEAF],packed,packed);
   facts.push_back(run(c.norm,key,key));facts.push_back(run(c.succ,key,key));
  }else{
   Symbol lp=term(boolean.P0,path,path),rp=term(boolean.P1,path,path);
   BulkShape l=build_bulk(first,n/2,lp),r=build_bulk(first+n/2,n-n/2,rp);
   packed=term(boolean.Pair,l.code,r.code);z.code=term(c.bulk[BT_FORK],l.code,r.code);
   facts={l.value,r.value,l.list,r.list,l.read,r.read,l.range,r.range};
   Symbol mid=number(first+n/2);facts.push_back(run(equality_axioms.Eq,mid,mid));
   facts.push_back(run(boolean.And,boolean.True,boolean.True));
  }
  // Every native fold shares the same parameter substitution and child facts.
  // In particular no equality/application round trip is done per operation.
  auto results=bulk_fold(leaf?bulk_leaf_laws:bulk_fork_laws,packed,Y,facts,leaf);
  z.value=own(results[0]);z.list=own(results[1]);z.range=own(results[2]);z.read=own(results[3]);
  z.values=out(z.value);z.view=out(z.list);z.reader=out(z.read);
  save_application(c.bulk[BT_RANGE],z.code,z.code,z.range);
  bulk_fragments[key]=z;return z;
 }
 Theorem bulk_valid(const BulkShape&z){
  ThmBody range=*get_thm(theory_node(out(z.range)).definition);
  need(range.f==boolean.Pair,"bulk interval record");
  ThmBody ends=*get_thm(theory_node(range.y).definition);need(ends.f==boolean.Pair,"bulk interval endpoints");
  Theorem eq=run(equality_axioms.Eq,ends.x,boolean.False),both=run(boolean.And,range.x,out(eq));
  Theorem facts[]={z.range,eq,both};
  Theorem raw=proof_application_instantiate_facts(theory_node(c.bulk[BT_VALID]).definition,z.code,z.code,3,facts);
  Theorem equation=proof_trans(proof_equation(raw),proof_symm(proof_equation(both)));
  return proof_as_application(proof_symm(equation),c.bulk[BT_VALID],z.code,z.code);
 }
 void verify_bulk_recipes(){
  if(!c.bulk_lookups)return;
  prepare_bulk();
  // Both scalar and pair-valued leaves are valid. Duplicate, gapped and
  // reversed keys must give false, not an unguarded readback equality.
  BulkShape leaf0=build_bulk(0,1,X),leaf1=build_bulk(1,1,Y),leaf2=build_bulk(2,1,boolean.Pair);
  need(out(bulk_valid(leaf0))==boolean.True,"bulk singleton diagnostic");
  need(out(bulk_valid(leaf2))==boolean.False,"bulk nonzero start diagnostic");
  auto join=[&](const BulkShape&l,const BulkShape&r){
   BulkShape z;z.code=term(c.bulk[BT_FORK],l.code,r.code);Symbol packed=term(boolean.Pair,l.code,r.code);
   std::vector<Theorem> facts={l.value,r.value,l.list,r.list,l.range,r.range,l.read,r.read};
   auto results=bulk_fold(bulk_fork_laws,packed,Y,facts,false);
   z.range=results[2];return out(bulk_valid(z));
  };
  need(join(leaf0,leaf1)==boolean.True,"bulk valid join diagnostic");
  need(join(leaf0,leaf0)==boolean.False,"bulk duplicate key diagnostic");
  need(join(leaf0,leaf2)==boolean.False,"bulk missing key diagnostic");
  need(join(leaf1,leaf0)==boolean.False,"bulk reversed keys diagnostic");
 }
 BulkShape& bulk_shape(unsigned n){
  auto hit=bulk_shapes.find(n);if(hit!=bulk_shapes.end())return hit->second;
  uint64_t before=record_proof_input_steps();
  prepare_bulk();BulkShape z=build_bulk(0,n,X);uint64_t built=record_proof_input_steps();
  Theorem valid=bulk_valid(z);
  need(out(valid)==boolean.True,"bulk key interval");
  uint64_t validated=record_proof_input_steps();
  Theorem facts[]={valid,z.value,z.list};
  Theorem readback=proof_template_instantiate_facts(c.equations.at("bulk-readback"),z.code,Y,3,facts);
  ThmBody h=*get_thm(readback);ThmBody branches=*get_thm(theory_node(h.f).definition);
  need(branches.f==conditional.Ite,"bulk readback conditional");
  Theorem chosen=ite_true(z.values,h.out);
  readback=proof_trans(readback,chosen);
  proof_recipes_add_constructor(z.reader);
  // The code only depends on X. Supply its checked invariance explicitly:
  // other consumers may have registered subterms as folded constructors.
  Theorem diagonal=invariant(z.code,1),x=run(X,X,z.view);
  Theorem unchanged=sub2(diagonal,x,x,diagonal);
  Theorem table_arg=run(Y,X,z.view),reader_value=proof_app(z.reader,X,z.view);
  Theorem reader=sub1(z.read,unchanged,table_arg,reader_value);
  Theorem root=proof_trans(proof_symm(readback),proof_symm(proof_equation(reader)));
  z.root=own(proof_as_application(root,z.reader,X,z.view));
  uint64_t root_done=record_proof_input_steps();
  split_reader(z.reader,z.root,X,z.view);
  for(unsigned i=0;i<n;++i){auto f=cache.find({c.at,z.view,number(i)});need(f!=cache.end(),"bulk prepared leaf");table_accessors[{n,i}]=own(f->second);}
  if(std::getenv("MM4CT_BULK_PROFILE"))std::fprintf(stderr,"bulk n=%u build=%llu valid=%llu root=%llu split=%llu\n",n,(unsigned long long)(built-before),(unsigned long long)(validated-built),(unsigned long long)(root_done-validated),(unsigned long long)(record_proof_input_steps()-root_done));
  lookup_phase("bulk-shape",n,record_proof_input_steps()-before);
  counts.lookup_preparation+=record_proof_input_steps()-before;
  tag_input(z.view,"generic-shape");
  return bulk_shapes.emplace(n,z).first->second;
 }
 void split_reader(Symbol reader,Theorem parent,Symbol table,Symbol data){
  ThmBody h=*get_thm(theory_node(reader).definition);
  if(h.f==c.at){
   need(h.x==Y&&numbers.count(h.y),"bulk reader leaf");
   Theorem a=run(Y,table,data),b=run(h.y,table,data);
   Theorem result=sub1(theory_node(reader).definition,a,b,parent);
   save_application(c.at,out(a),h.y,result);return;
  }
  need(h.f==boolean.Pair,"bulk reader fork");
  auto found=reader_children.find(reader);
  if(found==reader_children.end()){
   std::array<Theorem,2> laws;
   for(unsigned i=0;i<2;++i){Symbol p=i?boolean.P1:boolean.P0;
    Theorem t=proof_template_substitute(p,reader,reader);laws[i]=own(t);
    need(out(t)==(i?h.y:h.x),"bulk child projection");
   }
   found=reader_children.emplace(reader,laws).first;
  }
  for(unsigned i=0;i<2;++i){Symbol child=i?h.y:h.x,p=i?boolean.P1:boolean.P0;
   Theorem local=run(p,out(parent),out(parent));
   Theorem result=sub2(found->second[i],parent,parent,local);
   split_reader(child,result,table,data);
  }
 }
 NumericSpan numeric_span(Symbol a){
  auto hit=numeric_spans.find(a);if(hit!=numeric_spans.end())return hit->second;
  NumericSpan span;
  auto leaf=lists.find(a);
  if(leaf!=lists.end()&&leaf->second.second==boolean.False){
   auto n=numbers.find(leaf->second.first);
   if(n!=numbers.end())span={true,1,n->second,n->second,true,true};
  }else if(joins.count(a)){
   auto parts=joins.at(a);auto x=numeric_span(parts.first),y=numeric_span(parts.second);
   if(x.valid&&y.valid)span={true,x.size+y.size,std::min(x.lo,y.lo),std::max(x.hi,y.hi),x.sorted&&y.sorted&&x.hi<y.lo,x.ordered&&y.ordered&&x.hi<=y.lo};
  }
  numeric_spans[a]=span;return span;
 }
 void list_elements(Symbol a,std::vector<Symbol>&out){
  if(a==boolean.False)return;
  if(joins.count(a)){auto p=joins.at(a);list_elements(p.first,out);list_elements(p.second,out);return;}
  need(lists.count(a),"sorted view input list");auto p=lists.at(a);out.push_back(p.first);list_elements(p.second,out);
 }
 Symbol balanced_list(const std::vector<Symbol>&v,unsigned lo,unsigned n){
  if(!n)return boolean.False;
  if(n==1)return out(run(c.cons,v[lo],boolean.False));
  Symbol a=balanced_list(v,lo,n/2),b=balanced_list(v,lo+n/2,n-n/2);
  return out(run(c.concat,a,b));
 }
 Key key(Symbol a){
  auto hit=keys.find(a);if(hit!=keys.end())return hit->second;
  Key r;auto n=numbers.find(a);if(n!=numbers.end())r={OK_NAT,{int64_t(n->second)}};
  else{auto d=theory_node(a).definition;
   if(d){ThmBody p=*get_thm(d);if(p.f==boolean.Pair){
    if(numbers.count(p.x)&&numbers.count(p.y))r={OK_EDGE,{int64_t(numbers.at(p.x)),int64_t(numbers.at(p.y))}};
    else if(p.x==boolean.False||p.x==boolean.True){auto inner=theory_node(p.y).definition;
     if(inner){ThmBody q=*get_thm(inner);if(q.f==boolean.Pair){
      r={OK_NAME,{p.x==boolean.True?1:0}};
      for(Symbol part:{q.x,q.y}){
       if(part!=boolean.False&&!lists.count(part)&&!joins.count(part)){r.kind=-1;break;}
       std::vector<Symbol> bits;list_elements(part,bits);
       for(auto bit:bits){if(bit!=boolean.False&&bit!=boolean.True){r.kind=-1;break;}r.code.push_back(bit==boolean.True?1:0);}
       r.code.push_back(-1);
      }
     }}
    }
   }}
  }
  return keys[a]=r;
 }
 OrderedSpan ordered_span(Symbol a){
  auto hit=ordered_spans.find(a);if(hit!=ordered_spans.end())return hit->second;
  OrderedSpan r;
  if(lists.count(a)&&lists.at(a).second==boolean.False){auto v=lists.at(a).first;auto k=key(v);r={k.kind,1,v,v,k.kind>=0,k.kind>=0};}
  else if(joins.count(a)){auto p=joins.at(a);auto l=ordered_span(p.first),h=ordered_span(p.second);r.size=l.size+h.size;
   if(l.kind>=0&&l.kind==h.kind){auto akey=key(l.hi),bkey=key(h.lo);r={l.kind,r.size,key(l.lo).code<key(h.lo).code?l.lo:h.lo,key(l.hi).code<key(h.hi).code?h.hi:l.hi,l.strict&&h.strict&&akey.code<bkey.code,l.ordered&&h.ordered&&akey.code<=bkey.code};}
  }
  return ordered_spans[a]=r;
 }
 // Sorting is an untrusted proposal. Fixed, order-independent rearrangement
 // laws certify every partition and assembly; key comparisons never prove a
 // theorem. Actual query pruning still checks the sorted summaries as before.
 Symbol indexed_cover_view(Symbol original){
  std::vector<Symbol> entries;list_elements(original,entries);
  std::vector<unsigned> order;for(unsigned i=0;i<entries.size();++i)order.push_back(i);
  std::stable_sort(order.begin(),order.end(),[&](unsigned a,unsigned b){return key(entries[a]).code<key(entries[b]).code;});
  std::vector<Symbol> tags;
  for(unsigned i:order)tags.push_back(out(run(boolean.Pair,number(i),entries[i])));
  Symbol tagged=balanced_list(tags,0,tags.size());
  // Share the full view; only generic index recipes are needed for witnesses.
  // Do not generate a concrete indexed-access theorem for every tag: consumers
  // need containment, and its recipe reads the value directly by projections.
  if(c.table_view&&tags.size()>1){
   Theorem access=table_accessor(tags.size(),0);ThmBody h=*get_thm(access);
   Symbol root=pair_data(tagged);(void)shape_application(h.x,root,tagged);
   complete_table_views.insert({h.x,root,X});
   for(unsigned i=1;i<tags.size();++i)(void)table_accessor(tags.size(),i);
  }
  Symbol view=out(run(c.indexed_view[IV_VALUES],tagged,tagged));
  Theorem fact;
  try{fact=use("indexed-cover-counts",original,tagged);}
  catch(const std::exception&e){throw std::runtime_error("indexed-cover containment: "+std::string(e.what()));}
  need(out(fact)==boolean.True,"indexed containment rejected");
  fact=save_application(c.count_same,original,view,fact);
  Symbol data=out(run(boolean.Pair,original,view));constant(data);
  sorted_views[original]={view,data,0,0,0,own(fact)};
  return view;
 }
 Symbol rearranged_view(Symbol original){
  auto found=sorted_views.find(original);if(found!=sorted_views.end()){
   if(found->second.rearrangement)save_application(c.count_same,original,found->second.view,found->second.rearrangement);
   return found->second.view;
  }
  std::vector<Symbol> values;list_elements(original,values);
  if(std::is_sorted(values.begin(),values.end(),[&](Symbol a,Symbol b){return key(a).code<key(b).code;}))return original;
  std::vector<Symbol> sorted=values;
  std::stable_sort(sorted.begin(),sorted.end(),[&](Symbol a,Symbol b){return key(a).code<key(b).code;});
  size_t mid=sorted.size()/2;std::map<Symbol,unsigned> wanted;
  for(size_t i=0;i<mid;++i)++wanted[sorted[i]];
  std::vector<unsigned> prefix{0};
  for(Symbol v:values){bool take=wanted[v]!=0;if(take)--wanted[v];prefix.push_back(prefix.back()+take);}
  struct Split {Symbol left,right;};
  auto join=[&](Symbol a,Symbol b){return a==boolean.False?b:b==boolean.False?a:out(run(c.concat,a,b));};
  auto pair=[&](Symbol a,Symbol b){return out(run(boolean.Pair,a,b));};
  auto publish=[&](Symbol a,Symbol b,Theorem proof){
   ThmBody h=*get_thm(proof);need(h.out==boolean.True,"rearrangement premise failed");
   return save_application(c.count_same,a,b,proof);
  };
  std::function<Split(Symbol,unsigned)> partition=[&](Symbol tree,unsigned offset)->Split{
   auto span=ordered_span(tree);unsigned n=span.size;
   need(span.kind>=0&&offset+n<prefix.size(),"partition shape/offset");
   unsigned selected=prefix[offset+n]-prefix[offset];
   if(!selected)return {boolean.False,tree};
   if(selected==n)return {tree,boolean.False};
   need(joins.count(tree),"mixed partition must be a concatenation");auto parts=joins.at(tree);
   Split a=partition(parts.first,offset),b=partition(parts.second,offset+ordered_span(parts.first).size);
   Split result{join(a.left,b.left),join(a.right,b.right)};Symbol output=join(result.left,result.right);
   if(output!=tree){
    unsigned l=(a.left!=boolean.False?1:0)|(a.right!=boolean.False?2:0);
    unsigned r=(b.left!=boolean.False?1:0)|(b.right!=boolean.False?2:0);
    Symbol inputs=pair(parts.first,parts.second),left=pair(a.left,a.right),right=pair(b.left,b.right);
    Theorem proof=use("rearrange-part-"+std::to_string(l)+std::to_string(r),inputs,pair(left,right));
    publish(tree,output,proof);
   }
   return result;
  };
  Split parts=partition(original,0);
  Symbol left=rearranged_view(parts.left),right=rearranged_view(parts.right),view=join(left,right);
  Symbol split=pair(parts.left,parts.right),input=pair(original,split),output=pair(left,right);
  Theorem fact=publish(original,view,use("rearrange-finish",input,output));
  Symbol data=pair(original,view);constant(data);
  sorted_views[original]={view,data,0,0,0,own(fact)};
  return view;
 }
 SortedView& sorted_view(Symbol original){
  auto found=sorted_views.find(original);if(found!=sorted_views.end())return found->second;
  uint64_t before=record_proof_input_steps();std::vector<Symbol> values;list_elements(original,values);
  if(c.count_same){
   Symbol view=c.indexed_view[IV_COVER]?indexed_cover_view(original):rearranged_view(original);auto found=sorted_views.find(original);
   if(found==sorted_views.end()){
    Symbol data=out(run(boolean.Pair,original,view));constant(data);
    Theorem fact=own(run(c.count_same,original,view));
    found=sorted_views.emplace(original,SortedView{view,data,0,0,0,fact}).first;
   }
   ++counts.sorted_view_builds;counts.sorted_view_preparation+=record_proof_input_steps()-before;
   tag_input(view,"aux.rearranged-values");return found->second;
  }
  std::vector<unsigned> indices;for(unsigned i=0;i<values.size();++i)indices.push_back(i);
  std::stable_sort(indices.begin(),indices.end(),[&](unsigned a,unsigned b){return key(values[a]).code<key(values[b]).code;});
  std::vector<Symbol> sorted,perm,inverse(values.size());
  for(unsigned i=0;i<indices.size();++i){unsigned j=indices[i];sorted.push_back(values[j]);perm.push_back(number(j));inverse[j]=number(i);}
  Symbol view=balanced_list(sorted,0,sorted.size()),p=balanced_list(perm,0,perm.size()),q=balanced_list(inverse,0,inverse.size());
  tag_input(view,"aux.sorted-values");tag_input(p,"aux.forward-permutation");tag_input(q,"aux.inverse-permutation");
  Symbol pq=out(run(boolean.Pair,p,q)),tail=out(run(boolean.Pair,view,pq)),data=out(run(boolean.Pair,original,tail));
  constant(data);Theorem valid=run(c.sorted_view[SV_CHECK],data,data);need(out(valid)==boolean.True,"sorted view permutation rejected");
  ++counts.sorted_view_builds;counts.sorted_view_preparation+=record_proof_input_steps()-before;
  return sorted_views[original]={view,data,0,0,0};
 }
 Theorem sorted_transport(Symbol original){
  auto& v=sorted_view(original);if(v.count)return v.count;
  uint64_t before=record_proof_input_steps();need(!symbolic_count,"nested symbolic count");symbolic_count=true;
  if(v.rearrangement)save_application(c.count_same,original,v.view,v.rearrangement);
  v.count=own(use(c.count_same?"rearrange-count":"sorted-view-count",v.data,Y));symbolic_count=false;
  ThmBody h=*get_thm(v.count);compile(h.out);prepare_programs();
  counts.sorted_view_preparation+=record_proof_input_steps()-before;return v.count;
 }
 Theorem inter_transport(Symbol original,bool right){
  auto& v=sorted_view(original);Theorem& law=right?v.right:v.left;if(law)return law;
  uint64_t before=record_proof_input_steps();need(!symbolic_inter,"nested symbolic intersection");symbolic_inter=true;
  if(v.rearrangement)save_application(c.count_same,original,v.view,v.rearrangement);
  law=own(use(c.count_same?(right?"rearrange-inter-right":"rearrange-inter-left"):
   (right?"sorted-view-inter-right":"sorted-view-inter-left"),v.data,Y));symbolic_inter=false;
  ThmBody h=*get_thm(law);compile(h.out);prepare_programs();
  counts.sorted_view_preparation+=record_proof_input_steps()-before;return law;
 }
 int sorted_index(Symbol a,unsigned q){
  std::array<Symbol,3> key={a,Symbol(q),0};auto hit=sorted_positions.find(key);
  if(hit!=sorted_positions.end())return hit->second;
  auto span=numeric_span(a);int i=-1;
  if(span.valid&&span.sorted&&q>=span.lo&&q<=span.hi){
   if(span.size==1)i=0;
   else{auto parts=joins.at(a);auto left=numeric_span(parts.first);
    if(q<=left.hi)i=sorted_index(parts.first,q);
    else{i=sorted_index(parts.second,q);if(i>=0)i+=left.size;}
   }
  }
  sorted_positions[key]=i;return i;
 }
 std::vector<std::array<uint64_t,10>> benchmark_membership(unsigned maximum){
  std::vector<std::array<uint64_t,10>> rows;if(!c.absent)return rows;
  for(unsigned n=8;n<=maximum;n*=2){
   uint64_t start=record_proof_input_steps();std::vector<Symbol> entries;
   // Non-numeric, non-sorted elements: a witness requires no order assumption.
   for(unsigned i=0;i<n;++i)entries.push_back(out(run(boolean.Pair,number((i*3)%n),number(n+i))));
   Symbol table=balanced_list(entries,0,n);
   uint64_t cold_calls=0,depth=0,off_path=0,cold_preparation=0;
   if(c.prepared_membership&&c.table_view){
    need(!table_data.count(table),"cold membership already has table data");
    uint64_t before=record_proof_input_steps(),views=counts.table_views,lookups=counts.table_lookups,prep=counts.membership_preparation;
    ScratchMark mark=theory_scratch_mark();Theorem cold=table_membership(table,n,n/3);
    need(out(cold)==boolean.False,"cold membership");theory_scratch_reset(mark);
    cold_calls=record_proof_input_steps()-before;cold_preparation=counts.membership_preparation-prep;for(unsigned k=n;k>1;k/=2)++depth;
    off_path=counts.table_views-views+counts.table_lookups-lookups;
    need(!off_path,"cold membership performed table lookup/view");
   }
   Symbol length=out(run(c.len,table,table));
   for(unsigned i=0;i<n;++i){need(out(run(c.at,table,number(i)))==entries[i],"membership lookup witness");need(out(run(c.lt,number(i),length))==boolean.True,"membership bound");}
   if(c.prepared_membership&&c.table_view)for(unsigned i=0;i<n;++i){
    ScratchMark mark=theory_scratch_mark();(void)table_membership(table,n,i);theory_scratch_reset(mark);
   }
   uint64_t prepared=record_proof_input_steps(),largest=0;
   for(auto entry:entries){uint64_t before=record_proof_input_steps();need(out(run(c.absent,table,entry))==boolean.False,"positive membership");largest=std::max(largest,record_proof_input_steps()-before);}
   uint64_t end=record_proof_input_steps();for(auto entry:entries)run(c.absent,table,entry);
   rows.push_back({n,n,prepared-start,end-prepared,largest,record_proof_input_steps()-end,cold_calls,depth,off_path,cold_preparation});
  }
  // Default out-of-range value 0 must not become a membership witness.
  Symbol x=number(5),single=out(run(c.cons,x,boolean.False));
  need(out(run(c.at,single,number(3)))==boolean.False,"out-of-range lookup");
  need(out(run(c.absent,single,boolean.False))==boolean.True,"invalid membership witness rejected");
  need(out(run(c.absent,boolean.False,boolean.False))==boolean.True,"empty contains nothing");
  Symbol duplicate=out(run(c.concat,single,single));
  need(out(run(c.absent,duplicate,x))==boolean.False,"duplicate membership");
  need(out(run(c.full_count,duplicate,x))==number(2),"containment does not imply uniqueness");
  return rows;
 }
 std::vector<std::array<uint64_t,8>> benchmark_counts(unsigned maximum){
  std::vector<std::array<uint64_t,8>> rows;
  if(!c.full_count||!c.numeric_sorted)return rows;
  for(unsigned n=8;n<=maximum;n*=2)for(unsigned shuffled=0;shuffled<2;++shuffled){
   uint64_t before=record_proof_input_steps();std::vector<Symbol> items;
   for(unsigned i=0;i<n;++i)items.push_back(number(2+3*shuffled+6*(shuffled?(i*(n/2-1))%n:i)));
   Symbol table=balanced_list(items,0,n);constant(table);
   uint64_t data=record_proof_input_steps()-before;before=record_proof_input_steps();
   if(c.range_counts)(void)run(c.numeric_range[NR_RANGE],table,table);
   Symbol view=table;
   if(shuffled&&c.sorted_views){auto law=sorted_transport(table);ThmBody h=*get_thm(theory_node(out(law)).definition);need(h.f==c.full_count,"count view body");view=h.x;}
   if(c.range_counts)(void)run(c.numeric_range[NR_RANGE],view,view);
   if(c.sorted_counts&&numeric_span(view).sorted)(void)run(c.numeric_sorted,view,view);
   uint64_t preparation=record_proof_input_steps()-before;before=record_proof_input_steps();
   unsigned queries=6*n+6,offset=2+3*shuffled;
   for(unsigned q=0;q<queries;++q){unsigned expected=q>=offset&&(q-offset)%6==0&&(q-offset)/6<n;
    need(out(run(c.full_count,table,number(q)))==number(expected),"count benchmark result");}
   uint64_t calls=record_proof_input_steps()-before;before=record_proof_input_steps();
   for(unsigned q=0;q<queries;++q)(void)run(c.full_count,table,number(q));
   rows.push_back({n,shuffled,queries,data,preparation,calls,record_proof_input_steps()-before,get_thm_used_space()});
  }
  return rows;
 }
 // Raw-export diagnostics retain even facts not used by the graph challenge.
 // Expected host values only choose/check results; every result is replayed.
 std::vector<std::array<uint64_t,10>> benchmark_ordered(unsigned maximum){
  std::vector<std::array<uint64_t,10>> rows;
  if(!c.ordered[OT_INTERSECTION])return rows;
  auto pair=[&](Symbol a,Symbol b){return out(run(boolean.Pair,a,b));};
  auto value=[&](unsigned kind,unsigned i){
   if(kind==OK_NAT)return number(200+2*i);
   if(kind==OK_EDGE)return pair(number(7),number(200+2*i));
   Symbol bits=boolean.False;for(unsigned j=0;j<10;++j)bits=out(run(c.cons,(i>>j)&1?boolean.True:boolean.False,bits));
   return pair(boolean.True,pair(bits,boolean.False));
  };
  auto expected=[&](const std::vector<Symbol>&a,const std::vector<Symbol>&b){unsigned n=0;for(auto x:a)n+=std::find(b.begin(),b.end(),x)!=b.end();return n;};
  for(unsigned kind=0;kind<OK_KINDS;++kind){
   // Strict comparison, then the ADDITIONAL cost of the two selection forms
   // and disequality, with the same comparator result already available.
   for(unsigned i=0;i<3;++i){Symbol a=value(kind,145+2*i),b=value(kind,146+2*i);
    Symbol less=kind==OK_NAT?c.lt:c.ordered[kind==OK_EDGE?OT_EDGE_LESS:OT_NAME_LESS];
    uint64_t begin=record_proof_input_steps();need(out(run(less,a,b))==boolean.True,"order comparison");uint64_t lt=record_proof_input_steps()-begin;
    begin=record_proof_input_steps();need(out(run(c.order_summary[kind][OS_MIN],a,b))==a,"order min");uint64_t mn=record_proof_input_steps()-begin;
    begin=record_proof_input_steps();need(out(run(c.order_summary[kind][OS_MAX],a,b))==b,"order max");uint64_t mx=record_proof_input_steps()-begin;
    begin=record_proof_input_steps();need(out(run(equality_axioms.Eq,a,b))==boolean.False,"order distinct");
    rows.push_back({kind,0,i,lt,mn,mx,record_proof_input_steps()-begin,0,0,0});
   }
   // Counts and intersections preserve LEFT multiplicity, not set cardinality.
   std::vector<std::vector<Symbol>> examples={{},{value(kind,1)},{value(kind,1),value(kind,1)},
    {value(kind,3),value(kind,0),value(kind,2),value(kind,1)},
    {value(kind,1),value(kind,1),value(kind,3),value(kind,0),value(kind,3)}};
   for(auto&a:examples)for(auto&b:examples){
    Symbol x=balanced_list(a,0,a.size()),y=balanced_list(b,0,b.size());unsigned n=expected(a,b);
    need(out(run(c.ordered[OT_INTERSECTION],x,y))==number(n),"ordered intersection multiplicity");
    Symbol chain=boolean.False;for(auto i=a.rbegin();i!=a.rend();++i)chain=out(run(c.cons,*i,chain));
    need(out(run(c.ordered[OT_INTERSECTION],chain,y))==number(n),"cons intersection multiplicity");
    for(auto item:b){unsigned count=std::count(a.begin(),a.end(),item);need(out(run(c.full_count,x,item))==number(count),"ordered count multiplicity");}
   }
   for(unsigned n=8;n<=maximum;n*=2)for(unsigned scenario=0;scenario<3;++scenario){
    std::vector<Symbol>a,b;for(unsigned i=0;i<n;++i)a.push_back(value(kind,i+20));
    if(scenario==0)for(unsigned i=0;i<n;++i)b.push_back(value(kind,i+20+n)); // separated
    if(scenario==1)for(unsigned i=0;i<n;++i)b.push_back(value(kind,2*i+20)); // interleaved
    if(scenario==2)for(unsigned i:{1u,n/3,n/2,n+1})b.push_back(value(kind,i+20)); // small vs large
    uint64_t begin=record_proof_input_steps();Symbol x=balanced_list(a,0,a.size()),y=balanced_list(b,0,b.size());
    (void)run(c.order_summary[kind][OS_SUMMARY],x,x);(void)run(c.order_summary[kind][OS_SUMMARY],y,y);
    uint64_t prep=record_proof_input_steps()-begin;begin=record_proof_input_steps();uint64_t visits=ordered_intersections,cuts=ordered_cuts;
    need(out(run(c.ordered[OT_INTERSECTION],x,y))==number(expected(a,b)),"ordered intersection benchmark");
    uint64_t calls=record_proof_input_steps()-begin;visits=ordered_intersections-visits;cuts=ordered_cuts-cuts;begin=record_proof_input_steps();
    (void)run(c.ordered[OT_INTERSECTION],x,y);
    rows.push_back({kind,n,scenario,prep,calls,record_proof_input_steps()-begin,expected(a,b),visits,cuts,b.size()});
   }
  }
  // Projected counts include reversed edges and loops, never double-count loops.
  Symbol a=number(19),b=number(23),ab=pair(a,b),ba=pair(b,a),aa=pair(a,a);
  std::vector<Symbol> edges={ab,ba,aa,ab};Symbol table=balanced_list(edges,0,edges.size());
  need(out(run(c.ordered[OT_EDGE_COUNT],table,ab))==number(3),"unordered edge multiplicity");
  need(out(run(c.ordered[OT_EDGE_COUNT],table,aa))==number(1),"loop counted once");
  need(out(run(c.ordered[OT_GROUP_COUNT],table,a))==number(3),"projected group multiplicity");
  // Force the concat equality interface even when ordinary evaluation could
  // bypass it by node sharing. Raw replay retains all of these diagnostics.
  if(rules.count("encoding-eq-concat")){
   Symbol sa=out(run(c.cons,a,boolean.False)),sb=out(run(c.cons,b,boolean.False));
   Symbol joined=out(run(c.concat,sa,sb)),chain=out(run(c.cons,a,sb)),reverse=out(run(c.concat,sb,sa));
   auto check=[&](Symbol l0,Symbol l1,Symbol r0,Symbol r1,bool same){
    Theorem t=use("encoding-eq-concat",pair(l0,l1),pair(r0,r1));
    need(out(t)==(same?boolean.True:boolean.False),"aligned concat equality diagnostic");
   };
   // Exercise the general scan meaning directly, even when shortcuts or
   // pointer identity would avoid it. All cases remain in raw replay.
   auto extensional=[&](Symbol l,Symbol r,bool same){
    need(out(use("encoding-list-equality",l,r))==(same?boolean.True:boolean.False),
         "list equality scan diagnostic");
   };
   extensional(boolean.False,boolean.False,true);
   extensional(boolean.False,sa,false);
   extensional(joined,chain,true);
   extensional(joined,reverse,false);
   extensional(joined,sa,false);
   check(joined,sa,chain,sa,true); // equal blocks, different representations
   check(joined,sa,reverse,sa,false); // unequal first block
   check(joined,sa,chain,sb,false); // unequal second block
   check(boolean.False,joined,boolean.False,chain,true); // empty prefix
   check(joined,boolean.False,chain,boolean.False,true); // empty suffix
   Symbol l=out(run(c.concat,sa,out(run(c.cons,b,sa)))),r=out(run(c.concat,joined,sa));
   need(out(run(equality_axioms.Eq,l,r))==boolean.True,"unequal split positions use extensional equality");
  }
  return rows;
 }

 void verify_count_ranges(){
  if(!c.numeric_range[NR_RANGE]||!c.full_count)return;
  // The host proposes expected counts; all matching facts, including rejected
  // range shortcuts and both interval endpoints, remain in the raw certificate.
  for(unsigned size:{4u,9u,33u})for(unsigned kind=0;kind<3;++kind){
   std::vector<unsigned> data;
   for(unsigned i=0;i<size;++i)data.push_back(5+(kind==0?i:kind==1?(i*7)%size:i%3));
   std::function<Symbol(unsigned,unsigned)> build=[&](unsigned lo,unsigned n)->Symbol{
    if(n==1)return out(run(c.cons,number(data[lo]),boolean.False));
    Symbol a=build(lo,n/2),b=build(lo+n/2,n-n/2);return out(run(c.concat,a,b));
   };
   Symbol table=build(0,size);
   bool increasing=std::adjacent_find(data.begin(),data.end(),[](unsigned a,unsigned b){return a>=b;})==data.end();
   need(out(run(c.numeric_sorted,table,table))==(increasing?boolean.True:boolean.False),"strict order diagnostic");
   unsigned hi=*std::max_element(data.begin(),data.end());
   for(unsigned q:{0u,4u,5u,6u,hi,hi+1}){
    unsigned expected=std::count(data.begin(),data.end(),q);
    Theorem result=run(c.full_count,table,number(q));
    need(out(result)==number(expected),"numeric range count mismatch");
    uint64_t before=record_proof_input_steps();(void)run(c.full_count,table,number(q));
    need(record_proof_input_steps()==before,"numeric range repeated query not shared");
   }
  }
  if(c.sorted_view[SV_CHECK]){
   auto list=[&](std::initializer_list<unsigned> values){std::vector<Symbol> items;for(unsigned x:values)items.push_back(number(x));return balanced_list(items,0,items.size());};
   Symbol original=list({7,11,5,9}),view=list({5,7,9,11}),perm=list({2,0,3,1}),inverse=list({1,3,0,2});
   auto check=[&](Symbol v,Symbol p,Symbol q,bool expected){
    Symbol pq=out(run(boolean.Pair,p,q)),tail=out(run(boolean.Pair,v,pq)),data=out(run(boolean.Pair,original,tail));
    need(out(run(c.sorted_view[SV_CHECK],data,data))==(expected?boolean.True:boolean.False),"permutation diagnostic");
   };
   check(view,perm,inverse,true);
   check(list({5,7,9,12}),perm,inverse,false); // changed value
   check(view,list({2,0,3,0}),inverse,false); // duplicate index
   check(view,perm,list({0,3,1,2}),false); // wrong inverse
   check(view,list({2,0,3,4}),inverse,false); // out of domain
   check(list({5,7,9}),perm,inverse,false); // unequal length
  }
  if(c.indexed_view[IV_COVER]){
   auto pair=[&](Symbol a,Symbol b){return out(run(boolean.Pair,a,b));};
   auto list=[&](std::initializer_list<unsigned> data){std::vector<Symbol> v;for(unsigned n:data)v.push_back(number(n));return balanced_list(v,0,v.size());};
   auto tags=[&](std::initializer_list<std::pair<unsigned,unsigned>> data){std::vector<Symbol> v;for(auto [i,x]:data)v.push_back(pair(number(i),number(x)));return balanced_list(v,0,v.size());};
   auto check=[&](Symbol original,unsigned offset,Symbol tagged,bool covered,bool equal_length){
    Symbol input=pair(number(offset),original);
    need(out(run(c.indexed_view[IV_COVER],input,tagged))==(covered?boolean.True:boolean.False),"indexed coverage diagnostic");
    Symbol n=out(run(c.len,original,original)),m=out(run(c.len,tagged,tagged));
    need(out(run(equality_axioms.Eq,n,m))==(equal_length?boolean.True:boolean.False),"indexed coverage length diagnostic");
   };
   Symbol original=list({7,11,7});
   check(original,0,tags({{2,7},{0,7},{1,11}}),true,true);
   check(original,3,tags({{5,7},{3,7},{4,11}}),true,true);
   check(original,0,tags({{0,7},{0,7},{1,11}}),false,true); // missing occurrence
   check(original,0,tags({{2,7},{0,7},{1,12}}),false,true); // wrong value
   check(original,0,tags({{3,7},{0,7},{1,11}}),false,true); // wrong index
   check(original,0,tags({{2,7},{0,7},{1,11},{3,9}}),true,false); // extra entry
   check(original,0,tags({{0,7},{1,11}}),false,false);
   check(boolean.False,0,boolean.False,true,true);
   check(boolean.False,0,tags({{0,7}}),true,false);
  }
 }
 bool truth(Symbol v){need(v==boolean.True||v==boolean.False,"direct Boolean required");return v==boolean.True;}
 Theorem shift_chain(Theorem first,Theorem second){
  Symbol left=get_thm(first)->f,right=get_thm(second)->out;
  if(left!=right)first=proof_trans(first,fol_equal(left,right));
  return proof_trans(first,second);
 }
 Theorem shift_instantiate(Theorem law,Symbol x,Symbol y){
  return proof_equation(proof_template_instantiate(law,x,y));
 }
 void prepare_shift(unsigned k){
  if(shifts.empty()){
   shift_normal.push_back(c.equations.at("nat-normal-successor"));
   shifts.push_back(get_thm(shift_normal.back())->f);
  }
  while(shifts.size()<=k){
   Symbol previous=shifts.back();
   Theorem normal=own(shift_instantiate(shift_normal.back(),previous,previous));
   shifts.push_back(get_thm(normal)->f);shift_normal.push_back(normal);
  }
 }
 Theorem shift_equation(Symbol f,unsigned k){
  auto key=std::make_pair(f,k);auto hit=shift_equations.find(key);
  if(hit!=shift_equations.end())return hit->second;
  const char*base=f==equality_axioms.Eq?"eq-successors":f==c.lt?"lt-successors":f==c.add?"add-successor":"subtract-successors";
  if(!k)return shift_equations[key]=c.equations.at(base);
  prepare_shift(k);Theorem previous=shift_equation(f,k-1);
  Symbol p=shifts[k-1];
  if(f==c.add){
   Theorem lifted=shift_instantiate(previous,p,Y);
   Theorem normalized=proof_congruence(f,shift_normal[k-1],proof_refl(Y));
   Theorem inner=shift_chain(normalized,previous);
   Theorem changed=proof_diagonal_congruence(p,inner);
   return shift_equations[key]=own(shift_chain(lifted,changed));
  }
  Symbol q=out(proof_template_substitute(p,Y,Y));
  Theorem lifted=shift_instantiate(previous,p,q);
  Theorem ny=shift_instantiate(shift_normal[k-1],Y,Y);
  Theorem middle=proof_congruence(f,shift_normal[k-1],ny);
  Theorem joined=shift_chain(lifted,middle);
  return shift_equations[key]=own(shift_chain(joined,previous));
 }
 Theorem block_comparison(Symbol f,unsigned k,Symbol a,Symbol b){
  auto key=std::make_pair(f,k);auto hit=shift_applications.find(key);
  if(hit==shift_applications.end()){
   uint64_t begin=record_proof_input_steps();
   ProofConstructorScope constructors;
   proof_constructors_begin(&constructors);
   for(Symbol operation:{f,c.succ,c.norm})proof_recipes_add_constructor(operation);
   Theorem equation=shift_equation(f,k);
   proof_constructors_end(&constructors);
   ThmBody lhs=*get_thm(theory_node(get_thm(equation)->out).definition);
   need(lhs.f==f,"shift comparison head");
   Theorem native=own(proof_as_application(proof_symm(equation),f,lhs.x,lhs.y));
   ThmBody body=*get_thm(native);compile(body.x);compile(body.y);compile(body.out);
   // Newly compiled shifts contain only compositions, never new branch gates.
   for(auto&[g,p]:programs){(void)p;unsigned mask=depends(g);
    if((mask==1||mask==2)&&!invariants.count(g))invariants[g]=invariant(g,mask);
   }
   counts.preparation+=record_proof_input_steps()-begin;
   hit=shift_applications.emplace(key,native).first;
  }
  return use_law(hit->second,a,b);
 }

 // Tagged names and bit lists repeatedly share head 0 or 1. Cancel that
 // common head in one derived template, rather than rechecking it per pair.
 Theorem shared_head(bool list,Symbol head,Symbol a,Symbol b){
  auto key=std::make_pair(list,head);auto hit=shared_head_rules.find(key);
  if(hit==shared_head_rules.end()){
   uint64_t begin=record_proof_input_steps();
   Symbol x=term(boolean.Pair,head,X),y=term(boolean.Pair,head,Y);
   Theorem eq=shift_instantiate(c.equations.at(list?"encoding-eq-cons":"encoding-eq-pairs"),x,y);
   ThmBody rhs=*get_thm(theory_node(get_thm(eq)->f).definition);
   need(rhs.f==boolean.And,"common head equality conjunction");
   Theorem same=proof_equation_symm(eq_reflexive(head));
   need(get_thm(same)->out==rhs.x,"common head reflexivity endpoint");
   Theorem reduced=proof_congruence(boolean.And,same,proof_refl(rhs.y));
   Theorem identity=proof_equation_symm(proof_application_instantiate_facts(bools[0][1],rhs.y,Y,0,nullptr));
   eq=proof_trans(proof_trans(eq,reduced),identity);
   ThmBody lhs=*get_thm(theory_node(get_thm(eq)->out).definition);
   need(lhs.f==equality_axioms.Eq,"common head equality result");
   Theorem native=own(proof_as_application(proof_symm(eq),equality_axioms.Eq,lhs.x,lhs.y));
   ThmBody h=*get_thm(native);compile(h.x);compile(h.y);compile(h.out);prepare_programs();
   counts.preparation+=record_proof_input_steps()-begin;
   hit=shared_head_rules.emplace(key,native).first;
  }
  return use_law(hit->second,a,b);
 }
 Theorem application(Symbol f,Symbol a,Symbol b){
  if(!c.shared_applications)return proof_app(f,a,b);
  return proof_app_with(f,a,b,[](void*self,Symbol g,Symbol x,Symbol y){return static_cast<Impl*>(self)->run(g,x,y);},this);
 }
 Theorem verify_box(Theorem result,Symbol f,Symbol a,Symbol b){
  if(c.verify_list_recipes&&list_recipe_depth==1){Theorem reference=program(f,a,b);need(out(reference)==out(result),"box recipe differs from original indexed definition");++counts.verified_list_recipes;}
  return result;
 }
 int member_index(Symbol list,Symbol value){
  auto& index=occurrences[list];auto hit=index.indices.find(value);
  if(hit!=index.indices.end())return hit->second;
  if(!index.complete){
   std::vector<Symbol> entries;list_elements(list,entries);
   for(unsigned i=0;i<entries.size();++i)index.indices.emplace(entries[i],i);
   index.complete=true;hit=index.indices.find(value);
   if(hit!=index.indices.end())return hit->second;
  }
  return -1;
 }
 Theorem atom(Symbol f,Symbol a,Symbol b){
  if(f==c.concat&&rules.count("catalog-append-empty")){
   if(a==boolean.False)return use("catalog-append-empty",X,b);
   if(b==boolean.False)return use("catalog-append-empty-right",a,Y);
  }
  if(f&&f==c.indexed_view[IV_COVER]){
   Theorem d=theory_node(a).definition;need(d,"indexed cover argument");
   ThmBody data=*get_thm(d);need(data.f==boolean.Pair,"indexed cover argument pair");
   Symbol offset=data.x,list=data.y;
   if(list==boolean.False)return use("indexed-cover-empty",offset,b);
   bool joined=joins.count(list);need(joined||lists.count(list),"indexed cover list");
   auto parts=joined?joins.at(list):lists.at(list);
   if(!joined)need(parts.second==boolean.False,"indexed cover singleton");
   Symbol body=joined?out(run(boolean.Pair,parts.first,parts.second)):parts.first;
   Symbol input=out(run(boolean.Pair,offset,body));
   return use(joined?"indexed-cover-concat":"indexed-cover-singleton",input,b);
  }
  if(f&&f==c.indexed_view[IV_VALUES]){
   if(a==boolean.False)return use("indexed-values-empty");
   bool joined=joins.count(a);need(joined||lists.count(a),"indexed values list");
   auto parts=joined?joins.at(a):lists.at(a);
   return use(joined?"indexed-values-concat":"indexed-values-cons",parts.first,parts.second);
  }
  if(c.count_same&&f==c.count_same){
   need(a==b,"missing proved rearrangement");return use("rearrange-refl",a,a);
  }
  if(c.absent&&f==c.absent){
   if(c.witness_membership){int i=member_index(a,b);
    if(i>=0){uint64_t start=record_proof_input_steps();Theorem result;int n=table_size(a);
     if(c.prepared_membership&&c.table_view&&n>1)result=table_membership(a,n,i);
     else result=use("list-present-at",a,number(i));
     ++counts.membership_witnesses;counts.membership_calls+=record_proof_input_steps()-start;return result;
    }
   }
   return program(f,a,b);
  }
  if(c.box_meet&&f==c.box_meet){
   ListRecipeScope scope(list_recipe_depth);
   if(a==boolean.False)return verify_box(use("box-meet-empty",X,b),f,a,b);
   if(lists.count(a)&&(b==boolean.False||lists.count(b))){
    auto x=lists.at(a);Symbol px=out(run(boolean.Pair,x.first,x.second));
    if(b==boolean.False)return verify_box(use("box-meet-pad",px),f,a,b);
    auto y=lists.at(b);Symbol py=out(run(boolean.Pair,y.first,y.second));
    return verify_box(use("box-meet-cons",px,py),f,a,b);
   }
   need(false,"native meet needs cons/empty boxes; use MM4CT_INDEXED_MEETS for other shapes");
   return 0;
  }
  if(c.box_subset&&(f==c.box_subset||f==c.box_disjoint)){
   ListRecipeScope scope(list_recipe_depth);
   bool dis=f==c.box_disjoint;
   if(!dis&&a==b)return verify_box(use("box-subset-reflexive",a),f,a,b);
   if(lists.count(a)&&lists.count(b)){
    auto x=lists.at(a),y=lists.at(b);
    Symbol px=out(run(boolean.Pair,x.first,x.second)),py=out(run(boolean.Pair,y.first,y.second));
    return verify_box(use(dis?"box-disjoint-cons":"box-subset-cons",px,py),f,a,b);
   }
   if(joins.count(a)&&joins.count(b)){
    auto x=joins.at(a),y=joins.at(b);
    Symbol nx=out(run(c.len,x.first,x.first)),ny=out(run(c.len,y.first,y.first));
    if(nx==ny){
     Symbol px=out(run(boolean.Pair,x.first,x.second)),py=out(run(boolean.Pair,y.first,y.second));
     return verify_box(use(dis?"box-disjoint-concat":"box-subset-concat",px,py),f,a,b);
    }
   }
   // Arbitrary lengths, empty operands or unequal tree shapes retain the
   // original compiled definition, not an unchecked host-side comparison.
   return program(f,a,b);
  }
  if(c.external.count(f)){need(bool(c.resolve),"missing direct consumer resolver");return c.resolve(f,a,b);}
  if(f<=Y||f==boolean.P0||f==boolean.P1)return application(f,a,b);
  if(f==boolean.Pair||f==c.cons||f==c.concat||f==c.succ){
   Theorem r=application(f,a,b);Symbol v=out(r);
   // Generic lookup/membership recipes also build open constructor shapes.
   // Record their shape, but never misclassify them as closed literal data.
   if(data_value(a)&&data_value(b))values.insert(v);
   if(f==c.cons)lists[v]={a,b};
   if(f==c.concat)joins[v]={a,b};
   if(f==c.succ){need(numbers.count(a),"direct successor natural");numbers[v]=numbers.at(a)+1;}
   return r;
  }
  if(f==boolean.And||f==boolean.Or)return use_law(own_bool(f,a),b,Y);
  if(f==boolean.Not)return use_law(neg[truth(a)],X,Y); // converted below
  if(f==conditional.Ite){auto d=theory_node(b).definition;need(d,"direct ite pair");ThmBody h=*get_thm(d);need(h.f==boolean.Pair,"direct ite constructor");return proof_as_application(proof_symm(truth(a)?ite_true(h.x,h.y):ite_false(h.x,h.y)),f,a,b);}
  auto ni=numbers.find(a),nj=numbers.find(b);
  if(c.normalized_index_counts&&c.index_full_count&&f==c.index_prefix_count){
   Theorem d=theory_node(b).definition;need(d,"normalized count input definition");ThmBody pair=*get_thm(d);
   need(pair.f==boolean.Pair,"normalized count input pair");
   // Only whole lists may use the bridge: proper prefixes and padded reads
   // retain their original indexed semantics.
   int n=table_size(pair.x);
   if(ni!=numbers.end()&&n>1&&ni->second==unsigned(n)){
    ListRecipeScope scope(list_recipe_depth);
    Theorem definition=theory_node(c.index_full_count).definition;ThmBody body=*get_thm(definition);
    Theorem length=run(body.x,pair.x,pair.y),packed=run(body.y,pair.x,pair.y);
    Theorem value=run(c.index_full_count,pair.x,pair.y);
    Theorem result=sub1(definition,length,packed,value);
    if(c.verify_list_recipes&&list_recipe_depth==1){
     bool saved=c.normalized_index_counts;c.normalized_index_counts=false;
     Theorem reference=atom(f,a,b);c.normalized_index_counts=saved;
     need(out(reference)==out(result),"whole index count differs from indexed recurrence");++counts.verified_list_recipes;
    }
    return result;
   }
  }
  if(c.index_full_count&&f==c.index_full_count)return use("index-count-normalized",a,b);
  if(c.full_count&&f==c.prefix_count){
   auto d=theory_node(b).definition;
   if(d){ThmBody pair=*get_thm(d);
    if(pair.f==boolean.Pair){
     Theorem definition=theory_node(c.full_count).definition;
     ThmBody body=*get_thm(definition);
     Theorem length=run(body.x,pair.x,pair.y);
     if(out(length)==a){
      Theorem packed=run(body.y,pair.x,pair.y);
      Theorem value=run(c.full_count,pair.x,pair.y);
      return sub1(definition,length,packed,value);
     }
    }
   }
  }
  if(f&&f==c.ordered[OT_BIT_LESS]){
   if(a==boolean.False)return use("bit-less-empty",X,b);
   if(joins.count(a)||joins.count(b)){
    Theorem definition=theory_node(f).definition;ThmBody body=*get_thm(definition);
    Theorem length=run(body.x,a,b),packed=run(body.y,a,b),answer=run(body.f,out(length),out(packed));
    return sub2(definition,length,packed,answer);
   }
   need(lists.count(a),"bit-order cons left");auto x=lists.at(a);Symbol px=out(run(boolean.Pair,x.first,x.second));
   if(b==boolean.False)return use("bit-less-right-empty",px);
   need(lists.count(b),"bit-order cons right");auto y=lists.at(b);Symbol py=out(run(boolean.Pair,y.first,y.second));return use("bit-less-cons",px,py);
  }
  for(unsigned k=1;k<OK_KINDS;++k)if(f&&f==c.order_summary[k][OS_SUMMARY]){
   auto stem="ordered-"+std::to_string(k)+"-";
   if(a==boolean.False)return use(stem+"empty");
   if(joins.count(a)){auto p=joins.at(a);return use(stem+"concat",p.first,p.second);}
   need(lists.count(a)&&lists.at(a).second==boolean.False,"ordered singleton");return use(stem+"singleton",lists.at(a).first);
  }
  if(f&&(f==c.ordered[OT_GROUP_KEYS]||f==c.ordered[OT_EDGE_KEYS]||f==c.natural_keys)){
   std::string stem=f==c.natural_keys?"natural-keys-":f==c.ordered[OT_GROUP_KEYS]?"group-keys-":"edge-keys-";
   if(a==boolean.False)return use(stem+"empty");
   if(joins.count(a)){auto p=joins.at(a);return use(stem+"concat",p.first,p.second);}
   need(lists.count(a),"projected keys constructor");auto p=lists.at(a);return use(stem+"cons",p.first,p.second);
  }
  if(f&&f==c.ordered[OT_GROUP_COUNT])return use("projected-group-count",a,b);
  if(f&&f==c.ordered[OT_EDGE_COUNT])return use("projected-edge-count",a,b);
  if(c.ordered_queries&&f&&(f==c.prefix_group||f==c.prefix_edge)){
   auto pd=theory_node(b).definition;if(pd){ThmBody p=*get_thm(pd);if(p.f==boolean.Pair){
    Symbol wrapper=c.ordered[f==c.prefix_group?OT_GROUP_COUNT:OT_EDGE_COUNT];
    Theorem definition=theory_node(wrapper).definition;ThmBody body=*get_thm(definition);
    Theorem length=run(body.x,p.y,p.x);
    if(out(length)==a){Theorem packed=run(body.y,p.y,p.x),value=run(wrapper,p.y,p.x);return sub1(definition,length,packed,value);}
   }}
  }
  if(c.ordered_queries&&c.ordered[OT_INTERSECTION]&&f==c.prefix_inter){
   auto pd=theory_node(b).definition;if(pd){ThmBody p=*get_thm(pd);if(p.f==boolean.Pair){
    Theorem definition=theory_node(c.ordered[OT_INTERSECTION]).definition;ThmBody body=*get_thm(definition);
    Theorem length=run(body.x,p.x,p.y);
    if(out(length)==a){Theorem packed=run(body.y,p.x,p.y),value=run(c.ordered[OT_INTERSECTION],p.x,p.y);return sub1(definition,length,packed,value);}
   }}
  }
  if(f&&f==c.ordered[OT_INTERSECTION]){
   ++ordered_intersections;
   if(symbolic_inter&&(a==Y||b==Y))return proof_app(f,a,b);
   if(a==boolean.False)return use("intersection-empty-left",X,b);
   if(b==boolean.False)return use("intersection-empty-right",a);
   if(a==b)return use("intersection-same",a);
   auto left=ordered_span(a),right=ordered_span(b);
   if(left.kind>=0&&left.kind==right.kind&&left.strict&&right.strict&&
      (key(left.hi).code<key(right.lo).code||key(right.hi).code<key(left.lo).code))
    {++ordered_cuts;return use("ordered-"+std::to_string(left.kind)+"-inter-zero",a,b);}
   if(lists.count(a)&&lists.at(a).second==boolean.False)return use("intersection-singleton-left",lists.at(a).first,b);
   if(lists.count(b)&&lists.at(b).second==boolean.False)return use("intersection-singleton-right",a,lists.at(b).first);
   if(left.kind>=0&&!left.ordered&&left.size>=3){Theorem t=inter_transport(a,false);return use_law(t,b,b);}
   if(right.kind>=0&&!right.ordered&&right.size>=3){Theorem t=inter_transport(b,true);return use_law(t,a,a);}
   // Split the SMALLER side: splitting the larger one first can scan it all
   // when a few keys span a wide interval. Right-side addition additionally
   // needs distinctness; left-side addition preserves duplicates unconditionally.
   if(right.kind>=0&&right.strict&&right.size<=left.size&&joins.count(b)){
    auto p=joins.at(b);Symbol packed=out(run(boolean.Pair,p.first,p.second));return use("ordered-"+std::to_string(right.kind)+"-inter-right",a,packed);
   }
   bool joined=joins.count(a);need(joined||lists.count(a),"intersection list constructor");
   auto p=joined?joins.at(a):lists.at(a);Symbol packed=out(run(boolean.Pair,p.first,p.second));return use(joined?"intersection-concat-left":"intersection-cons-left",packed,b);
  }
  if(f&&f==c.numeric_sorted)return use("numeric-sorted-summary",a,a);
  if(f&&f==c.sorted_summary[NS_SUMMARY]){
   if(a==boolean.False)return use("sorted-summary-empty");
   if(joins.count(a)){auto v=joins.at(a);return use("sorted-summary-concat",v.first,v.second);}
   need(lists.count(a)&&lists.at(a).second==boolean.False,"sorted summary singleton");
   return use("sorted-summary-singleton",lists.at(a).first);
  }
  if(f&&f==c.numeric_range[NR_RANGE]){
   if(c.sorted_counts&&numeric_span(a).sorted)return use("numeric-range-from-sorted",a,a);
   if(a==boolean.False)return use("numeric-range-empty");
   if(joins.count(a)){auto v=joins.at(a);return use("numeric-range-concat",v.first,v.second);}
   need(lists.count(a)&&lists.at(a).second==boolean.False,"numeric range singleton");
   return use("numeric-range-singleton",lists.at(a).first);
  }
  if(c.full_count&&f==c.full_count){
   if(symbolic_count&&b==Y)return proof_app(f,a,b);
   if(a==boolean.False)return use("list-count-empty",X,b);
   if(c.ordered_queries){auto span=ordered_span(a);auto q=key(b);
    if(span.kind>=0&&q.kind==span.kind&&span.size>=3){auto stem="ordered-"+std::to_string(span.kind)+"-";
     if(span.strict&&(q.code<key(span.lo).code||key(span.hi).code<q.code))return use(stem+"count-zero",a,b);
     if(c.witness_membership&&span.strict&&member_index(a,b)>=0)return use(stem+"count-one",a,b);
     if(!span.ordered){Theorem t=sorted_transport(a);return use_law(t,b,b);}
    }
   }
   if(c.range_counts&&c.numeric_range[NR_RANGE]&&nj!=numbers.end()){
    auto span=numeric_span(a);
    if(span.valid&&span.size>=4&&(nj->second<span.lo||nj->second>span.hi))
     return use("numeric-range-count-zero",a,b);
    if(span.valid&&span.size>=3&&span.lo==span.hi&&span.lo==nj->second)
     return use("numeric-range-count-full",a,b);
   }
   if(c.sorted_counts&&c.numeric_sorted&&nj!=numbers.end()){
    auto span=numeric_span(a);
    if(span.sorted&&span.size>=3){int i=sorted_index(a,nj->second);
     if(i>=0)return use("numeric-sorted-count-at",a,number(i));
    }
   }
   if(c.sorted_views&&(c.sorted_view[SV_CHECK]||c.count_same)&&nj!=numbers.end()){
    auto span=numeric_span(a);
    if(span.valid&&!span.ordered&&span.size>=8){
     Theorem law=sorted_transport(a);++counts.sorted_view_queries;return use_law(law,b,b);
    }
   }
   bool joined=joins.count(a);need(joined||lists.count(a),"full count list constructor");
   auto parts=joined?joins.at(a):lists.at(a);
   Symbol packed=out(run(boolean.Pair,parts.first,parts.second));
   return use(joined?"list-count-concat":"list-count-cons",packed,b);
  }
  if(c.block_naturals&&f==c.add&&ni!=numbers.end()&&nj!=numbers.end()&&ni->second>=2){
   unsigned k=0,block=1;while(block<=ni->second/2){block*=2;++k;}
   return block_comparison(f,k,number(ni->second-block),b);
  }
  if(c.block_naturals&&(f==equality_axioms.Eq||f==c.lt||f==c.sub)&&
     ni!=numbers.end()&&nj!=numbers.end()&&ni->second>=2&&nj->second>=2&&
     !(f==equality_axioms.Eq&&a==b)){
   unsigned minimum=std::min(ni->second,nj->second),k=0,block=1;
   while(block<=minimum/2){block*=2;++k;}
   return block_comparison(f,k,number(ni->second-block),number(nj->second-block));
  }
  if(c.prefix_counts.count(f)&&ni!=numbers.end()&&ni->second){
   ListRecipeScope scope(list_recipe_depth);
   auto d=theory_node(b).definition;need(d,"count input pair");ThmBody body=*get_thm(d);need(body.f==boolean.Pair,"count input constructor");
   Symbol xs=body.x,value=body.y;bool joined=joins.count(xs);
   if(joined||lists.count(xs)){
    auto parts=joined?joins.at(xs):lists.at(xs);
    Symbol pair=out(run(boolean.Pair,parts.first,parts.second));
    Symbol packed=out(run(boolean.Pair,pair,value));
    Theorem result=use(c.prefix_counts.at(f)+(joined?"concat":"cons"),joined?a:number(ni->second-1),packed);
    if(c.verify_list_recipes&&list_recipe_depth==1){Theorem reference=use(c.folds.at(f)+"-step",number(ni->second-1),b);
     need(out(reference)==out(result),"count recipe differs from original indexed recurrence");++counts.verified_list_recipes;
    }
    return result;
   }
  }
  if(f==c.listnorm){
   if(a==boolean.False)return use("encoding-list-normal-empty");
   if(joins.count(a))return use("encoding-list-normal-concat",joins.at(a).first,joins.at(a).second);
   need(lists.count(a),"direct normalized list");return use("encoding-list-normal-cons",lists.at(a).first,lists.at(a).second);
  }
  if(f==c.norm){need(ni!=numbers.end(),"direct normalization natural");return ni->second?use("nat-normal-successor",number(ni->second-1)):use("nat-normal-zero");}
  if(f==equality_axioms.Eq){
   if(a==b)return eq_reflexive(a);
   if(a==boolean.True&&b==boolean.False)return use("eq-true-false");
   if(a==boolean.False&&b==boolean.True)return use("eq-false-true");
   if(rules.count("encoding-eq-pairs")){
    auto ispair=[&](Symbol v){Theorem d=theory_node(v).definition;return d&&get_thm(d)->f==boolean.Pair;};
    if(ispair(a)&&ispair(b)){
     ThmBody x=*get_thm(theory_node(a).definition),y=*get_thm(theory_node(b).definition);
     if(c.shared_head_equality&&x.x==y.x&&(x.x==boolean.False||x.x==boolean.True))
      return shared_head(false,x.x,x.y,y.y);
     return use("encoding-eq-pairs",a,b);
    }
    auto islist=[&](Symbol v){return v==boolean.False||lists.count(v)||joins.count(v);};
    if(islist(a)&&islist(b)){
     if(c.shared_head_equality&&lists.count(a)&&lists.count(b)){
      auto x=lists.at(a),y=lists.at(b);
      if(x.first==y.first&&(x.first==boolean.False||x.first==boolean.True))
       return shared_head(true,x.first,x.second,y.second);
     }
     if(c.constructor_list_equality){
      bool cons=lists.count(a)&&lists.count(b),concat=joins.count(a)&&joins.count(b);
      if(cons||concat){
       auto x=cons?lists.at(a):joins.at(a),y=cons?lists.at(b):joins.at(b);
       if(cons||out(run(c.len,x.first,x.first))==out(run(c.len,y.first,y.first))){
        Symbol px=out(run(boolean.Pair,x.first,x.second)),py=out(run(boolean.Pair,y.first,y.second));
        return use(cons?"encoding-eq-cons":"encoding-eq-concat",px,py);
       }
      }
     }
     return use("encoding-list-equality",a,b);
    }
   }
   need(ni!=numbers.end()&&nj!=numbers.end(),"direct equality natural");
   if(!ni->second)return use("eq-zero-successor",number(nj->second-1));
   if(!nj->second)return use("eq-successor-zero",number(ni->second-1));
   return use("eq-successors",number(ni->second-1),number(nj->second-1));
  }
  if(f==c.lt){need(ni!=numbers.end()&&nj!=numbers.end(),"direct comparison natural");
   if(!ni->second&&!nj->second)return use("lt-zero-zero");
   if(!ni->second)return use("lt-zero-successor",number(nj->second-1));
   if(!nj->second)return use("lt-successor-zero",number(ni->second-1));
   return use("lt-successors",number(ni->second-1),number(nj->second-1));
  }
  if(f==c.sub){need(ni!=numbers.end()&&nj!=numbers.end(),"direct subtraction natural");if(!nj->second)return use("subtract-zero",a);if(!ni->second)return use("subtract-from-zero",X,number(nj->second-1));return use("subtract-successors",number(ni->second-1),number(nj->second-1));}
  if(f==c.add){need(ni!=numbers.end(),"direct addition natural");return ni->second?use("add-successor",number(ni->second-1),b):use("add-zero",X,b);}
  if(f==c.len){
   if(c.table_length_views&&c.table_view&&!preparing_lookup){
    int n=table_size(a);
    bool ready=false;auto data=table_data.find(a);auto shape=table_shapes.find(n);
    if(data!=table_data.end()&&shape!=table_shapes.end())ready=cache.count({shape->second,data->second,X});
    if(n>1&&(ready||(c.eager_length_min&&unsigned(n)>=c.eager_length_min))&&data_value(a))return table_length(a,n);
   }
   if(a==boolean.False)return use("length-empty");
   if(joins.count(a))return use("length-concat",joins.at(a).first,joins.at(a).second);
   if(!lists.count(a))theory_diagnose_terms("direct length expected a concrete list",c.len,a);
   need(lists.count(a),("direct length list "+std::to_string(a)).c_str());
   return use("length-cons",lists.at(a).first,lists.at(a).second);
  }
  if(f==c.at){if(a==boolean.False)return use("at-empty",X,b);
   if(nj==numbers.end()){
    theory_diagnose_terms("direct index expected a concrete natural",b,a);
    std::string trace="direct index natural";
    for(size_t i=frames.size()>12?frames.size()-12:0;i<frames.size();++i){
     auto name=c.profile_names.find(frames[i].owner);
     trace+=" -> "+(name==c.profile_names.end()?std::to_string(frames[i].owner):name->second);
    }
    throw std::runtime_error(trace);
   }
   if(c.table_view&&!preparing_lookup){int n=table_size(a);if(n>1&&nj->second<unsigned(n))return table_lookup(a,n,nj->second);}
   if(joins.count(a)){auto v=joins.at(a);Symbol packed=out(run(boolean.Pair,v.first,v.second));
    if(c.constructive_lookups&&rules.count("at-concat-right")){
     Symbol length=out(run(c.len,v.first,v.first));need(numbers.count(length),"lookup prefix length");
     unsigned prefix=numbers.at(length);
     if(nj->second>=prefix)return use("at-concat-right",packed,number(nj->second-prefix));
    }
    return use("at-concat",packed,b);
   }
   need(lists.count(a),"direct index list");auto v=lists.at(a);
   if(!nj->second)return use("at-head",v.first,v.second);
   Symbol packed=out(run(boolean.Pair,v.first,v.second));return use("at-tail",packed,number(nj->second-1));
  }
  auto fold=c.folds.find(f);if(fold!=c.folds.end()){
   if(ni==numbers.end())theory_diagnose_terms(("direct fold index: "+fold->second).c_str(),a,boolean.False);
   need(ni!=numbers.end(),"direct fold natural");
   const unsigned n=ni->second;
   // Prefix folds always need their previous accumulator. Schedule missing
   // prefixes bottom-up instead of nesting run/program/use_law for every row.
   // Keep exactly the existing recurrence proofs and cache ownership. Each
   // child finds its predecessor already cached, so native stack depth no
   // longer grows with the number of rows. Small folds retain their old order.
   // The bit-comparison scan can terminate without its preceding prefix;
   // eagerly scheduling those prefixes would defeat its short-circuit rule.
   static const bool recursive=std::getenv("MM4CT_RECURSIVE_FOLDS")!=nullptr;
   if(n>32&&f!=c.ordered[OT_BIT_SCAN]&&!recursive){
    unsigned first=n-1;
    while(first&&!cache.count({f,number(first),b}))--first;
    for(unsigned i=first;i<n;++i)if(!cache.count({f,number(i),b}))run(f,number(i),b);
   }
   return n?use(fold->second+"-step",number(n-1),b):use(fold->second+"-zero",X,b);}
  throw std::runtime_error("direct unsupported primitive "+std::to_string(f));
 }
 Theorem own_bool(Symbol f,Symbol value){unsigned i=f==boolean.Or,j=truth(value);return bools[i][j];}
 Theorem program(Symbol f,Symbol a,Symbol b){
   auto it=programs.find(f);need(it!=programs.end(),("direct uncompiled operator "+std::to_string(f)+" (no unfolding fallback)").c_str());const Program&p=it->second;
   if(p.gate){Theorem condition=run(p.condition,a,b);bool yes=truth(out(condition));
    if(c.direct_booleans&&((p.kind==boolean.And&&yes)||(p.kind==boolean.Or&&!yes))){
     Theorem right=run(yes?p.yes:p.no,a,b);
     Theorem value=run(p.kind,out(condition),out(right));
     return sub2(theory_node(f).definition,condition,right,value);
    }
    Theorem packed=run(boolean.Pair,a,b);
    Theorem value=run(yes?p.yes:p.no,a,b),v=run(yes?boolean.True:boolean.False,a,b);
    Theorem selected=sub1(selectors.at(p.gate)[yes],v,packed,value);
    ++counts.selections;return sub2(p.body,condition,packed,selected);
   }
   Theorem body=p.original&&!c.witness_membership?p.original:p.body;
   ThmBody h=*get_thm(body);Theorem x=run(h.x,a,b),y=h.x==h.y?x:run(h.y,a,b),v=run(h.f,out(x),out(y));return sub2(body,x,y,v);
 }
 Theorem run(Symbol f,Symbol a,Symbol b){
  struct Scope {unsigned&n;Scope(unsigned&v):n(v){++n;}~Scope(){--n;}} scope(active);
  static const unsigned depth_limit=[](){const char*v=std::getenv("MM4CT_NATIVE_DEPTH_LIMIT");return v?unsigned(std::stoul(v)):0;}();
  if(depth_limit&&active>depth_limit){
   std::string trace="native depth budget at "+std::to_string(f)+"("+std::to_string(a)+","+std::to_string(b)+")";
   for(size_t i=frames.size()>16?frames.size()-16:0;i<frames.size();++i){auto name=c.profile_names.find(frames[i].owner);trace+=" -> "+(name==c.profile_names.end()?std::to_string(frames[i].owner):name->second);}
   throw std::runtime_error(trace);
  }
  need(started,"direct backend not started");
  bool routed=c.profile_routing&&(f==X||f==Y||f==c.at);
  Symbol consumer=Symbol(-1);RouteKey route{Symbol(-1),0,0,0};
  if(c.profile_routing){
   Symbol caller=frames.empty()?Symbol(-1):frames.back().owner;
   consumer=c.profile_consumers.count(f)?f:frames.empty()?Symbol(-1):frames.back().consumer;
   if(routed)route={f,caller,consumer,Symbol(preparing_lookup!=0)};
  }
  std::array<Symbol,3> key{f,a,b};auto hit=cache.find(key);if(hit!=cache.end()){
   ++counts.hits;if(c.external.count(f))++counts.external_hits;
   if(routed)++routing_counts[route][1];
   return hit->second;
  }
  bool profiled=!c.profile_names.empty(),named=profiled&&c.profile_names.count(f);
  std::string query;
  if(profiled){
   if(c.absent&&f==c.absent)query="membership";
   else if(c.full_count&&f==c.full_count&&!symbolic_count)query="exact-count";
   else if(named){auto name=c.profile_names.at(f);
    if(name=="structureIntersection"||f==c.ordered[OT_INTERSECTION])query="intersection";
    if(name=="encodingGroupMemberCount")query="group-count";
    if(name=="encodingEdgeMatchCount")query="edge-count";
   }
  }
  bool query_root=!query.empty()&&query_depth==0;
  uint64_t query_start=record_proof_input_steps();if(!query.empty())++query_depth;
  std::string equality_kind;
  if(profiled&&f==equality_axioms.Eq){
   auto ispair=[](Symbol v){auto d=theory_node(v).definition;return d&&get_thm(d)->f==boolean.Pair;};
   auto islist=[&](Symbol v){return v==boolean.False||lists.count(v)||joins.count(v);};
   equality_kind=a==b?"same-node":numbers.count(a)&&numbers.count(b)?"distinct-numerals":
     ispair(a)&&ispair(b)?"distinct-pairs":islist(a)&&islist(b)?"distinct-lists":"other";
  }
  if(profiled){size_t eq_frame=f==equality_axioms.Eq?frames.size():
    !named&&!frames.empty()?frames.back().eq_frame:SIZE_MAX;
   if(c.profile_routing&&!named&&!frames.empty())route=frames.back().route;
   frames.push_back({named?f:frames.empty()?Symbol(-1):frames.back().owner,record_proof_input_steps(),0,0,eq_frame,consumer,route});
  }
  ScratchMark mark=theory_scratch_mark();
  bool shared=c.shared_operations.count(f);
  Theorem result=shared?c.shared_lookup(f,a,b):0;
  if(!result&&c.query)result=c.query(f,a,b);
  if(result){} // Imported theorem; the endpoint is checked below as usual.
  else if(data_value(f)){constant(f);result=application(f,a,b);}
  else if(a!=b&&invariants.count(f)){bool first=dependencies.at(f)==1;Symbol v=first?a:b;Theorem diagonal=run(f,v,v),projection=run(first?X:Y,a,b);result=sub2(invariants.at(f),projection,projection,diagonal);++counts.invariant_uses;}
  else if(theory_node(f).unary&&a!=b){Theorem diagonal=run(f,a,a),p=run(X,a,b);result=sub2(theory_node(f).unary,p,p,diagonal);}
  else if(primitive(f))result=atom(f,a,b);
  else result=program(f,a,b);
  ThmBody h=*get_thm(result);need(h.f==f&&h.x==a&&h.y==b,("direct result endpoint expected "+std::to_string(f)+","+std::to_string(a)+","+std::to_string(b)+" got "+std::to_string(h.f)+","+std::to_string(h.x)+","+std::to_string(h.y)).c_str());
  if(shared)c.shared_remember(result);
  if(c.profile_routing){
   if(f&&f==c.ordered[OT_GROUP_KEYS])tag_input(h.out,"aux.group-keys");
   if(f&&f==c.ordered[OT_EDGE_KEYS])tag_input(h.out,"aux.edge-keys");
  }
  // Preserve the witness already obtained by a checked element lookup. This
  // avoids even a host-side binary search when counting that same element.
  if(c.witness_membership&&c.absent&&f==c.at&&numbers.count(b)){
   unsigned i=numbers.at(b);int n=table_size(a);
   if(n>=0&&i<unsigned(n))occurrences[a].indices.emplace(h.out,i);
  }
  if(c.sorted_counts&&c.numeric_sorted&&f==c.at&&numbers.count(b)&&numbers.count(h.out)){
   auto span=numeric_span(a);unsigned index=numbers.at(b);
   if(span.sorted&&index<span.size)sorted_positions[{a,Symbol(numbers.at(h.out)),0}]=index;
  }
  result=theory_retain(result);theory_scratch_reset(mark);
  if(!query.empty()){
   --query_depth;
   if(query_root){
    std::string outcome=query=="membership"?(h.out==boolean.False?"present":"absent"):
      numbers.count(h.out)?std::to_string(std::min(numbers.at(h.out),2u)):"other";
    auto&r=query_counts[query+"/"+outcome];uint64_t calls=record_proof_input_steps()-query_start;
    ++r[0];r[1]+=calls;r[2]=std::max(r[2],calls);
   }
  }
  auto previous=cache.find(key);if(previous!=cache.end())theory_release(previous->second);
  else cache_added(f,a,b);
  bool inserted=previous==cache.end();
  cache[key]=result;
  if(inserted&&c.external.count(f))external_keys[f].push_back(key);
  if(profiled){auto frame=frames.back();frames.pop_back();uint64_t total=record_proof_input_steps()-frame.begin;
   auto&row=profile_counts[c.profile_names.count(frame.owner)?c.profile_names.at(frame.owner):"anonymous"];
   row[1]+=total-frame.children;if(named){++row[0];row[2]+=total;}
   if(c.profile_routing){
    auto&cost=consumer_counts[frame.consumer];
    if(f==frame.consumer)++cost[0];
    cost[1]+=total-frame.children;
   }
   if(c.profile_routing&&frame.route[0]!=Symbol(-1)){
    auto&r=routing_counts[frame.route];r[2]+=total-frame.children;
    if(routed){++r[0];r[3]+=total;r[4]=std::max(r[4],total);}
   }
   if(!equality_kind.empty()){
    auto&detail=equality_counts[equality_kind+(h.out==boolean.True?"/true":h.out==boolean.False?"/false":"/other")];
    ++detail[0];detail[1]+=total-frame.children+frame.eq_work;detail[2]+=total;
   }
   if(frame.eq_frame<frames.size())frames[frame.eq_frame].eq_work+=total-frame.children;
   if(!frames.empty())frames.back().children+=total;
  }
  return result;
 }
 size_t trim(const std::function<bool(Symbol,Symbol,Symbol)>&keep,const std::set<Symbol>*policy){
  need(!active,"direct cache trimming during an application");size_t released=0;
  // Small consumers benefit from keeping individual queries. Large traversals
  // checkpoint them in bounded batches while preserving the table/view facts.
  const bool keep_elements=element_cache_count<=65536;
  const bool keep_boxes=box_cache_count<=65536;
  const bool keep_indices=c.retained_index_counts&&index_cache_count<=c.retained_index_counts;
  const bool drop_meets=meet_cache_count>65536;
  const std::array<bool,4> limits{keep_elements,keep_boxes,keep_indices,drop_meets};
  auto wanted=[&](const std::array<Symbol,3>&k){
   return !(drop_meets&&c.box_meet&&k[0]==c.box_meet)&&(c.external.count(k[0])||(k[0]==c.at&&keep_elements)||(box_query(k[0])&&keep_boxes)||
      (keep_indices&&index_query(k[0]))||keep(k[0],k[1],k[2])||
      (k[2]==X&&complete_table_views.count(k)));
  };
  auto remove=[&](auto i){const auto k=i->first;
   if(k[0]==c.at)--element_cache_count;
   if(box_query(k[0]))--box_cache_count;
   if(index_query(k[0]))--index_cache_count;
   if(c.box_meet&&k[0]==c.box_meet)--meet_cache_count;
   theory_release(i->second);++released;return cache.erase(i);
  };
  bool incremental=policy&&trim_ready&&!trim_overflow&&*policy==trim_policy&&limits==trim_limits;
  if(incremental){
   ++counts.trim_incremental_scans;
   for(const auto&k:trim_added){++counts.trim_visits;auto i=cache.find(k);if(i!=cache.end()&&!wanted(k))remove(i);}
  }else{
   ++counts.trim_full_scans;
   for(auto i=cache.begin();i!=cache.end();){++counts.trim_visits;if(wanted(i->first))++i;else i=remove(i);}
  }
  // Diagnostic only: compare the incremental result with the exhaustive
  // policy, using exactly the pre-scan limit decisions. No proof is inferred.
  if(c.verify_cache_trim)for(const auto&[k,t]:cache){(void)t;need(wanted(k),"incremental cache trim retained a rejected entry");}
  trim_ready=c.incremental_cache_trim&&policy;
  if(trim_ready){trim_policy=*policy;trim_limits=limits;}
  trim_added.clear();trim_overflow=false;
  return released;
 }
 void collect_temporaries(){
  need(!active,"definition collection during direct evaluation");
  if(theory_symbol_count()<next_collection)return;
  // Weak data indexes below are rebuilt when a discarded body is defined
  // afresh. Recipes and auxiliary views, in contrast, keep explicit symbols
  // for later use even when no particular cached application mentions them.
  std::vector<Symbol> roots;
  if(c.collection_roots)c.collection_roots(roots);
  for(auto [s,n]:numbers){(void)n;roots.push_back(s);}
  for(const auto&[s,p]:programs){roots.push_back(s);if(p.factor)roots.push_back(p.factor);}
  for(auto [n,s]:table_shapes){(void)n;roots.push_back(s);}
  for(auto [s,v]:table_data){roots.push_back(s);roots.push_back(v);}
  for(const auto&[key,v]:member_paths){roots.push_back(key.second);roots.push_back(v.view);roots.push_back(v.value);}
  for(const auto&[s,v]:sorted_views){roots.push_back(s);roots.push_back(v.view);roots.push_back(v.data);}
  for(Symbol s:shifts)roots.push_back(s);
  for(const auto&[key,t]:shift_equations){(void)t;roots.push_back(key.first);}
  for(const auto&[key,t]:shift_applications){(void)t;roots.push_back(key.first);}
  for(const auto&[s,t]:reader_children){(void)t;roots.push_back(s);}
  auto shape=[&](const BulkShape&v){for(Symbol s:{v.code,v.reader,v.values,v.view})roots.push_back(s);};
  for(const auto&[n,v]:bulk_shapes){(void)n;shape(v);}
  // The first two key fields are host indices, only the third is a symbol.
  for(const auto&[key,v]:bulk_fragments){roots.push_back(key[2]);shape(v);}
  std::sort(roots.begin(),roots.end());roots.erase(std::unique(roots.begin(),roots.end()),roots.end());
  TheoryRoots*hold=theory_roots(roots.data(),roots.size());
  size_t before=theory_reserved_count();
  theory_collect_temporary_definitions(true);
  if(std::getenv("MM4CT_TRACE_COMPONENTS"))
   std::fprintf(stderr,"temporary collection: reserved %zu -> %zu, explicit roots %zu, symbols %zu\n",
                before,theory_reserved_count(),roots.size(),theory_symbol_count());
  theory_roots_end(hold);
  auto live=[](Symbol s){if(s<=Y)return true;auto n=theory_node(s);return n.definition||n.constant||n.name;};
  auto prune=[&](auto&map){for(auto i=map.begin();i!=map.end();)if(live(i->first))++i;else i=map.erase(i);};
  prune(lists);prune(joins);prune(numeric_spans);prune(ordered_spans);
  prune(keys);prune(occurrences);prune(table_sizes);
  for(auto i=values.begin();i!=values.end();)if(live(*i))++i;else i=values.erase(i);
  for(auto i=sorted_positions.begin();i!=sorted_positions.end();)
   if(live(i->first[0]))++i;else i=sorted_positions.erase(i);
  next_collection=theory_symbol_count()+std::max(size_t(262144),values.size()/4);
 }
 void clear(){for(auto&[key,t]:cache){(void)key;theory_release(t);}cache.clear();external_keys.clear();element_cache_count=box_cache_count=index_cache_count=meet_cache_count=0;trim_added.clear();trim_ready=false;trim_overflow=false;}
 ~Impl(){clear();for(Theorem t:owned)theory_release(t);if(prepared_roots)theory_roots_end(prepared_roots);}
};
DirectGround::DirectGround(const DirectGroundConfig&c,std::map<Symbol,unsigned>&n,std::set<Symbol>&v,std::map<Symbol,std::pair<Symbol,Symbol>>&l,std::map<Symbol,std::pair<Symbol,Symbol>>&j,std::function<Symbol(unsigned)>num,std::function<Theorem(Symbol)>con):p(new Impl(c,n,v,l,j,num,con)){}
DirectGround::~DirectGround()=default;
void DirectGround::collect_temporaries(){p->collect_temporaries();}
void DirectGround::start(const Theorem b[2][2],const Theorem n[2]){p->start(b,n);}
Theorem DirectGround::apply(Symbol f,Symbol x,Symbol y){return p->run(f,x,y);}
Theorem DirectGround::cached(Symbol f,Symbol x,Symbol y)const{
 auto i=p->cache.find({f,x,y});return i==p->cache.end()?0:i->second;
}
std::map<Symbol,size_t> DirectGround::cache_counts()const{
 std::map<Symbol,size_t> counts;for(const auto&[key,t]:p->cache){(void)t;++counts[key[0]];}return counts;
}
DirectGroundStats DirectGround::stats()const{auto s=p->counts;s.cache=p->cache.size();s.programs=p->programs.size();s.owned_theorems=p->owned.size();s.complete_views=p->complete_table_views.size();s.index_counts=p->index_cache_count;return s;}
std::map<std::string,std::array<uint64_t,3>> DirectGround::equality_profile()const{return p->equality_counts;}
std::map<std::string,std::array<uint64_t,3>> DirectGround::profile()const{return p->profile_counts;}
void DirectGround::verify_bulk_recipes(){p->verify_bulk_recipes();}
Theorem DirectGround::equation(const std::string&name,Symbol a,Symbol b){return p->use(name,a,b);}
Theorem DirectGround::unconstrained_offset(Symbol f,Symbol a,Symbol b){return p->unconstrained_offset(f,a,b);}
void DirectGround::forget_external(const std::set<Symbol>&ops){
 need(!p->active,"forgetting facts during native application");
 for(Symbol f:ops)need(p->c.external.count(f),"forgetting non-external operation");
 for(Symbol f:ops){auto keys=p->external_keys.find(f);if(keys==p->external_keys.end())continue;
  for(const auto&key:keys->second){auto i=p->cache.find(key);if(i!=p->cache.end()){theory_release(i->second);p->cache.erase(i);}}
  p->external_keys.erase(keys);
 }
}
void DirectGround::clear(){p->clear();}

size_t DirectGround::trim(const std::function<bool(Symbol,Symbol,Symbol)>&keep,const std::set<Symbol>*policy){return p->trim(keep,policy);}

void DirectGround::verify_count_ranges(){p->verify_count_ranges();}

std::vector<std::array<uint64_t,8>> DirectGround::benchmark_counts(unsigned n){return p->benchmark_counts(n);}

std::map<std::string,std::array<uint64_t,3>> DirectGround::query_profile()const{return p->query_counts;}
std::vector<std::array<uint64_t,10>> DirectGround::benchmark_membership(unsigned n){return p->benchmark_membership(n);}

std::vector<std::array<uint64_t,10>> DirectGround::benchmark_ordered(unsigned n){return p->benchmark_ordered(n);}

std::map<std::string,std::array<uint64_t,5>> DirectGround::routing_profile()const{
 std::map<std::string,std::array<uint64_t,5>> result;
 auto name=[&](Symbol f){auto i=p->c.profile_names.find(f);return i==p->c.profile_names.end()?"outside":i->second;};
 for(auto&[k,v]:p->routing_counts){auto&row=result[name(k[0])+"\t"+name(k[1])+"\t"+name(k[2])+"\t"+std::to_string(k[3])];
  for(unsigned i=0;i<4;++i)row[i]+=v[i];
  row[4]=std::max(row[4],v[4]);}
 return result;
}

std::map<std::string,uint64_t> DirectGround::lookup_phase_profile()const{return p->lookup_phases;}
std::map<std::string,std::array<uint64_t,2>> DirectGround::consumer_profile()const{
 std::map<std::string,std::array<uint64_t,2>> result;
 for(const auto&[f,cost]:p->consumer_counts){
  auto name=p->c.profile_names.find(f);
  auto&row=result[name==p->c.profile_names.end()?"outside":name->second];
  row[0]+=cost[0];row[1]+=cost[1];
 }
 return result;
}

void DirectGround::tag_input(Symbol v,const std::string&label){p->tag_input(v,label);}
std::vector<std::string> DirectGround::table_view_profile()const{
 std::vector<std::string> result;
 for(auto&r:p->concrete_views){auto o=p->table_origins.find(r.table);std::string origin=o==p->table_origins.end()?"other-generated":o->second;
  result.push_back(std::to_string(r.table)+"\t"+std::to_string(r.length)+"\t"+std::to_string(r.calls)+"\t"+origin);
 }
 return result;
}
