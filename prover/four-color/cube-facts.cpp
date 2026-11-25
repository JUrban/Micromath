#include "cube-facts.h"
#include <algorithm>
#include <map>
#include <set>
#include <functional>
extern "C" {
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/bool.h"
#include "prover/logic/boolean-prover.h"
}
namespace fourcolor {
namespace {
Symbol A(Symbol a,Symbol b){return term(boolean.And,a,b);}
Symbol P(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
Symbol N(Symbol a){return unary(boolean.Not,a);}
Theorem schema(const char*key,ThmBody expected,const std::function<Theorem()>&build){
 if(!lemma_store_active())return theory_retain(build());
 auto invoke=+[](void*data)->Theorem{return (*static_cast<const std::function<Theorem()>*>(data))();};
 return theory_retain(lemma_require(key,expected,invoke,const_cast<std::function<Theorem()>*>(&build)));
}
}
struct CubeFacts::Impl {
 std::map<Symbol,std::pair<Symbol,Symbol>> children;
 std::map<Symbol,std::pair<Symbol,Symbol>> unions;
 std::map<Symbol,std::set<Symbol>> leaves;
 std::map<std::pair<Symbol,Symbol>,Theorem> member,apart;
 Theorem lift[2]{},distribute[2]{},orzero=0,clash=0,idempotent=0;
 uint64_t prep=0;
 Symbol build(const std::vector<Symbol>&xs,size_t lo,size_t hi){
  theory_require(lo<hi,"nonempty count cube");
  if(hi-lo==1){leaves[xs[lo]].insert(xs[lo]);return xs[lo];}
  size_t mid=lo+(hi-lo)/2;Symbol a=build(xs,lo,mid),b=build(xs,mid,hi),c=A(a,b);
  children[c]={a,b};leaves[c]=leaves[a];leaves[c].insert(leaves[b].begin(),leaves[b].end());return c;
 }
 void prepare(){
  if(clash)return;
  uint64_t start=record_proof_input_steps();
  Symbol a=unary(boolean.P0,Y),b=unary(boolean.P1,Y);
  Symbol atoms[]={X,a,b};
  for(unsigned side=0;side<2;++side){
   Symbol value=A(X,A(a,b)),child=side?b:a,rhs=A(value,child);
   // Both descendants use the SAME packed child pair and the SAME existing
   // root-to-parent absorption fact. Their substitutions are shared below.
   lift[side]=schema(side?"lemma.fourcolor.cube.child1.v1":"lemma.fourcolor.cube.child0.v1",{value,boolean.And,value,child},[&]{return proof_as_application(boolean_equation(value,rhs,3,atoms),boolean.And,value,child);});
  }
  Symbol c=unary(boolean.P0,X),d=unary(boolean.P1,X),v=Y;
  Symbol vars[]={c,d,v};Symbol l=A(c,v),r=A(d,N(v));
  clash=schema("lemma.fourcolor.cube.clash.v1",{boolean.False,boolean.And,l,r},[&]{return proof_as_application(boolean_equation(boolean.False,A(l,r),3,vars),boolean.And,l,r);});
  idempotent=theory_retain(proof_as_application(proof_symm(bool_and_idempotent(X)),boolean.And,X,X));
  Symbol joined=term(boolean.Or,a,b);
  for(unsigned side=0;side<2;++side){
   Symbol lhs=side?A(X,joined):A(joined,X);
   Symbol l=side?A(X,a):A(a,X),r=side?A(X,b):A(b,X);
   Symbol rhs=term(boolean.Or,l,r);
   distribute[side]=schema(side?"lemma.fourcolor.cube.distribute1.v1":"lemma.fourcolor.cube.distribute0.v1",{lhs,rhs,X,Y},[&]{return boolean_equation(lhs,rhs,3,atoms);});
  }
  orzero=theory_retain(proof_as_application(proof_symm(bool_or_false(boolean.False)),boolean.Or,boolean.False,boolean.False));
  prep=record_proof_input_steps()-start;
 }
 void save_member(Symbol root,Symbol node,Theorem t){
  ThmBody h=*get_thm(t);theory_require(h.out==root&&h.f==boolean.And&&h.x==root&&h.y==node,"native cube membership");
  auto key=std::make_pair(root,node);
  if(!member.count(key))member[key]=theory_retain(t);
 }
 Theorem include(Symbol cube,Symbol lit){
  auto key=std::make_pair(cube,lit);auto old=member.find(key);if(old!=member.end())return old->second;
  theory_require(leaves.count(cube)&&leaves.at(cube).count(lit),"cube membership witness");
  ScratchMark mark=theory_scratch_mark();
  if(!member.count({cube,cube}))save_member(cube,cube,proof_application_instantiate_facts(idempotent,cube,Y,0,nullptr));
  Symbol node=cube;
  while(node!=lit){
   auto [left,right]=children.at(node);
   if(!member.count({cube,left})||!member.count({cube,right})){
    Theorem facts[]={member.at({cube,node}),theory_node(node).definition},results[2];
    proof_applications_instantiate_facts(2,lift,cube,P(left,right),2,facts,results);
    save_member(cube,left,results[0]);save_member(cube,right,results[1]);
   }
   node=leaves.at(left).count(lit)?left:right;
  }
  Theorem t=member.at(key);theory_scratch_reset(mark);return t;
 }
 Theorem disjoint(Symbol a,Symbol b,Symbol positive){
  auto key=std::make_pair(a,b);auto old=apart.find(key);if(old!=apart.end())return old->second;
  prepare();ScratchMark mark=theory_scratch_mark();Symbol negative=N(positive);
  theory_require(leaves.at(a).count(positive)&&leaves.at(b).count(negative),"complementary cube witnesses");
  Theorem facts[]={include(a,positive),include(b,negative)};
  Theorem t=proof_application_instantiate_facts(clash,P(a,b),positive,2,facts);
  ThmBody h=*get_thm(t);theory_require(h.out==boolean.False&&h.f==boolean.And&&h.x==a&&h.y==b,"native cube conflict");
  t=theory_retain(t);apart[key]=t;theory_scratch_reset(mark);return t;
 }
 Theorem separate(Symbol a,Symbol b){
  auto key=std::make_pair(a,b);auto old=apart.find(key);if(old!=apart.end())return old->second;
  ScratchMark mark=theory_scratch_mark();Theorem t;
  auto reverse=apart.find({b,a});
  if(reverse!=apart.end()){
   Theorem fact=reverse->second;
   t=proof_application_instantiate_facts(boolean.commutative,b,a,1,&fact);
  }else{
   bool side=!unions.count(a);
   theory_require(unions.count(side?b:a),"missing certified cube-pair conflict");
   auto [l,r]=unions.at(side?b:a);Symbol other=side?a:b;
   Theorem left=side?separate(other,l):separate(l,other);
   Theorem right=side?separate(other,r):separate(r,other);
   Theorem facts[]={left,right,orzero};
   t=proof_template_instantiate_facts(distribute[side],other,P(l,r),3,facts);
   t=proof_as_application(proof_symm(t),boolean.And,a,b);
  }
  ThmBody h=*get_thm(t);theory_require(h.out==boolean.False&&h.f==boolean.And&&h.x==a&&h.y==b,"native disjunction separation");
  apart[key]=theory_retain(t);theory_scratch_reset(mark);return t;
 }
 ~Impl(){for(auto&kv:member)theory_release(kv.second);for(auto&kv:apart)theory_release(kv.second);
  for(Theorem t:lift)if(t)theory_release(t);
  for(Theorem t:distribute)if(t)theory_release(t);
  if(orzero)theory_release(orzero);
  if(clash)theory_release(clash);
  if(idempotent)theory_release(idempotent);}
};
CubeFacts::CubeFacts():p(new Impl){} CubeFacts::~CubeFacts()=default;
Symbol CubeFacts::cube(const std::vector<Symbol>&xs){
 // A pattern is a set of tests. Normalize before defining its conjunction;
 // this is not an identification of two existing kernel symbols. Target
 // occurrences (and hence their multiplicity in a count) remain separate.
 std::vector<Symbol> tests=xs;std::sort(tests.begin(),tests.end());
 tests.erase(std::unique(tests.begin(),tests.end()),tests.end());
 return p->build(tests,0,tests.size());
}
Symbol CubeFacts::either(Symbol a,Symbol b){Symbol r=term(boolean.Or,a,b);p->unions[r]={a,b};return r;}
void CubeFacts::prepare(){p->prepare();}
void CubeFacts::import_conflict(Theorem t){
 ThmBody h=*get_thm(t);theory_require(h.out==boolean.False&&h.f==boolean.And,"import native pattern conflict");
 auto key=std::make_pair(h.x,h.y);if(!p->apart.count(key))p->apart[key]=theory_retain(t);
}
Theorem CubeFacts::disjoint(Symbol a,Symbol b,Symbol lit){return p->disjoint(a,b,lit);}
Theorem CubeFacts::separate(Symbol a,Symbol b){p->prepare();return p->separate(a,b);}
uint64_t CubeFacts::preparation()const{return p->prep;}
size_t CubeFacts::memberships()const{return p->member.size();}
size_t CubeFacts::conflicts()const{return p->apart.size();}
}
