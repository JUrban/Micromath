#include "scalar-count.h"
#include <algorithm>
#include <map>
extern "C" {
#include "definitions/four-color/scalar-count.h"
#include "definitions/four-color/structure.h"
#include "definitions/arithmetic.h"
#include "prover/core/recipes.h"
#include "prover/logic/ite.h"
#include "prover/logic/bool.h"
}
namespace fourcolor {
namespace {
Symbol P(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
Symbol R(Symbol a){return unary(conditional.RoundBool,a);}
}
ScalarCountLaws declare_scalar_count_laws(DefinitionState*s,ScalarCountAdmission admit){
 ScalarCountLaws z{};z.add=four_color_structure_require(s,SC_ADD);z.upper=require_pattern_count_upper(s);
 z.succ=require_natural_successor(s);z.nat=require_to_nat(s);
 Symbol zero=boolean.False,one=unary(z.succ,zero);
 z.bit=admit(boolean.True,z.upper,R(X),one,"count indicator upper (global)");
 Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),k=unary(boolean.P0,Y),l=unary(boolean.P1,Y);
 Symbol result=term(z.upper,term(z.add,a,b),term(z.add,k,l));
 Symbol premise=term(boolean.And,term(z.upper,a,k),term(z.upper,b,l));
 z.join=admit(result,boolean.Or,premise,result,"count sum upper (global)");
 Symbol sum=term(z.add,R(X),R(Y)),value=R(term(boolean.Or,X,Y));
 Symbol chosen=term(conditional.Ite,term(boolean.And,X,Y),P(sum,value));
 z.exclusive=admit(chosen,z.add,R(X),R(Y),"count exclusive sum (global)");
 z.norm_zero=admit(zero,z.nat,zero,zero,"count natural zero (global)");
 Symbol sx=unary(z.succ,X);
 z.norm_succ=admit(sx,z.nat,sx,sx,"count natural successor (global)");
 z.add_zero=admit(unary(z.nat,Y),z.add,zero,Y,"count add zero (global)");
 z.add_succ=admit(unary(z.succ,term(z.add,X,Y)),z.add,sx,Y,"count add successor (global)");
 z.commute=admit(term(z.add,Y,X),z.add,X,Y,"count sum commutativity (global)");
 Symbol h=unary(boolean.P0,X),tail=unary(boolean.P1,X);
 z.associate=admit(term(z.add,h,term(z.add,tail,Y)),z.add,term(z.add,h,tail),Y,"count sum associativity (global)");
 return z;
}
struct ScalarCounts::Impl {
 ScalarCountLaws laws;CubeFacts&cubes;std::vector<ScalarCountNode>nodes;
 std::vector<Symbol>numbers{boolean.False};std::map<unsigned,Theorem>normal;
 std::map<std::pair<unsigned,unsigned>,Theorem>sums;
 std::map<int,Theorem>values,bounds;
 std::map<int,Theorem>loose_bounds;
 unsigned width(int i)const{return nodes.at(i).occurrences;}
 struct Normal {std::vector<Symbol>leaves;Symbol sum;Theorem equation;};
 std::map<int,Normal>normals;
 std::map<std::pair<Symbol,Symbol>,Normal>merges;
 Theorem tt=0,ortrue=0;ProofConstructorScope scope{};bool started=false;
 Impl(ScalarCountLaws l,CubeFacts&c):laws(l),cubes(c){}
 Symbol number(unsigned n){theory_require(n<=4096,"count numeral budget");while(numbers.size()<=n)numbers.push_back(unary(laws.succ,numbers.back()));return numbers[n];}
 Symbol add(Symbol a,Symbol b){return term(laws.add,a,b);}
 void prepare(){if(started)return;started=true;proof_constructors_begin(&scope);
  for(Symbol f:{laws.add,laws.upper,laws.succ,laws.nat,conditional.RoundBool,conditional.Ite,boolean.And,boolean.Or,boolean.Not,boolean.Pair})proof_recipes_add_constructor(f);
  tt=theory_retain(proof_as_application(proof_symm(bool_and_idempotent(boolean.True)),boolean.And,boolean.True,boolean.True));
  Theorem comm=proof_equation(proof_application_instantiate_facts(proof_as_application(bool_or_commutative(boolean.True,X),boolean.Or,X,boolean.True),X,Y,0,nullptr));
  ortrue=theory_retain(proof_as_application(proof_symm(proof_trans(comm,bool_or_true(X))),boolean.Or,boolean.True,X));
 }
 Theorem nat(unsigned n){auto hit=normal.find(n);if(hit!=normal.end())return hit->second;
  Theorem t=n?proof_application_instantiate_facts(laws.norm_succ,number(n-1),Y,0,nullptr):laws.norm_zero;
  return normal[n]=theory_retain(t);
 }
 Theorem plus(unsigned a,unsigned b){auto key=std::make_pair(a,b);auto hit=sums.find(key);if(hit!=sums.end())return hit->second;
  ScratchMark mark=theory_scratch_mark();Theorem fact=a?plus(a-1,b):nat(b);
  Theorem t=proof_application_instantiate_facts(a?laws.add_succ:laws.add_zero,a?number(a-1):Symbol(X),number(b),1,&fact);
  ThmBody h=*get_thm(t);theory_require(h.out==number(a+b)&&h.f==laws.add&&h.x==number(a)&&h.y==number(b),"count numeral addition");
  t=theory_retain(t);sums[key]=t;theory_scratch_reset(mark);return t;
 }
 Theorem value(int i){auto hit=values.find(i);if(hit!=values.end())return hit->second;
  const auto node=nodes.at(i);ScratchMark mark=theory_scratch_mark();Theorem t;
  if(node.left<0)t=proof_refl(node.sum);
  else{
   const auto l=nodes.at(node.left),r=nodes.at(node.right);Theorem le=value(node.left),re=value(node.right);
   Theorem apart=cubes.separate(l.any,r.any);
   Symbol sum=add(R(l.any),R(r.any)),v=R(node.any);
   Theorem select=proof_as_application(proof_symm(ite_false(sum,v)),conditional.Ite,boolean.False,P(sum,v));
   Theorem facts[]={apart,select};
   t=proof_application_instantiate_facts(laws.exclusive,l.any,r.any,2,facts);
   t=proof_equation(proof_rewrite_arguments(t,le,re));
  }
  ThmBody h=*get_thm(t);theory_require(h.out==R(node.any)&&h.f==node.sum&&h.x==X&&h.y==Y,"exact group sum normalization");
  t=theory_retain(t);values[i]=t;theory_scratch_reset(mark);return t;
 }
 Theorem group(int i){prepare();auto hit=bounds.find(i);if(hit!=bounds.end())return hit->second;
  ScratchMark mark=theory_scratch_mark();Theorem eq=value(i);
  Theorem t=proof_application_instantiate_facts(laws.bit,nodes.at(i).any,Y,0,nullptr);
  t=proof_rewrite_arguments(t,eq,proof_refl(number(1)));
  t=theory_retain(t);bounds[i]=t;theory_scratch_reset(mark);return t;
 }
 Theorem loose(int i){prepare();auto hit=loose_bounds.find(i);if(hit!=loose_bounds.end())return hit->second;
  ScratchMark mark=theory_scratch_mark();const auto n=nodes.at(i);Theorem t;
  if(n.left<0)t=proof_application_instantiate_facts(laws.bit,n.any,Y,0,nullptr);
  else{Theorem l=loose(n.left),r=loose(n.right);t=join(l,r,width(n.left),width(n.right));}
  t=theory_retain(t);loose_bounds[i]=t;theory_scratch_reset(mark);return t;
 }
 Theorem join(Theorem left,Theorem right,unsigned k,unsigned l){prepare();
  ThmBody a=*get_thm(left),b=*get_thm(right);
  theory_require(a.out==boolean.True&&b.out==boolean.True&&a.f==laws.upper&&b.f==laws.upper&&a.y==number(k)&&b.y==number(l),"count sum premise shape");
  ScratchMark mark=theory_scratch_mark();Theorem arithmetic=plus(k,l);
  Theorem facts[]={left,right,tt,arithmetic};
  Theorem step=proof_application_instantiate_facts(laws.join,P(a.x,b.x),P(a.y,b.y),4,facts);
  ThmBody h=*get_thm(step);theory_require(h.f==boolean.Or&&h.x==boolean.True&&h.y==h.out,"count sum conditional rule");
  Theorem yes=proof_application_instantiate_facts(ortrue,h.out,Y,0,nullptr);
  Theorem result=proof_trans(proof_equation(yes),proof_symm(proof_equation(step)));
  result=proof_as_application(result,laws.upper,add(a.x,b.x),number(k+l));
  return theory_scratch_return(mark,result);
 }
 Symbol spine(const std::vector<Symbol>&v,size_t start=0){
  theory_require(start<v.size(),"nonempty count sum");Symbol r=v.back();
  for(size_t i=v.size()-1;i>start;--i)r=add(v[i-1],r);
  return r;
 }
 Normal merge(const std::vector<Symbol>&a,const std::vector<Symbol>&b){
  Symbol as=spine(a),bs=spine(b);auto key=std::make_pair(as,bs);auto old=merges.find(key);if(old!=merges.end())return old->second;
  ScratchMark mark=theory_scratch_mark();Theorem eq;std::vector<Symbol>sorted;
  std::merge(a.begin(),a.end(),b.begin(),b.end(),std::back_inserter(sorted));
  if(a.front()>b.front()){
   Normal reversed=merge(b,a);
   Theorem comm=proof_equation(proof_application_instantiate_facts(laws.commute,as,bs,0,nullptr));
   eq=proof_trans(reversed.equation,comm);
  }else if(a.size()==1)eq=proof_refl(add(as,bs));
  else{
   std::vector<Symbol>tail(a.begin()+1,a.end());Normal rest=merge(tail,b);
   Theorem lifted=proof_congruence(laws.add,proof_refl(a.front()),rest.equation);
   Theorem assoc=proof_equation(proof_application_instantiate_facts(laws.associate,P(a.front(),spine(tail)),bs,0,nullptr));
   eq=proof_trans(lifted,assoc);
  }
  Symbol result=spine(sorted);ThmBody h=*get_thm(eq);
  theory_require(h.out==result&&h.f==add(as,bs)&&h.x==X&&h.y==Y,"count merge exact endpoints");
  Normal n{sorted,result,theory_retain(eq)};merges.emplace(key,n);theory_scratch_reset(mark);return n;
 }
 Normal normalize(int i){auto old=normals.find(i);if(old!=normals.end())return old->second;
  ScalarCountNode node=nodes.at(i);ScratchMark mark=theory_scratch_mark();Normal n;
  if(node.left<0)n={{node.sum},node.sum,proof_refl(node.sum)};
  else{Normal a=normalize(node.left),b=normalize(node.right);n=merge(a.leaves,b.leaves);
   Theorem children=proof_congruence(laws.add,a.equation,b.equation);
   n.equation=proof_trans(n.equation,children);}
  n.equation=theory_retain(n.equation);normals.emplace(i,n);theory_scratch_reset(mark);return n;
 }
 Theorem rearrange(int a,int b){prepare();ScratchMark mark=theory_scratch_mark();
  if(nodes.at(a).sum==nodes.at(b).sum)return theory_scratch_return(mark,proof_refl(nodes.at(a).sum));
  Normal left=normalize(a),right=normalize(b);
  theory_require(left.sum==right.sum,"count sums have different occurrences");
  Theorem result=proof_trans(proof_symm(left.equation),right.equation);
  return theory_scratch_return(mark,result);
 }
 ~Impl(){for(auto&kv:normal)theory_release(kv.second);for(auto&kv:sums)theory_release(kv.second);for(auto&kv:values)theory_release(kv.second);for(auto&kv:bounds)theory_release(kv.second);
  for(auto&kv:loose_bounds)theory_release(kv.second);
  for(auto&kv:normals)theory_release(kv.second.equation);
  for(auto&kv:merges)theory_release(kv.second.equation);
  if(tt)theory_release(tt);
  if(ortrue)theory_release(ortrue);
  if(started)proof_constructors_end(&scope);}
};
ScalarCounts::ScalarCounts(ScalarCountLaws l,CubeFacts&c):p(new Impl(l,c)){} ScalarCounts::~ScalarCounts()=default;
int ScalarCounts::bit(Symbol c){p->nodes.push_back({R(c),c,-1,-1});return int(p->nodes.size()-1);}
int ScalarCounts::join(int a,int b){auto l=p->nodes.at(a),r=p->nodes.at(b);p->nodes.push_back({p->add(l.sum,r.sum),p->cubes.either(l.any,r.any),a,b,l.occurrences+r.occurrences});return int(p->nodes.size()-1);}
Symbol ScalarCounts::sum(int i)const{return p->nodes.at(i).sum;}
ScalarCountNode ScalarCounts::node(int i)const{return p->nodes.at(i);}
unsigned ScalarCounts::width(int i)const{return p->width(i);}
Symbol ScalarCounts::number(unsigned n){return p->number(n);}
Symbol ScalarCounts::upper(Symbol a,Symbol b)const{return term(p->laws.upper,a,b);}
void ScalarCounts::prepare(){p->prepare();}
Theorem ScalarCounts::group(int i){return p->group(i);}
Theorem ScalarCounts::loose(int i){return p->loose(i);}
Theorem ScalarCounts::plus(unsigned a,unsigned b){p->prepare();return p->plus(a,b);}
Theorem ScalarCounts::add(Theorem a,Theorem b,unsigned k,unsigned l){return p->join(a,b,k,l);}
Theorem ScalarCounts::rearrange(int a,int b){return p->rearrange(a,b);}
}
