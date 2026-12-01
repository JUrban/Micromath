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
#include "prover/logic/fol.h"
}
namespace fourcolor {
namespace {
Symbol P(Symbol a,Symbol b){return term(boolean.Pair,a,b);}
Symbol R(Symbol a){return unary(conditional.RoundBool,a);}
Symbol B(Symbol a,Symbol b){return term(boolean.And,a,b);}
}
Theorem scalar_select(Theorem equation,Theorem condition){
 Theorem definition=theory_node(get_thm(equation)->f).definition;
 theory_require(definition,"scalar selection definition");
 ThmBody select=*get_thm(definition);
 Theorem pair=theory_node(select.y).definition;
 theory_require(select.f==conditional.Ite&&pair,"scalar selection branches");
 ThmBody branches=*get_thm(pair);
 theory_require(branches.f==boolean.Pair,"scalar selection pair");
 Theorem test=proof_equation(condition);
 theory_require(get_thm(test)->out==boolean.True,"checked scalar condition");
 test=proof_trans(test,fol_equal(get_thm(test)->f,select.x));
 Theorem value=proof_congruence(conditional.Ite,proof_symm(test),proof_refl(select.y));
 return proof_trans(proof_trans(equation,value),ite_true(branches.x,branches.y));
}
ScalarCountLaws declare_scalar_count_laws(DefinitionState*s,ScalarCountAdmission admit){
 ScalarCountLaws z{};z.add=four_color_structure_require(s,SC_ADD);z.upper=require_pattern_count_upper(s);
 z.succ=require_natural_successor(s);z.nat=require_to_nat(s);z.natural=require_natural(s);
 Symbol zero=boolean.False,one=unary(z.succ,zero);
 auto N=[&](Symbol x){return unary(z.natural,x);};
 auto when=[&](Symbol original,Symbol result,Symbol condition,const char*name){
  return admit(original,conditional.Ite,condition,P(result,original),name);
 };
 z.bit=admit(boolean.True,z.upper,R(X),one,"count indicator upper (global)");
 Symbol a=unary(boolean.P0,X),b=unary(boolean.P1,X),k=unary(boolean.P0,Y),l=unary(boolean.P1,Y);
 Symbol result=term(z.upper,term(z.add,a,b),term(z.add,k,l));
 Symbol premise=term(boolean.And,term(z.upper,a,k),term(z.upper,b,l));
 Symbol types=B(B(N(a),N(b)),B(N(k),N(l)));
 z.join=when(result,boolean.True,B(types,premise),"count sum upper (global)");
 Symbol sum=term(z.add,R(X),R(Y)),value=R(term(boolean.Or,X,Y));
 Symbol chosen=term(conditional.Ite,term(boolean.And,X,Y),P(sum,value));
 z.exclusive=admit(chosen,z.add,R(X),R(Y),"count exclusive sum (global)");
 z.norm_zero=admit(zero,z.nat,zero,zero,"count natural zero (global)");
 Symbol sx=unary(z.succ,X);
 z.norm_succ=admit(sx,z.nat,sx,sx,"count natural successor (global)");
 z.add_zero=admit(unary(z.nat,Y),z.add,zero,Y,"count add zero (global)");
 z.add_succ=admit(unary(z.succ,term(z.add,unary(z.nat,X),Y)),z.add,sx,Y,"count add successor (global)");
 z.commute=when(term(z.add,Y,X),term(z.add,X,Y),B(N(X),N(Y)),"count sum commutativity (global)");
 Symbol h=unary(boolean.P0,X),tail=unary(boolean.P1,X);
 z.associate=when(term(z.add,h,term(z.add,tail,Y)),term(z.add,term(z.add,h,tail),Y),
  B(B(N(h),N(tail)),N(Y)),"count sum associativity (global)");
 Symbol normalized=unary(z.nat,X),round=R(X);
 z.normalized_natural=admit(boolean.True,z.natural,normalized,normalized,"count normalized natural (global)");
 z.rounded_natural=admit(boolean.True,z.natural,round,round,"count rounded natural (global)");
 Symbol typed=B(N(X),N(Y)),sum_nat=N(term(z.add,X,Y));
 z.sum_natural=admit(boolean.True,boolean.Impl,typed,sum_nat,"count addition natural (global)");
 return z;
}
struct ScalarCounts::Impl {
 ScalarCountLaws laws;CubeFacts&cubes;std::vector<ScalarCountNode>nodes;
 std::vector<Symbol>numbers{boolean.False};std::map<unsigned,Theorem>normal;
 std::map<Symbol,unsigned>numeral_indices{{boolean.False,0}};
 std::map<Symbol,Theorem>number_facts;
 std::map<std::pair<unsigned,unsigned>,Theorem>sums;
 std::map<int,Theorem>values,bounds;
 std::map<int,Theorem>loose_bounds;
 unsigned width(int i)const{return nodes.at(i).occurrences;}
 struct Normal {std::vector<Symbol>leaves;Symbol sum;Theorem equation;};
 std::map<int,Normal>normals;
 std::map<std::pair<Symbol,Symbol>,Normal>merges;
 Theorem tt=0;ProofConstructorScope scope{};bool started=false;
 Impl(ScalarCountLaws l,CubeFacts&c):laws(l),cubes(c){}
 Symbol number(unsigned n){theory_require(n<=4096,"count numeral budget");while(numbers.size()<=n){
  Symbol next=unary(laws.succ,numbers.back());numeral_indices.emplace(next,numbers.size());numbers.push_back(next);
 }return numbers[n];}
 Symbol add(Symbol a,Symbol b){return term(laws.add,a,b);}
 void prepare(){if(started)return;started=true;proof_constructors_begin(&scope);
  for(Symbol f:{laws.add,laws.upper,laws.succ,laws.nat,laws.natural,conditional.RoundBool,conditional.Ite,boolean.And,boolean.Or,boolean.Not,boolean.Pair})proof_recipes_add_constructor(f);
  tt=theory_retain(proof_as_application(proof_symm(bool_and_idempotent(boolean.True)),boolean.And,boolean.True,boolean.True));
 }
 Theorem nat(unsigned n){auto hit=normal.find(n);if(hit!=normal.end())return hit->second;
  Theorem t=n?proof_application_instantiate_facts(laws.norm_succ,number(n-1),Y,0,nullptr):laws.norm_zero;
  return normal[n]=theory_retain(t);
 }
 Theorem conjunct(Theorem left,Theorem right){
  Theorem a=proof_equation(left),b=proof_equation(right);
  return proof_trans(proof_equation(tt),proof_congruence(boolean.And,a,b));
 }
 Theorem natural(Symbol value){
  auto cached=number_facts.find(value);if(cached!=number_facts.end())return cached->second;
  ScratchMark mark=theory_scratch_mark();Theorem result;
  auto numeral=numeral_indices.find(value);
  if(numeral!=numeral_indices.end()){
   Theorem normal=nat(numeral->second);
   result=proof_application_instantiate_facts(laws.normalized_natural,value,Y,1,&normal);
  }else{
   Theorem definition=theory_node(value).definition;
   theory_require(definition,"scalar natural constructor");
   ThmBody call=*get_thm(definition);
   if(call.f==conditional.RoundBool){
    result=proof_application_instantiate_facts(laws.rounded_natural,call.x,Y,0,nullptr);
   }else{
    theory_require(call.f==laws.add,"scalar sum constructor");
    Theorem left=natural(call.x),right=natural(call.y);
    Theorem premise=conjunct(left,right);
    Theorem rule=proof_application_instantiate_facts(laws.sum_natural,call.x,call.y,0,nullptr);
    result=bool_apply_implication(rule,premise);
   }
  }
  result=proof_equation(result);
  result=proof_trans(result,fol_equal(get_thm(result)->f,unary(laws.natural,value)));
  result=proof_as_application(result,laws.natural,value,value);
  result=theory_retain(result);number_facts[value]=result;theory_scratch_reset(mark);return result;
 }
 Theorem sum_types(Symbol a,Symbol b,unsigned k,unsigned l){
  ScratchMark mark=theory_scratch_mark();
  Theorem left=natural(a),right=natural(b),k_nat=natural(number(k)),l_nat=natural(number(l));
  return theory_scratch_return(mark,conjunct(conjunct(left,right),conjunct(k_nat,l_nat)));
 }
 Theorem plus(unsigned a,unsigned b){auto key=std::make_pair(a,b);auto hit=sums.find(key);if(hit!=sums.end())return hit->second;
  ScratchMark mark=theory_scratch_mark();
  Theorem facts[2];
  facts[0]=a?nat(a-1):nat(b);
  if(a)facts[1]=plus(a-1,b);
  Theorem t=proof_application_instantiate_facts(a?laws.add_succ:laws.add_zero,a?number(a-1):Symbol(X),number(b),a?2:1,facts);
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
  ScratchMark mark=theory_scratch_mark();
  Theorem typed=sum_types(a.x,b.x,k,l);
  Theorem condition=conjunct(typed,conjunct(left,right));
  Theorem step=proof_equation(proof_application_instantiate_facts(laws.join,P(a.x,b.x),P(a.y,b.y),0,nullptr));
  Theorem result=proof_as_application(proof_symm(scalar_select(step,condition)),laws.upper,add(a.x,b.x),add(a.y,b.y));
  result=proof_rewrite_arguments(result,proof_refl(add(a.x,b.x)),proof_equation_symm(plus(k,l)));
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
   eq=proof_trans(reversed.equation,scalar_select(comm,conjunct(natural(as),natural(bs))));
  }else if(a.size()==1)eq=proof_refl(add(as,bs));
  else{
   std::vector<Symbol>tail(a.begin()+1,a.end());Normal rest=merge(tail,b);
   Theorem lifted=proof_congruence(laws.add,proof_refl(a.front()),rest.equation);
   Symbol head=a.front(),suffix=spine(tail);
   Theorem assoc=proof_equation(proof_application_instantiate_facts(laws.associate,P(head,suffix),bs,0,nullptr));
   Theorem condition=conjunct(conjunct(natural(head),natural(suffix)),natural(bs));
   eq=proof_trans(lifted,scalar_select(assoc,condition));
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
  for(auto&kv:number_facts)theory_release(kv.second);
  for(auto&kv:loose_bounds)theory_release(kv.second);
  for(auto&kv:normals)theory_release(kv.second.equation);
  for(auto&kv:merges)theory_release(kv.second.equation);
  if(tt)theory_release(tt);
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
Theorem ScalarCounts::normalize_number(unsigned n){p->prepare();return p->nat(n);}
Theorem ScalarCounts::sum_types(Symbol a,Symbol b,unsigned k,unsigned l){p->prepare();return p->sum_types(a,b,k,l);}
Theorem ScalarCounts::add(Theorem a,Theorem b,unsigned k,unsigned l){return p->join(a,b,k,l);}
Theorem ScalarCounts::rearrange(int a,int b){return p->rearrange(a,b);}
}
