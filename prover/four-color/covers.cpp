#include "covers.h"
#include <algorithm>
extern "C" {
#include "prover/core/setup.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
}
namespace fourcolor {
static Symbol left(Theorem t){return get_thm(t)->out;}
static Symbol right(Theorem t){return get_thm(t)->f;}
static Theorem refl(Symbol s){return proof_refl(s);}
static Theorem chain(Theorem a,Theorem b){return proof_trans(a,b);}
static Theorem keep(Theorem t){return theory_retain(t);}
static bool binary(Symbol node,Symbol op,ThmBody& b){Theorem d=theory_node(node).definition;if(!d)return false;b=*get_thm(d);return b.f==op;}
CoverProofs::CoverProofs(CoverDefinitions&d):defs(d){}
CoverProofs::~CoverProofs(){
  for(auto [s,t]:expanded){(void)s;theory_release(t);}for(auto [s,t]:products){(void)s;theory_release(t);}
  for(auto [s,v]:unions){(void)s;theory_release(v.second);}for(auto [s,v]:normal){(void)s;theory_release(v.second);}
  for(auto [s,t]:polynomial_facts){(void)s;theory_release(t);}
  for(auto [s,t]:facts){(void)s;theory_release(t);}boolean_lemma_release(split_left);boolean_lemma_release(split_right);
  for(auto [k,p]:exchange){(void)k;theory_release(p);}
  for(auto [key,t]:projections){(void)key;theory_release(t);}
  for(Theorem t:absorption)if(t)theory_release(t);
  for(Theorem t:units)if(t)theory_release(t);
  if(all_true)theory_release(all_true);
}
Theorem CoverProofs::product(Symbol a,Symbol b){
  auto key=std::make_pair(a,b);auto old=products.find(key);if(old!=products.end())return old->second;
  ScratchMark mark=theory_scratch_mark();Symbol source=term(boolean.And,a,b);Theorem result;ThmBody d{};
  if(binary(a,boolean.Or,d)||binary(b,boolean.Or,d)){
    bool first=binary(a,boolean.Or,d);if(!first)binary(b,boolean.Or,d);BooleanLemma*& lemma=first?split_left:split_right;
    if(!lemma){uint64_t before=record_proof_input_steps();Symbol x=unary(boolean.P0,X),y=unary(boolean.P1,X),z=Y,args[]={x,y,z};
      Symbol sum=term(boolean.Or,x,y),l=term(boolean.And,first?x:z,first?z:x),r=term(boolean.And,first?y:z,first?z:y);
      Symbol src=term(boolean.And,first?sum:z,first?z:sum),dst=term(boolean.Or,l,r);
      theory_require(boolean_equation_acquire(src,dst,3,args,BOOLEAN_DEFAULT_BUDGET,&lemma)==BOOLEAN_PROVED,"cover distribution template");library_calls+=record_proof_input_steps()-before;
    }
    Symbol args[]={d.x,d.y,first?b:a};Theorem distribute=boolean_lemma_apply(lemma,3,args);
    Theorem l=first?product(d.x,b):product(a,d.x),r=first?product(d.y,b):product(a,d.y);
    result=chain(distribute,proof_congruence(boolean.Or,l,r));
  }else if(a==boolean.True)result=chain(proof_equation(proof_instantiate(boolean.commutative,a,b)),proof_equation_symm(proof_instantiate(boolean.identity,b,Y)));
  else if(b==boolean.True)result=proof_equation_symm(proof_instantiate(boolean.identity,a,Y));
  else if(a==boolean.False)result=chain(proof_equation(proof_instantiate(boolean.commutative,a,b)),bool_and_false(b));
  else if(b==boolean.False)result=bool_and_false(a);
  else result=refl(source);
  theory_require(left(result)==source,"cover product source");result=keep(result);products[key]=result;theory_scratch_reset(mark);return result;
}
Theorem CoverProofs::expand(Symbol s){
  auto old=expanded.find(s);if(old!=expanded.end())return old->second;
  ScratchMark mark=theory_scratch_mark();ThmBody d{};Theorem result;
  if(binary(s,boolean.And,d)||binary(s,boolean.Or,d)){
    Theorem a=expand(d.x),b=expand(d.y);result=proof_congruence(d.f,a,b);
    if(d.f==boolean.And)result=chain(result,product(right(a),right(b)));
  }else result=refl(s);
  result=keep(result);expanded[s]=result;theory_scratch_reset(mark);return result;
}
std::pair<unsigned,Theorem> CoverProofs::unite(unsigned k,unsigned a,unsigned b){
  ++union_requests;auto key=std::array<unsigned,3>{k,a,b};auto old=unions.find(key);if(old!=unions.end()){++union_hits;return old->second;}
  auto& s=defs.space(k);CoverTree u=s.trees[a],v=s.trees[b];ScratchMark mark=theory_scratch_mark();unsigned id;Theorem result;
  if(!a||!b||a==b){
    id=a?a:b;unsigned form=!b?0:!a?1:2;
    if(!units[form]){
      uint64_t before=record_proof_input_steps();
      Theorem eq=form==2?proof_symm(bool_or_idempotent(X)):proof_symm(bool_or_false(X));
      if(form==1)eq=chain(eq,bool_or_commutative(X,boolean.False));
      units[form]=keep(proof_as_application(eq,boolean.Or,form==1?boolean.False:Symbol(X),form==0?boolean.False:Symbol(X)));
      library_calls+=record_proof_input_steps()-before;
    }
    ThmBody law=*get_thm(units[form]);Symbol value=s.trees[id].symbol;
    Theorem x=proof_app(law.x,value,Y),y=law.x==law.y?x:proof_app(law.y,value,Y);
    Theorem v=law.out==law.x?x:proof_app(law.out,value,Y);
    result=theory_scratch_reserve(1);
    theory_require(rule_substitute1(units[form],x,y,v,result),"cover union unit instance");
  }
  else{
    theory_require(u.left||u.right,"distinct cover leaves cannot share a position");
    ThmBody larger{};unsigned form=4;
    if(binary(u.symbol,boolean.Or,larger)){if(larger.x==v.symbol)form=0;else if(larger.y==v.symbol)form=1;}
    if(form==4&&binary(v.symbol,boolean.Or,larger)){if(larger.x==u.symbol)form=2;else if(larger.y==u.symbol)form=3;}
    if(form<4){
      id=form<2?a:b;
      if(!absorption[form]){uint64_t before=record_proof_input_steps();
        Symbol both=term(boolean.Or,X,Y),child=form%2?Symbol(Y):Symbol(X);
        Symbol l=form<2?both:child,r=form<2?child:both,atoms[]={X,Y};
        absorption[form]=keep(proof_as_application(boolean_equation(both,term(boolean.Or,l,r),2,atoms),boolean.Or,l,r));
        library_calls+=record_proof_input_steps()-before;
      }
      Theorem known=theory_node(s.trees[id].symbol).definition;
      result=proof_application_instantiate_facts(absorption[form],larger.x,larger.y,1,&known);
    }else{
    auto l=unite(k,u.left,v.left),r=unite(k,u.right,v.right);id=defs.tree(s,l.first,r.first);
    if(!u.left&&!v.left)result=r.second;
    else if(!u.right&&!v.right)result=l.second;
    else {
      Symbol args[]={s.trees[u.left].symbol,s.trees[u.right].symbol,s.trees[v.left].symbol,s.trees[v.right].symbol};
      // Only distinct nonzero children are parameters. Sparse and equal-child
      // cases do not need four arguments or dummy pair projections.
      unsigned signature=0,which[4];std::vector<Symbol> values;
      for(unsigned i=0;i<4;++i){
        if(args[i]==boolean.False)which[i]=0;
        else {auto at=std::find(values.begin(),values.end(),args[i]);
          if(at==values.end()){values.push_back(args[i]);which[i]=values.size();}
          else which[i]=unsigned(at-values.begin())+1;}
        signature|=which[i]<<(3*i);
      }
      Theorem& lemma=exchange[signature];size_t n=values.size();
      if(!lemma){uint64_t before=record_proof_input_steps();Symbol atoms[4]={X,Y,0,0};
        if(n>=3){atoms[0]=boolean.P0;atoms[1]=boolean.P1;atoms[2]=Y;}
        if(n==4){atoms[2]=unary(boolean.P0,Y);atoms[3]=unary(boolean.P1,Y);}
        Symbol q[4];for(unsigned i=0;i<4;++i)q[i]=which[i]?atoms[which[i]-1]:boolean.False;
        Symbol x=defs.disjunction(q[0],q[1]),y=defs.disjunction(q[2],q[3]);
        Symbol ll=defs.disjunction(q[0],q[2]),rr=defs.disjunction(q[1],q[3]);
        Symbol target=defs.disjunction(ll,rr),source=term(boolean.Or,x,y);
        Theorem eq=boolean_equation(target,source,n,atoms);
        lemma=keep(proof_as_application(eq,boolean.Or,x,y));library_calls+=record_proof_input_steps()-before;
      }
      Theorem supplied[8];size_t count=0;
      supplied[count++]=l.second;supplied[count++]=r.second;
      if(u.left&&u.right)supplied[count++]=theory_node(u.symbol).definition;
      if(v.left&&v.right)supplied[count++]=theory_node(v.symbol).definition;
      Symbol first=n<3?values[0]:term(boolean.Pair,values[0],values[1]);
      Symbol second=n==1?Symbol(Y):n==2?values[1]:n==3?values[2]:term(boolean.Pair,values[2],values[3]);
      if(n>=3)for(Symbol payload:{first,n==4?second:first})for(Symbol projection:{boolean.P0,boolean.P1}){
        auto key=std::make_pair(projection,payload);Theorem& cached=projections[key];
        if(!cached)cached=keep(proof_app(projection,payload,payload));
        supplied[count++]=cached;
      }
      result=proof_application_instantiate_facts(lemma,first,second,count,supplied);
    }
    }
    ThmBody checked=*get_thm(result);
    theory_require(checked.out==s.trees[id].symbol&&checked.f==boolean.Or&&checked.x==u.symbol&&checked.y==v.symbol,"native cover union endpoints");

  }
  result=keep(result);auto answer=std::make_pair(id,result);unions[key]=answer;theory_scratch_reset(mark);return answer;
}
std::pair<unsigned,Theorem> CoverProofs::normalize(unsigned k,Symbol value){
  auto key=std::make_pair(k,value);auto old=normal.find(key);if(old!=normal.end())return old->second;
  ScratchMark mark=theory_scratch_mark();auto& s=defs.space(k);unsigned id=0;Theorem result;ThmBody b{};
  auto leaf=s.leaves.find(value);
  if(value==boolean.False)result=refl(value);
  else if(leaf!=s.leaves.end()){id=leaf->second;result=refl(value);}
  else if(binary(value,boolean.Or,b)){
    auto a=normalize(k,b.x),c=normalize(k,b.y);auto joined=unite(k,a.first,c.first);id=joined.first;
    result=theory_scratch_reserve(1);
    theory_require(rule_substitute2(theory_node(value).definition,a.second,c.second,joined.second,result),"cover union normalization");
  }else {Theorem expanded=expand(value);theory_require(right(expanded)!=value,"cover expansion must reach a matching monomial");auto n=normalize(k,right(expanded));id=n.first;result=chain(n.second,proof_symm(expanded));}
  result=keep(result);auto answer=std::make_pair(id,result);normal[key]=answer;
  auto canonical=std::make_pair(k,left(result));if(normal.find(canonical)==normal.end())normal[canonical]={id,keep(refl(left(result)))};
  theory_scratch_reset(mark);return answer;
}
Theorem CoverProofs::canonical_application(unsigned pairs,Theorem application){
  ScratchMark mark=theory_scratch_mark();uint64_t before=record_proof_input_steps(),library_before=library_calls;
  auto value=normalize(pairs,left(application));Theorem result=application;
  if(left(value.second)!=left(application)){
    Theorem t=theory_scratch_reserve(3);eq_unfold(value.second,application,t,t+1);result=t;
  }
  normalize_calls+=record_proof_input_steps()-before-(library_calls-library_before);
  return theory_scratch_return(mark,result);
}
Theorem CoverProofs::canonical_union(unsigned pairs,Symbol a,Symbol b){
  uint64_t before=record_proof_input_steps(),library_before=library_calls;
  auto l=normalize(pairs,a),r=normalize(pairs,b);
  theory_require(left(l.second)==a&&left(r.second)==b,"canonical cover union inputs");
  auto joined=unite(pairs,l.first,r.first);
  auto key=std::make_pair(pairs,left(joined.second));
  if(normal.find(key)==normal.end())normal[key]={joined.first,keep(refl(key.second))};
  normalize_calls+=record_proof_input_steps()-before-(library_calls-library_before);
  return joined.second;
}
Theorem CoverProofs::selection(unsigned k,unsigned mask){
  auto& s=defs.space(k);auto result=normalize(k,defs.factor(s,mask,0,s.ports));
  theory_require(result.first==defs.mask(s,mask),"matching selection support");return result.second;
}
Theorem CoverProofs::prove(unsigned id){
  ++requests;auto old=facts.find(id);if(old!=facts.end()){++hits;return old->second;}
  theory_require(id<defs.covers.size(),"cover proof index");Cover c=defs.covers[id];
  uint64_t before=record_proof_input_steps(),library_before=library_calls;
  for(unsigned mask:c.masks)(void)selection(c.pairs,mask);
  normalize_calls+=record_proof_input_steps()-before-(library_calls-library_before);
  Theorem result=keep(prove_polynomial(c.pairs,c.sum));facts[id]=result;return result;
}
Theorem CoverProofs::prove_polynomial(unsigned pairs,Symbol sum,Symbol full){
  auto& space=defs.space(pairs);if(!full)full=defs.factor(space,0,0,space.ports);
  auto key=std::array<Symbol,3>{pairs,sum,full};auto old=polynomial_facts.find(key);if(old!=polynomial_facts.end())return old->second;
  auto& s=defs.space(pairs);
  ScratchMark mark=theory_scratch_mark();uint64_t before=record_proof_input_steps(),library_before=library_calls;
  auto complete=normalize(pairs,full),covered=normalize(pairs,sum);
  theory_require(complete.first==s.all&&covered.first==s.all,"incomplete matching cover");
  normalize_calls+=record_proof_input_steps()-before-(library_calls-library_before);before=record_proof_input_steps();library_before=library_calls;
  Theorem identity=chain(proof_symm(complete.second),covered.second);
  Symbol f=left(identity);Theorem tautology=proof_symm(bool_implies_refl(f));
  Theorem body=chain(proof_equation(tautology),proof_congruence(boolean.Impl,refl(f),identity));
  Theorem body_at=proof_equation(proof_instantiate(body,context.Bvar0,context.Bvar0));
  if(!all_true){uint64_t before=record_proof_input_steps();all_true=keep(logic_close(fol_all_intro(unary(quantifiers.All,boolean.True),logic_assume(boolean.True))));library_calls+=record_proof_input_steps()-before;}
  Theorem result=chain(proof_equation(all_true),proof_diagonal_congruence(quantifiers.All,body_at));
  result=keep(result);polynomial_facts[key]=result;closure_calls+=record_proof_input_steps()-before-(library_calls-library_before);theory_scratch_reset(mark);return result;
}
}
