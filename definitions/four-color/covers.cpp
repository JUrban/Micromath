#include "covers.h"
#include <algorithm>
#include <functional>
namespace fourcolor {
CoverDefinitions::CoverDefinitions(DefinitionState*s):state(s){
#define S(k) definition_symbol(s,k)
  And=S("bool.And");Or=S("bool.Or");Impl=S("bool.Impl");zero=S("bool.False");one=S("bool.True");
  all=S("quant.All");bvar=S("context.Bvar0");p0=S("bool.P0");p1=S("bool.P1");
#undef S
}
Symbol CoverDefinitions::term(Symbol f,Symbol a,Symbol b){return definition_term(state,f,a,b);}
Symbol CoverDefinitions::conjunction(Symbol a,Symbol b){return a==zero||b==zero?zero:(a==one?b:(b==one?a:term(And,a,b)));}
Symbol CoverDefinitions::disjunction(Symbol a,Symbol b){return a==zero?b:(b==zero?a:term(Or,a,b));}
Symbol CoverDefinitions::edge(unsigned n,unsigned a,unsigned b){
  (void)n;
  // Triangular rows have a uniform interpretation, independent of port count.
  Symbol row=X;for(unsigned i=0;i<a;++i)row=definition_unary(state,p1,row);
  row=definition_unary(state,p0,row);
  for(unsigned i=a+1;i<b;++i)row=definition_unary(state,p1,row);
  return definition_unary(state,p0,row);
}
std::vector<Matching> CoverDefinitions::enumerate(unsigned n,unsigned lo,unsigned hi){
  if(lo==hi)return {{one,{}}};
  std::vector<Matching> result;
  for(unsigned j=lo+1;j<hi;j+=2){
    auto inside=enumerate(n,lo+1,j),outside=enumerate(n,j+1,hi);Symbol e=edge(n,lo,j);
    for(auto& a:inside)for(auto& b:outside){Symbol product=conjunction(a.symbol,b.symbol);
      Matching m{conjunction(e,product),{{lo,j}}};m.chords.insert(m.chords.end(),a.chords.begin(),a.chords.end());m.chords.insert(m.chords.end(),b.chords.begin(),b.chords.end());result.push_back(std::move(m));}
  }return result;
}
unsigned CoverDefinitions::tree(CoverSpace&s,unsigned a,unsigned b){
  auto key=std::make_pair(a,b);auto old=s.joins.find(key);if(old!=s.joins.end())return old->second;
  // Keep the structural level even when the Boolean expression elides a zero.
  unsigned id=s.trees.size();s.trees.push_back({disjunction(s.trees[a].symbol,s.trees[b].symbol),a,b});s.joins[key]=id;return id;
}
unsigned CoverDefinitions::subtree(CoverSpace&s,unsigned bits,unsigned lo,unsigned hi){
  if(hi-lo==1){for(auto [a,b]:s.rows[lo].chords)if(((bits>>a)^(bits>>b))&1)return 0;return lo+1;}
  unsigned mid=(lo+hi)/2,a=subtree(s,bits,lo,mid),b=subtree(s,bits,mid,hi);
  return a||b?tree(s,a,b):0;
}
CoverSpace& CoverDefinitions::space(unsigned k){
  definitions_require(k>=1&&k<=7,"matching cover pair count 1..7");auto old=spaces.find(k);if(old!=spaces.end())return old->second;
  CoverSpace s{};s.ports=2*k;s.zero=zero;s.one=one;s.rows=enumerate(s.ports,0,s.ports);s.trees.push_back({zero});
  for(auto& row:s.rows)s.trees.push_back({row.symbol});
  std::function<unsigned(unsigned,unsigned,unsigned)> singleton=[&](unsigned lo,unsigned hi,unsigned row){
    if(hi-lo==1)return row+1;
    unsigned mid=(lo+hi)/2;
    if(row<mid){unsigned a=singleton(lo,mid,row);return tree(s,a,0);}
    unsigned b=singleton(mid,hi,row);return tree(s,0,b);
  };
  for(unsigned row=0;row<s.rows.size();++row)s.leaves[s.rows[row].symbol]=singleton(0,s.rows.size(),row);
  s.all=subtree(s,0,0,s.rows.size());auto [it,ok]=spaces.emplace(k,std::move(s));(void)ok;return it->second;
}
Symbol CoverDefinitions::factor(CoverSpace&s,unsigned bits,unsigned lo,unsigned hi){
  auto key=std::array<unsigned,3>{bits,lo,hi};auto old=s.factors.find(key);if(old!=s.factors.end())return old->second;
  Symbol result=lo==hi?one:zero;
  for(unsigned j=lo+1;j<hi;j+=2)if(!(((bits>>lo)^(bits>>j))&1)){
    Symbol a=factor(s,bits,lo+1,j),b=factor(s,bits,j+1,hi),e=edge(s.ports,lo,j);
    Symbol product=conjunction(a,b),branch=conjunction(e,product);result=disjunction(result,branch);
  }s.factors[key]=result;return result;
}
unsigned CoverDefinitions::mask(CoverSpace&s,unsigned bits){
  definitions_require(bits<(1u<<s.ports),"matching mask range");auto old=s.masks.find(bits);if(old!=s.masks.end())return old->second;
  return s.masks[bits]=subtree(s,bits,0,s.rows.size());
}
unsigned CoverDefinitions::request(unsigned k,std::vector<unsigned> masks){
  definitions_require(!masks.empty(),"nonempty matching cover");CoverSpace&s=space(k);
  unsigned full_mask=(1u<<s.ports)-1;
  for(unsigned& m:masks){definitions_require(m<=full_mask,"matching mask range");unsigned canonical=std::min(m,full_mask^m);
    // Equal endpoint bits describe the same chord restriction for a mask and
    // its complement. Check actual definition identity, not metadata names.
    Symbol original=factor(s,m,0,s.ports),same=factor(s,canonical,0,s.ports);
    definitions_require(original==same,"complementary masks have identical chord predicates");m=canonical;
  }
  std::sort(masks.begin(),masks.end());masks.erase(std::unique(masks.begin(),masks.end()),masks.end());
  auto key=masks;key.insert(key.begin(),k);auto old=index.find(key);if(old!=index.end())return old->second;
  Symbol sum=zero;
  for(unsigned m:masks){(void)mask(s,m);Symbol f=factor(s,m,0,s.ports);sum=disjunction(sum,f);}
  Symbol full=factor(s,0,0,s.ports),body=term(Impl,full,sum);
  Symbol under=definition_unary(state,body,bvar),closed=definition_unary(state,all,under);
  unsigned id=covers.size();covers.push_back({k,masks,sum,body,closed});index.emplace(std::move(key),id);return id;
}
}
