#include "exclusion-catalog.h"
#include <algorithm>
#include <functional>
#include <cinttypes>
#include <cstdio>
#include <unordered_set>
#include <vector>
extern "C" {
#include "definitions/four-color/exclusion.h"
#include "prover/logic/bool.h"
#include "prover/logic/guarded.h"
#include "internal.h"
}
namespace fourcolor {
ExclusionCatalog::ExclusionCatalog(DefinitionState*s):operation(require_configuration_excluded(s)){}
ExclusionCatalog::~ExclusionCatalog(){for(auto&entry:facts)theory_release(entry.second);}
Symbol ExclusionCatalog::add(Theorem proof){
 ThmBody h=*get_thm(proof);
 theory_require(h.out==boolean.True,"catalog entry must be a proved exclusion");
 Symbol source;
 if(h.f==operation){theory_require(h.x==h.y,"unary exclusion entry");source=h.x;}
 else{
  theory_require(h.x==X&&h.y==Y,"canonical exclusion entry");
  Theorem d=theory_node(h.f).definition;
  theory_require(d,"defined exclusion entry");ThmBody call=*get_thm(d);
  theory_require(call.f==operation&&call.x==call.y,"catalog entry must be configurationExcluded");
  source=call.x;
 }
 if(facts.count(source))return source;
 if(h.f!=operation)proof=proof_as_application(proof,operation,source,source);
 facts.emplace(source,theory_retain(proof));
 return source;
}
Theorem ExclusionCatalog::summary()const{
 ScratchMark mark=theory_scratch_mark();
 std::vector<Symbol> sources;for(const auto&entry:facts)sources.push_back(entry.first);
 std::sort(sources.begin(),sources.end());
 Theorem tt=proof_equation(proof_instantiate(boolean.identity,boolean.True,Y));
 std::function<Theorem(size_t,size_t)> join=[&](size_t lo,size_t hi)->Theorem{
  if(lo==hi)return proof_refl(boolean.True);
  if(hi-lo==1)return proof_equation(get(sources[lo]));
  size_t mid=(lo+hi)/2;Theorem a=join(lo,mid),b=join(mid,hi);
  return proof_trans(tt,proof_congruence(boolean.And,a,b));
 };
 return theory_scratch_return(mark,join(0,sources.size()));
}
void ExclusionCatalog::load(Theorem summary){
 ScratchMark mark=theory_scratch_mark();std::unordered_set<Symbol> seen;
 std::function<void(Theorem)> split=[&](Theorem fact){
  fact=proof_equation(fact);ThmBody h=*get_thm(fact);
  theory_require(h.out==boolean.True,"proved catalog summary");
  if(h.f==boolean.True||!seen.insert(h.f).second)return;
  Theorem d=theory_node(h.f).definition;
  if(d&&get_thm(d)->f==boolean.And){
   Theorem g=logic_from_truth(boolean.True,fact);
   Theorem a=logic_close(logic_and_left(g)),b=logic_close(logic_and_right(g));
   split(a);split(b);
  }else if(d&&get_thm(d)->f!=operation){
   // A consumer may keep its unary endpoint Excluded(p0 X) or
   // Excluded(p1 X) folded. Open precisely this projection wrapper, with a
   // kernel substitution; never traverse the source or exclusion definition.
   ThmBody call=*get_thm(d);Theorem body=theory_node(call.f).definition;
   theory_require(body,"catalog endpoint has a definition");
   ThmBody b=*get_thm(body);
   bool projection=b.x==boolean.P0||b.x==boolean.P1;
   Theorem selector=theory_node(b.x).definition;
   if(selector){ThmBody p=*get_thm(selector);
    projection|=(p.f==boolean.P0||p.f==boolean.P1)&&p.x==X&&p.y==X;
   }
   theory_require(b.f==operation&&b.x==b.y&&projection,"catalog endpoint is a projected exclusion");
   ProofConstructorScope scope;proof_constructors_begin(&scope);
   proof_recipes_add_constructor(operation);
   Theorem expanded=proof_trans(fact,opened(call.f,call.x,call.y));
   proof_constructors_end(&scope);split(expanded);
  }else add(fact);
 };
 split(summary);theory_scratch_reset(mark);
}
Theorem ExclusionCatalog::get(Symbol source)const{
 auto it=facts.find(source);
 if(it==facts.end()){
  // Diagnostic only: source tuples must still match exactly. In particular,
  // do not silently identify maps with different auxiliary witnesses.
  auto fields=[](Symbol s){std::vector<Symbol> out;
   for(unsigned i=0;i<32;++i){Theorem d=theory_node(s).definition;if(!d)break;
    ThmBody h=*get_thm(d);if(h.f!=boolean.Pair)break;out.push_back(h.x);s=h.y;
   }return out;};
  auto wanted=fields(source);size_t best=0;Symbol closest=0;
  for(const auto&entry:facts){auto have=fields(entry.first);size_t same=0;
   for(size_t i=0;i<std::min(have.size(),wanted.size());++i)same+=have[i]==wanted[i];
   if(same>best){best=same;closest=entry.first;}
  }
  std::fprintf(stderr,"Missing exclusion source %" PRIu64 " (%zu fields); closest %" PRIu64 " shares %zu fields; catalog has %zu sources\n",source,wanted.size(),closest,best,facts.size());
  if(closest){auto have=fields(closest);
   for(size_t i=0;i<std::min(have.size(),wanted.size());++i)if(have[i]!=wanted[i])
    std::fprintf(stderr," source field %zu: requested %" PRIu64 ", closest %" PRIu64 "\n",i,wanted[i],have[i]);
  }
 }
 theory_require(it!=facts.end(),"missing proved configuration exclusion for actual source");
 return it->second;
}
Theorem ExclusionCatalog::resolve(void*data,Symbol source){return static_cast<ExclusionCatalog*>(data)->get(source);}
}

#include "prover/core/checkpoint-io.h"
namespace fourcolor {
bool ExclusionCatalog::checkpoint(FILE*f,bool writing){
 if(!checkpoint_header(f,"exclusions-1",writing))return false;
 uint64_t n=facts.size();if(!CP_VALUE(f,n,writing)||n>get_thm_used_space())return false;
 if(writing){for(const auto&entry:facts){Symbol s=entry.first;Theorem t=entry.second;if(!CP_VALUE(f,s,true)||!CP_VALUE(f,t,true))return false;}}
 else {if(!facts.empty())return false;for(uint64_t i=0;i<n;++i){Symbol s;Theorem t;
   if(!CP_VALUE(f,s,false)||!CP_VALUE(f,t,false)||!t||t>=get_thm_used_space()||!theory_is_reserved(t))return false;
   ThmBody h=*get_thm(t);if(h.out!=boolean.True||h.f!=operation||h.x!=s||h.y!=s||facts.count(s))return false;
   facts.emplace(s,t); // Ownership was restored with the producer registry.
 }}return true;
}
}
