#ifndef MICROMATH_FOUR_COLOR_SCHEMA_FINGERPRINT_H
#define MICROMATH_FOUR_COLOR_SCHEMA_FINGERPRINT_H
#include <functional>
#include <map>
#include <vector>
extern "C" {
#include "prover/core/theory.h"
}
/* Diagnostic only, NEVER proof evidence. Compare expression DAGs independently
 * of allocation order. Opaque primitives are numbered in first-use order. */
inline uint64_t schema_fingerprint(const std::vector<Theorem>& facts){
 std::map<Symbol,uint64_t> hashes,opaque;uint64_t next=0;
 auto mix=[](uint64_t h,uint64_t x){return (h^x)*UINT64_C(1099511628211);};
 std::function<uint64_t(Symbol)> hash=[&](Symbol s)->uint64_t{
  auto old=hashes.find(s);if(old!=hashes.end())return old->second;
  uint64_t h=UINT64_C(14695981039346656037);
  if(s<=Y)h=mix(h,s);
  else if(Theorem d=theory_node(s).definition){
   ThmBody b=*get_thm(d);h=mix(h,2);
   h=mix(h,hash(b.f));h=mix(h,hash(b.x));h=mix(h,hash(b.y));
  }else{auto it=opaque.emplace(s,next);if(it.second)++next;h=mix(mix(h,3),it.first->second);}
  return hashes[s]=h;
 };
 uint64_t result=UINT64_C(14695981039346656037);
 for(Theorem t:facts){ThmBody h=*get_thm(t);
  for(Symbol s:{h.out,h.f,h.x,h.y})result=mix(result,hash(s));
 }
 return result;
}
#endif
