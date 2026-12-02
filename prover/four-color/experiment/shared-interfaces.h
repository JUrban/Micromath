#ifndef FOUR_COLOR_SHARED_INTERFACES_H
#define FOUR_COLOR_SHARED_INTERFACES_H
#include <map>
#include <string>
#include <tuple>
#include <array>
#include <vector>
#include <cstdlib>
#include <cerrno>
extern "C" {
#include "prover/core/theory.h"
}
namespace fourcolor {
// One kernel session. Keys never cross kernel resets or use metadata as proof.
struct SharedInterfaces {
    bool enabled=false,sealed=false;
    std::map<std::pair<std::string,unsigned>,std::pair<std::string,Symbol>> symbols;
    std::map<std::array<Symbol,4>,Theorem> admissions;
    std::map<Symbol,Theorem> reductions;
    std::map<std::array<uint64_t,4>,Theorem> rules,counts;
    // Checked interval templates with free order X and coloring Y. Their
    // native inputs include the exact bounds and color, never a graph ID.
    std::map<std::array<Symbol,3>,Theorem> palette_intervals;
    uint64_t rule_hits=0,rule_builds=0,count_hits=0;
    uint64_t hits=0,misses=0;
    // Optional host-only overlap census: no retained proof and no proof reuse.
    // Reset at the kernel-session boundary, just like the actual dictionaries.
    uint64_t extension_profile_owner=0;
    std::map<std::array<Symbol,4>,uint64_t> extension_profile_seen;
    // Native compiler results, independent of any concrete graph. The fourth
    // key field distinguishes matching-normalization contexts. Dictionary
    // eviction drops only its reference; each compiler owns its local hits.
    struct NativeFact {
        std::array<Symbol,4> key{};
        Theorem proof=0;
        uint64_t owner=0,own_calls=0;
    };
    std::vector<NativeFact> native;
    bool native_configured=false,native_shadow=false;
    uint64_t native_owner=0,native_hits=0,native_cross_hits=0,native_misses=0,native_evictions=0;
    size_t native_entries=0;
    void native_configure(){
        if(native_configured)return;
        native_configured=true;size_t capacity=131072;
        if(const char* value=std::getenv("UM4CT_SHARED_NATIVE")){
            char* end;errno=0;unsigned long long n=std::strtoull(value,&end,10);
            theory_require(!errno&&*value&&*value!='-'&&!*end&&n<=262144,"shared native cache limit");
            capacity=static_cast<size_t>(n);
        }
        if(!capacity&&std::getenv("UM4CT_PROFILE_NATIVE_SHARING")){
            capacity=32768;native_shadow=true;
        }
        native.resize(capacity);
    }
    NativeFact* native_entry(const std::array<Symbol,4>& key){
        if(!enabled)return nullptr;
        native_configure();if(native.empty())return nullptr;
        uint64_t h=0;
        for(uint64_t v:key){h^=v+UINT64_C(0x9e3779b97f4a7c15)+(h<<6)+(h>>2);
            h=(h^(h>>30))*UINT64_C(0xbf58476d1ce4e5b9);
            h=(h^(h>>27))*UINT64_C(0x94d049bb133111eb);h^=h>>31;}
        return &native[h%native.size()];
    }
    Theorem native_find(const std::array<Symbol,4>& key,uint64_t owner,uint64_t& prior_own){
        NativeFact* f=native_entry(key);if(!f)return 0;
        if(!f->owner||f->key!=key){++native_misses;return 0;}
        ++native_hits;if(f->owner!=owner)++native_cross_hits;
        prior_own=f->own_calls;
        if(f->proof){ThmBody h=*get_thm(f->proof);
            theory_require(h.f==key[0]&&h.x==key[1]&&h.y==key[2],"shared native endpoints");}
        return f->proof;
    }
    void native_save(const std::array<Symbol,4>& key,Theorem proof,uint64_t owner,uint64_t own_calls){
        NativeFact* f=native_entry(key);if(!f)return;
        ThmBody h=*get_thm(proof);
        theory_require(h.f==key[0]&&h.x==key[1]&&h.y==key[2],"published native endpoints");
        Theorem held=native_shadow?0:theory_retain(proof);
        if(f->owner){if(f->key!=key)++native_evictions;}
        else ++native_entries;
        if(f->proof)theory_release(f->proof);
        *f=NativeFact{key,held,owner,own_calls};
    }
    Symbol opaque(const char* scope,unsigned index,const char* name) {
        if(!enabled)return theory_opaque(name);
        auto key=std::make_pair(std::string(scope),index);auto old=symbols.find(key);
        if(old!=symbols.end()){
            theory_require(old->second.first==name,"shared interpreter vocabulary order");
            return old->second.second;
        }
        Symbol s=theory_opaque(name);symbols.emplace(key,std::make_pair(std::string(name),s));return s;
    }
    Theorem find(Symbol source) {
        if(!enabled)return 0;
        auto old=reductions.find(source);if(old==reductions.end()){++misses;return 0;}
        ThmBody b=*get_thm(old->second);
        theory_require(b.out==source&&b.x==X&&b.y==Y,"shared reduction endpoints");
        ++hits;return old->second;
    }
    void save(Symbol source,Theorem t) {
        if(!enabled)return;
        ThmBody b=*get_thm(t);
        theory_require(b.out==source&&b.x==X&&b.y==Y,"published reduction endpoints");
        auto old=reductions.find(source);
        if(old==reductions.end())reductions.emplace(source,theory_retain(t));
        else {ThmBody a=*get_thm(old->second);theory_require(a.f==b.f,"shared reduction agreement");}
    }
    void clear_proofs(){
        for(auto [key,t]:palette_intervals){(void)key;theory_release(t);}palette_intervals.clear();
        extension_profile_seen.clear();extension_profile_owner=0;
        for(auto& f:native){if(f.proof)theory_release(f.proof);f=NativeFact{};}
        native_entries=0;
        for(auto [s,t]:reductions){(void)s;theory_release(t);}reductions.clear();
        for(auto [s,t]:rules){(void)s;theory_release(t);}rules.clear();
        for(auto [s,t]:counts){(void)s;theory_release(t);}counts.clear();
    }
    void clear_admissions(){
        for(auto [shape,t]:admissions){(void)shape;theory_release(t);}admissions.clear();
    }
};
inline SharedInterfaces shared_interfaces;
}
#endif
