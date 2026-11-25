#include "extension-code.h"
#include "bit-tuple.h"
#include <algorithm>
#include <set>
extern "C" {
#include "definitions/lists.h"
}
namespace fourcolor {
Symbol ExtensionCode::term(Symbol f,Symbol a,Symbol b){return definition_term(state,f,a,b);}
Symbol ExtensionCode::pair(Symbol a,Symbol b){return term(definition_symbol(state,"bool.Pair"),a,b);}
Symbol ExtensionCode::list(const std::vector<Symbol>& a){Symbol n=definition_symbol(state,"bool.False");for(size_t i=a.size();i-->0;)n=term(cons,a[i],n);return n;}
Symbol ExtensionCode::tree(const std::vector<Symbol>& a,size_t lo,size_t hi){
    if(lo==hi)return definition_symbol(state,"bool.False");
    if(hi-lo==1)return list({a[lo]});
    size_t mid=(lo+hi)/2;Symbol l=tree(a,lo,mid),r=tree(a,mid,hi);return term(concat,l,r);
}
ExtensionCode::ExtensionCode(DefinitionState*s,unsigned nv,const std::vector<unsigned>& ring,const std::vector<std::pair<unsigned,unsigned>>& edges):state(s){
    cons=require_list_cons(s);concat=require_list_concat(s);
    definitions_require(ring.size()>=3,"extension boundary needs at least three vertices");
    std::vector<int> position(nv,-1);for(unsigned v:ring){definitions_require(v<nv&&position[v]==-1,"extension ring vertices");position[v]=-2;}
    // Only the implicit boundary cycle is represented by this format. Do not
    // silently lose a chord, or invent a missing cycle edge during decoding.
    std::set<std::pair<unsigned,unsigned>> cycle,present;
    for(size_t i=0;i<ring.size();++i)cycle.insert(std::minmax(ring[i],ring[(i+1)%ring.size()]));
    for(auto[a,b]:edges){
        definitions_require(a<nv&&b<nv&&a!=b,"extension edge endpoints");
        if(position[a]==-2&&position[b]==-2){
            auto e=std::minmax(a,b);
            definitions_require(cycle.count(e),"extension code cannot represent boundary chords");
            present.insert(e);
        }
    }
    definitions_require(present==cycle,"extension code requires every boundary cycle edge");
    for(unsigned v=0;v<nv;++v)if(position[v]!=-2){position[v]=inside.size();inside.push_back(v);}
    std::vector<Symbol> ip=bit_tuple_paths(s,2*inside.size()),bp=bit_tuple_paths(s,2*ring.size());
    std::vector<Symbol> vertices,interior_edges,groups;
    for(size_t i=0;i<inside.size();++i){interior_paths.push_back({ip[2*i],ip[2*i+1]});vertices.push_back(pair(ip[2*i],ip[2*i+1]));}
    for(auto[a,b]:edges){definitions_require(a<nv&&b<nv&&a!=b,"extension edge endpoints");if(position[a]>=0&&position[b]>=0)interior_edges.push_back(pair(vertices[position[a]],vertices[position[b]]));}
    for(size_t i=0;i<ring.size();++i){unsigned v=ring[i];boundary_paths.push_back({bp[2*i],bp[2*i+1]});std::vector<Symbol> neighbors;
        for(auto[a,b]:edges){if(a==v&&position[b]>=0)neighbors.push_back(vertices[position[b]]);if(b==v&&position[a]>=0)neighbors.push_back(vertices[position[a]]);}
        Symbol row=pair(bp[2*i],bp[2*i+1]),adj=tree(neighbors,0,neighbors.size());groups.push_back(pair(row,adj));}
    Symbol ee=tree(interior_edges,0,interior_edges.size()),gg=list(groups),vv=list(vertices),tail=pair(gg,vv);graph=pair(ee,tail);
}
Symbol ExtensionCode::boundary_bits(const std::vector<std::array<Symbol,2>>& bits,const std::vector<unsigned>& ring){
    std::vector<Symbol> values;for(unsigned v:ring){definitions_require(v<bits.size(),"extension boundary bits");values.push_back(bits[v][0]);values.push_back(bits[v][1]);}return bit_tuple(state,values);
}
}
