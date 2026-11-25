/* Shared SAT encodings for untrusted four-color experiments. */
#ifndef FOUR_COLOR_EXPERIMENT_COLOR_SAT_H
#define FOUR_COLOR_EXPERIMENT_COLOR_SAT_H
#include "cadical.hpp"
#include <algorithm>
#include <array>
#include <chrono>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Clause=std::vector<int>;
using Clock=std::chrono::steady_clock;
inline double elapsed(Clock::time_point t){return std::chrono::duration<double>(Clock::now()-t).count();}
struct Budget:CaDiCaL::Terminator{Clock::time_point start=Clock::now();double seconds=30;bool terminate()override{return elapsed(start)>seconds;}};
struct Formula {
    CaDiCaL::Solver sat;int variables=0;std::vector<Clause> clauses;
    Formula(){sat.set("quiet",1);}
    int var(){return ++variables;}
    void add(const Clause& c){clauses.push_back(c);for(int x:c)sat.add(x);sat.add(0);}
    void dump(const std::string& path){std::ofstream o(path);if(!o)throw std::runtime_error("cannot write CNF");o<<"p cnf "<<variables<<' '<<clauses.size()<<'\n';for(const auto& c:clauses){for(int x:c)o<<x<<' ';o<<"0\n";}o.close();if(!o)throw std::runtime_error("CNF close failed");}
    // Forbid assignments having the wrong XOR parity.
    void parity(const Clause& v,int p){for(unsigned bits=0;bits<(1u<<v.size());bits++)if((__builtin_popcount(bits)&1)!=p){Clause c;for(size_t i=0;i<v.size();i++)c.push_back(bits&(1u<<i)?-v[i]:v[i]);add(c);}}
};
struct Graph {
    int n,r;std::vector<int> ring;std::vector<std::pair<int,int>> edges;
    explicit Graph(const char *path){
        std::ifstream input(path);std::string magic;int version,ne;
        if(!(input>>magic>>version>>n>>r>>ne)||magic!="FC-GRAPH"||version!=1||n<3||n>100||r<3||r>14||r>n||ne<1||ne>300)throw std::runtime_error("bad graph header");
        ring.resize(r);std::vector<bool> seen(n);
        for(int& v:ring){if(!(input>>v)||v<0||v>=n||seen[v])throw std::runtime_error("bad ring vertex");seen[v]=true;}
        edges.resize(ne);for(auto& [a,b]:edges)if(!(input>>a>>b)||a<0||a>=n||b<0||b>=n||a==b)throw std::runtime_error("bad edge");
        std::string extra;if(input>>extra)throw std::runtime_error("trailing graph data");
    }
};
inline std::vector<std::array<int,2>> graph_coloring(Formula& f,const Graph& g){
    std::vector<std::array<int,2>> colors(g.n);for(auto& c:colors)for(int& bit:c)bit=f.var();
    for(auto [a,b]:g.edges)for(int c=0;c<4;c++){Clause clause;for(int bit=0;bit<2;bit++){int sign=(c>>bit)&1?-1:1;clause.push_back(sign*colors[a][bit]);clause.push_back(sign*colors[b][bit]);}f.add(clause);}
    return colors;
}
inline std::vector<std::array<int,4>> color_indicators(Formula& f,const std::vector<std::array<int,2>>& bits){
    std::vector<std::array<int,4>> eq(bits.size());
    for(size_t v=0;v<bits.size();v++)for(int c=0;c<4;c++){
        int e=eq[v][c]=f.var();Clause reverse={e};
        for(int b=0;b<2;b++){int literal=(c>>b&1)?bits[v][b]:-bits[v][b];f.add({-e,literal});reverse.push_back(-literal);}f.add(reverse);
    }return eq;
}
// First occurrences of 0,1,2,3 in this order: exactly the lexicographically
// least word in each orbit of palette permutations. Interior follows boundary.
inline void lex_palette(Formula& f,const Graph& g,const std::vector<std::array<int,4>>& eq){
    std::vector<int> order=g.ring;for(int v=0;v<g.n;v++)if(std::find(order.begin(),order.end(),v)==order.end())order.push_back(v);
    for(size_t i=0;i<order.size();i++)for(int c=1;c<4;c++){
        Clause clause={-eq[order[i]][c]};for(size_t j=0;j<i;j++)clause.push_back(eq[order[j]][c-1]);f.add(clause);
    }
}
#endif
