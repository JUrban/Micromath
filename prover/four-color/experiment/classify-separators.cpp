/* Untrusted, exact classification of single-cut Kempe repairs. No kernel calls.
 * Enumerate every connected interior region containing exactly one endpoint
 * of ONE contracted edge. A permutation of two colors inside the region
 * repairs that edge when its external frontier avoids those colors.
 * No color of another vertex inside the region enters the certificate.
 * Classify partial patterns by SAT over proper contracted colorings, WITHOUT
 * lex/palette restrictions. Different models may use different cut witnesses. */
#include "color-sat.h"
#include <cstdint>
#include <set>
#include <sstream>

using Mask=uint64_t;
struct Witness {int root,a,b,var;Mask region,cut;Clause clause;};
static int atom(int v,int c){return 4*v+c+1;}
static std::vector<int> members(Mask m){std::vector<int> out;while(m){int v=__builtin_ctzll(m);out.push_back(v);m&=m-1;}return out;}
static void array(std::ostream& out,const std::vector<int>& v){out<<'[';for(size_t i=0;i<v.size();++i){if(i)out<<',';out<<v[i];}out<<']';}
static std::vector<Clause> cnf(const char *path,int& vars){
    std::ifstream in(path);if(!in)throw std::runtime_error("cannot open CNF");
    std::string line;std::vector<Clause> rows;Clause row;size_t expected=0;vars=0;
    while(std::getline(in,line)){
        if(line.empty()||line[0]=='c')continue;
        std::istringstream words(line);
        if(line[0]=='p'){std::string p,kind;words>>p>>kind>>vars>>expected;if(kind!="cnf"||vars<=0)throw std::runtime_error("CNF header");continue;}
        int lit;while(words>>lit){if(lit){if(std::abs(lit)>vars)throw std::runtime_error("CNF variable");row.push_back(lit);}else{rows.push_back(row);row.clear();}}
    }
    if(!row.empty()||rows.size()!=expected)throw std::runtime_error("CNF count");
    return rows;
}
static void add_graph(Formula& f,const Graph& g,int a,int b){
    f.variables=4*g.n;
    for(int v=0;v<g.n;++v){Clause row;for(int c=0;c<4;++c)row.push_back(atom(v,c));f.add(row);
        for(int c=0;c<4;++c)for(int d=c+1;d<4;++d)f.add({-atom(v,c),-atom(v,d)});}
    for(auto [u,v]:g.edges){
        bool contract=(u==a&&v==b)||(u==b&&v==a);
        for(int c=0;c<4;++c)if(contract){f.add({-atom(u,c),atom(v,c)});f.add({atom(u,c),-atom(v,c)});}else f.add({-atom(u,c),-atom(v,c)});
    }
}
static std::vector<int> model(Formula& f,int n){
    std::vector<int> colors(n,-1);
    for(int v=0;v<n;++v)for(int c=0;c<4;++c)if(f.sat.val(atom(v,c))>0){if(colors[v]>=0)throw std::runtime_error("non-onehot model");colors[v]=c;}
    if(std::find(colors.begin(),colors.end(),-1)!=colors.end())throw std::runtime_error("incomplete model");
    return colors;
}
static bool applies(const Witness& w,const std::vector<int>& c){
    if(c[w.root]!=w.a)return false;
    for(int v:members(w.cut))if(c[v]==w.a||c[v]==w.b)return false;
    return true;
}
static void validate_model(const Graph& g,int a,int b,const Clause& cube,const std::vector<int>& c){
    for(auto [u,v]:g.edges)if((u==a&&v==b)||(u==b&&v==a)){if(c[u]!=c[v])throw std::runtime_error("model contraction");}else if(c[u]==c[v])throw std::runtime_error("model edge");
    for(int lit:cube)if(lit<=0||c[(lit-1)/4]!=(lit-1)%4)throw std::runtime_error("model pattern");
}
int main(int argc,char **argv){try{
    if(argc!=8){std::cerr<<"Usage: classify-separators GRAPH FULL_CNF BASE_CLAUSES END_A END_B OUTPUT_PREFIX SECONDS\n";return 2;}
    Graph g(argv[1]);int base=std::stoi(argv[3]),a=std::stoi(argv[4]),b=std::stoi(argv[5]);std::string prefix=argv[6];
    if(g.n>63||a<0||b<0||a>=g.n||b>=g.n||a==b)throw std::runtime_error("single edge or mask bound");
    Mask boundary=0;for(int v:g.ring)boundary|=Mask(1)<<v;
    if(boundary&(Mask(1)<<a|Mask(1)<<b))throw std::runtime_error("selected edge must be interior");
    bool found=false;std::vector<Mask> adj(g.n);
    for(auto [u,v]:g.edges){if((u==a&&v==b)||(u==b&&v==a)){found=true;continue;}adj[u]|=Mask(1)<<v;adj[v]|=Mask(1)<<u;}
    if(!found)throw std::runtime_error("selected edge absent");
    std::vector<int> interior;for(int v=0;v<g.n;++v)if(!(boundary>>v&1))interior.push_back(v);
    if(interior.size()>20)throw std::runtime_error("interior enumeration bound (20)");
    int vars;auto input=cnf(argv[2],vars);if(vars!=4*g.n||base<0||size_t(base)>input.size())throw std::runtime_error("one-hot input/base count");
    Formula f;add_graph(f,g,a,b);Budget budget;budget.seconds=std::stod(argv[7]);f.sat.connect_terminator(&budget);
    std::vector<Witness> witnesses;std::set<Clause> unique;unsigned regions=0;
    for(unsigned subset=1;subset<(1u<<interior.size());++subset){
        Mask region=0;for(size_t j=0;j<interior.size();++j)if(subset>>j&1)region|=Mask(1)<<interior[j];
        bool ra=region>>a&1,rb=region>>b&1;if(ra==rb)continue;
        int root=ra?a:b,other=ra?b:a;Mask visited=0,todo=Mask(1)<<root,cut=0;
        while(todo){int v=__builtin_ctzll(todo);todo&=todo-1;visited|=Mask(1)<<v;todo|=adj[v]&region&~visited;cut|=adj[v]&~region;}
        if(visited!=region||(cut>>other&1))continue;
        ++regions;
        for(int c=0;c<4;++c)for(int d=0;d<4;++d)if(c!=d){
            Clause clause={-atom(root,c)};for(int v:members(cut)){clause.push_back(atom(v,c));clause.push_back(atom(v,d));}
            std::sort(clause.begin(),clause.end());if(!unique.insert(clause).second)continue;
            int flag=f.var();
            // flag iff the separator-repair condition (the clause's negation).
            for(int lit:clause)f.add({-flag,-lit});
            Clause back=clause;back.push_back(flag);f.add(back);
            witnesses.push_back({root,c,d,flag,region,cut,clause});
        }
    }
    int any=f.var();Clause ors={-any};for(const auto& w:witnesses){ors.push_back(w.var);f.add({-w.var,any});}f.add(ors);
    std::ofstream witness_file(prefix+".witnesses.json");witness_file<<"{\"regions\":"<<regions<<",\"witnesses\":[";
    for(size_t i=0;i<witnesses.size();++i){const auto& w=witnesses[i];if(i)witness_file<<',';
        witness_file<<"{\"id\":"<<i<<",\"endpoint\":"<<w.root<<",\"swap\":["<<w.a<<','<<w.b<<"],\"region\":";array(witness_file,members(w.region));
        witness_file<<",\"separator\":";array(witness_file,members(w.cut));witness_file<<",\"clause\":";array(witness_file,w.clause);witness_file<<'}';}
    witness_file<<"]}\n";witness_file.close();if(!witness_file)throw std::runtime_error("write witnesses");
    std::ofstream output(prefix+".classification.jsonl");uint64_t calls=0,counts[4]={0},uniforms=0;
    auto solve=[&](const Clause& cube,int extra){for(int lit:cube)f.sat.assume(lit);if(extra)f.sat.assume(extra);++calls;int res=f.sat.solve();if(res!=10&&res!=20)throw std::runtime_error("SAT time limit");return res;};
    for(size_t i=base;i<input.size();++i){
        Clause cube;for(int lit:input[i]){if(lit>=0)throw std::runtime_error("expected negative color block");cube.push_back(-lit);}
        output<<"{\"clause_id\":"<<i+1;
        if(solve(cube,0)==20){++counts[0];output<<",\"kind\":\"structural\"}\n";continue;}
        auto initial=model(f,g.n);validate_model(g,a,b,cube,initial);
        bool initial_sep=std::any_of(witnesses.begin(),witnesses.end(),[&](const Witness& w){return applies(w,initial);});
        std::vector<int> sep_model,other_model;
        if(initial_sep)sep_model=initial;else other_model=initial;
        bool has_sep=initial_sep || solve(cube,any)==10;
        if(has_sep&&!initial_sep)sep_model=model(f,g.n);
        bool has_other=!initial_sep || solve(cube,-any)==10;
        if(has_other&&initial_sep)other_model=model(f,g.n);
        int kind=has_sep?(has_other?2:1):3;const char *names[]={"structural","separation-only","mixed","other-only"};++counts[kind];
        output<<",\"kind\":\""<<names[kind]<<'"';
        std::vector<size_t> candidates;
        if(has_sep){validate_model(g,a,b,cube,sep_model);for(size_t k=0;k<witnesses.size();++k)if(applies(witnesses[k],sep_model))candidates.push_back(k);
            if(candidates.empty())throw std::runtime_error("positive separator model");
            output<<",\"separation_witness\":"<<candidates[0]<<",\"separation_model\":";array(output,sep_model);}
        if(has_other){validate_model(g,a,b,cube,other_model);for(const auto& w:witnesses)if(applies(w,other_model))throw std::runtime_error("negative separator model");
            output<<",\"other_model\":";array(output,other_model);}
        if(kind==1){
            int common=-1;
            while(!candidates.empty()){
                size_t w=candidates.back();if(solve(cube,-witnesses[w].var)==20){common=w;++uniforms;break;}
                auto counter=model(f,g.n);validate_model(g,a,b,cube,counter);
                candidates.erase(std::remove_if(candidates.begin(),candidates.end(),[&](size_t k){return !applies(witnesses[k],counter);}),candidates.end());
            }
            output<<",\"uniform_witness\":"<<common;
        }
        output<<"}\n";
        if((i-base+1)%1000==0)std::cerr<<"CLASSIFIED "<<i-base+1<<'/'<<input.size()-base<<" queries="<<calls<<" seconds="<<elapsed(budget.start)<<'\n';
    }
    output.close();if(!output)throw std::runtime_error("write classification");
    std::cout<<"{\"regions\":"<<regions<<",\"separator_clauses\":"<<witnesses.size()<<",\"blocks\":"<<input.size()-base<<",\"structural\":"<<counts[0]<<",\"separation_only\":"<<counts[1]<<",\"mixed\":"<<counts[2]<<",\"other_only\":"<<counts[3]<<",\"uniform_witnesses\":"<<uniforms<<",\"SAT_queries\":"<<calls<<",\"seconds\":"<<elapsed(budget.start)<<"}\n";
    return 0;
}catch(const std::exception& error){std::cerr<<"classify-separators: "<<error.what()<<'\n';return 2;}}
