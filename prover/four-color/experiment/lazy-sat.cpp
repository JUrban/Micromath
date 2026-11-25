/* Untrusted lazy SAT/Kempe experiment; no Micromath axioms or kernel calls.
 * A learned semantic clause has one escape witness for EVERY compatible
 * noncrossing chord matching. SAT UNSAT is conditional on these obligations.
 * Chromogram interpretation: cfcolor.v/chromogram.v; see ../data/NOTICE.md. */
#include "cadical.hpp"
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <sys/resource.h>
using Clock=std::chrono::steady_clock;
static double seconds(Clock::time_point a){return std::chrono::duration<double>(Clock::now()-a).count();}
struct Deadline : CaDiCaL::Terminator {
    Clock::time_point start=Clock::now(); double budget=60;
    bool terminate() override {return seconds(start)>budget;}
};
using Pair=std::pair<int,int>;
using Matching=std::vector<Pair>;
static std::vector<Matching> matchings(int lo,int hi){
    if(lo==hi)return {Matching{}};
    std::vector<Matching> out;
    for(int j=lo+1;j<hi;j+=2)for(auto a:matchings(lo+1,j))for(auto b:matchings(j+1,hi)){
        Matching m={{lo,j}};m.insert(m.end(),a.begin(),a.end());m.insert(m.end(),b.begin(),b.end());out.push_back(m);
    }
    return out;
}
struct Experiment {
    int ring, pow3[15]={1};
    std::vector<int> index, code, variable, registered; std::vector<std::array<unsigned char,14>> colors;
    std::vector<unsigned char> base,contract,candidate,known_false;
    std::vector<std::array<int,3>> support;
    std::array<std::vector<Matching>,8> patterns;
    uint64_t queries=0,pattern_checks=0,lookups=0,cuts=0,literals=0,witnesses=0,cache_hits=0,rounds=0;
    double solve_time=0,oracle_time=0; int batch=256; bool dense=false,prefer_fixed=false;
    std::ofstream cnf,cert; uint64_t cnf_clauses=0;
    Deadline deadline;CaDiCaL::Solver sat;
    Experiment(int r):ring(r){
        for(int i=1;i<=r;i++)pow3[i]=3*pow3[i-1];
        index.assign(pow3[r],0);
        code.push_back(0);colors.push_back({});
        std::array<unsigned char,14> c={};
        std::function<void(int,int,int,int)> enumerate=[&](int at,int max,int parity,int value){
            if(at==ring){if(parity)return;int id=code.size();code.push_back(value);colors.push_back(c);
                std::array<int,3> perm={1,2,3};do{int v=0;for(int i=0;i<ring;i++)v+=(perm[c[i]-1]-1)*pow3[i];index[v]=id;}while(std::next_permutation(perm.begin(),perm.end()));return;}
            for(int x=1;x<=std::min(3,max+1);x++){c[at]=x;enumerate(at+1,std::max(max,x),parity^x,value+(x-1)*pow3[at]);}
        };enumerate(0,0,0,0);
        variable.resize(code.size());known_false.resize(code.size());base.resize(code.size());contract.resize(code.size());candidate.resize(code.size());support.resize(code.size(),{-1,-1,-1});
        for(int k=0;k<=ring/2;k++)patterns[k]=matchings(0,2*k);
        sat.set("quiet",1);sat.connect_terminator(&deadline);
    }
    void read(const char *path,std::vector<unsigned char>& set){
        std::ifstream in(path);if(!in)throw std::runtime_error("cannot open trace table: "+std::string(path));uint32_t raw;
        while(in>>raw){int v=0;for(int i=0;i<ring;i++){int x=(raw>>(2*i))&3;if(!x)throw std::runtime_error("zero trace digit");v+=(x-1)*pow3[i];}
            if((raw>>(2*ring)) || !index[v])throw std::runtime_error("invalid trace");
            set[index[v]]=1;}
        if(!in.eof())throw std::runtime_error("malformed trace table");
    }
    void clause(const std::vector<int>& xs){
        for(int x:xs){int s=std::abs(x);if(!variable[s]){variable[s]=sat.declare_one_more_variable();registered.push_back(s);sat.freeze(variable[s]);sat.phase(dense?variable[s]:-variable[s]);}sat.add(x<0?-variable[s]:variable[s]);if(cnf)cnf<<x<<' ';}sat.add(0);if(cnf)cnf<<"0\n";++cnf_clauses;
    }
    // Return an escape outside the candidate family, or zero if all switches
    // of this matching remain inside. Gray order changes one chord at a time.
    int escape(int s,int fixed,const std::vector<int>& active,const Matching& m){
        ++pattern_checks;int delta[7],v=code[s];
        for(size_t j=0;j<m.size();j++){int a=active[m[j].first],b=active[m[j].second];
            delta[j]=(((colors[s][a]^fixed)-1)-(colors[s][a]-1))*pow3[a]
                    +(((colors[s][b]^fixed)-1)-(colors[s][b]-1))*pow3[b];}
        unsigned old=0;int first=0;
        for(unsigned i=1;i<(1u<<m.size());i++){
            unsigned gray=i^(i>>1),bit=__builtin_ctz(gray^old);v+=(gray&(1u<<bit))?delta[bit]:-delta[bit];old=gray;
            ++lookups;int t=index[v];if(!t)throw std::runtime_error("switch left valid trace space");
            if(!candidate[t]){if(!prefer_fixed || known_false[t])return t;if(!first)first=t;}
        }return first;
    }
    // A failed support search returns a clause, with a target for each matching.
    bool cut(int s,int fixed,std::vector<int>& targets){
        ++queries;std::vector<int> active;for(int i=0;i<ring;i++)if(colors[s][i]!=fixed)active.push_back(i);
        if(active.size()%2)throw std::runtime_error("unbalanced active positions");
        const auto& ms=patterns[active.size()/2];int cached=support[s][fixed-1];
        if(cached>=0 && !escape(s,fixed,active,ms[cached])){++cache_hits;return false;}
        targets.clear();
        for(size_t j=0;j<ms.size();j++){
            int t=escape(s,fixed,active,ms[j]);if(!t){support[s][fixed-1]=j;return false;}targets.push_back(t);
        }return true;
    }
    void setup(){
        sat.set("lucky",0);sat.set("walk",0);sat.set("forcephase",1);
        for(size_t i=1;i<code.size();i++)if(base[i])clause({-int(i)});
        std::vector<int> cs;for(size_t i=1;i<code.size();i++)if(contract[i])cs.push_back(i);clause(cs);
    }
    const char *run(){
        setup();
        while(!deadline.terminate()){
            auto begin=Clock::now();int result=sat.solve();solve_time+=seconds(begin);++rounds;
            if(result==20)return "UNSAT";
            if(result!=10)return "UNKNOWN";
            std::vector<int> selected;
            std::fill(candidate.begin(),candidate.end(),dense);
            for(int s:registered){candidate[s]=sat.val(variable[s])>0;known_false[s]=sat.fixed(variable[s])<0;}
            for(size_t s=1;s<code.size();s++)if(candidate[s])selected.push_back(s);
            // Snapshot before adding any clauses: model queries are no longer
            // valid after the first addition. Prefer contraction obligations.
            std::stable_sort(selected.begin(),selected.end(),[&](int a,int b){return contract[a]>contract[b];});
            begin=Clock::now();int added=0;bool interrupted=false;
            for(int s:selected){
                if(deadline.terminate()){interrupted=true;break;}
                std::vector<int> targets;
                for(int fixed=1;fixed<=3;fixed++)if(cut(s,fixed,targets)){
                    if(cert){cert<<s<<' '<<fixed;for(int t:targets)cert<<' '<<t;cert<<"\n";}
                    witnesses+=targets.size();std::sort(targets.begin(),targets.end());targets.erase(std::unique(targets.begin(),targets.end()),targets.end());
                    std::vector<int> cl={-s};cl.insert(cl.end(),targets.begin(),targets.end());clause(cl);++cuts;literals+=cl.size();++added;break;
                }
                if(added==batch)break;
            }
            oracle_time+=seconds(begin);
            if(rounds%100==0)std::cerr<<"round "<<rounds<<" model "<<selected.size()<<" cuts "<<cuts<<" lookups "<<lookups<<" seconds "<<seconds(deadline.start)<<'\n';
            if(interrupted)return "UNKNOWN";
            if(!added)return "SAT"; // Checked closed family, not a realizable exterior.
        }return "UNKNOWN";
    }
    void check(const char *path){
        std::ifstream in(path);if(!in)throw std::runtime_error("cannot open witnesses");std::string line;
        setup();
        while(std::getline(in,line)){
            std::istringstream row(line);int s,fixed;if(!(row>>s>>fixed)||s<1||s>=int(code.size())||fixed<1||fixed>3)throw std::runtime_error("bad witness header");
            std::vector<int> active;for(int i=0;i<ring;i++)if(colors[s][i]!=fixed)active.push_back(i);
            std::vector<int> targets;
            for(const auto& m:patterns[active.size()/2]){
                int t;if(!(row>>t)||t<1||t>=int(code.size()))throw std::runtime_error("missing/invalid witness target");
                bool reachable=false;std::array<int,3> perm={1,2,3};
                do {
                    uint32_t diff=0;for(int i=0;i<ring;i++)diff|=uint32_t(colors[s][i]^perm[colors[t][i]-1])<<(2*i);
                    bool ok=true;
                    for(auto [i,j]:m){uint32_t mask=(uint32_t(fixed)<<(2*active[i]))|(uint32_t(fixed)<<(2*active[j]));
                        uint32_t part=diff&mask;if(part && part!=mask){ok=false;break;}diff&=~mask;}
                    if(ok && !diff){reachable=true;break;}
                }while(std::next_permutation(perm.begin(),perm.end()));
                if(!reachable)throw std::runtime_error("unreachable witness target");
                targets.push_back(t);++witnesses;
            }
            std::sort(targets.begin(),targets.end());targets.erase(std::unique(targets.begin(),targets.end()),targets.end());
            targets.insert(targets.begin(),-s);clause(targets);
            std::string extra;if(row>>extra)throw std::runtime_error("extra witnesses");++cuts;
        }if(!in.eof())throw std::runtime_error("witness read error");
    }
};
int main(int argc,char **argv){try{
    if(argc<4){std::cerr<<"Usage: lazy-sat RING INITIAL CONTRACT [--dense] [--prefer-fixed] [--seconds N] [--batch N] [--cnf BODY] [--witness FILE] [--check FILE]\nTrace tables come from bulk --initial --dump. Untrusted finite model, no kernel proof.\n";return 2;}
    int ring=std::stoi(argv[1]);if(ring<3||ring>14)throw std::runtime_error("ring must be 3..14");Experiment e(ring);e.read(argv[2],e.base);e.read(argv[3],e.contract);const char *check=nullptr;
    for(int i=4;i<argc;i++){
        std::string a=argv[i];if(a=="--dense")e.dense=true;
        else if(a=="--prefer-fixed")e.prefer_fixed=true;
        else if(i+1<argc && a=="--seconds")e.deadline.budget=std::stod(argv[++i]);
        else if(i+1<argc && a=="--batch")e.batch=std::stoi(argv[++i]);
        else if(i+1<argc && a=="--cnf"){e.cnf.open(argv[++i]);if(!e.cnf)throw std::runtime_error("cannot open CNF body");}
        else if(i+1<argc && a=="--witness"){e.cert.open(argv[++i]);if(!e.cert)throw std::runtime_error("cannot open witnesses");}
        else if(i+1<argc && a=="--check")check=argv[++i];else throw std::runtime_error("unknown option");
    }
    if(e.batch<1||e.deadline.budget<=0)throw std::runtime_error("nonpositive limit");
    const char *result;if(check){e.check(check);result="WITNESSES_CHECKED";}else result=e.run();
    if(e.cnf.is_open()){e.cnf.close();if(!e.cnf)throw std::runtime_error("CNF write failed");}
    if(e.cert.is_open()){e.cert.close();if(!e.cert)throw std::runtime_error("witness write failed");}
    struct rusage usage;getrusage(RUSAGE_SELF,&usage);
    std::cout<<"{\"result\":\""<<result<<"\",\"states\":"<<e.code.size()-1<<",\"rounds\":"<<e.rounds
             <<",\"cuts\":"<<e.cuts<<",\"cut_literals\":"<<e.literals<<",\"witnesses\":"<<e.witnesses<<",\"clauses\":"<<e.cnf_clauses
             <<",\"queries\":"<<e.queries<<",\"patterns_checked\":"<<e.pattern_checks<<",\"switch_lookups\":"<<e.lookups
             <<",\"support_cache_hits\":"<<e.cache_hits<<",\"solver_seconds\":"<<e.solve_time<<",\"oracle_seconds\":"<<e.oracle_time
             <<",\"seconds\":"<<seconds(e.deadline.start)<<",\"conflicts\":"<<e.sat.get_statistic_value("conflicts")<<",\"decisions\":"<<e.sat.get_statistic_value("decisions")<<",\"peak_rss_kib\":"<<usage.ru_maxrss<<"}\n";
    return 0;
}catch(const std::exception& e){std::cerr<<"lazy-sat: "<<e.what()<<'\n';return 2;}}
