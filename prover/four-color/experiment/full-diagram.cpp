/* Full symbolic contraction obstruction. Untrusted theory solver: boundary
 * colors stay SAT variables, and learned repair families are reused as switch
 * targets. No precomputed boundary-state list or bulk recurrence is input.
 * See FullDiagram.md for the certificate interface and soundness boundary. */
#include "color-sat.h"
#include "component-theory.h"
#include <cstdint>
#include <memory>
#include <set>
#include <map>
#include <unordered_map>
using Bits=std::vector<std::array<int,2>>;
using Indicators=std::vector<std::array<int,4>>;
using Box=std::vector<int>;
static Bits new_bits(Formula& f,int n){Bits b(n);for(auto& a:b)for(int& x:a){x=f.var();f.sat.freeze(x);}return b;}
static void freeze(Formula& f,const Indicators& e){for(auto a:e)for(int x:a)f.sat.freeze(x);}
static void neq(Formula& f,const std::array<int,2>& a,const std::array<int,2>& b){for(int c=0;c<4;c++){Clause cl;for(int k=0;k<2;k++){int s=(c>>k&1)?-1:1;cl.push_back(s*a[k]);cl.push_back(s*b[k]);}f.add(cl);}}
static void ring_constraints(Formula& f,const Bits& b,bool anchor=true){for(size_t i=0;i<b.size();i++)neq(f,b[i],b[(i+1)%b.size()]);if(anchor)for(int x:b[0])f.add({-x});}
static void symmetry(Formula& f,const Indicators& e){for(size_t i=0;i<e.size();i++)for(int c=1;c<4;c++){Clause cl={-e[i][c]};for(size_t j=0;j<i;j++)cl.push_back(e[j][c-1]);f.add(cl);}}
static Clause assumptions(const Bits& b,const Box& w){Clause a;for(size_t i=0;i<b.size();i++)for(int k=0;k<2;k++)a.push_back((w[i]>>k&1)?b[i][k]:-b[i][k]);return a;}
static Clause outside(const Indicators& e,const Box& box){Clause cl;for(size_t i=0;i<box.size();i++)for(int c=0;c<4;c++)if(!(box[i]>>c&1))cl.push_back(e[i][c]);return cl;}
static void vector_out(std::ostream& o,const Box& a){for(int x:a)o<<' '<<x;}
// Reduced four-way decision DAG for the union of certified color boxes.
// Constructed by symbolic union, never by enumerating boundary assignments.
struct Domains {
    struct Node {int level;std::array<int,4> child;};
    int r,root=0;double seconds=0;size_t gc_limit=100000;std::vector<Node> nodes;std::map<std::array<int,5>,int> unique;
    std::vector<std::array<std::vector<uint64_t>,4>> witness_index;
    std::unordered_map<unsigned,int> witness_cache;
    size_t family_count=0;long witness_queries=0,witness_hits=0;double witness_seconds=0;
    explicit Domains(int r_):r(r_),witness_index(r_){nodes.push_back({r,{0,0,0,0}});nodes.push_back({r,{1,1,1,1}});}
    // Find the earliest supporting family, as the previous linear scan did.
    // Intersect color-membership bitsets in 64-family blocks. Positive cached
    // answers remain valid because families are append-only.
    int witness(const Box& word){
        auto start=Clock::now();++witness_queries;unsigned code=0;
        for(int c:word)code=(code<<2)|unsigned(c);
        auto found=witness_cache.find(code);
        if(found!=witness_cache.end()){++witness_hits;witness_seconds+=elapsed(start);return found->second;}
        for(size_t block=0;block<(family_count+63)/64;block++){
            uint64_t mask=~uint64_t(0);
            for(int i=0;i<r&&mask;i++)mask&=witness_index[i][word[i]][block];
            if(!mask)continue;
            int id=int(64*block+__builtin_ctzll(mask));
            if(witness_cache.size()>=65536)witness_cache.clear();
            witness_cache.emplace(code,id);witness_seconds+=elapsed(start);return id;
        }
        witness_seconds+=elapsed(start);return -1;
    }
    int make(int level,std::array<int,4> c){if(c[0]==c[1]&&c[0]==c[2]&&c[0]==c[3])return c[0];
        std::array<int,5> key={level,c[0],c[1],c[2],c[3]};auto it=unique.find(key);if(it!=unique.end())return it->second;
        int id=nodes.size();nodes.push_back({level,c});unique.emplace(key,id);return id;
    }
    void compact(){
        auto old=std::move(nodes);nodes={{r,{0,0,0,0}},{r,{1,1,1,1}}};unique.clear();
        std::unordered_map<int,int> remap;
        auto go=[&](auto&& go,int n)->int{if(n<2)return n;auto it=remap.find(n);if(it!=remap.end())return it->second;
            auto v=old[n];for(int& c:v.child)c=go(go,c);int id=make(v.level,v.child);remap.emplace(n,id);return id;};root=go(go,root);gc_limit=std::max(size_t(100000),2*nodes.size());
    }
    void add(const Box& box){auto started=Clock::now();
        size_t block=family_count/64;uint64_t bit=uint64_t(1)<<(family_count%64);
        for(int i=0;i<r;i++)for(int c=0;c<4;c++){
            auto& words=witness_index[i][c];if(block==words.size())words.push_back(0);
            if(box[i]>>c&1)words[block]|=bit;
        }
        ++family_count;
        if(nodes.size()>gc_limit)compact();
        std::unordered_map<long long,int> cache;
        auto go=[&](auto&& go,int node,int level)->int{
            if(node==1||level==r)return 1;
            long long key=(long long)node*(r+1)+level;auto it=cache.find(key);if(it!=cache.end())return it->second;
            auto old=nodes[node];std::array<int,4> c;
            for(int k=0;k<4;k++){int child=old.level==level?old.child[k]:node;c[k]=(box[level]>>k&1)?go(go,child,level+1):child;}
            int result=make(level,c);cache.emplace(key,result);return result;
        };root=go(go,root,0);seconds+=elapsed(started);
    }
};
struct Chord {int a,b,var,guard;};
// A reusable fixed-active-set matching problem. Query-specific cuts are
// guarded, then disabled; periodically rebuild to release obsolete variables.
struct LocalMatching {
    Formula f;std::vector<Chord> chords;int pass=0,uses=0;
    LocalMatching(const std::vector<int>& active,Budget& budget){
        f.sat.connect_terminator(&budget);
        for(size_t i=0;i<active.size();i++)for(size_t j=i+1;j<active.size();j+=2){
            int v=f.var();f.sat.freeze(v);chords.push_back({active[i],active[j],v,0});
        }
        for(int vertex:active){Clause incident;for(auto e:chords)if(e.a==vertex||e.b==vertex)incident.push_back(e.var);
            f.add(incident);for(size_t i=0;i<incident.size();i++)for(size_t j=i+1;j<incident.size();j++)f.add({-incident[i],-incident[j]});}
        for(size_t i=0;i<chords.size();i++)for(size_t j=i+1;j<chords.size();j++){
            auto e=chords[i],h=chords[j];if((e.a<h.a&&h.a<e.b&&e.b<h.b)||(h.a<e.a&&e.a<h.b&&h.b<e.b))f.add({-e.var,-h.var});
        }
    }
    void start(){if(pass)f.add({-pass});pass=f.var();f.sat.freeze(pass);++uses;}
};
struct Query {
    Formula outer;Bits source;Indicators eq;std::vector<int> inactive;
    std::vector<Chord> chords;Domains& domains;Budget& budget;int fixed,r;bool minimize_nodes;
    std::map<unsigned,std::unique_ptr<LocalMatching>> matching_pool;
    long matching_builds=0,exported_switches=0,family_queries=0;double family_seconds=0;
    struct Repair {int family;unsigned mask;int guard;};
    struct Components {std::vector<unsigned> edge,prefix;};
    std::unordered_map<unsigned long long,Components> component_cache;
    std::unordered_map<unsigned,std::vector<Chord>> blocked_components;
    long blocked_hits=0,blocked_released=0;
    long component_hits=0,component_builds=0;
    long tries=0,switches=0,core_queries=0;double sat_seconds=0,core_seconds=0,theory_seconds=0;std::ofstream log;
    Query(int r_,int fixed_,Budget& budget,const std::string& prefix,Domains& d,bool minimize):domains(d),budget(budget),fixed(fixed_),r(r_),minimize_nodes(minimize){
        outer.sat.connect_terminator(&budget);
        source=new_bits(outer,r);eq=color_indicators(outer,source);freeze(outer,eq);ring_constraints(outer,source);
        inactive.resize(r);
        for(int i=0;i<r;i++){
            int a=r-1-i,b=(r-2-i+r)%r;std::array<int,2> diff;
            for(int k=0;k<2;k++){diff[k]=outer.var();outer.parity({diff[k],source[a][k],source[b][k]},0);}
            inactive[i]=outer.var();outer.sat.freeze(inactive[i]);Clause back={inactive[i]};
            for(int k=0;k<2;k++){int lit=(fixed>>k&1)?diff[k]:-diff[k];outer.add({-inactive[i],lit});back.push_back(-lit);}outer.add(back);
        }
        for(int a=0;a<r;a++)for(int b=a+1;b<r;b++){
            Chord e={a,b,outer.var(),0};outer.sat.freeze(e.var);chords.push_back(e);
            outer.add({-e.var,-inactive[a]});outer.add({-e.var,-inactive[b]});
        }
        for(int a=0;a<r;a++){Clause cl={inactive[a]};for(auto e:chords)if(e.a==a||e.b==a)cl.push_back(e.var);outer.add(cl);
            for(size_t i=1;i<cl.size();i++)for(size_t j=i+1;j<cl.size();j++)outer.add({-cl[i],-cl[j]});}
        for(size_t i=0;i<chords.size();i++)for(size_t j=i+1;j<chords.size();j++){auto e=chords[i],f=chords[j];if((e.a<f.a&&f.a<e.b&&e.b<f.b)||(f.a<e.a&&e.a<f.b&&f.b<e.b))outer.add({-e.var,-f.var});}
        outer.dump(prefix+".base.cnf");log.open(prefix+".events");if(!log)throw std::runtime_error("cannot write query log");log<<"scoped\n";
    }
    void add(const Box& box){log<<"known";vector_out(log,box);log<<'\n';}
    // Restrict the target-family DAG by the linear equations induced by a
    // matching. Seven chord bits suffice at ring 14. This searches the shared
    // diagram, not the 2^7 switches or the complete boundary color space.
    bool find_switch(const Box& word,const std::vector<Chord>& chosen,unsigned& mask){
        unsigned long long key=0;for(size_t i=0;i<chosen.size();i++)key|=(unsigned long long)(16*chosen[i].a+chosen[i].b+1)<<(8*i);
        auto found=component_cache.find(key);
        if(found==component_cache.end()){
            if(component_cache.size()>=8192)component_cache.clear();
            Components c;c.edge.resize(r);c.prefix.resize(r);
            for(size_t i=0;i<chosen.size();i++)c.edge[chosen[i].a]=c.edge[chosen[i].b]=1u<<i;
            for(int i=1;i<r;i++)c.prefix[i]=c.prefix[i-1]^c.edge[r-1-i];
            found=component_cache.emplace(key,std::move(c)).first;++component_builds;
        }else ++component_hits;
        const auto& prefix=found->second.prefix;
        using Basis=std::array<unsigned,7>;Basis answer{};
        auto insert=[](Basis& basis,unsigned lhs,bool rhs){unsigned row=lhs|(unsigned(rhs)<<7);
            for(int i=6;i>=0;i--)if(row>>i&1){if(basis[i])row^=basis[i];else{basis[i]=row;return true;}}
            return !(row>>7&1);
        };
        auto visit=[&](auto&& visit,int node,Basis basis)->bool{
            if(node==0)return false;
            if(node==1){answer=basis;return true;}
            auto n=domains.nodes[node];for(int b=0;b<2;b++){Basis next=basis;if(insert(next,prefix[n.level],b)&&visit(visit,n.child[word[n.level]^(b?fixed:0)],next))return true;}return false;
        };
        if(!visit(visit,domains.root,Basis{}))return false;
        unsigned values=0;for(int i=0;i<7;i++)if(answer[i]){bool rhs=(answer[i]>>7&1)^(__builtin_parity(answer[i]&values));if(rhs)values|=1u<<i;}
        mask=0;for(size_t i=0;i<chosen.size();i++)if(values>>i&1)mask|=(1u<<chosen[i].a)|(1u<<chosen[i].b);
        return true;
    }
    Clause pullback(const Repair& repair,const std::vector<Box>& families)const{
        Box pulled(r);int offset=0;
        for(int i=0;i<r;i++){
            if(i)offset^=(repair.mask>>(r-1-i)&1)?fixed:0;
            for(int c=0;c<4;c++)if(families[repair.family][i]>>(c^offset)&1)pulled[i]|=1<<c;
        }
        Clause block=outside(eq,pulled);for(int i=0;i<r;i++)if(repair.mask>>i&1)block.push_back(inactive[i]);
        for(auto e:chords)if(((repair.mask>>e.a)^(repair.mask>>e.b))&1)block.push_back(e.var);
        return block;
    }
    // Only successful fixed-color checks enter this more general formula.
    int generalize(const Box& word,const std::vector<Box>& families,const std::vector<Repair>& repairs,Box& learned){
        auto begin=Clock::now();Formula verify;verify.variables=outer.variables;verify.sat.connect_terminator(&budget);
        for(const auto& cl:outer.clauses)verify.add(cl);
        for(auto b:source)for(int bit:b)verify.sat.freeze(bit);
        for(auto witness:repairs)verify.add(pullback(witness,families));
        auto input=assumptions(source,word);for(int lit:input)verify.sat.assume(lit);
        ++family_queries;int result=verify.sat.solve();family_seconds+=elapsed(begin);
        if(!result)return -1;
        if(result!=20)throw std::runtime_error("fixed matching coverage failed symbolic validation");
        Clause core;for(int lit:input)if(verify.sat.failed(lit))core.push_back(lit);
        auto core_start=Clock::now();
        if(minimize_nodes)for(int vertex=0;vertex<r;vertex++){
            Clause trial;for(int lit:core)if(std::abs(lit)!=source[vertex][0]&&std::abs(lit)!=source[vertex][1])trial.push_back(lit);
            if(trial.size()==core.size())continue;
            for(int lit:trial)verify.sat.assume(lit);
            verify.sat.limit("conflicts",64);++core_queries;
            if(verify.sat.solve()==20)core=std::move(trial);
        }
        core_seconds+=elapsed(core_start);learned.assign(r,15);learned[0]=1;
        for(int i=0;i<r;i++)for(int k=0;k<2;k++)if(std::find(core.begin(),core.end(),input[2*i+k])!=core.end())
            for(int c=0;c<4;c++)if((c>>k&1)!=(word[i]>>k&1))learned[i]&=~(1<<c);
        log<<"begin\n";
        for(auto repair:repairs)log<<"switch "<<repair.family<<' '<<repair.mask<<'\n';
        exported_switches+=repairs.size();log<<"family "<<families.size();vector_out(log,learned);log<<"\nend\n";
        return 1;
    }
    // 1: a proved repair family; 0: a matching still blocks this source;
    // -1: resource limit. Fixed-color clauses never enter another query.
    int check(const Box& word,const std::vector<Box>& families,Box& learned){
        unsigned code=0;for(int c:word)code=(code<<2)|unsigned(c);
        auto blocked=blocked_components.find(code);
        if(blocked!=blocked_components.end()){
            auto start=Clock::now();unsigned mask=0;bool repaired=find_switch(word,blocked->second,mask);theory_seconds+=elapsed(start);
            if(!repaired){++blocked_hits;return 0;}
            ++blocked_released;blocked_components.erase(blocked);
        }
        unsigned key=0;std::vector<int> active;
        for(int i=0;i<r;i++)if((word[r-1-i]^word[(r-2-i+r)%r])!=fixed){active.push_back(i);key|=1u<<i;}
        if(active.size()%2)throw std::runtime_error("odd active trace");
        auto at=matching_pool.find(key);
        if(at==matching_pool.end()){
            if(matching_pool.size()>=128)matching_pool.clear();
            at=matching_pool.emplace(key,std::make_unique<LocalMatching>(active,budget)).first;++matching_builds;
        }else if(at->second->uses>=32){at->second=std::make_unique<LocalMatching>(active,budget);++matching_builds;}
        auto& match=*at->second;match.start();std::vector<Repair> repairs;
        for(;;){
            match.f.sat.assume(match.pass);for(auto repair:repairs)match.f.sat.assume(repair.guard);
            auto start=Clock::now();++tries;int result=match.f.sat.solve();sat_seconds+=elapsed(start);
            if(!result)return -1;
            if(result==20){
                std::vector<Repair> needed;for(auto repair:repairs)if(match.f.sat.failed(repair.guard))needed.push_back(repair);
                return generalize(word,families,needed,learned);
            }
            std::vector<Chord> selected;for(auto e:match.chords)if(match.f.sat.val(e.var)>0)selected.push_back(e);
            auto theory_start=Clock::now();unsigned mask=0;
            if(!find_switch(word,selected,mask)){
                theory_seconds+=elapsed(theory_start);if(blocked_components.size()>=32768)blocked_components.clear();blocked_components[code]=selected;return 0;
            }
            Box target=word;int offset=0;for(int i=1;i<r;i++){offset^=(mask>>(r-1-i)&1)?fixed:0;target[i]^=offset;}
            int family=domains.witness(target);if(family<0)throw std::runtime_error("switch target missing its witness family");
            theory_seconds+=elapsed(theory_start);
            int guard=match.f.var();match.f.sat.freeze(guard);
            Clause cut={-match.pass,-guard};for(auto e:match.chords)if(((mask>>e.a)^(mask>>e.b))&1)cut.push_back(e.var);
            match.f.add(cut);repairs.push_back({family,mask,guard});++switches;
        }
    }

};
struct CandidateStats {long solves=0,known_models=0;double seconds=0;};
// Only the coloring enumeration solvers use this profile. Matching queries
// and the independent proof-producing replay retain their own settings.
static std::string enumeration_profile="tuned";
static void configure_enumeration(CaDiCaL::Solver& sat){
    if(enumeration_profile=="default")return;
    if(!sat.set("ilb",2))throw std::runtime_error("CaDiCaL lacks ilb");
    if(enumeration_profile=="ilb")return;
    for(const char* option:{"sweep","congruence","backbone","condition","elim","vivify","probe","subsume","transred","walk"})
        if(!sat.set(option,0))throw std::runtime_error(std::string("CaDiCaL lacks ")+option);
}
struct Candidate {
    Formula f;Bits bits;Indicators eq,all_eq;bool contracted;int pass=0;std::unique_ptr<ComponentTheory> components;
    Domains* known_domains=nullptr;const std::vector<Box>* known=nullptr;CandidateStats* stats=nullptr;
    std::set<std::pair<int,int>> seen_families;
    std::vector<std::pair<int,int>> used_families;
    Candidate(const Graph& g,Budget& budget,bool contracted_,int ca,int cb,SeparationStore* separations=nullptr,bool lazy=false):contracted(contracted_){
        configure_enumeration(f.sat);
        f.sat.connect_terminator(&budget);
        if(contracted){
            all_eq.resize(g.n);
            for(auto& row:all_eq){Clause at_least;
                for(int& v:row){v=f.var();at_least.push_back(v);}f.add(at_least);
                for(int c=0;c<4;c++)for(int d=c+1;d<4;d++)f.add({-row[c],-row[d]});}
            for(auto [a,b]:g.edges)for(int c=0;c<4;c++){
                if((a==ca&&b==cb)||(a==cb&&b==ca)){
                    f.add({-all_eq[a][c],all_eq[b][c]});f.add({all_eq[a][c],-all_eq[b][c]});
                }else f.add({-all_eq[a][c],-all_eq[b][c]});
            }
            for(int v:g.ring)eq.push_back(all_eq[v]);
            std::vector<int> order={ca,cb};for(int v:g.ring)if(v!=ca&&v!=cb)order.push_back(v);
            for(int v=0;v<g.n;v++)if(std::find(order.begin(),order.end(),v)==order.end())order.push_back(v);
            for(size_t i=0;i<order.size();i++)for(int c=1;c<4;c++){
                Clause cl={-all_eq[order[i]][c]};for(size_t j=0;j<i;j++)cl.push_back(all_eq[order[j]][c-1]);f.add(cl);
            }
        }else{bits=new_bits(f,g.r);ring_constraints(f,bits);eq=color_indicators(f,bits);}
        freeze(f,eq);
        if(!contracted)symmetry(f,eq);
        if(contracted&&separations)components=std::make_unique<ComponentTheory>(f,*separations,all_eq,lazy);
    }
    Box word(){Box out;for(auto row:eq){int c=0;while(c<4&&f.sat.val(row[c])<=0)++c;
        if(c==4)throw std::runtime_error("missing candidate color");
        out.push_back(c);}return out;}
    void begin_pass(){if(pass)f.add({-pass});pass=f.var();f.sat.freeze(pass);}
    void attach(Domains& d,const std::vector<Box>& families,CandidateStats& statistics){known_domains=&d;known=&families;stats=&statistics;}
    int solve(){
        if(components)components->sync();
        for(;;){
            if(pass)f.sat.assume(pass);
            auto start=Clock::now();int result=f.sat.solve();stats->seconds+=elapsed(start);++stats->solves;
            if(result!=10)return result;
            Box word=this->word();int shift=word[0];
            for(int& c:word)c^=shift;
            int node=known_domains->root;
            while(node>1){const auto& p=known_domains->nodes[node];node=p.child[word[p.level]];}
            if(!node)return 10;
            int id=known_domains->witness(word);
            if(id<0)throw std::runtime_error("candidate has no family witness");
            if(!seen_families.insert({id,shift}).second)throw std::runtime_error("SAT model violates a previously added family clause");
            used_families.push_back({id,shift});++stats->known_models;
            Box translated(word.size());for(size_t i=0;i<word.size();i++)for(int c=0;c<4;c++)if((*known)[id][i]>>c&1)translated[i]|=1<<(c^shift);
            f.add(outside(eq,translated));
        }
    }
    void add(const Box& b,bool temporary=false){
        for(int shift=0;shift<(contracted?4:1);shift++){
            Box translated(b.size());for(size_t i=0;i<b.size();i++)for(int c=0;c<4;c++)if(b[i]>>c&1)translated[i]|=1<<(c^shift);
            Clause clause=outside(eq,translated);if(temporary&&pass)clause.insert(clause.begin(),-pass);f.add(clause);
        }
    }
};
int main(int argc,char** argv){try{
    if(argc<6){std::cerr<<"Usage: full-diagram GRAPH SEED_CUBES CONTRACT_A CONTRACT_B PREFIX [--seconds N] [--resume PREFIX] [--separation eager|lazy|off] [--no-minimize-nodes] [--retry-repairs N] [--enumeration default|ilb|tuned]\n";return 2;}
    Graph g(argv[1]);int ca=std::stoi(argv[3]),cb=std::stoi(argv[4]);std::string prefix=argv[5];Budget budget;budget.seconds=120;std::string separation_mode="eager";bool minimize=true;int retry_every=0;
    std::string resume;bool goal_search=true;
    for(int i=6;i<argc;i++){if(std::string(argv[i])=="--seconds"&&i+1<argc)budget.seconds=std::stod(argv[++i]);else if(std::string(argv[i])=="--separation"&&i+1<argc)separation_mode=argv[++i];else if(std::string(argv[i])=="--retry-repairs"&&i+1<argc)retry_every=std::stoi(argv[++i]);else if(std::string(argv[i])=="--enumeration"&&i+1<argc)enumeration_profile=argv[++i];else if(std::string(argv[i])=="--enumerate-families")goal_search=false;else if(std::string(argv[i])=="--resume"&&i+1<argc)resume=argv[++i];else if(std::string(argv[i])=="--no-minimize-nodes")minimize=false;else throw std::runtime_error("bad option");}
    if(enumeration_profile!="default"&&enumeration_profile!="ilb"&&enumeration_profile!="tuned")throw std::runtime_error("bad enumeration profile");
    if(retry_every<0)throw std::runtime_error("negative retry interval");
    if(separation_mode!="off"&&separation_mode!="lazy"&&separation_mode!="eager")throw std::runtime_error("bad separation mode");
    if(ca<0||cb<0||ca>=g.n||cb>=g.n||std::find(g.edges.begin(),g.edges.end(),std::make_pair(ca,cb))==g.edges.end())throw std::runtime_error("contract must be one graph edge");
    // This prototype's vertex cube representation assumes no boundary chords.
    for(auto [a,b]:g.edges){auto x=std::find(g.ring.begin(),g.ring.end(),a),y=std::find(g.ring.begin(),g.ring.end(),b);if(x!=g.ring.end()&&y!=g.ring.end()){int d=std::abs(int(x-y));if(d!=1&&d!=g.r-1)throw std::runtime_error("boundary chords unsupported");}}
    std::ofstream meta(prefix+".meta");meta<<"{\"lazy_families\":true,\"fixed_red\":false,\"onehot\":true,\"all_color_indicators\":true,\"contract\":["<<ca<<','<<cb<<"]}\n";meta.close();if(!meta)throw std::runtime_error("cannot write metadata");
    SeparationStore separations(g,ca,cb,prefix+".separations",minimize,false);
    auto store=separation_mode=="off"?nullptr:&separations;bool lazy=separation_mode=="lazy";
    Domains domains(g.r);Candidate main(g,budget,true,ca,cb,store,lazy);std::array<std::unique_ptr<Query>,3> queries;
    for(int i=0;i<3;i++)queries[i]=std::make_unique<Query>(g.r,i+1,budget,prefix+".q"+std::to_string(i+1),domains,minimize);
    std::vector<Box> families;CandidateStats candidate_stats;main.attach(domains,families,candidate_stats);std::set<Box> seen;std::ofstream log(prefix+".families");if(!log)throw std::runtime_error("cannot write families");
    int seeds=0,repairs=0,round=0,target_retries=0;long candidates=0,deferred=0;std::unique_ptr<Candidate> search,target_search;
    auto add=[&](const Box& b,int origin){
        std::array<int,4> p={0,1,2,3};do{Box transformed(g.r);for(int i=0;i<g.r;i++)for(int c=0;c<4;c++)if(b[i]>>c&1)transformed[i]|=1<<p[c];transformed[0]&=1;
            if(!transformed[0]||!seen.insert(transformed).second)continue;
            log<<families.size()<<' '<<origin;vector_out(log,transformed);log<<'\n';families.push_back(transformed);domains.add(transformed);for(auto& q:queries)q->add(transformed);
        }while(std::next_permutation(p.begin(),p.end()));
    };
    std::ifstream input(argv[2]);std::string magic;int version,n,r,sym;if(!(input>>magic>>version>>n>>r>>sym)||magic!="FC-CUBES"||version!=1||n!=g.n||r!=g.r)throw std::runtime_error("bad seed header");
    std::string token;while(input>>token){if(token!="cube")throw std::runtime_error("bad seed cube");for(int i=0,x;i<n-r;i++)if(!(input>>x))throw std::runtime_error("missing seed witness");input>>token;if(token!="|")throw std::runtime_error("bad seed separator");Box b(r);for(int& x:b)if(!(input>>x)||x<1||x>15)throw std::runtime_error("bad seed mask");add(b,-1);++seeds;}
    size_t seed_families=families.size(),resumed_families=0;std::string result="UNKNOWN";
    if(!resume.empty()){
        // Resume proof-bearing families, never a bare survivor table. The
        // auditor rechecks the entire old+new sequence of argument witnesses.
        std::ifstream old(resume+".families");if(!old)throw std::runtime_error("resume families unavailable");
        int id,origin;while(old>>id>>origin){Box box(g.r);for(int& v:box)if(!(old>>v)||v<1||v>15)throw std::runtime_error("resume family mask");
            if(id<int(seed_families)){if(id<0||families[id]!=box||origin!=-1)throw std::runtime_error("resume seed mismatch");continue;}
            if(id!=int(families.size())||origin<1||origin>3||!seen.insert(box).second)throw std::runtime_error("resume family order");
            log<<id<<' '<<origin;vector_out(log,box);log<<'\n';families.push_back(box);domains.add(box);++resumed_families;
        }
        for(auto& q:queries){
            std::ifstream events(resume+".q"+std::to_string(q->fixed)+".events");if(!events)throw std::runtime_error("resume argument log unavailable");
            q->log.close();q->log.open(prefix+".q"+std::to_string(q->fixed)+".events",std::ios::trunc);
            q->log<<events.rdbuf();if(!q->log)throw std::runtime_error("resume argument copy failed");
        }
    }
    // The full-graph SAT model is the consumer. Failed matching checks generate
    // only prerequisite goals for that coloring, rather than an independent
    // enumeration of arbitrary boundary states.
    auto contains=[&](const Box& word){int node=domains.root;while(node>1){auto p=domains.nodes[node];node=p.child[word[p.level]];}return node!=0;};
    auto canonical=[](Box word){std::array<int,4> rename={-1,-1,-1,-1};int next=0;
        for(int& c:word){if(rename[c]<0)rename[c]=next++;c=rename[c];}return word;};
    long main_models=0,goal_expansions=0;
    if(goal_search)while(!budget.terminate()){
        int status=main.solve();if(status==20){result="COMPLETE";break;}if(!status)break;
        Box root=canonical(main.word());++main_models;
        std::vector<Box> goals={root};std::set<Box> pending={root};bool closed=false,stalled=false;
        auto prove=[&](const Box& word){
            if(contains(word))return 1;
            ++candidates;
            for(auto& q:queries){Box box;int ok=q->check(word,families,box);
                if(ok<0)return -1;
                if(ok){add(box,q->fixed);++repairs;return 1;}}
            return 0;
        };
        while(!budget.terminate()&&!closed){
            ++round;size_t before=families.size();
            for(size_t i=0;i<goals.size()&&!budget.terminate();++i){
                Box word=goals[i];if(contains(word))continue;
                int ok=prove(word);if(ok<0)break;
                if(ok){int root_ok=prove(root);if(root_ok<0)break;if(root_ok){closed=true;break;}continue;}
                ++deferred;
                unsigned code=0;for(int c:word)code=(code<<2)|unsigned(c);
                for(auto& q:queries){
                    auto at=q->blocked_components.find(code);if(at==q->blocked_components.end())continue;
                    const auto chosen=at->second;
                    for(unsigned subset=1;subset<(1u<<chosen.size());++subset){
                        unsigned mask=0;for(size_t j=0;j<chosen.size();++j)if(subset>>j&1)mask|=(1u<<chosen[j].a)|(1u<<chosen[j].b);
                        Box target=word;int offset=0;
                        for(int j=1;j<g.r;++j){offset^=(mask>>(g.r-1-j)&1)?q->fixed:0;target[j]^=offset;}
                        target=canonical(std::move(target));
                        if(!contains(target)&&pending.insert(target).second){goals.push_back(std::move(target));++goal_expansions;}
                    }
                }
                if(candidates%1000==0)std::cerr<<"goal progress root "<<main_models<<" checked "<<candidates<<" pending "<<goals.size()<<" repairs "<<repairs<<" seconds "<<elapsed(budget.start)<<std::endl;
            }
            if(contains(root)){closed=true;break;}
            if(families.size()==before){stalled=true;break;}
        }
        if(!closed){result=stalled?"STALLED":"UNKNOWN";break;}
    }
    else
    while(!budget.terminate()){
        ++round;size_t before=families.size();search=std::make_unique<Candidate>(g,budget,false,ca,cb);target_search=std::make_unique<Candidate>(g,budget,true,ca,cb,store,lazy);search->attach(domains,families,candidate_stats);target_search->attach(domains,families,candidate_stats);
        long round_candidates=0,round_deferred=0;
        // Target-first search, then discover auxiliary repairs anywhere on the
        // boundary. Failed candidates are only skipped in this round, never
        // asserted good. They are retried after the known-good set grows.
        bool target=true;int retry_after=repairs;if(retry_every)target_search->begin_pass();
        while(!budget.terminate()){
            if(!target&&retry_every&&repairs-retry_after>=retry_every){target_search->begin_pass();target=true;retry_after=repairs;++target_retries;}
            Candidate& solver=target?*target_search:*search;int s=solver.solve();
            if(s==20){if(target){if(main.solve()==20){result="COMPLETE";break;}target=false;retry_after=repairs;continue;}else break;}if(!s)break;
            Box w=solver.word();int shift=w[0];for(int& c:w)c^=shift;++candidates;++round_candidates;
            if(candidates%1000==0)std::cerr<<"progress "<<candidates<<" repairs "<<repairs<<" families "<<families.size()<<" seconds "<<elapsed(budget.start)<<std::endl;
            bool good=false,unknown=false;
            for(auto& q:queries){Box b;int ok=q->check(w,families,b);if(ok<0){unknown=true;break;}if(ok){add(b,q->fixed);++repairs;good=true;break;}}
            if(unknown)break;
            if(!good){Box exact;for(int c:w)exact.push_back(1<<c);search->add(exact);if(target)target_search->add(exact,true);++deferred;++round_deferred;}
            else if(repairs%50==0&&main.solve()==20){result="COMPLETE";break;}
        }
        std::cerr<<"round "<<round<<" candidates "<<round_candidates<<" deferred "<<round_deferred<<" families "<<families.size()<<" repairs "<<repairs<<" seconds "<<elapsed(budget.start)<<'\n';
        if(result=="COMPLETE"||budget.terminate())break;
        if(families.size()==before){result="STALLED";break;}
    }
    std::ofstream used(prefix+".used-families");for(auto [family,shift]:main.used_families)used<<family<<' '<<shift<<'\n';used.close();if(!used)throw std::runtime_error("cannot write used families");
    if(main.components)main.components->sync();
    main.f.dump(prefix+".coverage.cnf");long attempts=0,switches=0,clauses=0,core_queries=0,exported_switches=0,matching_builds=0,family_queries=0,component_hits=0,component_builds=0,blocked_hits=0,blocked_released=0;double matching_seconds=0,core_seconds=0,theory_seconds=0,family_seconds=0;for(auto& q:queries){q->outer.dump(prefix+".q"+std::to_string(q->fixed)+".coverage.cnf");exported_switches+=q->exported_switches;matching_builds+=q->matching_builds;family_queries+=q->family_queries;family_seconds+=q->family_seconds;attempts+=q->tries;switches+=q->switches;core_queries+=q->core_queries;component_hits+=q->component_hits;component_builds+=q->component_builds;blocked_hits+=q->blocked_hits;blocked_released+=q->blocked_released;matching_seconds+=q->sat_seconds;core_seconds+=q->core_seconds;theory_seconds+=q->theory_seconds;clauses+=q->outer.clauses.size();}
    log.close();if(!log)throw std::runtime_error("family log failed");
    std::cout<<"{\"result\":\""<<result<<"\",\"seconds\":"<<elapsed(budget.start)<<",\"seed_cubes\":"<<seeds<<",\"seed_families\":"<<seed_families<<",\"goal_search\":"<<(goal_search?"true":"false")<<",\"main_models\":"<<main_models<<",\"goal_expansions\":"<<goal_expansions<<",\"resumed_families\":"<<resumed_families<<",\"families\":"<<families.size()<<",\"repair_derivations\":"<<repairs<<",\"rounds\":"<<round<<",\"boundary_candidates\":"<<candidates<<",\"deferred_candidates\":"<<deferred<<",\"matching_queries\":"<<attempts<<",\"switch_conflicts\":"<<switches<<",\"decision_nodes\":"<<domains.nodes.size()<<",\"domain_union_seconds\":"<<domains.seconds<<",\"matching_sat_seconds\":"<<matching_seconds<<",\"core_queries\":"<<core_queries<<",\"core_seconds\":"<<core_seconds<<",\"theory_switch_seconds\":"<<theory_seconds<<",\"component_cache_hits\":"<<component_hits<<",\"component_builds\":"<<component_builds<<",\"separation_mode\":\""<<separation_mode<<"\",\"separation_checks\":"<<separations.checks<<",\"separation_conflicts\":"<<separations.facts.size()<<",\"partial_separation_conflicts\":"<<separations.partial<<",\"separator_nodes_before\":"<<separations.before<<",\"separator_nodes_after\":"<<separations.after<<",\"separator_min_checks\":"<<separations.min_checks<<",\"separation_seconds\":"<<separations.seconds<<",\"blocked_component_hits\":"<<blocked_hits<<",\"blocked_component_released\":"<<blocked_released<<",\"target_retries\":"<<target_retries<<",\"retry_every\":"<<retry_every<<",\"exported_switch_conflicts\":"<<exported_switches<<",\"matching_builds\":"<<matching_builds<<",\"family_queries\":"<<family_queries<<",\"family_seconds\":"<<family_seconds<<",\"enumeration_profile\":\""<<enumeration_profile<<"\",\"candidate_solves\":"<<candidate_stats.solves<<",\"known_candidate_models\":"<<candidate_stats.known_models<<",\"candidate_sat_seconds\":"<<candidate_stats.seconds<<",\"main_family_clauses\":"<<main.used_families.size()<<",\"matching_clauses\":"<<clauses<<",\"main_variables\":"<<main.f.variables<<",\"main_clauses\":"<<main.f.clauses.size()<<"}\n";
}catch(const std::exception& e){std::cerr<<"full-diagram: "<<e.what()<<'\n';return 2;}return 0;}
