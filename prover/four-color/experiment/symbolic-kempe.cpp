/* Symbolic SAT experiment, no boundary-state or matching enumeration.
 * Inner SAT: two color bits per graph vertex and a switch bit per trace edge.
 * Outer SAT: noncrossing matching. A successful switch excludes ALL matchings
 * respecting that switch. Untrusted computation; no Micromath assumptions. */
#include "color-sat.h"
struct Chord{int a,b,outer,guard;};
// Split "some chord crosses S" into short negative clauses: on the smaller
// side, forbid every possible internal perfect matching. At ring <=14 the
// side has at most six vertices, hence at most five noncrossing matchings.
static std::vector<Clause> internal_matchings(const std::vector<int>& side,
                                             const std::vector<Chord>& chords){
    if(side.empty())return {Clause{}};
    std::vector<Clause> result;
    for(size_t j=1;j<side.size();j+=2){
        int variable=0;
        for(auto e:chords)if(e.a==side[0] && e.b==side[j])variable=e.outer;
        if(!variable)continue;
        std::vector<int> inside(side.begin()+1,side.begin()+j),outside(side.begin()+j+1,side.end());
        for(auto a:internal_matchings(inside,chords))for(auto b:internal_matchings(outside,chords)){
            Clause c={-variable};c.insert(c.end(),a.begin(),a.end());c.insert(c.end(),b.begin(),b.end());
            std::sort(c.begin(),c.end());result.push_back(c);
        }
    }return result;
}
static std::vector<Clause> subsumption(std::vector<Clause> clauses){
    std::sort(clauses.begin(),clauses.end(),[](const Clause& a,const Clause& b){return a.size()!=b.size()?a.size()<b.size():a<b;});
    std::vector<Clause> out;
    for(auto c:clauses){std::sort(c.begin(),c.end());bool redundant=false;
        for(const auto& a:out)if(std::includes(c.begin(),c.end(),a.begin(),a.end())){redundant=true;break;}
        if(!redundant)out.push_back(c);
    }return out;
}
// A cheap, proof-producing criterion for deleting a literal: T & original
// conflict & negation(candidate) closes by unit propagation. The replay tool
// independently reconstructs and checks the RUP derivation.
static bool rup(const std::vector<Clause>& formula,const Clause& goal,int variables){
    std::vector<int> values(variables+1);
    for(int lit:goal)values[std::abs(lit)]=lit>0?-1:1;
    bool changed=true;
    while(changed){changed=false;
        for(const auto& clause:formula){
            bool satisfied=false;int unset=0,last=0;
            for(int lit:clause){int value=values[std::abs(lit)];if(!value){++unset;last=lit;}else if(value==(lit>0?1:-1)){satisfied=true;break;}}
            if(satisfied)continue;
            if(!unset)return true;
            if(unset==1){values[std::abs(last)]=last>0?1:-1;changed=true;}
        }
    }return false;
}
int main(int argc,char **argv){try{
    if(argc<5){std::cerr<<"Usage: symbolic-kempe GRAPH BOUNDARY_COLOR_WORD FIXED_EDGE_COLOR OUTPUT_PREFIX [--seconds N] [--conflicts cut|trim|short|prime]\n";return 2;}
    Budget budget;std::string mode="prime";
    for(int i=5;i<argc;i++){
        std::string arg=argv[i];if(arg=="--seconds"&&i+1<argc)budget.seconds=std::stod(argv[++i]);
        else if(arg=="--conflicts"&&i+1<argc)mode=argv[++i];else throw std::runtime_error("bad options");
    }
    if(mode!="cut" && mode!="trim" && mode!="short" && mode!="prime")throw std::runtime_error("bad conflict mode");
    Graph graph(argv[1]);int n=graph.n,r=graph.r;const auto& ring=graph.ring;const auto& edges=graph.edges;
    std::string word=argv[2],prefix=argv[4];int fixed=std::stoi(argv[3]);if(int(word.size())!=r||fixed<1||fixed>3)throw std::runtime_error("bad coloring/fixed color");
    for(char c:word)if(c<'0'||c>'3')throw std::runtime_error("bad vertex color");
    std::vector<int> trace(r),active;
    for(int i=0;i<r;i++){trace[i]=(word[r-1-i]-'0')^(word[(r-2-i+r)%r]-'0');if(!trace[i])throw std::runtime_error("improper ring coloring");if(trace[i]!=fixed)active.push_back(i);}
    if(active.size()%2)throw std::runtime_error("odd active trace");
    Formula outer,inner;outer.sat.connect_terminator(&budget);inner.sat.connect_terminator(&budget);
    auto colors=graph_coloring(inner,graph);
    size_t graph_clauses=inner.clauses.size();
    std::vector<int> flip(r);for(int& x:flip)x=inner.var();
    for(int i=0;i<r;i++){
        if(trace[i]==fixed)inner.add({-flip[i]});
        for(int bit=0;bit<2;bit++){
            Clause args={colors[ring[r-1-i]][bit],colors[ring[(r-2-i+r)%r]][bit]};
            if((fixed>>bit)&1)args.push_back(flip[i]);
            inner.parity(args,(trace[i]>>bit)&1);
        }
    }
    // Fix irrelevant global color translation.
    for(int bit:colors[ring[r-1]])inner.add({-bit});
    std::vector<Chord> chords;
    for(size_t i=0;i<active.size();i++)for(size_t j=i+1;j<active.size();j++){
        // A noncrossing perfect chord must leave an even number inside it.
        if((j-i)%2==0)continue;
        Chord e={active[i],active[j],outer.var(),inner.var()};chords.push_back(e);outer.sat.freeze(e.outer);
        inner.add({-e.guard,-flip[e.a],flip[e.b]});inner.add({-e.guard,flip[e.a],-flip[e.b]});inner.sat.freeze(e.guard);
    }
    for(int v:active){Clause incident;for(auto e:chords)if(e.a==v||e.b==v)incident.push_back(e.outer);
        outer.add(incident);for(size_t i=0;i<incident.size();i++)for(size_t j=i+1;j<incident.size();j++)outer.add({-incident[i],-incident[j]});}
    for(size_t i=0;i<chords.size();i++)for(size_t j=i+1;j<chords.size();j++){
        auto e=chords[i],f=chords[j];if((e.a<f.a&&f.a<e.b&&e.b<f.b)||(f.a<e.a&&e.a<f.b&&f.b<e.b))outer.add({-e.outer,-f.outer});}
    const size_t structural_clauses=outer.clauses.size();
    outer.dump(prefix+".matching.cnf");inner.dump(prefix+".switch.cnf");
    std::ofstream witness(prefix+".witness");if(!witness)throw std::runtime_error("cannot write witnesses");
    if(mode=="cut")witness<<"FC-SYMBOLIC 1 ";else witness<<"FC-SYMBOLIC 2 "<<mode<<' ';
    witness<<r<<' '<<n<<' '<<fixed<<' '<<word<<'\n';
    int attempts=0,covers=0,source_extends=-1,minimize_queries=0,block_count=0,block_literals=0,raw_literals=0,small_matchings=0;
    double outer_seconds=0,inner_seconds=0,minimize_seconds=0;
    for(int x:flip)inner.sat.assume(-x);
    int base=inner.sat.solve();if(base==10)source_extends=1;else if(base==20)source_extends=0;
    std::string result="UNKNOWN";
    if(base)while(!budget.terminate()){
        auto start=Clock::now();int o=outer.sat.solve();outer_seconds+=elapsed(start);
        if(o==20){result="COVERED";break;}if(o!=10)break;
        std::vector<Chord> selected;for(auto e:chords)if(outer.sat.val(e.outer)>0){selected.push_back(e);inner.sat.assume(e.guard);}
        ++attempts;start=Clock::now();int s=inner.sat.solve();inner_seconds+=elapsed(start);
        if(s==20){result="UNCOVERED";witness<<"uncovered";for(auto e:selected)witness<<' '<<e.a<<' '<<e.b;witness<<'\n';break;}
        if(s!=10)break;
        unsigned mask=0;for(int i=0;i<r;i++)if(inner.sat.val(flip[i])>0)mask|=1u<<i;
        std::vector<int> assignment(n);for(int i=0;i<n;i++)for(int bit=0;bit<2;bit++)if(inner.sat.val(colors[i][bit])>0)assignment[i]|=1<<bit;
        // Check the concrete witness directly, independent of SAT's CNF encoding.
        for(auto [a,b]:edges)if(assignment[a]==assignment[b])throw std::runtime_error("SAT returned improper coloring");
        for(int i=0;i<r;i++)if((assignment[ring[r-1-i]]^assignment[ring[(r-2-i+r)%r]])!=(trace[i]^((mask>>i&1)?fixed:0)))throw std::runtime_error("bad switched trace");
        for(auto e:selected)if(((mask>>e.a)^(mask>>e.b))&1)throw std::runtime_error("switch splits selected chord");
        Clause block;for(auto e:chords)if(((mask>>e.a)^(mask>>e.b))&1)block.push_back(e.outer);
        ++covers;raw_literals+=block.size();witness<<"cover "<<mask;for(int c:assignment)witness<<' '<<c;witness<<'\n';
        auto minimize_start=Clock::now();std::vector<Clause> blocks;
        if(mode=="cut")blocks={block};
        else if(mode=="trim"){
            std::vector<Clause> theory(outer.clauses.begin(),outer.clauses.begin()+structural_clauses);theory.push_back(block);
            Clause candidate=block;
            for(size_t i=0;i<candidate.size();){
                Clause trial=candidate;trial.erase(trial.begin()+i);++minimize_queries;
                if(rup(theory,trial,outer.variables))candidate=trial;else ++i;
            }blocks={candidate};
        }
        else {
            std::vector<int> a,b;for(int v:active)((mask>>v)&1?a:b).push_back(v);
            if(b.size()<a.size() || (b.size()==a.size() && b<a))a=b;
            blocks=internal_matchings(a,chords);small_matchings+=blocks.size();
            if(blocks.empty())throw std::runtime_error("selected switch has no internal matching");
            if(mode=="prime"){
                Formula shrink;shrink.sat.connect_terminator(&budget);
                for(size_t i=0;i<structural_clauses;i++)shrink.add(outer.clauses[i]);
                shrink.add(block);for(auto e:chords)shrink.sat.freeze(e.outer);
                for(auto& c:blocks){
                    // Greedily delete premises Q while T & cut & Q remains
                    // UNSAT. The resulting !Q follows from T & cut alone;
                    // no earlier Kempe clauses participate in minimization.
                    for(size_t i=0;i<c.size();){
                        for(size_t j=0;j<c.size();j++)if(i!=j)shrink.sat.assume(-c[j]);
                        ++minimize_queries;int result=shrink.sat.solve();
                        if(result==20)c.erase(c.begin()+i);else if(result==10)++i;
                        else break; // Keeping remaining premises is sound.
                    }
                }
            }
            blocks=subsumption(blocks);
        }
        minimize_seconds+=elapsed(minimize_start);
        for(const auto& c:blocks){outer.add(c);++block_count;block_literals+=c.size();
            if(mode!="cut"){witness<<"block";for(int literal:c)witness<<' '<<literal;witness<<" 0\n";}}
        if(mode!="cut")witness<<"end\n";
    }
    witness.close();if(!witness)throw std::runtime_error("witness close failed");outer.dump(prefix+".coverage.cnf");
    std::cout<<"{\"result\":\""<<result<<"\",\"source_extends\":"<<source_extends<<",\"vertices\":"<<n<<",\"ring\":"<<r<<",\"active\":"<<active.size()
      <<",\"vertex_color_bits\":"<<2*n<<",\"graph_clauses\":"<<graph_clauses<<",\"matching_variables\":"<<outer.variables
      <<",\"matching_clauses\":"<<structural_clauses<<",\"inner_variables\":"<<inner.variables<<",\"inner_clauses\":"<<inner.clauses.size()
      <<",\"conflict_mode\":\""<<mode<<"\",\"blocks\":"<<block_count<<",\"block_literals\":"<<block_literals<<",\"raw_cut_literals\":"<<raw_literals<<",\"small_matchings\":"<<small_matchings<<",\"minimize_queries\":"<<minimize_queries<<",\"minimize_seconds\":"<<minimize_seconds<<",\"patterns_tried\":"<<attempts<<",\"cover_masks\":"<<covers<<",\"outer_seconds\":"<<outer_seconds<<",\"inner_seconds\":"<<inner_seconds
      <<",\"seconds\":"<<elapsed(budget.start)<<",\"outer_conflicts\":"<<outer.sat.get_statistic_value("conflicts")<<",\"inner_conflicts\":"<<inner.sat.get_statistic_value("conflicts")<<"}\n";
}catch(const std::exception& e){std::cerr<<"symbolic-kempe: "<<e.what()<<'\n';return 2;}return 0;}
