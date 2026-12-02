/* Untrusted cost extraction from resolved boundary states. No kernel calls.
 * A chromogram's noncrossing chords bound regions of the two complementary
 * color pairs. Changing chord bits toggles their descendant regions. Count
 * regions, not chord bits; complementary region choices differ by a global
 * palette permutation. The graph-to-region correspondence remains a separate
 * mathematical interface, tested on explicit small triangulated exteriors.
 */
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <deque>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

static constexpr unsigned INF=60000;
using Clock=std::chrono::steady_clock;
struct Shape {
    std::vector<std::pair<int,int>> pairs;
    std::vector<unsigned char> cost; // Gray-order chord assignments
};
static std::array<std::vector<Shape>,8> shapes;
static void make_shapes(int k) {
    std::vector<int> stack,partner(2*k,-1);
    auto emit=[&](){
        Shape s;std::vector<unsigned> below;std::vector<int> opens;
        for(int i=0;i<2*k;++i)if(partner[i]>i){
            int id=int(s.pairs.size());s.pairs.emplace_back(i,partner[i]);below.push_back(1u<<(id+1));
            while(!opens.empty()&&s.pairs[opens.back()].second<i)opens.pop_back();
            for(int parent:opens)below[parent]|=1u<<(id+1);
            opens.push_back(id);
        }
        unsigned regions=0;
        for(int step=0;step<(1<<k);++step){
            if(step)regions^=below[__builtin_ctz(unsigned(step))];
            unsigned n=__builtin_popcount(regions);
            s.cost.push_back(std::min(n,unsigned(k+1)-n));
        }
        shapes[k].push_back(std::move(s));
    };
    std::function<void(int,int)> visit=[&](int pos,int opened){
        if(pos==2*k){if(stack.empty())emit();return;}
        if(opened<k){stack.push_back(pos);visit(pos+1,opened+1);stack.pop_back();}
        if(!stack.empty()){
            int start=stack.back();stack.pop_back();partner[start]=pos;partner[pos]=start;
            visit(pos+1,opened);partner[start]=partner[pos]=-1;stack.push_back(start);
        }
    };
    visit(0,0);
}
struct State {
    std::string word;unsigned rank=0,cost=INF;
    unsigned segments=0,direction=0,cap=0;
    std::vector<int> trace;
    std::array<unsigned,6> codes{};
};
struct Engine {
    int n=0;std::vector<unsigned> powers;std::vector<uint16_t> costs;
    bool component_cost=false;
    uint64_t matching_queries=0,successor_queries=0;
    State state(std::string word,unsigned rank){
        if(word.size()!=unsigned(n))throw std::runtime_error("inconsistent boundary width");
        State s;s.word=word;s.rank=rank;
        for(int i=0;i<n;++i){
            if(word[i]<'0'||word[i]>'3')throw std::runtime_error("bad color");
            int t=(word[i]-'0')^(word[(i+1)%n]-'0');
            if(!t)throw std::runtime_error("improper boundary coloring");
            s.trace.push_back(t);
        }
        std::array<int,3> p={1,2,3};int id=0;
        do{unsigned code=0;for(int i=0;i<n;++i)code+=unsigned(p[s.trace[i]-1]-1)*powers[i];s.codes[id++]=code;}
        while(std::next_permutation(p.begin(),p.end()));
        return s;
    }
    void publish(const State& s){for(unsigned code:s.codes)costs[code]=uint16_t(s.cost);}
    unsigned arity(const State& s,int delta)const{
        return std::count_if(s.trace.begin(),s.trace.end(),[&](int t){return t!=delta;})/2;
    }
    unsigned direction_cost(const State& s,int delta,unsigned bound=INF){
            unsigned base=0;std::vector<int> active;std::array<int,14> digit{};
            for(int i=0;i<n;++i){
                int t=s.trace[i];if(t==1)t=delta;else if(t==delta)t=1;
                digit[i]=t;base+=unsigned(t-1)*powers[i];if(t!=1)active.push_back(i);
            }
            if(active.size()%2)throw std::runtime_error("odd active boundary");
            unsigned worst=0;
            for(const Shape& shape:shapes[active.size()/2]){
                ++matching_queries;int k=shape.pairs.size();std::array<int,7> change{};
                for(int j=0;j<k;++j){auto [a,b]=shape.pairs[j];a=active[a];b=active[b];
                    change[j]=(digit[a]==2?int(powers[a]):-int(powers[a]))+
                              (digit[b]==2?int(powers[b]):-int(powers[b]));}
                unsigned best=INF;int code=base;
                for(int step=1;step<(1<<k);++step){
                    int bit=__builtin_ctz(unsigned(step));unsigned gray=unsigned(step)^(unsigned(step)>>1);
                    code+=(gray>>bit&1)?change[bit]:-change[bit];++successor_queries;
                    unsigned next=costs[code];
                    if(next<INF)best=std::min(best,next+(component_cost?shape.cost[step]:1));
                    if(best<=worst||best==1)break;
                }
                worst=std::max(worst,best);
                if(worst>=bound)break;
            }
            return std::min(bound,worst);
    }
    unsigned evaluate(const State& s,unsigned bound=INF){
        for(int delta=1;delta<=3;++delta){
            bound=direction_cost(s,delta,bound);
            if(bound==1)break;
        }
        return bound;
    }
    // One earlier-batch witness for EVERY matching. Unlike direction_cost,
    // this enumerates all alternatives, so the predecessor tie-break is stable.
    std::vector<unsigned> witnesses(const State& s,int delta,
            const std::vector<unsigned>& owner,const std::vector<State>& states,
            unsigned* cover_count=nullptr,std::vector<std::pair<unsigned,unsigned>>* moves=nullptr){
        unsigned base=0;std::vector<int> active;std::array<int,14> digit{};
        for(int i=0;i<n;++i){
            int t=s.trace[i];if(t==1)t=delta;else if(t==delta)t=1;
            digit[i]=t;base+=unsigned(t-1)*powers[i];if(t!=1)active.push_back(i);
        }
        std::vector<unsigned> result;
        std::map<unsigned,std::vector<unsigned>> coverage;
        std::map<unsigned,unsigned> destinations;
        for(const Shape& shape:shapes[active.size()/2]){
            int k=shape.pairs.size();std::array<int,7> change{};std::array<unsigned,7> masks{};
            for(int j=0;j<k;++j){auto [a,b]=shape.pairs[j];a=active[a];b=active[b];
                masks[j]=(1u<<a)|(1u<<b);
                change[j]=(digit[a]==2?int(powers[a]):-int(powers[a]))+
                          (digit[b]==2?int(powers[b]):-int(powers[b]));}
            unsigned best=unsigned(states.size());int code=base;
            for(int step=1;step<(1<<k);++step){
                int bit=__builtin_ctz(unsigned(step));unsigned gray=unsigned(step)^(unsigned(step)>>1);
                code+=(gray>>bit&1)?change[bit]:-change[bit];
                unsigned id=owner[code];
                if(id==states.size()||states[id].rank>=s.rank||states[id].cost>=s.cost)continue;
                if(best==states.size()||states[id].cost<states[best].cost||
                    (states[id].cost==states[best].cost&&id<best))best=id;
            }
            if(best==states.size())return {};
            if(cover_count){
                code=base;unsigned mask=0;
                for(int step=1;step<(1<<k);++step){
                    int bit=__builtin_ctz(unsigned(step));unsigned gray=unsigned(step)^(unsigned(step)>>1);
                    code+=(gray>>bit&1)?change[bit]:-change[bit];mask^=masks[bit];
                    // Keep precisely the previous per-case predecessor. This
                    // compresses its cover without changing the dependency DAG.
                    if(owner[code]==best){coverage[mask].push_back(result.size());destinations[mask]=best;}
                }
            }
            result.push_back(best);
        }
        if(cover_count){
            std::vector<bool> covered(result.size());std::vector<unsigned> selected;
            unsigned remaining=result.size();
            while(remaining){
                unsigned best_mask=0,best_gain=0;
                for(const auto& [mask,cases]:coverage){unsigned gain=0;
                    for(unsigned c:cases)gain+=!covered[c];
                    if(gain>best_gain){best_gain=gain;best_mask=mask;}
                }
                if(!best_gain)throw std::runtime_error("incomplete recoloring cover");
                selected.push_back(best_mask);
                for(unsigned c:coverage.at(best_mask))if(!covered[c]){covered[c]=true;--remaining;}
            }
            // Remove redundant choices, as in the sample cover extractor.
            std::vector<unsigned> multiplicity(result.size());
            for(unsigned mask:selected)for(unsigned c:coverage.at(mask))++multiplicity[c];
            *cover_count=selected.size();
            for(auto it=selected.rbegin();it!=selected.rend();++it){
                const auto& cases=coverage.at(*it);
                if(std::all_of(cases.begin(),cases.end(),[&](unsigned c){return multiplicity[c]>1;})){
                    --*cover_count;for(unsigned c:cases)--multiplicity[c];
                }
                else if(moves)moves->emplace_back(*it,destinations.at(*it));
            }
            if(std::find(multiplicity.begin(),multiplicity.end(),0)!=multiplicity.end())
                throw std::runtime_error("lost matching in cover pruning");
        }
        return result;
    }
};

static void case_report(const std::vector<State>& states,const std::vector<bool>& targets,
                        Engine& engine,bool segments_first,const std::string& prefix,bool covers=false,bool export_moves=false){
    auto started=Clock::now();
    std::vector<unsigned> owner(engine.costs.size(),states.size());
    for(unsigned i=0;i<states.size();++i)for(unsigned code:states[i].codes)owner[code]=i;
    std::vector<std::vector<unsigned>> deps(states.size());
    std::vector<unsigned> arities(states.size()),directions(states.size()),cover_sizes(states.size());
    std::vector<std::vector<std::pair<unsigned,unsigned>>> moves(export_moves?states.size():0);
    for(unsigned i=0;i<states.size();++i){const auto& s=states[i];
        if(!s.cost||s.cost==INF)continue;
        for(int d=1;d<=3;++d){
            if(segments_first&&unsigned(d)!=s.direction)continue;
            unsigned k=engine.arity(s,d);
            if(!deps[i].empty()&&k>=arities[i])continue;
            auto candidate=engine.witnesses(s,d,owner,states);
            if(!candidate.empty()){deps[i]=std::move(candidate);arities[i]=k;directions[i]=d;}
        }
        if(deps[i].empty())throw std::runtime_error("no earlier-batch witnesses for "+s.word);
        unsigned depth=0;for(unsigned p:deps[i])depth=std::max(depth,states[p].cost+1);
        if(depth!=s.cost)throw std::runtime_error("witness depth mismatch for "+s.word);
        if(covers&&engine.witnesses(s,directions[i],owner,states,&cover_sizes[i],export_moves?&moves[i]:nullptr)!=deps[i])
            throw std::runtime_error("cover changed predecessors");
    }
    std::ofstream out(prefix+".cases.json");
    if(!out)throw std::runtime_error("cannot write case report");
    auto summary=[&](std::vector<unsigned> todo){
        std::vector<bool> seen(states.size());uint64_t cases=0,edges=0,nodes=0,seeds=0;
        std::map<unsigned,unsigned> histogram;
        std::map<unsigned,std::map<unsigned,unsigned>> cover_histogram;
        uint64_t total_cover=0;
        for(size_t q=0;q<todo.size();++q){unsigned i=todo[q];if(seen[i])continue;seen[i]=true;
            if(!states[i].cost){++seeds;continue;}++nodes;++histogram[arities[i]];
            if(covers){++cover_histogram[arities[i]][cover_sizes[i]];total_cover+=cover_sizes[i];}
            cases+=deps[i].size();auto unique=deps[i];std::sort(unique.begin(),unique.end());
            unique.erase(std::unique(unique.begin(),unique.end()),unique.end());edges+=unique.size();
            todo.insert(todo.end(),unique.begin(),unique.end());
        }
        out<<"{\"derived_nodes\":"<<nodes<<",\"seed_nodes\":"<<seeds<<",\"matching_cases\":"<<cases
           <<",\"extra_branches\":"<<(cases-nodes)<<",\"distinct_predecessor_edges\":"<<edges<<",\"segments_histogram\":{";
        bool first=true;for(auto [k,n]:histogram){if(!first)out<<',';first=false;out<<'"'<<k<<"\":"<<n;}out<<'}';
        if(covers){out<<",\"cover_choices\":"<<total_cover<<",\"cover_histogram_by_segments\":{";first=true;
            for(const auto& [k,h]:cover_histogram){if(!first)out<<',';first=false;out<<'"'<<k<<"\":{";
                bool inner=true;for(auto [size,count]:h){if(!inner)out<<',';inner=false;out<<'"'<<size<<"\":"<<count;}out<<'}';}out<<'}';}
        out<<'}';
    };
    std::vector<unsigned> all,roots,samples;
    unsigned deepest=unsigned(states.size());
    for(unsigned i=0;i<states.size();++i)if(states[i].cost<INF){all.push_back(i);
        if(targets[i]){roots.push_back(i);if(deepest==states.size()||states[i].cost>states[deepest].cost)deepest=i;}
        if(states[i].word=="01023101320131"||states[i].word=="01203021212121"||states[i].word=="01213232130213")samples.push_back(i);
    }
    if(deepest!=states.size()&&std::find(samples.begin(),samples.end(),deepest)==samples.end())samples.push_back(deepest);
    if(export_moves){
        auto todo=roots;std::vector<bool> seen(states.size());
        for(size_t q=0;q<todo.size();++q){unsigned i=todo[q];if(seen[i])continue;seen[i]=true;
            for(auto [mask,p]:moves[i]){(void)mask;todo.push_back(p);}}
        std::vector<unsigned> order;for(unsigned i=0;i<states.size();++i)if(seen[i])order.push_back(i);
        std::sort(order.begin(),order.end(),[&](unsigned a,unsigned b){return std::tie(states[a].rank,states[a].word)<std::tie(states[b].rank,states[b].word);});
        std::ofstream witness(prefix+".witness");if(!witness)throw std::runtime_error("cannot open witness output");
        witness<<"UMFLIP1 "<<engine.n<<' '<<order.size()<<'\n';
        for(unsigned i:order){const auto& s=states[i];unsigned d=directions[i];
            witness<<s.word<<' '<<s.rank<<' '<<targets[i]<<' '<<d<<' '<<arities[i]<<' '<<moves[i].size()<<'\n';
            for(auto [mask,p]:moves[i]){
                unsigned compact=0,at=0;for(int j=0;j<engine.n;++j)if(s.trace[j]!=int(d)){if(mask>>j&1)compact|=1u<<at;++at;}
                std::array<int,4> rename={-1,-1,-1,-1};unsigned next=0;bool flip=false;std::string result;
                for(int j=0;j<engine.n;++j){if(j&&((mask>>(j-1))&1))flip=!flip;
                    unsigned c=(s.word[j]-'0')^(flip?d:0);if(rename[c]<0)rename[c]=next++;result.push_back('0'+rename[c]);}
                for(int& c:rename)if(c<0)c=next++;
                if(result!=states[p].word)throw std::runtime_error("exported recoloring mismatch");
                unsigned permutation=0;for(unsigned c=0;c<4;++c)permutation|=unsigned(rename[c])<<(2*c);
                witness<<compact<<' '<<permutation<<' '<<states[p].word<<'\n';
            }
        }
        witness.close();if(!witness)throw std::runtime_error("witness write failed");
    }
    out<<"{\"scope\":\"Host-checked acyclic witnesses, not a kernel certificate. One case per compatible noncrossing matching; count each derived arrangement once in the shared dependency DAG. Predecessors minimize depth, then lexical word, within earlier batches. No claim of minimum total DAG size.\",\"all_prepared\":";
    summary(all);out<<",\"all_targets_shared\":";summary(roots);out<<",\"samples\":[";
    bool first=true;for(unsigned i:samples){if(!first)out<<',';first=false;
        out<<"{\"boundary\":\""<<states[i].word<<"\",\"depth\":"<<states[i].cost<<",\"root_segments\":"<<arities[i]<<",\"derivation\":";summary({i});out<<'}';}
    out<<"],\"cover_policy\":\"Greedy edge-mask cover, then redundant-choice removal, preserving the chosen predecessor of every matching. Not a minimum cover.\",\"seconds\":"<<std::chrono::duration<double>(Clock::now()-started).count()<<"}\n";
    out.close();if(!out)throw std::runtime_error("case report write failed");
}

static int saved_case_report(int argc,char** argv){
    if(argc!=4)throw std::runtime_error("Usage: swap-cost --case-report TABLE.tsv OUTPUT_PREFIX");
    std::ifstream input(argv[2]);if(!input)throw std::runtime_error("cannot open cost table");
    std::string line;std::getline(input,line);bool segments=line.find("\tsegments\tdirection\tmaximum_segments")!=std::string::npos;
    if(line!="boundary\trank\tguaranteed_swaps\ttarget"&&
       line!="boundary\trank\tguaranteed_swaps\ttarget\tsegments\tdirection\tmaximum_segments")
        throw std::runtime_error("unexpected cost table header");
    Engine engine;std::vector<State> states;std::vector<bool> targets;
    while(std::getline(input,line)){
        std::istringstream row(line);std::string word;int rank,cost,target;unsigned k=0,d=0,cap=0;
        if(!(row>>word>>rank>>cost>>target)||(segments&&!(row>>k>>d>>cap)))throw std::runtime_error("bad cost row");
        std::string extra;if(row>>extra)throw std::runtime_error("extra cost field");
        if(rank< -1||cost< -1||(rank==-1)!=(cost==-1)||target<0||target>1||cost>=int(INF))
            throw std::runtime_error("bad cost/rank");
        if(!engine.n){engine.n=word.size();if(engine.n<2||engine.n>14)throw std::runtime_error("bad boundary width");
            unsigned p=1;for(int i=0;i<engine.n;++i){engine.powers.push_back(p);p*=3;}engine.costs.assign(p,INF);
            for(int j=0;j<=engine.n/2;++j)make_shapes(j);}
        State s=engine.state(word,rank<0?INF:unsigned(rank));s.cost=cost<0?INF:unsigned(cost);
        s.segments=k;s.direction=d;s.cap=cap;states.push_back(s);targets.push_back(target);
    }
    if(!input.eof()||states.empty())throw std::runtime_error("empty or unreadable table");
    case_report(states,targets,engine,segments,argv[3],true,std::string(argv[1])=="--certificate-input");return 0;
}

// A separate entry point starts from seed words ONLY. It neither loads the
// previous ranks nor restricts intermediate states to the old resolved set.
static int layered(int argc,char** argv){
    if(argc!=6)throw std::runtime_error("Usage: swap-cost --layers|--segments|--segments-single INITIAL_WORDS TARGET_WORDS OUTPUT_PREFIX SECONDS");
    bool single=std::string(argv[1])=="--segments-single";
    bool segments_first=single||std::string(argv[1])=="--segments";
    auto started=Clock::now();double limit=std::stod(argv[5]);
    if(!(limit>0))throw std::runtime_error("time limit must be positive");
    auto seconds=[&](){return std::chrono::duration<double>(Clock::now()-started).count();};
    auto canonical=[](std::string word){std::array<int,4> names={-1,-1,-1,-1};int next=0;
        for(char& c:word){if(c<'0'||c>'3')throw std::runtime_error("invalid boundary color");
            int value=c-'0';if(names[value]<0)names[value]=next++;c=char('0'+names[value]);}return word;};
    std::ifstream seed_input(argv[2]),target_input(argv[3]);
    if(!seed_input||!target_input)throw std::runtime_error("cannot read seed/target files");
    std::vector<std::string> seed_words,target_words;std::string word;
    while(seed_input>>word)seed_words.push_back(canonical(word));
    while(target_input>>word)target_words.push_back(canonical(word));
    if(!seed_input.eof()||!target_input.eof()||seed_words.empty()||target_words.empty())
        throw std::runtime_error("malformed or empty seed/target input");
    Engine engine;engine.n=seed_words[0].size();
    if(engine.n<2||engine.n>14)throw std::runtime_error("boundary width outside 2..14");
    unsigned power=1;for(int i=0;i<engine.n;++i){engine.powers.push_back(power);power*=3;}
    engine.costs.assign(power,INF);
    for(int k=0;k<=engine.n/2;++k)make_shapes(k);
    std::vector<State> states;std::unordered_map<std::string,size_t> index;
    word="0";
    auto generate=[&](auto&& self,int maximum)->void{
        if(word.size()==unsigned(engine.n)){
            if(word.back()!='0'){index.emplace(word,states.size());states.push_back(engine.state(word,INF));}
            return;
        }
        char previous=word.back();
        for(int c=0;c<=std::min(3,maximum+1);++c)if(char('0'+c)!=previous){
            word.push_back(char('0'+c));self(self,std::max(c,maximum));word.pop_back();}
    };
    generate(generate,0);
    auto find=[&](const std::string& w){auto it=index.find(w);if(it==index.end())throw std::runtime_error("input is not a proper boundary of the chosen width");return it->second;};
    // Layered mode publishes membership only (cost zero); evaluate(s)==1
    // means every matching has an earlier witness. Segment mode publishes
    // actual depth as the secondary objective within its chosen arity.
    auto publish=[&](const State& s){for(unsigned code:s.codes)engine.costs[code]=segments_first?s.cost:0;};
    unsigned resolved=0,seeds=0;
    for(const auto& w:seed_words){auto& s=states[find(w)];if(s.cost==INF){s.rank=s.cost=0;publish(s);++resolved;++seeds;}}
    std::vector<bool> target(states.size());unsigned target_count=0,remaining=0;
    for(const auto& w:target_words){size_t i=find(w);if(!target[i]){target[i]=true;++target_count;remaining+=states[i].cost==INF;}}
    std::map<unsigned,unsigned> histogram;histogram[0]=target_count-remaining;
    struct Layer {unsigned depth,added,target_added;};
    std::vector<Layer> layers={{0,seeds,target_count-remaining}};
    bool timed_out=false,fixed_point=false;
    unsigned maximum_segments=0;
    uint64_t worklist_trials=0,worklist_neighbors=0,worklist_enqueues=0;
    if(single){
        // A source/arity entry is tested only initially or after a possible
        // predecessor is published. Queued duplicates are suppressed; failed
        // entries stay dormant. Cheap entries preempt expensive ones immediately.
        const unsigned count=states.size();
        // FIFO within an arity preserves breadth-first worklist order; new
        // entries do not jump ahead of older entries of the same priority.
        std::array<std::deque<unsigned>,8> work;
        std::vector<unsigned char> queued(count);
        std::vector<unsigned> owner(engine.costs.size(),count);
        auto enqueue=[&](unsigned i,unsigned k){
            if(states[i].cost!=INF||!k||(queued[i]&(1u<<k)))return;
            queued[i]|=1u<<k;work[k].push_back(i);++worklist_enqueues;
        };
        for(unsigned i=0;i<count;++i){
            for(unsigned code:states[i].codes)owner[code]=i;
            for(int d=1;d<=3;++d)enqueue(i,engine.arity(states[i],d));
        }
        unsigned sequence=0;
        while(remaining){
            if(worklist_trials%256==0&&seconds()>limit){timed_out=true;break;}
            unsigned k=1;while(k<work.size()&&work[k].empty())++k;
            if(k==work.size()){fixed_point=true;break;}
            unsigned i=work[k].front();work[k].pop_front();
            queued[i]&=~(1u<<k);if(states[i].cost!=INF)continue;
            ++worklist_trials;unsigned best=INF,delta=0;
            for(unsigned d=1;d<=3;++d)if(engine.arity(states[i],d)==k){
                unsigned c=engine.direction_cost(states[i],d,best);
                if(c<best){best=c;delta=d;}
            }
            if(best==INF)continue;
            auto& s=states[i];s.rank=++sequence;s.cost=best;s.segments=k;s.direction=delta;
            maximum_segments=std::max(maximum_segments,k);s.cap=maximum_segments;publish(s);
            ++resolved;remaining-=target[i];if(target[i])++histogram[best];
            layers.push_back({sequence,1,unsigned(target[i])});
            // Reverse reachability: toggling an even subset of active edges
            // gives every possible predecessor source (and harmless extras).
            // Matching/chord-union moves are involutions. The chosen color-pair
            // division keeps its arity under toggling and palette normalization.
            std::vector<unsigned> notified;
            for(int d=1;d<=3;++d){
                int code=0;std::vector<int> active;std::array<int,14> digit{};
                for(int j=0;j<engine.n;++j){int t=s.trace[j];if(t==1)t=d;else if(t==d)t=1;
                    digit[j]=t;code+=(t-1)*engine.powers[j];if(t!=1)active.push_back(j);}
                if(active.empty())continue;
                int pivot=active.back();unsigned arity=active.size()/2;
                for(unsigned step=1;step<(1u<<(active.size()-1));++step){
                    int a=active[__builtin_ctz(step)];
                    for(int v:{a,pivot}){code+=digit[v]==2?int(engine.powers[v]):-int(engine.powers[v]);digit[v]^=1;}
                    ++worklist_neighbors;unsigned source=owner[code];
                    if(source==count)throw std::runtime_error("reverse recoloring left boundary universe");
                    if(states[source].cost==INF&&!(queued[source]&(1u<<arity))){
                        queued[source]|=1u<<arity;notified.push_back(arity*count+source);
                    }
                }
            }
            // Deterministic FIFO insertion for simultaneously awakened entries.
            std::sort(notified.begin(),notified.end());
            for(unsigned entry:notified){work[entry/count].push_back(entry%count);++worklist_enqueues;}
            if(sequence%2048==0||!remaining)
                std::cerr<<"published "<<sequence<<" segments "<<k<<" remaining "<<remaining<<" seconds "<<seconds()<<'\n';
        }
    }else for(unsigned depth=1;remaining;++depth){
        std::vector<size_t> pending;
        struct Choice {unsigned cost,delta;};std::vector<Choice> choices;
        unsigned selected_segments=0;
        for(unsigned k=segments_first?1:0;k<=(segments_first?unsigned(engine.n/2):0);++k){
        for(size_t i=0;i<states.size();++i){
            if(i%256==0&&seconds()>limit){timed_out=true;break;}
            if(states[i].cost!=INF)continue;
            if(!segments_first){if(engine.evaluate(states[i])==1)pending.push_back(i);continue;}
            unsigned best=INF,delta=0;
            for(unsigned d=1;d<=3;++d)if(engine.arity(states[i],d)==k){
                unsigned c=engine.direction_cost(states[i],d,best);
                if(c<best){best=c;delta=d;}
            }
            if(best<INF){pending.push_back(i);choices.push_back({best,delta});}
        }
        if(timed_out||!pending.empty()){selected_segments=k;break;}
        }
        if(timed_out)break; // Discard the entire unfinished layer.
        if(pending.empty()){fixed_point=true;break;}
        unsigned target_added=0;
        maximum_segments=std::max(maximum_segments,selected_segments);
        for(size_t j=0;j<pending.size();++j){size_t i=pending[j];states[i].rank=depth;
            states[i].cost=segments_first?choices[j].cost:depth;
            states[i].segments=selected_segments;states[i].cap=maximum_segments;
            states[i].direction=segments_first?choices[j].delta:0;
            publish(states[i]);target_added+=target[i];
            if(target[i])++histogram[states[i].cost];}
        resolved+=pending.size();remaining-=target_added;
        layers.push_back({depth,unsigned(pending.size()),target_added});
        std::cerr<<"batch "<<depth<<" segments "<<selected_segments<<" added "<<pending.size()<<" targets "<<target_added<<" remaining "<<remaining<<" seconds "<<seconds()<<'\n';
    }
    std::ofstream table(std::string(argv[4])+".tsv"),report(std::string(argv[4])+".json");
    if(!table||!report)throw std::runtime_error("cannot open layered output");
    table<<"boundary\trank\tguaranteed_swaps\ttarget";
    if(segments_first)table<<"\tsegments\tdirection\tmaximum_segments";
    table<<'\n';
    for(size_t i=0;i<states.size();++i){int d=states[i].cost==INF?-1:int(states[i].cost);
        table<<states[i].word<<'\t'<<(d<0?-1:int(states[i].rank))<<'\t'<<d<<'\t'<<target[i];
        if(segments_first)table<<'\t'<<states[i].segments<<'\t'<<states[i].direction<<'\t'<<states[i].cap;
        table<<'\n';}
    report<<"{\"algorithm\":\""<<(single?"segments_single":segments_first?"segments_first":"synchronous_layers")<<"\",\"cost_mode\":\"family\",\"scope\":\"Seed-only matching closure. Segment modes prioritize smaller arity; segments_single preempts after each publication using a dirty source/arity FIFO worklist. Depth is secondary. Exist direction, forall matching, exist earlier-published destination. Not a kernel proof.\",\"complete\":"<<(remaining?"false":"true")
          <<",\"fixed_point\":"<<(fixed_point?"true":"false")<<",\"timed_out\":"<<(timed_out?"true":"false")
          <<",\"states\":"<<states.size()<<",\"seeds\":"<<seeds<<",\"resolved\":"<<resolved<<",\"targets\":"<<target_count<<",\"unresolved_targets\":"<<remaining
          <<",\"seconds\":"<<seconds()<<",\"matching_queries\":"<<engine.matching_queries<<",\"successor_queries\":"<<engine.successor_queries
          <<",\"worklist_trials\":"<<worklist_trials<<",\"worklist_neighbors\":"<<worklist_neighbors<<",\"worklist_enqueues\":"<<worklist_enqueues<<",\"histogram\":{";
    bool first=true;for(auto [d,count]:histogram){if(!first)report<<',';first=false;report<<'"'<<d<<"\":"<<count;}
    report<<'}';
    if(segments_first){
        auto counts=[&](const char* name,bool caps,bool targets_only){std::map<unsigned,unsigned> h;
            for(size_t i=0;i<states.size();++i)if(states[i].cost<INF&&(!targets_only||target[i]))++h[caps?states[i].cap:states[i].segments];
            report<<",\""<<name<<"\":{";bool comma=false;for(auto [k,count]:h){if(comma)report<<',';comma=true;report<<'"'<<k<<"\":"<<count;}report<<'}';};
        counts("target_step_segments",false,true);counts("target_required_segment_cap",true,true);counts("all_step_segments",false,false);
    }
    report<<",\"layers\":[";first=true;for(auto layer:layers){if(!first)report<<',';first=false;
        report<<"{\"depth\":"<<layer.depth<<",\"added\":"<<layer.added<<",\"target_added\":"<<layer.target_added<<'}';}
    report<<"]}\n";table.close();report.close();if(!table||!report)throw std::runtime_error("layered output write failed");
    if(!timed_out)case_report(states,target,engine,segments_first,argv[4]);
    return timed_out?3:0;
}

int main(int argc,char** argv){try{
    if(argc>1&&(std::string(argv[1])=="--case-report"||std::string(argv[1])=="--certificate-input"))return saved_case_report(argc,argv);
    if(argc>1&&(std::string(argv[1])=="--layers"||std::string(argv[1])=="--segments"||std::string(argv[1])=="--segments-single"))return layered(argc,argv);
    if(argc!=6&&argc!=7)throw std::runtime_error("Usage: swap-cost RANKS TARGET_WORDS OUTPUT_PREFIX SECONDS MAX_SWEEPS [family|components] (default: family)");
    auto started=Clock::now();double limit=std::stod(argv[4]);int sweeps=std::stoi(argv[5]);
    auto seconds=[&](){return std::chrono::duration<double>(Clock::now()-started).count();};
    std::ifstream ranks(argv[1]),target_file(argv[2]);if(!ranks||!target_file)throw std::runtime_error("cannot open boundary inputs");
    std::vector<State> states;Engine engine;std::string word;unsigned rank;
    if(argc==7){std::string mode=argv[6];if(mode!="family"&&mode!="components")throw std::runtime_error("unknown cost mode");engine.component_cost=mode=="components";}
    while(ranks>>rank>>word){
        if(!engine.n){engine.n=word.size();if(engine.n<2||engine.n>14)throw std::runtime_error("boundary width outside 2..14");
            unsigned p=1;for(int i=0;i<engine.n;++i){engine.powers.push_back(p);p*=3;}engine.costs.assign(p,INF);}
        states.push_back(engine.state(word,rank));
    }
    if(!ranks.eof()||states.empty())throw std::runtime_error("bad or empty rank file");
    for(int k=0;k<=engine.n/2;++k)make_shapes(k);
    std::sort(states.begin(),states.end(),[](const State&a,const State&b){return std::tie(a.rank,a.word)<std::tie(b.rank,b.word);});
    std::map<std::string,size_t> index;for(size_t i=0;i<states.size();++i)if(!index.emplace(states[i].word,i).second)throw std::runtime_error("duplicate boundary");
    std::vector<size_t> targets;while(target_file>>word){auto it=index.find(word);if(it==index.end())throw std::runtime_error("unresolved target in input");targets.push_back(it->second);}
    if(!target_file.eof()||targets.empty())throw std::runtime_error("bad or empty target file");
    for(size_t begin=0;begin<states.size();){
        size_t end=begin;while(end<states.size()&&states[end].rank==states[begin].rank)++end;
        for(size_t i=begin;i<end;++i){
            if(i%256==0&&seconds()>limit)throw std::runtime_error("time budget during rank pass");
            states[i].cost=states[i].rank?engine.evaluate(states[i]):0;
            if(states[i].cost>=INF)throw std::runtime_error("recorded closure rank failed explicit matching check");
        }
        for(size_t i=begin;i<end;++i)engine.publish(states[i]);
        std::cerr<<"rank "<<states[begin].rank<<" resolved "<<end<<" seconds "<<seconds()<<'\n';begin=end;
    }
    std::map<unsigned,unsigned> baseline;for(size_t i:targets)++baseline[states[i].cost];
    bool stable=false,timed_out=false;int completed=0;std::vector<unsigned> proposed(states.size());
    for(int pass=0;pass<sweeps;++pass){
        unsigned changed=0;
        for(size_t i=0;i<states.size();++i){
            if(i%256==0&&seconds()>limit){timed_out=true;break;}
            proposed[i]=states[i].cost<=1?states[i].cost:engine.evaluate(states[i],states[i].cost);
            changed+=proposed[i]<states[i].cost;
        }
        if(timed_out)break;
        for(size_t i=0;i<states.size();++i){states[i].cost=proposed[i];engine.publish(states[i]);}
        ++completed;std::cerr<<"improvement "<<completed<<" changed "<<changed<<" seconds "<<seconds()<<'\n';
        if(!changed){stable=true;break;}
    }
    std::ofstream table(std::string(argv[3])+".tsv"),report(std::string(argv[3])+".json");
    if(!table||!report)throw std::runtime_error("cannot open output files");
    table<<"boundary\trank\tguaranteed_swaps\ttarget\n";
    std::vector<bool> is_target(states.size());for(size_t i:targets)is_target[i]=true;
    for(size_t i=0;i<states.size();++i)table<<states[i].word<<'\t'<<states[i].rank<<'\t'<<states[i].cost<<'\t'<<is_target[i]<<'\n';
    auto histogram=[&](const std::map<unsigned,unsigned>& h){report<<'{';bool first=true;for(auto [c,n]:h){if(!first)report<<',';first=false;report<<'"'<<c<<"\":"<<n;}report<<'}';};
    std::map<unsigned,unsigned> final;for(size_t i:targets)++final[states[i].cost];
    report<<"{\"cost_mode\":\""<<(engine.component_cost?"components":"family")<<"\",\"scope\":\"Guaranteed cost within the supplied resolved-state matching model; family mode counts one arbitrary permitted recoloring as one step, not individual components; not a kernel proof\",\"states\":"<<states.size()<<",\"targets\":"<<targets.size()<<",\"seconds\":"<<seconds()<<",\"stable\":"<<(stable?"true":"false")<<",\"timed_out\":"<<(timed_out?"true":"false")<<",\"improvement_sweeps\":"<<completed<<",\"matching_queries\":"<<engine.matching_queries<<",\"successor_queries\":"<<engine.successor_queries<<",\"rank_order_histogram\":";
    histogram(baseline);report<<",\"histogram\":";histogram(final);report<<"}\n";
    table.close();report.close();if(!table||!report)throw std::runtime_error("output write failed");
}catch(const std::exception& e){std::cerr<<"swap-cost: "<<e.what()<<'\n';return 2;}}
