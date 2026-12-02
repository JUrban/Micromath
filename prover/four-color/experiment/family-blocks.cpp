/* Untrusted family-level investigation. No kernel calls or new assumptions.
 * A family is position-wise color masks intersected with proper ring colorings.
 * Each derived family has ONE fixed matching cover, and each flip maps the
 * ENTIRE family into one previously justified family. No union of unrelated
 * arguments is used to relax a premise.
 */
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using Masks=std::array<unsigned char,14>;
static void require(bool b,const char* s){if(!b)throw std::runtime_error(s);}
struct Move {unsigned mask,perm;std::string target;};
struct Input {std::string word;unsigned rank,d,k;bool target;std::vector<Move> moves;};
struct Parent {unsigned family,mask,perm;};
struct Block {Masks masks{};bool seed=false;int join_position=-1;unsigned d=0,k=0;std::string source;std::vector<Parent> parents;std::vector<int> interior;uint64_t members=0;unsigned depth=0;std::vector<std::pair<uint64_t,unsigned>> evaluations;};
struct Family {Masks masks{};unsigned block,perm;uint64_t members;};
static unsigned n,nv;static std::vector<unsigned> ring,inside;static std::vector<std::vector<unsigned>> adjacency;
static std::vector<Input> inputs;static std::vector<Block> blocks;static std::vector<Family> families;
static std::array<unsigned,14> power;static std::array<std::array<unsigned,4>,6> palettes;
static std::unordered_map<uint64_t,unsigned> orbits;static std::vector<int> best;
static std::unordered_map<unsigned,std::vector<unsigned>> candidates;
static bool synthesize=false,merge_families=false,restrict_seeds=false,all_directions=false,seed_bias=false,short_flips=false,target_bias=false,reuse_bias=false,exchange_cover=false,edge_cost=false,cover_shapes=false;
static unsigned dependency_weight=2,dag_passes=0;
static unsigned parent_limit=UINT32_MAX;
static bool dag_context=false,shared_evaluations=false;
static unsigned evaluation_block_size=4,closing_cost=6;
struct EvalRef {unsigned cost=0,refs=0,stamp=0;};
static std::unordered_map<uint64_t,EvalRef> evaluation_refs;
static std::vector<unsigned> live_refs,visit_marks;
static unsigned visit_stamp=0;
static int64_t live_work=0;
static uint64_t dag_before=0,dag_after=0,dag_trials=0,dag_improvements=0,dag_capped=0;
static std::set<unsigned> referenced_blocks;
static std::set<unsigned> witness_seeds;
static std::unordered_map<uint64_t,unsigned> join_index;
static uint64_t cube_probes=0,mask_probes=0;
static std::vector<unsigned char> is_target;static unsigned remaining=0;
static uint64_t seed_assignments=0,seed_orbits=0,member_visits=0,branch_checks=0;
static std::set<unsigned> initial_classes;
static uint64_t key(const Masks& m){uint64_t k=0;for(unsigned i=0;i<n;++i)k|=uint64_t(m[i])<<(4*i);return k;}
static unsigned code(const std::string& w){require(w.size()==n&&w[0]=='0',"word width/anchor");for(char a:w)require(a>='0'&&a<='3',"color outside palette");unsigned c=0;for(unsigned i=0;i<n;++i){unsigned t=(w[i]-'0')^(w[(i+1)%n]-'0');require(t!=0,"improper word");c+=(t-1)*power[i];}return c;}
static std::string canonical(std::string w){int map[4]={-1,-1,-1,-1};int next=0;for(char& c:w){int a=c-'0';if(map[a]<0)map[a]=next++;c='0'+map[a];}return w;}
static Masks permute(const Masks& m,const std::array<unsigned,4>& p){Masks r{};for(unsigned i=0;i<n;++i)for(unsigned c=0;c<4;++c)if(m[i]>>c&1)r[i]|=1u<<p[c];return r;}
static uint64_t orbit(const Masks& m){uint64_t k=UINT64_MAX;for(auto p:palettes)k=std::min(k,key(permute(m,p)));return k;}
static std::vector<std::string> members(const Masks& m){std::vector<std::string> result;std::string w(n,'0');
    std::function<void(unsigned)> visit=[&](unsigned i){if(i==n){if(w.back()!='0')result.push_back(w);return;}
        for(unsigned c=0;c<4;++c)if(m[i]>>c&1){if(i&&w[i-1]==char('0'+c))continue;if(!i&&c)continue;w[i]='0'+c;visit(i+1);}};
    visit(0);return result;
}
static bool contains(const Masks& m,const std::string& w){for(unsigned i=0;i<n;++i)if(!(m[i]>>(w[i]-'0')&1))return false;return true;}
static bool subset(const Masks& a,const Masks& b){for(unsigned i=0;i<n;++i)if(a[i]&~b[i])return false;return true;}
static unsigned position_mask(const Input& s,unsigned compact){unsigned mask=0,at=0;for(unsigned i=0;i<n;++i)if(unsigned((s.word[i]-'0')^(s.word[(i+1)%n]-'0'))!=s.d){if(compact>>at&1)mask|=1u<<i;++at;}require(at==2*s.k&&!(compact>>at),"active-edge mask");return mask;}
static void validate_cover(const Input& s){std::vector<unsigned> stack;std::vector<std::pair<unsigned,unsigned>> chords;
    std::function<void(unsigned,unsigned)> go=[&](unsigned p,unsigned opened){if(p==2*s.k){bool any=false;for(auto m:s.moves){bool ok=true;for(auto [a,b]:chords)ok&=((m.mask>>a)&1)==((m.mask>>b)&1);any|=ok;}require(any,"incomplete matching cover");return;}
        if(opened<s.k){stack.push_back(p);go(p+1,opened+1);stack.pop_back();}
        if(!stack.empty()){unsigned a=stack.back();stack.pop_back();chords.emplace_back(a,p);go(p+1,opened);chords.pop_back();stack.push_back(a);}};go(0,0);
}
static unsigned install(Block b){uint64_t o=orbit(b.masks);auto old=orbits.find(o);if(old!=orbits.end())return old->second;
    auto words=members(b.masks);require(!words.empty(),"empty block");b.members=words.size();for(auto p:b.parents)b.depth=std::max(b.depth,blocks[families[p.family].block].depth+unsigned(b.join_position<0));unsigned id=blocks.size();blocks.push_back(b);orbits[o]=id;for(auto p:b.parents)referenced_blocks.insert(families[p.family].block);
    std::set<uint64_t> variants;
    for(unsigned pi=0;pi<6;++pi){auto masks=permute(b.masks,palettes[pi]);if(!variants.insert(key(masks)).second)continue;
        unsigned f=families.size();families.push_back({masks,id,pi,b.members});
        for(const auto& w:words){std::string v=w;for(char& c:v)c='0'+palettes[pi][c-'0'];unsigned at=code(v);++member_visits;
            if(b.seed){initial_classes.insert(code(canonical(v)));
                if(restrict_seeds&&!witness_seeds.count(code(canonical(v))))continue;
            }
            if(synthesize){
                auto& cs=candidates[at];bool redundant=false;
                for(unsigned old:cs)if(subset(masks,families[old].masks)){redundant=true;break;}
                if(!redundant){cs.erase(std::remove_if(cs.begin(),cs.end(),[&](unsigned old){return subset(families[old].masks,masks);}),cs.end());cs.push_back(f);}
            }
            if(best[at]<0){if(is_target[at])--remaining;best[at]=f;}
            else if(families[best[at]].members<b.members)best[at]=f;
        }
    }
    return id;
}

// Exact union rule: families with identical domains at every position except
// one can be merged by unioning that one domain, still guarded by properness.
// The two proof parents remain explicit; this is not free table bookkeeping.
static size_t merge_cursor=0;
static void merge_pending(){
    if(!merge_families)return;
    while(merge_cursor<families.size()){
        require(blocks.size()<1000000,"family block budget");
        unsigned f=merge_cursor++;Masks m=families[f].masks;
        for(unsigned i=0;i<n;++i){uint64_t signature=key(m)&~(uint64_t(15)<<(4*i));auto it=join_index.find(signature);
            if(it==join_index.end()){join_index[signature]=f;continue;}
            unsigned g=it->second;if(f==g)continue;
            unsigned a=m[i],b=families[g].masks[i];
            if((a|b)==a){join_index[signature]=f;continue;}
            if((a|b)==b)continue;
            Block joined{};joined.masks=m;joined.masks[i]=a|b;joined.join_position=i;joined.parents={{g,0,0},{f,0,0}};
            // Independently audit the union rather than relying on the index.
            for(const auto& w:members(joined.masks))require(contains(m,w)||contains(families[g].masks,w),"invalid family union");
            install(joined);
        }
    }
}
static void initial(bool singleton){std::vector<int> colors(nv,-1);
    std::function<void(unsigned)> go=[&](unsigned at){if(at==inside.size()){
            ++seed_assignments;Block b{};b.seed=true;b.interior=colors;for(unsigned i=0;i<n;++i){b.masks[i]=15;for(unsigned v:adjacency[ring[i]])if(colors[v]>=0)b.masks[i]&=~(1u<<colors[v]);}b.masks[0]&=1;
            if(std::any_of(b.masks.begin(),b.masks.begin()+n,[](unsigned x){return !x;}))return;
            if(singleton){for(const auto& w:members(b.masks)){Block c=b;for(unsigned i=0;i<n;++i)c.masks[i]=1u<<(w[i]-'0');install(c);}}
            else if(!members(b.masks).empty())install(b);
            return;}
        unsigned v=inside[at];for(int c=0;c<4;++c){bool ok=true;for(unsigned u:adjacency[v])if(colors[u]==c)ok=false;if(ok){colors[v]=c;go(at+1);colors[v]=-1;}}};go(0);seed_orbits=blocks.size();
}
static void audit(const Block& b,const Input& s){
    // Independent finite audit of the resulting whole family: reconstruct the
    // recolored vertex word, rather than relying on the pullback bit formula.
    for(const auto& w:members(b.masks)){
        for(unsigned i=0;i<n;++i)require((unsigned((w[i]-'0')^(w[(i+1)%n]-'0'))!=s.d)==(unsigned((s.word[i]-'0')^(s.word[(i+1)%n]-'0'))!=s.d),"group pattern changed");
        for(const auto& p:b.parents){std::string v=w;bool flip=false;
            for(unsigned i=0;i<n;++i){if(i&&(p.mask>>(i-1)&1))flip=!flip;unsigned c=(w[i]-'0')^(flip?s.d:0);v[i]='0'+((p.perm>>(2*c))&3);}
            (void)code(v);require(contains(families[p.family].masks,v),"block image not contained in chosen parent");
        }
    }
}

static void derive(const Input& s,bool single_output){Block b{};b.source=s.word;b.d=s.d;b.k=s.k;
    for(unsigned i=0;i<n;++i){unsigned c=s.word[i]-'0';b.masks[i]=(1u<<c)|(1u<<(c^s.d));}b.masks[0]=1;
    validate_cover(s);
    for(const auto& move:s.moves){int f=best[code(move.target)];require(f>=0,"predecessor family not yet available");unsigned pm=position_mask(s,move.mask);bool flip=false;
        const auto& parent=families[f];
        for(unsigned i=0;i<n;++i){if(i&&(pm>>(i-1)&1))flip=!flip;unsigned allowed=0;
            for(unsigned c=0;c<4;++c){unsigned out=(move.perm>>(2*(c^(flip?s.d:0))))&3;if(parent.masks[i]>>out&1)allowed|=1u<<c;}
            b.masks[i]&=allowed;require(b.masks[i]>>(s.word[i]-'0')&1,"source lost by pullback");++branch_checks;
        }
        b.parents.push_back({unsigned(f),pm,move.perm});
    }
    if(single_output)for(unsigned i=0;i<n;++i)b.masks[i]=1u<<(s.word[i]-'0');
    audit(b,s);
    install(b);
}

// A matching is stored as its possible nonempty unions of whole chords.
// This table depends only on k, not on a coloring or a family.
static const std::vector<std::vector<unsigned>>& matchings(unsigned k){
    static std::map<unsigned,std::vector<std::vector<unsigned>>> cache;
    auto found=cache.find(k);if(found!=cache.end())return found->second;
    std::vector<std::vector<unsigned>> result;std::vector<unsigned> stack,chords;
    std::function<void(unsigned,unsigned)> go=[&](unsigned p,unsigned opened){
        if(p==2*k){std::vector<unsigned> unions;
            for(unsigned bits=1;bits<(1u<<k);++bits){unsigned mask=0;for(unsigned j=0;j<k;++j)if(bits>>j&1)mask|=chords[j];unions.push_back(mask);}
            result.push_back(std::move(unions));return;}
        if(opened<k){stack.push_back(p);go(p+1,opened+1);stack.pop_back();}
        if(!stack.empty()){unsigned a=stack.back();stack.pop_back();chords.push_back((1u<<a)|(1u<<p));go(p+1,opened);chords.pop_back();stack.push_back(a);}
    };go(0,0);return cache.emplace(k,std::move(result)).first->second;
}
// Predict the uncached transducer steps after identity-tail specialization.
// The closing boundary transition is not visited by the list evaluator.
static unsigned flip_work(const Input& s,unsigned compact,unsigned perm){
    unsigned remaining=compact,previous=0,sw=0,work=0;
    if(edge_cost){for(unsigned i=0;i<n;++i){if(!remaining&&perm==228)return work+1;
            unsigned edge=(s.word[i]-'0')^(s.word[(i+1)%n]-'0');if(edge!=s.d)remaining>>=1;work+=2;}return work;}
    for(char ch:s.word){if(!remaining){bool identity=true;for(unsigned c=0;c<4;++c)identity&=((perm>>(2*(c^(sw?s.d:0))))&3)==c;
            if(identity)return work+1;}
        unsigned c=ch-'0',diff=previous^c;if(diff&&diff!=s.d){sw^=remaining&1;remaining>>=1;}previous=c;work+=2;
    }
    return work;
}
// Ideal shared evaluation model for the edge-label block evaluator. Recipe
// construction is charged too (four calls per internal recipe node, two for an
// identity recipe). Definition sharing can make actual preparation cheaper.
static std::vector<std::pair<uint64_t,unsigned>> evaluation_events(const std::string& word,unsigned d,unsigned physical,unsigned perm){
    std::vector<unsigned> edges;unsigned mask=0,at=0;for(unsigned i=0;i<n;++i){unsigned e=(word[i]-'0')^(word[(i+1)%n]-'0');edges.push_back(e);if(e!=d){if(physical>>i&1)mask|=1u<<at;++at;}}
    std::vector<std::pair<uint64_t,unsigned>> result;
    for(unsigned pos=0;pos<n;){unsigned remaining=n-pos,len=remaining%evaluation_block_size;if(!len)len=evaluation_block_size;
        uint64_t suffix=0;for(unsigned j=pos;j<n;++j)suffix|=uint64_t(edges[j])<<(2*(j-pos));
        if(!mask&&perm==228){result.push_back({(UINT64_C(1)<<63)|suffix,1});break;}
        uint64_t state=uint64_t(mask)|(uint64_t(perm)<<14)|(uint64_t(mask?d:1)<<22);
        unsigned m=mask;bool direct=false;
        for(unsigned off=0;off<len;++off){unsigned size=len-off;uint64_t prefix=0;for(unsigned j=off;j<len;++j)prefix|=uint64_t(edges[pos+j])<<(2*(j-off));
            if(!m&&perm==228){result.push_back({(UINT64_C(1)<<61)|prefix,2});direct=true;break;}
            if(size>1){uint64_t s=uint64_t(m)|(uint64_t(perm)<<14)|(uint64_t(m?d:1)<<22);result.push_back({(UINT64_C(1)<<62)|(s<<(2*evaluation_block_size))|prefix,4});}
            if(edges[pos+off]!=d)m>>=1;
        }
        result.push_back({(state<<28)|suffix,direct?1u:2u});
        if(direct)break;
        for(unsigned j=0;j<len;++j)if(edges[pos+j]!=d)mask>>=1;
        pos+=len;
    }
    std::sort(result.begin(),result.end());result.erase(std::unique(result.begin(),result.end()),result.end());return result;
}
static void fill_events(Block& b){b.evaluations.clear();if(!shared_evaluations||b.seed)return;
    for(auto p:b.parents){auto events=evaluation_events(b.source,b.d,p.mask,p.perm);b.evaluations.insert(b.evaluations.end(),events.begin(),events.end());}
    std::sort(b.evaluations.begin(),b.evaluations.end());b.evaluations.erase(std::unique(b.evaluations.begin(),b.evaluations.end()),b.evaluations.end());
}
static void add_events(const Block& b){for(auto [key,cost]:b.evaluations){auto& ref=evaluation_refs[key];ref.cost=cost;if(!ref.refs++)live_work+=cost;}}
static void drop_events(const Block& b){for(auto [key,cost]:b.evaluations){auto& ref=evaluation_refs.at(key);require(ref.refs>0,"evaluation ref underflow");if(!--ref.refs)live_work-=cost;}}
static unsigned event_work(const std::vector<std::pair<uint64_t,unsigned>>& events){unsigned cost=0;for(auto [key,c]:events){auto it=evaluation_refs.find(key);if(it==evaluation_refs.end()||!it->second.refs)cost+=c;}return cost;}
// Exact retention accounting for the chosen DAG, with a simple per-node
// uncached cost model. Shared ancestors are activated only on the first ref.
static uint64_t local_work(unsigned id){const auto& b=blocks[id];return b.seed?0:(shared_evaluations?(n+evaluation_block_size-1)/evaluation_block_size+closing_cost+2*b.parents.size():n+closing_cost+(2*n+2)*b.parents.size());}
static void add_live(unsigned id){if(live_refs[id]++)return;live_work+=local_work(id);if(shared_evaluations)add_events(blocks[id]);for(auto p:blocks[id].parents)add_live(families[p.family].block);}
static void drop_live(unsigned id){require(live_refs[id]>0,"live reference underflow");if(--live_refs[id])return;live_work-=local_work(id);if(shared_evaluations)drop_events(blocks[id]);for(auto p:blocks[id].parents)drop_live(families[p.family].block);}
static unsigned marginal_work(unsigned id){if(live_refs[id]||blocks[id].seed)return 0;
    ++visit_stamp;unsigned total=0,visited=0;std::vector<unsigned> todo={id};
    while(!todo.empty()){unsigned at=todo.back();todo.pop_back();if(live_refs[at]||blocks[at].seed||visit_marks[at]==visit_stamp)continue;visit_marks[at]=visit_stamp;
        if(++visited>128){++dag_capped;return 1000000;}total+=local_work(at);
        if(shared_evaluations)for(auto [key,cost]:blocks[at].evaluations){auto& ref=evaluation_refs[key];if(!ref.refs&&ref.stamp!=visit_stamp){ref.stamp=visit_stamp;total+=cost;}}
        for(auto p:blocks[at].parents)todo.push_back(families[p.family].block);}
    return total;
}
static bool cover_cube(const Input& s,const Masks& cube,std::vector<Parent>* output){
    ++cube_probes;
    struct Candidate {int state=0;Parent p{};};
    std::vector<Candidate> memo(1u<<(2*s.k));
    auto candidate=[&](unsigned compact)->Candidate&{
        auto& c=memo[compact];if(c.state)return c;++mask_probes;c.state=-1;
        unsigned physical=position_mask(s,compact);std::string word=s.word;bool flip=false;
        Masks image{};
        for(unsigned i=0;i<n;++i){if(i&&(physical>>(i-1)&1))flip=!flip;
            unsigned delta=flip?s.d:0;word[i]='0'+((s.word[i]-'0')^delta);
            for(unsigned a=0;a<4;++a)if(cube[i]>>a&1)image[i]|=1u<<(a^delta);
        }
        int perm[4]={-1,-1,-1,-1};unsigned next=0,packed=0;
        for(char ch:word)if(perm[ch-'0']<0)perm[ch-'0']=next++;
        for(unsigned a=0;a<4;++a)if(perm[a]<0)perm[a]=next++;
        std::array<unsigned,4> pp{};for(unsigned a=0;a<4;++a){pp[a]=perm[a];packed|=pp[a]<<(2*a);}
        for(char& ch:word)ch='0'+perm[ch-'0'];
        image=permute(image,pp);
        auto it=candidates.find(code(word));if(it==candidates.end())return c;
        for(unsigned f:it->second)if(families[f].block<parent_limit&&subset(image,families[f].masks)){c.state=1;c.p={f,physical,packed};break;}
        return c;
    };
    const auto& cases=matchings(s.k);
    // Cheap feasibility probes stop at the first impossible matching.
    for(const auto& masks:cases){bool found=false;for(unsigned mask:masks)if(candidate(mask).state==1){found=true;break;}if(!found)return false;}
    if(!output)return true;
    // Final cover: greedily share a flip across as many matchings as possible.
    std::map<unsigned,std::vector<unsigned>> coverage;
    for(unsigned i=0;i<cases.size();++i)for(unsigned m:cases[i])if(candidate(m).state==1)coverage[m].push_back(i);
    std::map<unsigned,unsigned> costs,parent_costs;
    for(const auto& [m,cs]:coverage){(void)cs;unsigned parent=families[memo[m].p.family].block;const auto& b=blocks[parent];
        bool preferred=b.seed||(target_bias&&!b.source.empty()&&is_target[code(b.source)])||(reuse_bias&&referenced_blocks.count(parent));
        if(dag_context){auto found=parent_costs.find(parent);unsigned cost=found==parent_costs.end()?marginal_work(parent):found->second;parent_costs[parent]=cost;costs[m]=(shared_evaluations?2+event_work(evaluation_events(s.word,s.d,memo[m].p.mask,memo[m].p.perm)):2*n+2)+cost;continue;}
        costs[m]=(short_flips?2+flip_work(s,m,memo[m].p.perm):1)*(((seed_bias||target_bias||reuse_bias)&&!preferred)?dependency_weight:1);}
    std::vector<bool> covered(cases.size());unsigned left=cases.size();std::vector<unsigned> selected;
    while(left){unsigned winner=0,score=0,weight=1;
        for(const auto& [m,cs]:coverage){unsigned gain=0;for(unsigned i:cs)gain+=!covered[i];unsigned cost=costs.at(m);
            if(gain*weight>score*cost){score=gain;weight=cost;winner=m;}}
        require(score>0,"synthesis lost coverage");selected.push_back(winner);for(unsigned i:coverage[winner])if(!covered[i]){covered[i]=true;--left;}}
    std::vector<unsigned> uses(cases.size());for(unsigned m:selected)for(unsigned i:coverage[m])++uses[i];
    for(auto it=selected.rbegin();it!=selected.rend();++it){bool redundant=true;for(unsigned i:coverage[*it])if(uses[i]==1)redundant=false;
        if(redundant){for(unsigned i:coverage[*it])--uses[i];*it=0;}}
    if(exchange_cover){
        selected.erase(std::remove(selected.begin(),selected.end(),0),selected.end());
        // Replace two chosen flips by one if their remaining obligations fit it.
        // Bitsets keep this local improvement independent of family enumeration.
        using Bits=std::array<uint64_t,7>;std::map<unsigned,Bits> sets;
        for(const auto& [m,cs]:coverage){Bits bits{};for(unsigned i:cs)bits[i/64]|=uint64_t(1)<<(i%64);sets[m]=bits;}
        bool improved=true;while(improved){improved=false;
            for(unsigned a=0;a<selected.size()&&!improved;++a)for(unsigned b=a+1;b<selected.size()&&!improved;++b){
                Bits missing{};for(unsigned i=0;i<cases.size();++i)missing[i/64]|=uint64_t(1)<<(i%64);
                for(unsigned j=0;j<selected.size();++j)if(j!=a&&j!=b)for(unsigned w=0;w<7;++w)missing[w]&=~sets[selected[j]][w];
                for(const auto& [m,bits]:sets){bool fits=true;for(unsigned w=0;w<7;++w)fits&=(missing[w]&~bits[w])==0;
                    if(fits){selected[a]=m;selected.erase(selected.begin()+b);improved=true;break;}}
            }
        }
    }
    Input checked=s;checked.moves.clear();output->clear();
    for(unsigned m:selected)if(m){output->push_back(memo[m].p);checked.moves.push_back({m,0,{}});}
    validate_cover(checked);return true;
}
static bool synthesize_block(const Input& s,bool singleton,Block& b){
    b={};b.source=s.word;b.d=s.d;b.k=s.k;
    for(unsigned i=0;i<n;++i)b.masks[i]=1u<<(s.word[i]-'0');
    if(!cover_cube(s,b.masks,nullptr))return false;
    // Components of equal pair-group along the boundary are alternating runs.
    // Freeing one run adds its complementary phase. Keep the run at zero fixed.
    if(!singleton){std::vector<unsigned> label(n);for(unsigned i=0;i<n;++i)label[i]=i;
        auto root=[&](unsigned i){while(label[i]!=i)i=label[i];return i;};
        for(unsigned i=0;i<n;++i)if(unsigned((s.word[i]-'0')^(s.word[(i+1)%n]-'0'))==s.d)label[root((i+1)%n)]=root(i);
        std::set<unsigned> tried;unsigned anchor=root(0);
        for(unsigned i=1;i<n;++i){unsigned r=root(i);if(r==anchor||!tried.insert(r).second)continue;
            Masks trial=b.masks;for(unsigned j=0;j<n;++j)if(root(j)==r)trial[j]|=1u<<((s.word[j]-'0')^s.d);
            if(cover_cube(s,trial,nullptr))b.masks=trial;
        }
    }
    require(cover_cube(s,b.masks,&b.parents),"final cube lost coverage");
    branch_checks+=b.parents.size()*n;audit(b,s);return true;
}
static void derive_synthesized(const Input& source,bool singleton){
    Block winner{};bool found=false;unsigned winner_cost=0;
    for(unsigned d=1;d<=3;++d){if(!all_directions&&d!=source.d)continue;Input s=source;s.d=d;s.k=0;
        for(unsigned i=0;i<n;++i)s.k+=unsigned((s.word[i]-'0')^(s.word[(i+1)%n]-'0'))!=d;
        require(!(s.k&1),"odd active-transition count");s.k/=2;if(!s.k)continue;
        Block candidate{};if(!synthesize_block(s,singleton,candidate))continue;
        // Cost of a concrete flip is independent of matching arity. Break ties
        // in favor of cheaper generic coverage preparation, then source order.
        unsigned cost=candidate.parents.size();
        if(short_flips){cost=0;for(auto p:candidate.parents){unsigned compact=0,at=0;for(unsigned i=0;i<n;++i)if(unsigned((s.word[i]-'0')^(s.word[(i+1)%n]-'0'))!=d){if(p.mask>>i&1)compact|=1u<<at;++at;}
                cost+=2+flip_work(s,compact,p.perm);}}
        if(!found||std::make_pair(cost,candidate.k)<std::make_pair(winner_cost,winner.k)){winner=std::move(candidate);winner_cost=cost;found=true;}
    }
    require(found,"singleton has no synthesized cover");install(winner);
}
static void improve_dag(const std::vector<unsigned>& roots){
    if(shared_evaluations)for(auto& b:blocks)fill_events(b);
    live_refs.assign(blocks.size(),0);visit_marks.assign(blocks.size(),0);for(unsigned id:roots)add_live(id);dag_before=live_work;
    for(unsigned pass=0;pass<dag_passes;++pass){uint64_t changed=0;
        for(unsigned id=blocks.size();id-->seed_orbits;){if(!live_refs[id])continue;Block& b=blocks[id];require(b.members==1&&b.join_position<0,"DAG search needs singleton blocks");
            int64_t before=live_work;Block old_block=b;auto old=b.parents;live_work-=local_work(id);if(shared_evaluations)drop_events(b);for(auto p:old)drop_live(families[p.family].block);
            Input source{};source.word=b.source;source.d=b.d;source.k=b.k;std::vector<Parent> candidate;
            dag_context=true;parent_limit=id;bool ok=cover_cube(source,b.masks,&candidate);dag_context=false;parent_limit=UINT32_MAX;
            require(ok,"DAG search lost original cover");++dag_trials;
            b.parents=candidate;fill_events(b);for(auto p:candidate)add_live(families[p.family].block);
            live_work+=local_work(id);if(shared_evaluations)add_events(b);
            if(live_work<before){audit(b,source);++changed;++dag_improvements;}
            else{if(shared_evaluations)drop_events(b);for(auto p:candidate)drop_live(families[p.family].block);b=std::move(old_block);for(auto p:old)add_live(families[p.family].block);if(shared_evaluations)add_events(b);live_work=before;}
        }
        int64_t verify=0;for(unsigned i=0;i<blocks.size();++i)if(live_refs[i])verify+=local_work(i);if(shared_evaluations)for(const auto& [key,ref]:evaluation_refs){(void)key;if(ref.refs)verify+=ref.cost;}require(verify==live_work,"DAG retention cost mismatch");
        std::cerr<<"DAG pass "<<pass+1<<" changed "<<changed<<" model work "<<live_work<<'\n';if(!changed)break;
    }
    for(auto& b:blocks){b.depth=0;for(auto p:b.parents)b.depth=std::max(b.depth,blocks[families[p.family].block].depth+1);}
    dag_after=live_work;
}
static uint64_t catalan(unsigned k){uint64_t c=1;for(unsigned i=1;i<=k;++i)c=c*2*(2*i-1)/(i+1);return c;}
static void histogram(std::ostream& out,const std::map<uint64_t,uint64_t>& h){out<<'{';bool first=true;for(auto [k,v]:h){if(!first)out<<',';first=false;out<<'"'<<k<<"\":"<<v;}out<<'}';}
static void summary(std::ostream& out,std::vector<unsigned> todo){std::vector<bool> seen(blocks.size());uint64_t seeds=0,derived=0,branches=0,cases=0,joins=0,depth=0;std::map<uint64_t,uint64_t> sizes,arities;
    for(size_t j=0;j<todo.size();++j){unsigned i=todo[j];if(seen[i])continue;seen[i]=true;const auto& b=blocks[i];depth=std::max(depth,uint64_t(b.depth));if(b.seed){++seeds;continue;}if(b.join_position>=0){++joins;for(auto p:b.parents)todo.push_back(families[p.family].block);continue;}++derived;branches+=b.parents.size();cases+=catalan(b.k);++sizes[b.members];++arities[catalan(b.k)];for(auto p:b.parents)todo.push_back(families[p.family].block);}
    out<<"{\"maximum_depth\":"<<depth<<",\"union_blocks\":"<<joins<<",\"union_check_cells\":"<<joins*n<<",\"seed_blocks\":"<<seeds<<",\"derived_blocks\":"<<derived<<",\"cover_branches\":"<<branches<<",\"matching_cases\":"<<cases<<",\"domain_inclusion_cells\":"<<branches*n<<",\"group_cells\":"<<derived*n<<",\"family_sizes_labelled_first_zero\":";histogram(out,sizes);out<<",\"arity_histogram\":";histogram(out,arities);out<<'}';
}

// Cover correctness depends on matching incidence, not on a boundary word,
// palette, or color-pair direction. Count the remaining reusable shapes.
static void shape_summary(std::ostream& out,const std::vector<unsigned>& roots){
    using Key=std::vector<unsigned>;std::set<Key> exact,unlabelled,symmetric;std::map<Key,Key> canonical_cache;
    std::vector<unsigned> todo=roots;std::vector<bool> seen(blocks.size());
    for(size_t at=0;at<todo.size();++at){unsigned id=todo[at];if(seen[id])continue;seen[id]=true;const auto& b=blocks[id];
        for(auto p:b.parents)todo.push_back(families[p.family].block);
        if(b.seed||b.join_position>=0)continue;
        Key e={b.k,b.d,n},shape={b.k};unsigned full=(1u<<(2*b.k))-1;
        for(auto p:b.parents){unsigned compact=0,j=0;for(unsigned i=0;i<n;++i)if(unsigned((b.source[i]-'0')^(b.source[(i+1)%n]-'0'))!=b.d){if(p.mask>>i&1)compact|=1u<<j;++j;}
            e.push_back(compact);e.push_back(p.perm);shape.push_back(std::min(compact,compact^full));}
        exact.insert(e);std::sort(shape.begin()+1,shape.end());shape.erase(std::unique(shape.begin()+1,shape.end()),shape.end());unlabelled.insert(shape);
        auto found=canonical_cache.find(shape);if(found!=canonical_cache.end()){symmetric.insert(found->second);continue;}
        Key smallest=shape;unsigned len=2*b.k;
        for(unsigned reflect=0;reflect<2;++reflect)for(unsigned shift=0;shift<len;++shift){Key image={b.k};
            for(size_t i=1;i<shape.size();++i){unsigned m=0;for(unsigned j=0;j<len;++j)if(shape[i]>>j&1)m|=1u<<((shift+(reflect?len-j:j))%len);image.push_back(std::min(m,m^full));}
            std::sort(image.begin()+1,image.end());smallest=std::min(smallest,image);}
        canonical_cache[shape]=smallest;symmetric.insert(smallest);
    }
    auto count=[&](const std::set<Key>& keys){uint64_t cases=0;for(const auto& k:keys)cases+=catalan(k[0]);return cases;};
    out<<"{\"exact_schemas\":"<<exact.size()<<",\"exact_schema_matching_cases\":"<<count(exact)<<",\"unlabelled_shapes\":"<<unlabelled.size()<<",\"unlabelled_matching_cases\":"<<count(unlabelled)<<",\"dihedral_shapes\":"<<symmetric.size()<<",\"dihedral_matching_cases\":"<<count(symmetric)<<'}';
}

static std::string recolor(const std::string& w,unsigned delta,const Parent& p){
    std::string v=w;bool flip=false;for(unsigned i=0;i<n;++i){if(i&&(p.mask>>(i-1)&1))flip=!flip;unsigned c=(w[i]-'0')^(flip?delta:0);v[i]='0'+((p.perm>>(2*c))&3);}return v;
}
static void export_singletons(const std::string& path){
    require(!merge_families,"singleton export cannot contain family unions");
    std::set<std::string> seeds,targets;std::set<unsigned> selected;
    std::function<void(unsigned)> visit=[&](unsigned id){if(!selected.insert(id).second)return;const auto& b=blocks[id];
        require(!b.seed&&b.members==1,"singleton export needs singleton derivations");
        for(auto p:b.parents){std::string word=recolor(b.source,b.d,p);unsigned j=families[p.family].block;
            if(blocks[j].seed)seeds.insert(word);else{require(word==blocks[j].source,"singleton predecessor palette");visit(j);}}
    };
    for(const auto& s:inputs)if(s.target){targets.insert(s.word);unsigned id=families[best[code(s.word)]].block;if(blocks[id].seed)seeds.insert(s.word);else visit(id);}
    std::ofstream out(path);out<<"UMFLIP1 "<<n<<' '<<seeds.size()+selected.size()<<'\n';
    for(const auto& w:seeds)out<<w<<" 0 "<<targets.count(w)<<" 0 0 0\n";
    unsigned rank=0;for(unsigned id:selected){const auto& b=blocks[id];out<<b.source<<' '<<++rank<<' '<<targets.count(b.source)<<' '<<b.d<<' '<<b.k<<' '<<b.parents.size()<<'\n';
        for(auto p:b.parents){unsigned compact=0,at=0;for(unsigned i=0;i<n;++i)if(unsigned((b.source[i]-'0')^(b.source[(i+1)%n]-'0'))!=b.d){if(p.mask>>i&1)compact|=1u<<at;++at;}
            out<<compact<<' '<<p.perm<<' '<<recolor(b.source,b.d,p)<<'\n';}}
    out.close();require(bool(out),"singleton witness write");
}
static void write_block(std::ostream& out,unsigned id){
    const auto& b=blocks[id];out<<"{\"block\":"<<id<<",\"source\":\""<<b.source<<"\",\"seed\":"<<(b.seed?"true":"false")<<",\"join_position\":"<<b.join_position<<",\"delta\":"<<b.d<<",\"k\":"<<b.k<<",\"members\":"<<b.members<<",\"masks\":[";
    for(unsigned j=0;j<n;++j){if(j)out<<',';out<<unsigned(b.masks[j]);}out<<"],\"interior_colors\":[";
    for(unsigned j=0;j<b.interior.size();++j){if(j)out<<',';out<<b.interior[j];}out<<"],\"parents\":[";
    bool first=true;for(auto p:b.parents){if(!first)out<<',';first=false;const auto& f=families[p.family];unsigned palette=0;for(unsigned c=0;c<4;++c)palette|=palettes[f.perm][c]<<(2*c);
        out<<"{\"block\":"<<f.block<<",\"mask\":"<<p.mask<<",\"permutation\":"<<p.perm<<",\"parent_palette\":"<<palette<<",\"masks\":[";
        for(unsigned j=0;j<n;++j){if(j)out<<',';out<<unsigned(f.masks[j]);}out<<"]}";}out<<"]}";
}
int main(int argc,char** argv){try{
    require(argc>=5,"Usage: family-blocks GRAPH WITNESS CLOSURE_TABLE REPORT [--synthesize] [--all-directions] [--seed-bias] [--short-flips] [--target-bias] [--reuse-bias] [--exchange-cover] [--dependency-weight N] [--edge-cost] [--cover-shapes] [--dag-passes N] [--shared-evaluations] [--evaluation-block-size N] [--closing-cost N] [--merge] [--singleton-seeds] [--singleton-output] [--export-singletons FILE] [--witness-seeds] [--audit]");
    bool singleton_seed=false,singleton_output=false,audit_output=false;std::string singleton_path;for(int i=5;i<argc;++i){std::string a=argv[i];if(a=="--evaluation-block-size"){require(i+1<argc,"missing evaluation block size");evaluation_block_size=std::stoul(argv[++i]);require(evaluation_block_size>=1&&evaluation_block_size<=6,"evaluation block size 1..6");}else if(a=="--closing-cost"){require(i+1<argc,"missing closing cost");closing_cost=std::stoul(argv[++i]);require(closing_cost>=1&&closing_cost<=16,"closing cost 1..16");}else if(a=="--shared-evaluations")shared_evaluations=true;else if(a=="--dag-passes"){require(i+1<argc,"missing DAG passes");dag_passes=std::stoul(argv[++i]);require(dag_passes<=3,"DAG pass limit");}else if(a=="--cover-shapes")cover_shapes=true;else if(a=="--edge-cost"){edge_cost=true;short_flips=true;}else if(a=="--dependency-weight"){require(i+1<argc,"missing dependency weight");dependency_weight=std::stoul(argv[++i]);require(dependency_weight>=1&&dependency_weight<=16,"dependency weight range");}else if(a=="--target-bias")target_bias=true;else if(a=="--reuse-bias")reuse_bias=true;else if(a=="--exchange-cover")exchange_cover=true;else if(a=="--short-flips")short_flips=true;else if(a=="--all-directions")all_directions=true;else if(a=="--seed-bias")seed_bias=true;else if(a=="--witness-seeds")restrict_seeds=true;else if(a=="--audit")audit_output=true;else if(a=="--export-singletons"){require(i+1<argc,"missing export path");singleton_path=argv[++i];}else if(a=="--merge")merge_families=true;else if(a=="--synthesize")synthesize=true;else if(a=="--singleton-seeds")singleton_seed=true;else if(a=="--singleton-output")singleton_output=true;else require(false,"unknown option");}
    require(!shared_evaluations||dag_passes,"shared evaluation scoring needs DAG passes");
    require(!dag_passes||(synthesize&&singleton_output&&!merge_families),"DAG passes require synthesized singleton proofs");
    require(!restrict_seeds||(singleton_output&&!merge_families),"witness-seeds requires singleton output without unions");
    auto started=std::chrono::steady_clock::now();auto seconds=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();};
    std::ifstream graph(argv[1]);unsigned ne;require(bool(graph>>nv>>n>>ne)&&n>=2&&n<=14&&nv<=40,"graph header");ring.resize(n);adjacency.resize(nv);std::vector<bool> on_ring(nv);
    for(unsigned& v:ring){require(bool(graph>>v)&&v<nv&&!on_ring[v],"ring vertex");on_ring[v]=true;}
    for(unsigned i=0;i<ne;++i){unsigned a,b;require(bool(graph>>a>>b)&&a<nv&&b<nv&&a!=b,"graph edge");adjacency[a].push_back(b);adjacency[b].push_back(a);}
    for(unsigned v=0;v<nv;++v)if(!on_ring[v])inside.push_back(v);
    // Interior colors are dynamically sized by nv. The old ten-vertex pilot
    // limit excluded valid catalogue graphs (cf238 has eleven; two have twelve).
    // The runner bounds resources; the graph header bounds representation size.
    for(unsigned i=0;i<n;++i)for(unsigned v:adjacency[ring[i]])if(on_ring[v])require(v==ring[(i+1)%n]||v==ring[(i+n-1)%n],"boundary chord requires richer family guard");
    unsigned p=1;for(unsigned i=0;i<n;++i){power[i]=p;p*=3;}best.assign(p,-1);is_target.resize(p);
    std::array<unsigned,4> palette={0,1,2,3};unsigned pi=0;do{palettes[pi++]=palette;}while(std::next_permutation(palette.begin()+1,palette.end()));
    std::ifstream witness(argv[2]);std::string magic;unsigned width,count;require(bool(witness>>magic>>width>>count)&&magic=="UMFLIP1"&&width==n,"witness header");
    for(unsigned i=0;i<count;++i){Input s{};unsigned target,nm;require(bool(witness>>s.word>>s.rank>>target>>s.d>>s.k>>nm)&&s.word.size()==n,"witness source");s.target=target;(void)code(s.word);require(!s.rank||(s.d>=1&&s.d<=3&&s.k>0&&2*s.k<=n),"direction/arity");
        for(unsigned j=0;j<nm;++j){Move m{};require(bool(witness>>m.mask>>m.perm>>m.target),"witness move");(void)code(m.target);unsigned seen=0;for(unsigned c=0;c<4;++c)seen|=1u<<((m.perm>>(2*c))&3);require(seen==15&&(m.perm&3)==0&&m.perm<256,"invalid palette");s.moves.push_back(m);}if(target&&!is_target[code(s.word)]){is_target[code(s.word)]=1;++remaining;}if(!s.rank)witness_seeds.insert(code(canonical(s.word)));inputs.push_back(s);}
    initial(singleton_seed);merge_pending();unsigned initial_targets=0;for(const auto& s:inputs)if(s.target&&best[code(s.word)]>=0)++initial_targets;
    // Initial families must be EXACTLY the direct-extension seeds independently
    // computed by the reference H/Y recurrence, including all palette orbits.
    std::ifstream table(argv[3]);std::string line;std::getline(table,line);std::set<unsigned> expected;
    while(std::getline(table,line)){std::istringstream row(line);std::string w;int rank,cost,target;require(bool(row>>w>>rank>>cost>>target),"closure table");if(cost==0)expected.insert(code(w));}
    require(expected==initial_classes,"interior families disagree with reference seed set");
    double initial_seconds=seconds();unsigned skipped=0,visited=0;
    // Resource limits belong to the invoking runner, including its --seconds
    // setting. A second fixed 120-second deadline defeats server-sized runs.
    for(const auto& s:inputs){if(!s.rank)continue;if(!remaining)break;++visited;
        if(best[code(s.word)]>=0){++skipped;continue;}if(synthesize)derive_synthesized(s,singleton_output);else derive(s,singleton_output);
        merge_pending();
        if(visited%5000==0)std::cerr<<"visited "<<visited<<" blocks "<<blocks.size()-seed_orbits<<" remaining "<<remaining<<'\n';}
    require(!remaining,"some targets still unproved");
    std::vector<unsigned> roots,all;for(unsigned i=0;i<blocks.size();++i)all.push_back(i);for(const auto& s:inputs)if(s.target)roots.push_back(families[best[code(s.word)]].block);
    if(dag_passes)improve_dag(roots);
    std::ofstream out(argv[4]);out<<"{\"evaluation_block_size\":"<<evaluation_block_size<<",\"closing_cost\":"<<closing_cost<<",\"shared_evaluations\":"<<(shared_evaluations?"true":"false")<<",\"evaluation_model_keys\":"<<evaluation_refs.size()<<",\"dag_trials\":"<<dag_trials<<",\"dag_improvements\":"<<dag_improvements<<",\"dag_model_before\":"<<dag_before<<",\"dag_model_after\":"<<dag_after<<",\"dag_capped_queries\":"<<dag_capped<<",\"dependency_weight\":"<<dependency_weight<<",\"edge_cost\":"<<(edge_cost?"true":"false")<<",\"target_bias\":"<<(target_bias?"true":"false")<<",\"reuse_bias\":"<<(reuse_bias?"true":"false")<<",\"exchange_cover\":"<<(exchange_cover?"true":"false")<<",\"short_flips\":"<<(short_flips?"true":"false")<<",\"all_directions\":"<<(all_directions?"true":"false")<<",\"seed_bias\":"<<(seed_bias?"true":"false")<<",\"restrict_seeds\":"<<(restrict_seeds?"true":"false")<<",\"merge\":"<<(merge_families?"true":"false")<<",\"synthesize\":"<<(synthesize?"true":"false")<<",\"cube_probes\":"<<cube_probes<<",\"mask_probes\":"<<mask_probes<<",\"scope\":\"Untrusted exact block-level investigation. A block has one fixed matching cover, each flip mapping its entire domain-mask family into one earlier family. Includes all six palette views fixing zero. Not a kernel proof.\",\"singleton_seeds\":"<<(singleton_seed?"true":"false")<<",\"singleton_output\":"<<(singleton_output?"true":"false")<<",\"interior_vertices\":"<<inside.size()<<",\"proper_labelled_interior_assignments\":"<<seed_assignments<<",\"seed_family_orbits\":"<<seed_orbits<<",\"seed_palette_classes\":"<<initial_classes.size()<<",\"initial_targets\":"<<initial_targets<<",\"visited_explicit_derivations\":"<<visited<<",\"skipped_explicit_derivations\":"<<skipped<<",\"families_including_palette_views\":"<<families.size()<<",\"member_enumeration_visits\":"<<member_visits<<",\"constructed_inclusion_cells\":"<<branch_checks<<",\"initial_seconds\":"<<initial_seconds<<",\"total_seconds\":"<<seconds()<<",\"all_constructed\":";summary(out,all);out<<",\"all_targets_shared\":";summary(out,roots);
    if(cover_shapes){out<<",\"cover_shapes\":";shape_summary(out,roots);}
    // A few nontrivial examples retain their actual parent families and flips.
    out<<",\"examples\":[";unsigned examples=0;for(unsigned id=seed_orbits;id<blocks.size()&&examples<3;++id){const auto& b=blocks[id];if(b.members<8||b.k<4)continue;if(examples++)out<<',';
        write_block(out,id);}
    out<<']';if(audit_output){out<<",\"audit_blocks\":[";for(unsigned id=0;id<blocks.size();++id){if(id)out<<',';write_block(out,id);}out<<']';}
    if(!singleton_path.empty())export_singletons(singleton_path);
    out<<"}\n";out.close();require(bool(out),"report write");std::cout<<"families "<<blocks.size()<<" visited "<<visited<<" skipped "<<skipped<<" seconds "<<seconds()<<'\n';
}catch(const std::exception& e){std::cerr<<"family-blocks: "<<e.what()<<'\n';return 2;}}
