/* ISOLATED ASSUMPTION-BASED COST EXPERIMENT, not a standard-theory 4CT proof.
 * Two generic transducer induction laws and sufficient-flip interfaces are admitted before
 * recording. Edge-mode counters and list constructors are now defined, and
 * their count equations are proved during recording. Flip states are defined
 * and all their equations derived from the two generic laws (--admitted-flips
 * retains the older per-state assumptions). --admitted-counts keeps
 * the historical comparison. No computed boundary goodness is admitted.
 * The challenge is conditional on all required direct-extension seeds.
 */
#include <algorithm>
#include <array>
#include <chrono>
#include <cerrno>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include "diagram-certificate.h"
#include "structure-proof.h"
#include "presentation-proof.h"
#include <filesystem>
#include <sys/wait.h>
#include <unistd.h>
#include "uniform-bound-proof.h"
#include "final-assembly.h"
#include "checkpoint.h"
#include "sufficient-flips.h"
#include "boundary-input-laws.h"
#include "prover/four-color/candidate-input.h"
#include "prover/four-color/occurrence-input.h"
#include "prover/four-color/exclusion-catalog.h"
#include "prover/four-color/covers.h"
extern "C" {
#include "prover/topology/theorems.h"
Theorem topology_opened(Symbol,Symbol,Symbol);
#include "definitions/four-color/occurrence-input.h"
#include "definitions/four-color/reflection.h"
#include "definitions/four-color/exclusion.h"
#include "definitions/four-color/guarded-bound.h"
#include "prover/logic/guarded.h"
#include "prover/core/setup.h"
#include "prover/core/state.h"
#include "prover/core/record.h"
#include "prover/core/export.h"
#include "prover/core/recipes.h"
#include "prover/core/cache.h"
#include "prover/logic/meet.h"
#include "theorem-dump.h"
#include "axiom-declarations.h"
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "prover/core/lemma-store.h"
#include "prover/four-color/scans.h"
#include "prover/four-color/flips.h"
#include "prover/four-color/theorems.h"
}
#include "shared-interfaces.h"
using Clock=std::chrono::steady_clock;

struct BatchLibrary {
    DefinitionState* state=nullptr;FourColorScans* scans=nullptr;
    FourColorFlips* flips=nullptr;fourcolor::CoverDefinitions* covers=nullptr;
    FourColorScanProofs* scanProofs=nullptr;FourColorFlipProofs* flipProofs=nullptr;
    fourcolor::CoverProofs* coverProofs=nullptr;
    fourcolor::BoundaryLemmas boundary{};
    Theorem occurrence=0;
};
static BatchLibrary batch_library;
static bool combinatorial_export;
struct FlipExperiment;
static FlipExperiment* active_experiment=nullptr;
static Theorem batch_admit(Symbol,Symbol,Symbol,Symbol,const char*);
static Theorem batch_uncons(Symbol,unsigned*,Symbol*);
static void shared_coloring_roots(std::vector<Symbol>&);
struct FlipExperiment {

void require(bool b,const char* s){theory_require(b,s);}
Theorem sub1(Theorem m,Theorem a,Theorem b,Theorem x,Theorem dest=0){
    if(!dest)dest=theory_scratch_reserve(1);
    if(!rule_substitute1(m,a,b,x,dest)){
        for(Theorem t:{m,a,b,x}){ThmBody h=*get_thm(t);std::cerr<<"SUB1 input "<<t<<": "<<h.out<<" = "<<h.f<<"("<<h.x<<","<<h.y<<")\n";}
        require(false,"flip experiment SUB1");}return dest;}
Theorem sub2(Theorem m,Theorem a,Theorem b,Theorem x,Theorem dest=0){
    if(!dest)dest=theory_scratch_reserve(1);
    require(rule_substitute2(m,a,b,x,dest),"flip experiment SUB2");return dest;}
Theorem def(Symbol f,Symbol x,Symbol y){return theory_define(f,x,y);}
Symbol out(Theorem t){return get_thm(t)->out;}
Symbol node(Symbol f,Symbol x,Symbol y){return out(def(f,x,y));}
FILE* inventory;
bool proved_counts=false,compiled_flips=false;
FourColorFlips *flip_definitions;
FourColorFlipProofs *flip_proofs;
uint64_t flip_library_steps=0,flip_table_steps=0,flip_schema_steps=0,flip_repeat_steps=0;
FourColorScans *count_definitions;
FourColorScanProofs *count_proofs;
DefinitionState *definition_state;
fourcolor::CoverDefinitions *cover_definitions;
fourcolor::SufficientFlips *sufficient;
bool compiled_rules=false;
std::string sufficient_report="null";
uint64_t sufficient_steps=0,sufficient_repeat_steps=0;
uint64_t cover_steps=0,cover_discharge_steps=0,cover_repeat_steps=0,cover_union_nodes=0,cover_union_requests=0,cover_union_hits=0,cover_expansions=0,cover_library_steps=0,cover_normalize_steps=0,cover_closure_steps=0;
uint64_t count_library_steps=0,count_schema_steps=0,compatibility_steps=0;
bool tail_sharing=false,edge_traces=false;
uint64_t identity_tails=0;
unsigned block_size=1;
std::vector<unsigned> block_layout;
bool adaptive_blocks=false;
double layout_seconds=0;
uint64_t layout_estimate=0;
size_t count_capacity=0;
uint64_t block_preparation=0,block_applications=0,count_preparation=0,count_hits=0;
std::vector<Theorem> admitted_theorems;
uint64_t global_admission_audit=0;
uint64_t assumptions=0;bool recording=false;
Theorem assume(Symbol o,Symbol f,Symbol x,Symbol y,const char* kind){
    if(combinatorial_export)throw std::runtime_error(std::string("missing ordinary four-color provider: ")+kind);
    require(!recording,"all experimental admissions precede recording");
    auto key=std::array<Symbol,4>{o,f,x,y};auto& common=fourcolor::shared_interfaces;
    Theorem t=0;auto old=common.admissions.find(key);
    if(common.enabled&&old!=common.admissions.end())t=old->second;
    else {require(!common.sealed,"new admission after fixed prefix was sealed");
        t=theory_reserve(1);require(_set_thm(o,f,x,y,t),kind);
        // A borrowed schema can also be returned unchanged by a proof recipe.
        // Keep a prefix owner so a temporary user's retain/release cannot free
        // the shared theorem before the next graph consumes it.
        if(common.enabled)common.admissions[key]=theory_retain(t);
    }
    ++assumptions;admitted_theorems.push_back(t);
    fprintf(inventory,"%s %llu %llu %llu %llu slot=%llu\n",kind,(unsigned long long)o,(unsigned long long)f,(unsigned long long)x,(unsigned long long)y,(unsigned long long)t);return t;}
struct Constructor {Symbol symbol;Theorem definition;unsigned head,tail,len;};
std::vector<Constructor> constructors;
std::map<std::pair<unsigned,unsigned>,unsigned> constructor_index;
unsigned make_constructor(unsigned head,unsigned tail){auto key=std::make_pair(head,tail);auto old=constructor_index.find(key);if(old!=constructor_index.end())return old->second;
    Constructor c{};c.head=head;c.tail=tail;c.len=1+constructors[tail].len;
    c.definition=def(constructors[head].symbol,constructors[tail].symbol,constructors[tail].symbol);c.symbol=out(c.definition);
    unsigned id=constructors.size();constructors.push_back(c);constructor_index[key]=id;return id;}
struct List {Symbol symbol;Theorem definition;unsigned head,tail;};
std::vector<List> lists;
std::unordered_map<uint64_t,unsigned> list_index;
Symbol cons[4],good,raw_good,guard;
unsigned prepend(unsigned c,unsigned t){uint64_t key=(uint64_t(t)<<32)|c;auto it=list_index.find(key);if(it!=list_index.end())return it->second;
    Theorem d=def(constructors[c].symbol,lists[t].symbol,lists[t].symbol);unsigned id=lists.size();lists.push_back({out(d),d,c,t});list_index.emplace(key,id);return id;}
unsigned list_word(const std::string& s){unsigned t=0;std::vector<unsigned> word;
    for(unsigned i=0;i<s.size();++i){unsigned c=s[i]-'0';if(edge_traces){unsigned e=c^(s[(i+1)%s.size()]-'0');require(e>=1&&e<=3,"boundary count/properness check");c=e-1;}word.push_back(c);}
    unsigned group=block_layout.size();
    for(unsigned end=word.size();end;){unsigned len=block_layout.empty()?std::min(end,block_size):block_layout[--group];unsigned start=end-len;unsigned c=word[end-1];for(unsigned i=end-1;i>start;--i)c=make_constructor(word[i-1],c);t=prepend(c,t);end=start;}return t;}

// Expose a checked one-label view of a block list to the seed/observation
// evaluators. The original interned node is retained; decomposition is proved.
Theorem diagram_uncons(Symbol l,unsigned* color,Symbol* tail){

    while(uncons_indexed<lists.size()){ids[lists[uncons_indexed].symbol]=uncons_indexed;++uncons_indexed;}
    auto it=ids.find(l);require(it!=ids.end()&&it->second,"diagram list node");
    List source=lists[it->second];Constructor c=constructors[source.head];*color=c.head;
    if(c.len==1){*tail=lists[source.tail].symbol;return source.definition;}
    unsigned t=prepend(c.tail,source.tail);*tail=lists[t].symbol;
    auto old=decomposed.find(l);if(old!=decomposed.end())return old->second;
    Theorem d=theory_retain(sub1(c.definition,lists[t].definition,lists[t].definition,source.definition));decomposed[l]=d;return d;
}

Theorem constant_laws(Symbol s){TheoryNode n=theory_node(s);if(n.constant)return n.constant;
    require(n.definition!=0,"closed definition expected");ThmBody h=*get_thm(n.definition);
    Theorem a=constant_laws(h.x),b=h.y==h.x?a:constant_laws(h.y),t=theory_reserve(2);
    sub2(n.definition,a,b,n.definition,t);sub2(n.definition,a+1,b+1,n.definition,t+1);theory_constant(s,t);return t;}
Theorem constant_at(Theorem laws,Symbol l){Theorem t=theory_scratch_reserve(3);subst_const(laws,l,l,t,t+1);return t;}
// Pull back a constant application through an already-proved truth value.
// If True = p(a,b), then True = True(p,p), evaluated using that fact and
// True = True(True,True), yields True = True(a,b) in one SUB2.
// The generic constant instances are prepared once per predicate, not per list.
std::map<Symbol,Theorem> truth_preimages;
Theorem true_self=0;
uint64_t close_preparation=0;
Theorem true_at_fact(Theorem fact){
    ThmBody h=*get_thm(fact);require(h.out==boolean.True,"closing truth premise");
    auto old=truth_preimages.find(h.f);
    if(old==truth_preimages.end()){
        uint64_t start=record_proof_input_steps();
        Theorem law=theory_retain(constant_at(boolean.true_constant,h.f));
        if(!true_self)true_self=theory_retain(constant_at(boolean.true_constant,boolean.True));
        old=truth_preimages.emplace(h.f,law).first;close_preparation+=record_proof_input_steps()-start;
    }
    return sub2(old->second,fact,fact,true_self);
}
struct Flip {unsigned compiled,delta,perm,mask,prev,sw;Symbol symbol;Theorem base;std::array<unsigned,4> next,color;std::array<Theorem,4> shape,law;};
std::vector<Flip> flips;std::unordered_map<uint64_t,unsigned> flip_index;
unsigned flip_id(unsigned d,unsigned p,unsigned m,unsigned c=0,unsigned sw=0){
    if(compiled_flips){unsigned seen=0;for(unsigned a=0;a<4;++a)seen|=1u<<((p>>(2*a))&3);
        require(p<256&&seen==15,"palette permutation");}
    if(edge_traces)c=sw=0;
    if(tail_sharing&&!m){unsigned effective=0;for(unsigned a=0;a<4;++a)effective|=((p>>(2*(a^(sw?d:0))))&3)<<(2*a);
        p=effective;d=1;c=sw=0;}
    uint64_t key=((uint64_t(m)*3+d-1)*256+p)*8+c*2+sw;
    auto it=flip_index.find(key);if(it!=flip_index.end())return it->second;
    require(!recording,"unprepared flip state");unsigned id=flips.size();Flip s{};s.delta=d;s.perm=p;s.mask=m;s.prev=c;s.sw=sw;if(compiled_flips){s.compiled=four_color_flip(flip_definitions,d,p,m);s.symbol=four_color_flip_view(flip_definitions,s.compiled).symbol;}else s.symbol=(tail_sharing&&!m&&p==228)?Symbol(X):theory_opaque("experiment.flipState");flips.push_back(s);flip_index[key]=id;return id;}
void prepare_flips(){
    for(size_t i=0;i<flips.size();++i){Flip s=flips[i];
        if(s.symbol==X){flips[i].base=theory_reserve(1);require(rule_proj1(boolean.False,boolean.False,flips[i].base),"empty identity tail");continue;}
        if(!compiled_flips)flips[i].base=assume(boolean.False,s.symbol,boolean.False,boolean.False,"flip-empty");
        for(unsigned c=0;c<4;++c){unsigned next,result;
            if(edge_traces){bool active=c<3&&c+1!=s.delta;unsigned e=(c+1)^((active&&(s.mask&1))?s.delta:0);
                next=flip_id(s.delta,s.perm,active?s.mask>>1:s.mask);
                result=c==3?3:((s.perm>>(2*e))&3)-1;
                require(result<4,"trace palette result");
            }else{unsigned diff=s.prev^c;bool active=diff&&diff!=s.delta;
                unsigned sw=s.sw^(active&&(s.mask&1));next=flip_id(s.delta,s.perm,active?s.mask>>1:s.mask,c,sw);
                result=(s.perm>>(2*(c^(sw?s.delta:0))))&3;}
            Symbol f=flips[next].symbol;
            Theorem shape=def(cons[result],f,f);Theorem law=compiled_flips?0:assume(out(shape),s.symbol,cons[c],cons[c],"flip-cons");
            flips[i].next[c]=next;flips[i].color[c]=result;flips[i].shape[c]=shape;flips[i].law[c]=law;
        }
    }
}
struct Counter {unsigned compiled,delta;int len,remaining,prev;Symbol symbol;Theorem base;std::array<unsigned,4> next;std::array<Theorem,4> law;};
std::vector<Counter> counters;std::map<std::tuple<unsigned,int,int,int>,unsigned> counter_index;
unsigned count_id(unsigned d,int len,int rem,int prev=4){
    if(edge_traces&&prev==4)prev=0;
    if(len<0||rem<0){d=0;len=rem=prev=0;}
    auto key=std::make_tuple(d,len,rem,prev);auto it=counter_index.find(key);if(it!=counter_index.end())return it->second;
    require(!recording,"unprepared counter state");unsigned id=counters.size();Counter s{};s.delta=d;s.len=len;s.remaining=rem;s.prev=prev;if(proved_counts){s.compiled=four_color_count(count_definitions,d,len,rem,prev);s.symbol=four_color_count_view(count_definitions,s.compiled).symbol;}else s.symbol=theory_opaque("experiment.countState");counters.push_back(s);counter_index[key]=id;return id;}
void prepare_counts(){
    for(size_t i=0;i<counters.size();++i){Counter s=counters[i];bool ok=s.delta&&s.len==0&&(edge_traces?(s.prev==0&&s.remaining==0):(s.prev>0&&s.prev<4&&s.remaining==int(unsigned(s.prev)!=s.delta)));
        if(!proved_counts)counters[i].base=assume(ok?boolean.True:boolean.False,s.symbol,boolean.False,boolean.False,"count-empty");
        for(int c=0;c<4;++c){unsigned next;
            if(edge_traces){if(!s.delta||!s.len||c==3)next=count_id(0,-1,-1);
                else next=count_id(s.delta,s.len-1,s.remaining-(unsigned(c+1)!=s.delta),s.prev^(c+1));}
            else if(!s.delta||!s.len||c==s.prev||(s.prev==4&&c!=0))next=count_id(0,-1,-1);
            else next=count_id(s.delta,s.len-1,s.remaining-(s.prev==4?0:((unsigned(s.prev)^unsigned(c))!=s.delta)),c);
            counters[i].next[c]=next;if(!proved_counts)counters[i].law[c]=assume(counters[next].symbol,s.symbol,cons[c],cons[c],"count-cons");
        }
    }
}
struct Move {unsigned mask,perm,target,flip;Theorem leaf;};
struct Boundary {std::string word;unsigned rank,delta,k,list,rule;bool target;std::vector<Move> moves;Symbol atom;Theorem atom_def,good_def,fact;};
std::vector<Boundary> boundaries;
// Untrusted representation planner. The proof still checks every concrete
// transducer application. A single position layout is shared by all lists,
// so no conversion is needed when a flip returns a previously proved list.
void choose_block_layout(unsigned width){
    struct Request {uint64_t suffix;unsigned d,perm,mask;};
    std::vector<Request> requests[14];
    for(const auto& b:boundaries)if(b.rank){
        uint64_t edges=0;for(unsigned i=0;i<width;++i)
            edges|=uint64_t(((b.word[i]-'0')^(b.word[(i+1)%width]-'0'))-1)<<(2*i);
        for(const auto& m:b.moves){unsigned mask=m.mask;
            for(unsigned pos=0;pos<width;++pos){
                requests[pos].push_back({edges>>(2*pos),mask?b.delta:1,m.perm,mask});
                if(((edges>>(2*pos))&3)+1!=b.delta)mask>>=1;
            }
        }
    }
    uint64_t costs[14][7]{};
    for(unsigned pos=0;pos<width;++pos)for(unsigned len=1;len<=6&&pos+len<=width;++len){
        std::unordered_set<uint64_t> cells,recipes,identities;
        for(auto r:requests[pos]){
            if(!r.mask&&r.perm==228){identities.insert(r.suffix);continue;}
            uint64_t state=uint64_t(r.mask)|(uint64_t(r.perm)<<14)|(uint64_t(r.d)<<22);
            cells.insert((state<<28)|r.suffix);
            unsigned mask=r.mask;
            for(unsigned off=0;off+1<len;++off){
                if(!mask&&r.perm==228)break;
                unsigned size=len-off;uint64_t prefix=(r.suffix>>(2*off))&((1ull<<(2*size))-1);
                uint64_t st=uint64_t(mask)|(uint64_t(r.perm)<<14)|(uint64_t(mask?r.d:1)<<22);
                recipes.insert((st<<16)|(uint64_t(size)<<12)|prefix);
                if(((r.suffix>>(2*off))&3)+1!=r.d)mask>>=1;
            }
        }
        costs[pos][len]=2*cells.size()+4*recipes.size()+identities.size();
    }
    uint64_t best[15]{};unsigned lengths[14]{};
    for(unsigned pos=width;pos--;){best[pos]=UINT64_MAX;
        for(unsigned len=1;len<=6&&pos+len<=width;++len){uint64_t cost=costs[pos][len]+best[pos+len];
            if(cost<best[pos]){best[pos]=cost;lengths[pos]=len;}}}
    layout_estimate=best[0];
    for(unsigned pos=0;pos<width;pos+=lengths[pos])block_layout.push_back(lengths[pos]);
    std::cerr<<"Adaptive block layout";for(unsigned len:block_layout)std::cerr<<' '<<len;
    std::cerr<<"; estimated flip work "<<best[0]<<'\n';
}

struct Tree {Symbol symbol;Theorem definition;int leaf=-1;unsigned left=0,right=0;};
struct Rule {Symbol moves=0;unsigned cover=0;Theorem cover_guard=0;unsigned counter,root;Theorem law;std::vector<Tree> tree;};
std::vector<Rule> rules;std::map<std::vector<unsigned>,unsigned> rule_index;
unsigned tree_build(std::vector<Tree>& tree,const std::vector<Symbol>& leaves,unsigned lo,unsigned hi){
    Tree t{};if(hi-lo==1){t.symbol=leaves[lo];t.leaf=lo;}
    else{unsigned mid=(lo+hi)/2;t.left=tree_build(tree,leaves,lo,mid);t.right=tree_build(tree,leaves,mid,hi);
        t.definition=def(boolean.And,tree[t.left].symbol,tree[t.right].symbol);t.symbol=out(t.definition);}
    unsigned id=tree.size();tree.push_back(t);return id;
}
void validate_cover(unsigned k,const std::vector<Move>& moves){
    require(k&&k<=7&&!moves.empty(),"nonempty cover");unsigned bound=1u<<(2*k);
    for(const auto& m:moves){require(m.mask&&m.mask<bound&&(__builtin_popcount(m.mask)%2==0),"flip mask range/parity");
        unsigned seen=0;for(unsigned c=0;c<4;++c)seen|=1u<<((m.perm>>(2*c))&3);require(seen==15&&m.perm<256,"palette permutation");}
    if(cover_definitions)return; // Coverage itself is checked by the kernel provider.
    std::vector<unsigned> stack;std::vector<std::pair<unsigned,unsigned>> chords;
    std::function<void(unsigned,unsigned)> visit=[&](unsigned p,unsigned opens){
        if(p==2*k){bool covered=false;for(const auto& m:moves){bool ok=true;for(auto [a,b]:chords)ok&=((m.mask>>a)&1)==((m.mask>>b)&1);covered|=ok;}require(covered,"incomplete matching cover");return;}
        if(opens<k){stack.push_back(p);visit(p+1,opens+1);stack.pop_back();}
        if(!stack.empty()){unsigned a=stack.back();stack.pop_back();chords.emplace_back(a,p);visit(p+1,opens);chords.pop_back();stack.push_back(a);}
    };visit(0,0);
}
unsigned prepare_rule(Boundary& b,unsigned width){
    std::vector<unsigned> key={b.delta,b.k,width};for(auto& m:b.moves){key.push_back(m.mask);key.push_back(m.perm);}
    auto it=rule_index.find(key);if(it!=rule_index.end())return it->second;
    validate_cover(b.k,b.moves);Rule r{};r.counter=count_id(b.delta,width,2*b.k);
    std::vector<Symbol> leaves={counters[r.counter].symbol};
    for(auto& m:b.moves){Symbol f=flips[m.flip].symbol;m.leaf=def(good,f,f);leaves.push_back(out(m.leaf));}
    if(compiled_flips&&cover_definitions){Tree root{};root.left=tree_build(r.tree,leaves,0,1);root.right=tree_build(r.tree,leaves,1,leaves.size());
        root.definition=def(boolean.And,r.tree[root.left].symbol,r.tree[root.right].symbol);root.symbol=out(root.definition);
        r.root=r.tree.size();r.tree.push_back(root);
    }else r.root=tree_build(r.tree,leaves,0,leaves.size());
    Symbol p=r.tree[r.root].symbol;
    if(cover_definitions){std::vector<unsigned> masks;for(auto& m:b.moves)masks.push_back(m.mask);
        r.cover=cover_definitions->request(b.k,std::move(masks));Symbol c=cover_definitions->covers[r.cover].closed;
        if(sufficient){std::vector<std::array<unsigned,2>> moves;for(auto& m:b.moves)moves.push_back({m.mask,m.perm});r.moves=sufficient->moves(moves);}
        else {r.cover_guard=def(boolean.And,c,p);
        r.law=assume(out(r.cover_guard),boolean.And,good,out(r.cover_guard),"sufficient-flips conditional on checked Catalan cover (semantic bridge pending)");}
    }else r.law=assume(p,boolean.And,good,p,"sufficient-flips (universal input list)");
    unsigned id=rules.size();rules.push_back(std::move(r));rule_index.emplace(std::move(key),id);return id;
}
// Derived during recording from the prepared one-label equations. Edge count
// equations and generic program induction interfaces are ordinary proofs,
// unless the legacy --admitted-flips experiment is explicitly requested.
// law: Q = f(Pin,Pin); shape: Q = Pout(end,end), or Pout(X,Y)
// when end is X. Concrete lists are defined directly with Pin/Pout constructors.
struct BlockRule {unsigned end,output;Theorem law,shape;};
std::map<std::pair<unsigned,unsigned>,BlockRule> block_rules;
BlockRule block_rule(unsigned f,unsigned c){auto key=std::make_pair(f,c);auto it=block_rules.find(key);if(it!=block_rules.end())return it->second;
    uint64_t before=record_proof_input_steps(),nested_before=block_preparation;ScratchMark mark=theory_scratch_mark();Constructor ctor=constructors[c];Flip s=flips[f];BlockRule r{};
    if(s.symbol==X){r.end=f;r.output=c;r.law=theory_scratch_reserve(1);r.shape=theory_scratch_reserve(1);
        require(rule_proj1(ctor.symbol,ctor.symbol,r.law)&&rule_refl(ctor.symbol,r.shape),"identity block recipe");}
    else if(ctor.len==1){r={s.next[c],s.color[c],s.law[c],s.shape[c]};}
    else{auto tail=block_rule(s.next[ctor.head],ctor.tail);
        r.end=tail.end;r.output=make_constructor(s.color[ctor.head],tail.output);
        Theorem q=def(cons[s.color[ctor.head]],out(tail.law),out(tail.law));
        Theorem h=sub2(s.shape[ctor.head],tail.law,tail.law,q);
        r.law=sub1(s.law[ctor.head],ctor.definition,ctor.definition,h);
        r.shape=sub2(constructors[r.output].definition,tail.shape,tail.shape,q);
    }
    r.law=theory_retain(r.law);r.shape=theory_retain(r.shape);theory_scratch_reset(mark);
    block_rules[key]=r;block_preparation+=record_proof_input_steps()-before-(block_preparation-nested_before);return r;}
struct CountRule {unsigned end;Theorem law;};
std::map<std::pair<unsigned,unsigned>,CountRule> count_rules;
CountRule count_rule(unsigned f,unsigned c){auto key=std::make_pair(f,c);auto it=count_rules.find(key);if(it!=count_rules.end())return it->second;
    uint64_t before=record_proof_input_steps(),nested_before=count_preparation;ScratchMark mark=theory_scratch_mark();auto ctor=constructors[c];auto state=counters[f];CountRule r{};
    if(ctor.len==1)r={state.next[c],state.law[c]};
    else{auto tail=count_rule(state.next[ctor.head],ctor.tail);r.end=tail.end;r.law=sub1(state.law[ctor.head],ctor.definition,ctor.definition,tail.law);}
    r.law=theory_retain(r.law);theory_scratch_reset(mark);count_rules[key]=r;count_preparation+=record_proof_input_steps()-before-(count_preparation-nested_before);return r;}
struct Cached {uint64_t key=UINT64_MAX;};
std::vector<Cached> cache,count_cache;Theorem cache_pool,count_pool;
uint64_t eval_requests=0,eval_hits=0,eval_cells=0;
uint64_t hashkey(uint64_t x){x^=x>>30;x*=UINT64_C(0xbf58476d1ce4e5b9);x^=x>>27;x*=UINT64_C(0x94d049bb133111eb);return x^(x>>31);}
Theorem evaluate_flip(unsigned f,unsigned l){
    ++eval_requests;if(!l)return flips[f].base;
    if(flips[f].symbol==X){++identity_tails;Theorem t=theory_scratch_reserve(1);
        require(rule_proj1(lists[l].symbol,lists[l].symbol,t),"identity tail projection");return t;}
    uint64_t key=(uint64_t(f)<<32)|l;size_t bucket=cache.empty()?0:hashkey(key)%cache.size();
    if(!cache.empty()&&cache[bucket].key==key){++eval_hits;return cache_pool+bucket;}
    ScratchMark mark=theory_scratch_mark();const Flip& s=flips[f];List source=lists[l];
    BlockRule r=block_size==1?BlockRule{s.next[source.head],s.color[source.head],s.law[source.head],s.shape[source.head]}:block_rule(f,source.head);
    bool identity_end=block_size>1&&flips[r.end].symbol==X&&out(r.law)==constructors[r.output].symbol;
    Theorem tail=identity_end?0:evaluate_flip(r.end,source.tail);Symbol tail_symbol=identity_end?lists[source.tail].symbol:out(tail);
    // Every output tail is a real interned list. Intern by symbol, without
    // trusting any input's declared target. Kernel steps check the conversion.
while(eval_indexed<lists.size()){symbol_to_list[lists[eval_indexed].symbol]=eval_indexed;++eval_indexed;}
    auto ti=symbol_to_list.find(tail_symbol);require(ti!=symbol_to_list.end(),"flip output list");
    unsigned result=prepend(r.output,ti->second);
    Theorem h=identity_end?lists[result].definition:sub2(r.shape,tail,tail,lists[result].definition);
    Theorem dest=cache.empty()?theory_scratch_reserve(1):cache_pool+bucket;
    sub1(r.law,source.definition,source.definition,h,dest);++eval_cells;if(block_size>1)++block_applications;
    if(!cache.empty()){cache[bucket].key=key;theory_scratch_reset(mark);return dest;}
    return theory_scratch_return(mark,dest);
}
Theorem evaluate_count(unsigned f,unsigned l){if(!l)return counters[f].base;
    uint64_t key=(uint64_t(f)<<32)|l;size_t bucket=count_cache.empty()?0:hashkey(key)%count_cache.size();
    if(!count_cache.empty()&&count_cache[bucket].key==key){++count_hits;return count_pool+bucket;}
    ScratchMark mark=theory_scratch_mark();const auto& c=counters[f];List s=lists[l];
    CountRule r=block_size==1?CountRule{c.next[s.head],c.law[s.head]}:count_rule(f,s.head);
    Theorem tail=evaluate_count(r.end,s.tail);Theorem dest=count_cache.empty()?theory_scratch_reserve(1):count_pool+bucket;
    sub1(r.law,s.definition,s.definition,tail,dest);
    if(!count_cache.empty()){count_cache[bucket].key=key;theory_scratch_reset(mark);return dest;}
    return theory_scratch_return(mark,dest);
}
Theorem and_tt=0;
Theorem join(const std::vector<Tree>& tree,unsigned root,const std::vector<Theorem>& facts){
    const auto& t=tree[root];if(t.leaf>=0)return facts[t.leaf];ScratchMark mark=theory_scratch_mark();
    Theorem a=join(tree,t.left,facts),b=join(tree,t.right,facts);return theory_scratch_return(mark,sub2(t.definition,a,b,and_tt));
}
Theorem guard_laws,good_identity=0;
MeetDescent descent;
void seeds(unsigned root,const std::vector<Tree>& tree,const std::vector<unsigned>& ids,Theorem premise){
    ScratchMark mark=theory_scratch_mark();const auto& t=tree[root];
    if(t.leaf>=0){auto& b=boundaries[ids[t.leaf]];Theorem eq=proof_equation_symm(premise);
        Theorem imp=bool_implies_intro(guard,b.atom,eq),h=constant_at(guard_laws,lists[b.list].symbol);
        sub2(theory_node(good).definition,h,b.atom_def,imp,b.fact);
    }else{Theorem both=meet_descend_both(&descent,premise,t.definition);seeds(t.left,tree,ids,both);seeds(t.right,tree,ids,both+1);}
    theory_scratch_reset(mark);
}

std::map<Symbol,unsigned> ids;size_t uncons_indexed=0;
std::map<Symbol,Theorem> decomposed;
std::unordered_map<Symbol,unsigned> symbol_to_list;size_t eval_indexed=0;
bool batch=false,raw=false;size_t capacity=65536;
unsigned width=0,count=0,seed_root=0,final_root=0;
std::string diagram_path,lrat_path,prefix;TheoremMetadata* metadata_ptr=nullptr;
Clock::time_point started,prepared;Theorem prefix_slots=0;Symbol challenge=0;
std::vector<unsigned> seed_ids,target_ids;std::vector<Tree> seed_tree,final_tree;
DiagramContext* diagram_context=nullptr;
std::string structure_path;StructureProof* structure=nullptr;Theorem structure_fact=0;
StructureSourceStore source_facts;
bool semantic_candidate=false;
bool occurrence_exclusion=false;
Theorem occurrence_fact=0;
uint64_t occurrence_calls=0;
fourcolor::OccurrenceClosureCost occurrence_cost;
std::string bound_path;
fourcolor::ExclusionCatalog* exclusion_catalog=nullptr;
StructureProof* bound_proof=nullptr;
GroundCheckFamily bound_family{};
uint64_t bound_calls=0;
size_t bound_schemas=0,bound_admissions=0;
Theorem bound_fact=0;
std::string reflection_path;
StructureProof* reflection_proof=nullptr;
GroundCheckFamily reflection_family{};
uint64_t reflection_calls=0;
size_t reflection_schemas=0,reflection_admissions=0;
Theorem reflection_fact=0;
Theorem candidate_fact=0;
fourcolor::CandidateInputCost candidate_cost;
uint64_t candidate_calls=0;
uint64_t boundary_library_calls=0;
uint64_t occurrence_library_calls=0;
size_t structural_schemas=0,structural_admissions=0;
uint64_t structural_calls=0,assembly_calls=0;Symbol coloring_challenge=0;
std::vector<Tree> assembly_tree;unsigned assembly_root=0;TheoryRoots* assembly_roots=nullptr;
Symbol prepare(int argc,char** argv,TheoremMetadata& metadata,bool isBatch){
    batch=isBatch;metadata_ptr=&metadata;active_experiment=this;
    diagram_context=diagram_context_create();diagram_context_select(diagram_context);
    if(const char* setting=getenv("MICROMATH_DIAGRAM_SEMANTIC")){
        require(std::string(setting)=="0"||std::string(setting)=="1","semantic diagram option is 0 or 1");
        semantic_candidate=*setting=='1';
    }
    if(const char* setting=getenv("MICROMATH_DIAGRAM_EXCLUSION")){
        require(std::string(setting)=="0"||std::string(setting)=="1","diagram exclusion option is 0 or 1");
        occurrence_exclusion=*setting=='1';semantic_candidate|=occurrence_exclusion;
    }
    if(const char* setting=getenv("MICROMATH_DIAGRAM_BOUND")){
        bound_path=setting;
        if(!bound_path.empty())occurrence_exclusion=semantic_candidate=true;
    }
    if(const char* setting=getenv("MICROMATH_DIAGRAM_REFLECTION")){
        reflection_path=setting;
        if(!reflection_path.empty())occurrence_exclusion=semantic_candidate=true;
    }

    if(argc<3){std::cerr<<"Usage: flip-certificate INPUT.witness PREFIX [--raw] [--admitted-counts] [--admitted-flips] [--admitted-compatibility] [--admitted-native] [--admitted-covers] [--admitted-rules] [--cache N] [--tail-sharing] [--edge-traces] [--block-size N | --block-layout N,... | --adaptive-blocks] [--count-cache N] [--diagram BUNDLE --lrat PROOF [--structure INPUT]]\nEXPERIMENTAL assumed interfaces; proves seed-goodness implies target-goodness.\n";throw std::runtime_error("missing arguments");}
    bool admitted_counts=false,admitted_flips=false,admitted_compatibility=false,admitted_native=false,admitted_covers=false,admitted_rules=false;for(int i=3;i<argc;++i){std::string a=argv[i];if(a=="--structure"&&i+1<argc)structure_path=argv[++i];else if(a=="--diagram"&&i+1<argc)diagram_path=argv[++i];else if(a=="--lrat"&&i+1<argc)lrat_path=argv[++i];else if(a=="--count-cache"&&i+1<argc){count_capacity=std::stoul(argv[++i]);require(count_capacity<=1048576,"bounded counter cache");}else if(a=="--block-size"&&i+1<argc){block_size=std::stoul(argv[++i]);require(block_size>=1&&block_size<=6,"block size 1..6");}else if(a=="--adaptive-blocks")adaptive_blocks=true;else if(a=="--block-layout"&&i+1<argc){std::istringstream values(argv[++i]);std::string v;while(std::getline(values,v,',')){unsigned n=std::stoul(v);require(n>=1&&n<=6,"layout block length 1..6");block_layout.push_back(n);}}else if(a=="--admitted-rules")admitted_rules=true;else if(a=="--admitted-covers")admitted_covers=true;else if(a=="--admitted-native")admitted_native=true;else if(a=="--admitted-compatibility")admitted_compatibility=true;else if(a=="--admitted-flips")admitted_flips=true;else if(a=="--admitted-counts")admitted_counts=true;else if(a=="--edge-traces")edge_traces=true;else if(a=="--tail-sharing")tail_sharing=true;else if(a=="--raw")raw=true;else if(a=="--cache"&&i+1<argc)capacity=std::stoull(argv[++i]);else throw std::runtime_error("unknown option");}
    if(batch&&!structure_path.empty())occurrence_exclusion=semantic_candidate=true;
    require(structure_path.empty()||!diagram_path.empty(),"structure assembly requires a diagram");
    require(!semantic_candidate||!structure_path.empty(),"semantic candidate requires structural data");
    require(!batch||(bound_path.empty()&&reflection_path.empty()),"batch consumers are prepared once, outside per-graph compilation");
    require(diagram_path.empty()==lrat_path.empty(),"diagram and LRAT together");require(diagram_path.empty()||edge_traces,"diagram uses XOR edge traces");require(capacity<=1048576,"bounded flip cache");started=Clock::now();
    std::ifstream input(argv[1]);std::string magic;require(bool(input>>magic>>width>>count)&&magic=="UMFLIP1"&&width>=2&&width<=14&&count&&count<=200000,"witness header");
    std::map<std::string,unsigned> index;
    for(unsigned i=0;i<count;++i){Boundary b{};unsigned target,n;
        require(bool(input>>b.word>>b.rank>>target>>b.delta>>b.k>>n)&&b.word.size()==width&&target<2&&n<=429,"boundary record");
        require(b.word[0]=='0'&&std::all_of(b.word.begin(),b.word.end(),[](char c){return c>='0'&&c<='3';}),"boundary colors");b.target=target;
        require(!index.count(b.word),"duplicate boundary");require((b.rank==0)==(n==0),"seed or derived boundary");
        if(n)require(b.delta>=1&&b.delta<=3&&b.k>=1&&b.k<=7,"direction and count");
        for(unsigned j=0;j<n;++j){Move m{};std::string targetword;require(bool(input>>m.mask>>m.perm>>targetword),"move record");auto it=index.find(targetword);
            require(it!=index.end()&&boundaries[it->second].rank<b.rank,"earlier predecessor required");m.target=it->second;b.moves.push_back(m);}
        index.emplace(b.word,i);boundaries.push_back(std::move(b));
    }
    std::string extra;require(!(input>>extra)&&input.eof(),"end of witness");
    if(adaptive_blocks){require(block_layout.empty()&&edge_traces&&tail_sharing,"adaptive edge layout options");auto planning=Clock::now();choose_block_layout(width);layout_seconds=std::chrono::duration<double>(Clock::now()-planning).count();}
    if(!block_layout.empty()){unsigned sum=0;for(unsigned n:block_layout)sum+=n;require(sum==width,"block layout covers boundary");block_size=*std::max_element(block_layout.begin(),block_layout.end());}
    proved_counts=edge_traces&&!admitted_counts;compiled_flips=proved_counts&&!admitted_flips&&tail_sharing;
    if(!batch)require(init(),"kernel initialization");
    if(proved_counts||!diagram_path.empty()){
        if(batch){
            definition_state=batch_library.state;count_definitions=batch_library.scans;
            flip_definitions=batch_library.flips;cover_definitions=batch_library.covers;
            require(proved_counts&&compiled_flips&&!admitted_covers&&!admitted_rules,"batch requires proved interfaces");
        }else{
        axioms_init();size_t n;const AxiomIdentifier* ids=axiom_identifiers(&n);
        for(size_t i=0;i<n;++i)if(!ids[i].theorem)require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"scan foundation identifiers");
        prover_library_attach(&metadata);definition_state=prover_definitions_begin(&metadata);
        if(proved_counts)count_definitions=four_color_scans_begin(definition_state,width);
        if(proved_counts&&!admitted_covers)cover_definitions=new fourcolor::CoverDefinitions(definition_state);
        if(compiled_flips)flip_definitions=four_color_flips_begin(definition_state,count_definitions);
        }
    }else axioms_init_bool();
    for(unsigned c=0;c<4;++c)cons[c]=proved_counts?four_color_scan_cons(count_definitions,c):theory_opaque("experiment.consColor");
    for(unsigned c=0;c<4;++c)constructors.push_back({cons[c],0,c,0,1});
    lists.push_back({boolean.False,0,0,0});raw_good=theory_opaque("experiment.rawGood");
    std::vector<Symbol> seed_atoms;
    for(unsigned i=0;i<count;++i){auto& b=boundaries[i];b.list=list_word(b.word);
        // Diagram goodness is defined after the seed predicates are known.
        // Do not allocate an unused residual-good atom for every boundary.
        if(diagram_path.empty()){b.atom_def=def(raw_good,lists[b.list].symbol,lists[b.list].symbol);b.atom=out(b.atom_def);}
        if(!b.rank){seed_ids.push_back(i);if(diagram_path.empty())seed_atoms.push_back(b.atom);}if(b.target)target_ids.push_back(i);}
    require(!seed_ids.empty()&&!target_ids.empty(),"seeds and targets required");
    prefix=argv[2];inventory=fopen((prefix+".assumptions").c_str(),"w");require(inventory!=nullptr,"assumption inventory");
    fputs("EXPERIMENTAL generic interfaces; no concrete seed or target facts admitted.\n",inventory);
    Symbol diagram_challenge=0;
    if(diagram_path.empty()){
        seed_root=tree_build(seed_tree,seed_atoms,0,seed_atoms.size());guard=seed_tree[seed_root].symbol;
        guard_laws=constant_laws(guard);good=node(boolean.Impl,guard,raw_good);
    }else{
        good=raw_good;guard=boolean.True;
        diagram_extension_setup(definition_state);
        if(proved_counts&&!admitted_native)diagram_native_setup(definition_state,count_definitions);
        if(proved_counts&&!admitted_compatibility)diagram_compatibility_setup(definition_state,count_definitions);
        diagram_setup(diagram_path,good,cons,batch_admit,batch_uncons);
        for(unsigned i:seed_ids)diagram_seed_prepare(boundaries[i].word);
        diagram_challenge=diagram_prepare(&good);
    }
    compiled_rules=compiled_flips&&cover_definitions&&!admitted_rules;
    if(compiled_rules)sufficient=new fourcolor::SufficientFlips(definition_state,count_definitions,flip_definitions,cover_definitions,good,batch_admit,diagram_path.empty()?nullptr:diagram_global_interfaces());
    // Matching coverage ignores palette and mask complement. Group equal
    // restrictions before constructing premise trees, preserving actual moves.
    for(auto& b:boundaries)if(b.rank){unsigned mask=(1u<<(2*b.k))-1;
        // Complementing selected active ports and composing the palette with
        // their global color exchange yields the same concrete recoloring.
        // This is only a proposed witness transformation: the existing kernel
        // counter/flip evaluations still check its result against m.target.
        if(edge_traces)for(auto& m:b.moves)if((mask^m.mask)<m.mask){
            unsigned palette=0;for(unsigned c=0;c<4;++c){unsigned e=c&&c!=b.delta?c^b.delta:c;
                palette|=((m.perm>>(2*e))&3)<<(2*c);}
            m.mask^=mask;m.perm=palette;
        }
        std::sort(b.moves.begin(),b.moves.end(),[mask](const Move&a,const Move&b){
            return std::make_tuple(std::min(a.mask,mask^a.mask),a.mask,a.perm)<std::make_tuple(std::min(b.mask,mask^b.mask),b.mask,b.perm);
        });
    }
    for(auto& b:boundaries)if(b.rank){for(auto& m:b.moves)m.flip=flip_id(b.delta,m.perm,m.mask);b.rule=prepare_rule(b,width);
        // Reused rules still need their leaf definition handles.
        for(auto& m:b.moves)m.leaf=def(good,flips[m.flip].symbol,flips[m.flip].symbol);}
    prepare_flips();prepare_counts();
    if(!diagram_path.empty()&&compiled_rules&&proved_counts&&compiled_flips&&cover_definitions&&diagram_global_interfaces()&&!admitted_compatibility&&!admitted_native){
        size_t audited=diagram_audit_admissions(admitted_theorems);global_admission_audit=audited;
        if(audited)fprintf(inventory,"AUDIT global-only %zu admissions; no concrete graph/seed/color dependencies\n",audited);
        if(audited)theorem_metadata_add_property(&metadata,"experiment.globalAdmissionAudit",audited);
    }
    require(!fclose(inventory),"close assumptions");
    good_identity=theory_retain(proof_instantiate(boolean.identity,good,Y));
    and_tt=theory_retain(proof_instantiate(boolean.identity,boolean.True,Y));
    descent=meet_prepare_descent();
    std::vector<Symbol> target_atoms;
    for(auto& b:boundaries)b.good_def=def(good,lists[b.list].symbol,lists[b.list].symbol);
    for(unsigned i:target_ids)target_atoms.push_back(out(boundaries[i].good_def));
    final_root=tree_build(final_tree,target_atoms,0,target_atoms.size());challenge=diagram_path.empty()?final_tree[final_root].symbol:diagram_challenge;
    coloring_challenge=challenge;
    if(!structure_path.empty()){
        const size_t expected_color_audit=0;
        if(global_admission_audit!=expected_color_audit)
            fprintf(stderr,"Structure coloring admission audit: expected %zu, got %zu\n",expected_color_audit,global_admission_audit);
        require(global_admission_audit==expected_color_audit,"structure assembly requires globally audited coloring interfaces");
        if(structure)structure_prepare_graph_data(structure,structure_path,diagram_encoding_code(),diagram_encoding_contracts());
        else structure=structure_prepare(definition_state,metadata,structure_path,prefix+".structure",true,true,diagram_encoding_code(),diagram_encoding_contracts(),"","",semantic_candidate,false,false,semantic_candidate,semantic_candidate,batch?batch_admit:nullptr);
        structure_set_source_store(structure,&source_facts);
        std::vector<Symbol> parts={structure_challenge(structure),coloring_challenge};
        assembly_root=tree_build(assembly_tree,parts,0,parts.size());challenge=assembly_tree[assembly_root].symbol;
        if(semantic_candidate)challenge=diagram_candidate_challenge(structure);
        if(occurrence_exclusion)challenge=unary(require_configuration_excluded(definition_state),structure_occurrence_input(structure).data);
        if(!bound_path.empty()||!reflection_path.empty())
            exclusion_catalog=new fourcolor::ExclusionCatalog(definition_state);
        if(!reflection_path.empty()){
            reflection_family={"closed-reflection","UM4CT-REFLECTION-1",RF_OPS,RF_CHECK,RF_CONCLUSION,four_color_reflection_require,four_color_reflection_name,four_color_reflection_fold};
            reflection_family.exclusion=fourcolor::ExclusionCatalog::resolve;reflection_family.exclusion_data=exclusion_catalog;
            reflection_proof=ground_check_prepare(definition_state,metadata,reflection_path,prefix+".reflection",&reflection_family,true);
            reflection_schemas=structure_schema_count(reflection_proof);reflection_admissions=structure_admission_count(reflection_proof);
            challenge=structure_challenge(reflection_proof);
        }
        if(!bound_path.empty()){
            bound_family={"closed-guarded-bound","UM4CT-GUARDED-BOUND-1",GB_OPS,GB_CHECK,GB_MAP_CONCLUSION,four_color_guarded_bound_require,four_color_guarded_bound_name,four_color_guarded_bound_fold};
            bound_family.intermediate=GB_INTERMEDIATE;
            if(std::getenv("UM4CT_SEMANTIC_BOUNDS"))bound_family=semantic_bound_family(true);
            bound_family.source_check=GB_QM_BASE+QZ_CHECK;bound_family.source_local=GB_QM_BASE+QZ_LOCAL;
            bound_family.source_store=&source_facts;
            bound_family.exclusion=fourcolor::ExclusionCatalog::resolve;bound_family.exclusion_data=exclusion_catalog;
            bound_proof=ground_check_prepare(definition_state,metadata,bound_path,prefix+".bound",&bound_family,true);
            bound_schemas=structure_schema_count(bound_proof);bound_admissions=structure_admission_count(bound_proof);
            challenge=structure_challenge(bound_proof);
        }
        assembly_roots=theory_roots(&challenge,1);
        theorem_metadata_add_property(&metadata,"experiment.combinedGlobalSchemas",global_admission_audit+structure_schema_count(structure)+bound_schemas+reflection_schemas);
    }
    if(!batch){
        theorem_metadata_add_name(&metadata,good,"experimentalGuardedGood");
        theorem_metadata_add_name(&metadata,raw_good,"experimentalRawGood");
        theorem_metadata_add_name(&metadata,guard,"seedHypothesis");
        theorem_metadata_add_property(&metadata,"experiment.admittedSchemas",assumptions);
        if(edge_traces)theorem_metadata_add_property(&metadata,"experiment.edgeTraces",1);
    }
    prepared=Clock::now();prefix_slots=get_thm_used_space();
    return challenge;
}
Theorem prove(){
    auto proof_started=Clock::now();
    active_experiment=this;diagram_context_select(diagram_context);
    uint64_t generation_start=record_proof_input_steps();
    for(auto& b:boundaries)b.fact=theory_reserve(1);
    if(capacity){cache.resize(capacity);cache_pool=theory_reserve(capacity);}
    if(count_capacity){count_cache.resize(count_capacity);count_pool=theory_reserve(count_capacity);}
    FILE* certificate=nullptr;
    if(!batch){certificate=fopen((prefix+".ump").c_str(),"wb");require(certificate&&(raw?record_proof_begin_raw(certificate):record_proof_begin(certificate)),"start proof recording");
        proof_cache_begin(8192);proof_cache_identities(65536);generation_start=record_proof_input_steps();}
    recording=true;
    // Full-export diagnostics only: 0..10 belong to SAT, 11..15 partition
    // the enclosing graph work. These scopes do not change proof generation.
    unsigned export_scope=proof_export_profile_scope(11); // structure/occurrence
    // Disjoint generated-call accounting, also available during streaming.
    // Nested library builders belong to the phase that first needs them.
    std::array<uint64_t,16> phase_calls{};
    unsigned active_phase=11;uint64_t phase_start=generation_start;
    auto phase=[&](unsigned next){
        uint64_t now=record_proof_input_steps();phase_calls[active_phase]+=now-phase_start;
        active_phase=next;phase_start=now;proof_export_profile_scope(next);
    };
    if(!batch&&(proved_counts||!diagram_path.empty())){
        lemma_store_begin(metadata_ptr,false);proof_recipes_begin_standard(256,true);
    }
    if(proved_counts){
    if(structure){
        // Own immutable scratch results only for this graph's preparation.
        // Its outgoing structure/candidate/occurrence facts are retained;
        // release the shared intermediates before compiling coloring rules.
        const char* structure_sharing=getenv("UM4CT_STRUCTURE_SHARING");
        bool share_structure=(!structure_sharing||std::string(structure_sharing)!="0")&&!proof_share_active();
        if(share_structure)proof_share_begin_bounded(262144);
        structural_schemas=structure_schema_count(structure)+bound_schemas+reflection_schemas;structural_admissions=structure_admission_count(structure)+bound_admissions+reflection_admissions;
        uint64_t before=record_proof_input_steps();structure_fact=structure_prove(structure);
        structural_calls=record_proof_input_steps()-before;structure_report(structure,false);
        if(semantic_candidate){
            auto boundary_laws=batch?batch_library.boundary:fourcolor::BoundaryLemmas{};
            if(!boundary_laws.empty){
                before=record_proof_input_steps();
                boundary_laws=fourcolor::require_boundary_input_laws(definition_state,{});
                if(batch){
                    batch_library.boundary={boundary_laws.paths,theory_retain(boundary_laws.empty),
                        theory_retain(boundary_laws.cons),theory_retain(boundary_laws.transport)};
                }
                boundary_library_calls=record_proof_input_steps()-before;
            }
            before=record_proof_input_steps();
            candidate_fact=theory_retain(diagram_candidate_compile(structure,boundary_laws,&candidate_cost));
            candidate_calls=record_proof_input_steps()-before;
        }
        if(share_structure)proof_share_end();
        if(occurrence_exclusion){
            Theorem occurrence_law=batch?batch_library.occurrence:0;
            if(!occurrence_law){
                before=record_proof_input_steps();
                occurrence_law=fourcolor::require_occurrence_input_law(definition_state);
                if(batch)batch_library.occurrence=theory_retain(occurrence_law);
                occurrence_library_calls=record_proof_input_steps()-before;
            }
            before=record_proof_input_steps();
            occurrence_fact=theory_retain(fourcolor::occurrence_candidate(definition_state,structure,occurrence_law));
            occurrence_calls=record_proof_input_steps()-before;
        }
        structure_destroy(structure);structure=nullptr;
    }
        phase(12); // count/flip/compatibility library
        uint64_t before=record_proof_input_steps();
        count_proofs=batch&&batch_library.scanProofs?batch_library.scanProofs:four_color_scan_proofs_begin(definition_state,count_definitions);
        if(batch)batch_library.scanProofs=count_proofs;
        count_library_steps=record_proof_input_steps()-before;before=record_proof_input_steps();
        for(auto& s:counters){
            s.base=four_color_count_empty(count_proofs,s.compiled);
            for(unsigned c=0;c<4;++c)s.law[c]=four_color_count_cons(count_proofs,s.compiled,c);
        }
        count_schema_steps=record_proof_input_steps()-before;before=record_proof_input_steps();
        diagram_compatibility_bind_proofs(count_proofs);
        diagram_native_bind_proofs(count_proofs);
        if(compiled_flips){before=record_proof_input_steps();
            four_color_flip_prepare_programs(flip_definitions);
            flip_table_steps=record_proof_input_steps()-before;before=record_proof_input_steps();
            flip_proofs=batch&&batch_library.flipProofs?batch_library.flipProofs:four_color_flip_proofs_begin(definition_state,flip_definitions,count_definitions,count_proofs);
            if(batch)batch_library.flipProofs=flip_proofs;
            flip_library_steps=record_proof_input_steps()-before;before=record_proof_input_steps();
            for(auto& s:flips){s.base=four_color_flip_empty(flip_proofs,s.compiled);
                if(s.symbol!=X)for(unsigned c=0;c<4;++c)s.law[c]=four_color_flip_cons(flip_proofs,s.compiled,c);}
            flip_schema_steps=record_proof_input_steps()-before;before=record_proof_input_steps();
            for(auto& s:flips){(void)four_color_flip_empty(flip_proofs,s.compiled);
                if(s.symbol!=X)for(unsigned c=0;c<4;++c)(void)four_color_flip_cons(flip_proofs,s.compiled,c);}
            flip_repeat_steps=record_proof_input_steps()-before;
        }
    }else if(diagram_path.empty())proof_recipes_begin_boolean(256);
    phase(13); // sufficient-flips compiler and covers
    if(cover_definitions){
        uint64_t before=record_proof_input_steps();fourcolor::CoverProofs* owned=nullptr;
        if(batch&&!batch_library.coverProofs)batch_library.coverProofs=new fourcolor::CoverProofs(*cover_definitions);
        fourcolor::CoverProofs& proofs=batch?*batch_library.coverProofs:*(owned=new fourcolor::CoverProofs(*cover_definitions));
        uint64_t old_library=proofs.library_calls,old_normal=proofs.normalize_calls,old_closure=proofs.closure_calls;
        if(sufficient)sufficient->begin(count_proofs);
        Theorem left_unit=theory_retain(sub2(boolean.commutative,proof_app(Y,boolean.True,X),proof_app(X,boolean.True,X),boolean.identity));
        cover_discharge_steps+=record_proof_input_steps()-before;
        for(auto& r:rules){ScratchMark mark=theory_scratch_mark();
            if(sufficient){const auto& c=counters[r.counter];unsigned k=cover_definitions->covers[r.cover].pairs;
                r.law=theory_retain(sufficient->prove(c.delta,c.len,k,r.moves,r.tree[r.root].symbol,proofs));
                uint64_t repeated=record_proof_input_steps();require(sufficient->prove(c.delta,c.len,k,r.moves,r.tree[r.root].symbol,proofs)==r.law,"sufficient rule reuse");sufficient_repeat_steps+=record_proof_input_steps()-repeated;
                theory_scratch_reset(mark);continue;
            }
            Theorem c=proofs.prove(r.cover);
            uint64_t repeated=record_proof_input_steps();require(proofs.prove(r.cover)==c,"cover proof reuse");cover_repeat_steps+=record_proof_input_steps()-repeated;
            uint64_t discharge=record_proof_input_steps();Symbol p=r.tree[r.root].symbol;
            Theorem identity=proof_instantiate(left_unit,p,Y);
            Theorem keep=proof_refl(p),guard=sub2(r.cover_guard,c,keep,identity);
            r.law=theory_retain(sub1(r.law,proof_refl(good),guard,guard));
            cover_discharge_steps+=record_proof_input_steps()-discharge;theory_scratch_reset(mark);
        }
        theory_release(left_unit);cover_steps=record_proof_input_steps()-before;cover_library_steps=proofs.library_calls-old_library;cover_union_nodes=proofs.unions.size();cover_union_requests=proofs.union_requests;cover_union_hits=proofs.union_hits;cover_expansions=proofs.expanded.size();cover_normalize_steps=proofs.normalize_calls-old_normal;cover_closure_steps=proofs.closure_calls-old_closure;
        if(sufficient){sufficient_steps=cover_steps-cover_library_steps-cover_normalize_steps-cover_closure_steps;
            cover_discharge_steps=sufficient_steps;sufficient_report=sufficient->report();std::cerr<<"Sufficient compiler "<<sufficient_report<<"\n";delete sufficient;sufficient=nullptr;}
        delete owned;
    }
    phase(15); // initial coloring witnesses
    ScratchMark outer=theory_scratch_mark();
    if(diagram_path.empty()){
        Theorem root=proof_as_application(proof_symm(bool_and_idempotent(guard)),boolean.And,guard,guard);
        seeds(seed_root,seed_tree,seed_ids,root);
    }else for(unsigned i:seed_ids){auto& b=boundaries[i];ScratchMark mark=theory_scratch_mark();Theorem t=diagram_seed(b.word,lists[b.list].symbol,b.good_def);axioms_copy_theorem(t,b.fact);theory_scratch_reset(mark);}
    theory_scratch_reset(outer);
    compatibility_steps=diagram_compatibility_calls();
    uint64_t seed_steps=record_proof_input_steps()-generation_start-structural_calls-count_library_steps-count_schema_steps-flip_library_steps-flip_table_steps-flip_schema_steps-flip_repeat_steps-compatibility_steps-diagram_native_calls()-cover_steps,flip_steps=0,count_steps=0,transport_steps=0,join_steps=0,close_steps=0;
    phase(14); // concrete Kempe derivations
    uint64_t used_flips=0;unsigned derived=0;
    for(auto& b:boundaries)if(b.rank){ScratchMark mark=theory_scratch_mark();const auto& r=rules[b.rule];uint64_t before=record_proof_input_steps();
        Theorem cf=evaluate_count(r.counter,b.list);require(out(cf)==boolean.True,"boundary count/properness check");count_steps+=record_proof_input_steps()-before;
        std::vector<Theorem> facts={cf};
        for(const auto& m:b.moves){before=record_proof_input_steps();Theorem eval=evaluate_flip(m.flip,b.list);flip_steps+=record_proof_input_steps()-before;
            before=record_proof_input_steps();facts.push_back(sub2(m.leaf,eval,eval,boundaries[m.target].fact));transport_steps+=record_proof_input_steps()-before;++used_flips;}
        before=record_proof_input_steps();Theorem combined=join(r.tree,r.root,facts);join_steps+=record_proof_input_steps()-before;
        before=record_proof_input_steps();Theorem a=sub1(r.law,b.good_def,combined,combined);
        Theorem t=true_at_fact(cf);sub2(good_identity,b.good_def,t,a,b.fact);close_steps+=record_proof_input_steps()-before;
        theory_scratch_reset(mark);if(++derived%5000==0)std::cerr<<"derived "<<derived<<" calls "<<record_proof_input_steps()<<'\n';}
    phase(0);proof_export_profile_scope(export_scope);
    uint64_t before=record_proof_input_steps(),native_before=diagram_native_calls();std::vector<Theorem> final_facts;
    if(diagram_path.empty())for(unsigned i:target_ids){auto& b=boundaries[i];Theorem t=theory_scratch_reserve(3);unique_out(b.fact,b.good_def,t,t+1);final_facts.push_back(t);}
    Theorem final;
    if(diagram_path.empty())final=join(final_tree,final_root,final_facts);
    else{
        for(unsigned i:target_ids){auto& b=boundaries[i];diagram_target(b.word,lists[b.list].symbol,b.fact);}
        // LRAT may collect definitions while the shared automata and cover
        // index still hold symbols needed by another configuration.
        std::vector<Symbol> live;
        if(batch)shared_coloring_roots(live);
        std::unique_ptr<TheoryRoots,decltype(&theory_roots_end)> roots(
            batch?theory_roots(live.data(),live.size()):nullptr,theory_roots_end);
        final=diagram_replay(lrat_path);
    }
    ThmBody color=*get_thm(final);
    require(color.out==boolean.True&&color.f==coloring_challenge&&color.x==X&&color.y==Y,"coloring conclusion before assembly");
    if(structure_fact){uint64_t start=record_proof_input_steps();
        if(semantic_candidate){
            Symbol guard=get_thm(candidate_fact)->x;
            final=proof_equation(logic_refute(candidate_fact,logic_from_truth(guard,final)));
            theory_release(candidate_fact);candidate_fact=0;
            if(occurrence_exclusion){
                final=fourcolor::occurrence_exclude(definition_state,occurrence_fact,final,&occurrence_cost);
                theory_release(occurrence_fact);occurrence_fact=0;
                if(exclusion_catalog){
                    Symbol original_source=exclusion_catalog->add(final);
                    if(reflection_proof){
                        uint64_t begin=record_proof_input_steps();
                        reflection_fact=structure_prove(reflection_proof);
                        reflection_calls=record_proof_input_steps()-begin;
                        // One or more reflected sources are all actual proved
                        // leaves of the resulting conjunction.
                        exclusion_catalog->load(reflection_fact);
                        structure_report(reflection_proof,false);structure_destroy(reflection_proof);reflection_proof=nullptr;
                        final=proof_equation(reflection_fact);
                    }
                    // Exercise the same proved summary boundary that will
                    // carry multiple catalog entries to presentation consumers.
                    Theorem catalog_summary=exclusion_catalog->summary();
                    auto* restored=new fourcolor::ExclusionCatalog(definition_state);
                    if(std::getenv("UM4CT_TEST_CATALOG")){
                        Theorem tt=proof_equation(proof_instantiate(boolean.identity,boolean.True,Y));
                        catalog_summary=proof_trans(tt,proof_congruence(boolean.And,catalog_summary,catalog_summary));
                    }
                    restored->load(catalog_summary);
                    if(std::getenv("UM4CT_TEST_CATALOG")){
                        Theorem duplicate=exclusion_catalog->get(original_source);
                        uint64_t before=record_proof_input_steps();restored->add(duplicate);
                        require(restored->size()==exclusion_catalog->size()&&record_proof_input_steps()==before,"duplicate catalog facts require no proof work");
                    }
                    delete exclusion_catalog;exclusion_catalog=restored;
                    bound_family.exclusion_data=exclusion_catalog;
                    theory_collect_definitions(true);
                    if(bound_proof){
                        uint64_t begin=record_proof_input_steps();
                        bound_fact=structure_prove(bound_proof);
                        bound_calls=record_proof_input_steps()-begin;
                        structure_report(bound_proof,false);structure_destroy(bound_proof);bound_proof=nullptr;
                        final=proof_equation(bound_fact);
                    }
                    delete exclusion_catalog;exclusion_catalog=nullptr;
                    if(reflection_fact&&!bound_fact){
                        // Summary import made proofs after the reflected
                        // endpoint. Explicitly select that endpoint as the
                        // last recorded fact, rather than a catalog helper.
                        Theorem last=theory_scratch_reserve(4);
                        require(rule_proj1(X,Y,last)&&rule_proj2(X,Y,last+1)&&
                            rule_refl(boolean.True,last+2)&&
                            rule_substitute1(final,last,last+1,last+2,last+3),"final reflected exclusion");
                        final=last+3;
                    }
                }
            }
        }else final=join(assembly_tree,assembly_root,{structure_fact,final});
        assembly_calls=record_proof_input_steps()-start;
        theory_release(structure_fact);structure_fact=0;
    }
    ThmBody expected={boolean.True,challenge,X,Y};ThmBody actual=*get_thm(final);
    require(actual.out==expected.out&&actual.f==expected.f&&actual.x==X&&actual.y==Y,"complete experimental challenge");
    uint64_t native_steps=diagram_native_calls(),final_steps=record_proof_input_steps()-before-(native_steps-native_before),generated=record_proof_input_steps()-generation_start;auto generated_at=Clock::now();
    phase_calls[active_phase]+=record_proof_input_steps()-phase_start;
    uint64_t phase_total=0;for(uint64_t calls:phase_calls)phase_total+=calls;
    require(phase_total==generated,"disjoint graph phase accounting");
    std::ofstream phases(prefix+".phases.json");
    phases<<"{\"structure_candidate_occurrence\":"<<phase_calls[11]
          <<",\"count_flip_library\":"<<phase_calls[12]
          <<",\"sufficient_rules_covers\":"<<phase_calls[13]
          <<",\"initial_witnesses_native_preparation\":"<<phase_calls[15]
          <<",\"concrete_kempe\":"<<phase_calls[14]
          <<",\"conversion_sat_assembly\":"<<phase_calls[0]
          <<",\"total\":"<<phase_total<<"}\n";
    phases.close();require(bool(phases),"write graph phase report");
    if(!batch)require(record_proof_end()&&!fclose(certificate),"finish proof export");
    recording=false;
    if(semantic_candidate){
        auto&c=candidate_cost;auto&q=c.clauses;
        std::ofstream out(prefix+".candidate.json");
        out<<"{\"generated\":"<<candidate_calls<<",\"boundary_library\":"<<boundary_library_calls<<",\"closure\":"<<c.closure
           <<",\"boundary\":"<<c.boundary<<",\"input_context\":"<<c.context<<",\"packing\":"<<c.packing
           <<",\"clause_preparation\":"<<q.preparation<<",\"onehot\":"<<q.onehot
           <<",\"edges\":"<<q.edges<<",\"palette\":"<<q.palette
           <<",\"palette_compilation\":{\"preparation\":"<<q.palette_compilation.preparation
           <<",\"applications\":"<<q.palette_compilation.applications
           <<",\"builds\":"<<q.palette_compilation.builds
           <<",\"shared_hits\":"<<q.palette_compilation.shared_hits
           <<",\"instances\":"<<q.palette_compilation.instances<<'}'
           <<",\"occurrence\":"<<occurrence_calls
           <<",\"occurrence_library\":"<<occurrence_library_calls
           <<",\"occurrence_preparation\":"<<occurrence_cost.preparation
           <<",\"occurrence_instantiation\":"<<occurrence_cost.instantiation
           <<",\"occurrence_closure\":"<<occurrence_cost.closure
           <<",\"bound_calls\":"<<bound_calls
           <<",\"bound_admissions\":"<<bound_admissions
           <<",\"reflection_calls\":"<<reflection_calls
           <<",\"reflection_admissions\":"<<reflection_admissions
           <<",\"assembly\":"<<assembly_calls<<"}\n";
        require(bool(out),"write candidate report");
    }
    std::ostringstream layout_json;layout_json<<'[';for(size_t i=0;i<block_layout.size();++i){if(i)layout_json<<',';layout_json<<block_layout[i];}layout_json<<']';
    std::ofstream report(prefix+".json");report<<"{\"structural_calls\":"<<structural_calls<<",\"assembly_calls\":"<<assembly_calls<<",\"combined_global_schemas\":"<<(structure_path.empty()?"null":std::to_string(global_admission_audit+structural_schemas))<<",\"combined_global_admissions\":"<<(structure_path.empty()?"null":std::to_string(global_admission_audit+structural_admissions))<<",\"global_admission_audit\":"<<global_admission_audit<<",\"global_admission_fingerprint\":"<<diagram_global_fingerprint()<<",\"sufficient\":"<<sufficient_report<<",\"compiled_rules\":"<<(compiled_rules?"true":"false")<<",\"sufficient_steps\":"<<sufficient_steps<<",\"sufficient_repeat_steps\":"<<sufficient_repeat_steps<<",\"proved_covers\":"<<(cover_definitions?"true":"false")<<",\"cover_steps\":"<<cover_steps<<",\"cover_library_steps\":"<<cover_library_steps<<",\"cover_normalize_steps\":"<<cover_normalize_steps<<",\"cover_closure_steps\":"<<cover_closure_steps<<",\"cover_discharge_steps\":"<<cover_discharge_steps<<",\"cover_repeat_steps\":"<<cover_repeat_steps<<",\"distinct_covers\":"<<(cover_definitions?cover_definitions->covers.size():0)<<",\"cover_union_nodes\":"<<cover_union_nodes<<",\"cover_union_requests\":"<<cover_union_requests<<",\"cover_union_hits\":"<<cover_union_hits<<",\"cover_expansions\":"<<cover_expansions<<",\"compiled_flips\":"<<(compiled_flips?"true":"false")<<",\"flip_library_steps\":"<<flip_library_steps<<",\"flip_table_steps\":"<<flip_table_steps<<",\"flip_schema_steps\":"<<flip_schema_steps<<",\"flip_repeat_steps\":"<<flip_repeat_steps<<",\"proved_counts\":"<<(proved_counts?"true":"false")<<",\"count_library_steps\":"<<count_library_steps<<",\"count_schema_steps\":"<<count_schema_steps<<",\"native_steps\":"<<native_steps<<",\"compatibility_steps\":"<<compatibility_steps<<",\"count_cache\":"<<count_capacity<<",\"count_cache_hits\":"<<count_hits<<",\"block_size\":"<<block_size<<",\"block_layout\":"<<layout_json.str()<<",\"layout_seconds\":"<<layout_seconds<<",\"layout_estimate\":"<<layout_estimate<<",\"block_preparation\":"<<block_preparation<<",\"block_applications\":"<<block_applications<<",\"count_preparation\":"<<count_preparation<<",\"block_recipes\":"<<block_rules.size()<<",\"edge_traces\":"<<(edge_traces?"true":"false")<<",\"tail_sharing\":"<<(tail_sharing?"true":"false")<<",\"identity_tails\":"<<identity_tails<<",\"scope\":\"EXPERIMENTAL remaining interfaces listed in inventory; proved_counts identifies ordinary counter proofs; compiled_flips derives state laws from proved generic program equations; not a standard-theory 4CT proof\",\"boundaries\":"<<count<<",\"derived\":"<<derived<<",\"seeds\":"<<seed_ids.size()<<",\"targets\":"<<target_ids.size()<<",\"flips\":"<<used_flips<<",\"assumptions\":"<<assumptions<<",\"cover_schemas\":"<<rules.size()<<",\"flip_states\":"<<flips.size()<<",\"counter_states\":"<<counters.size()<<",\"list_nodes\":"<<lists.size()<<",\"prefix_slots\":"<<prefix_slots<<",\"cache_capacity\":"<<capacity<<",\"eval_requests\":"<<eval_requests<<",\"eval_hits\":"<<eval_hits<<",\"evaluated_cells\":"<<eval_cells<<",\"seed_steps\":"<<seed_steps<<",\"count_steps\":"<<count_steps<<",\"flip_steps\":"<<flip_steps<<",\"transport_steps\":"<<transport_steps<<",\"join_steps\":"<<join_steps<<",\"close_preparation\":"<<close_preparation<<",\"close_steps\":"<<close_steps<<",\"final_steps\":"<<final_steps<<",\"generated\":"<<generated<<",\"exported\":"<<(batch?"null":std::to_string(record_proof_steps()))<<",\"slots\":"<<get_thm_used_space()<<",\"preparation_seconds\":"<<std::chrono::duration<double>(prepared-started).count()<<",\"generation_seconds\":"<<std::chrono::duration<double>(generated_at-(batch?proof_started:prepared)).count()<<",\"total_seconds\":"<<std::chrono::duration<double>(Clock::now()-started).count()<<"}\n";
    report.close();if(!diagram_path.empty()){std::ofstream extra(prefix+".diagram.json");extra<<diagram_report()<<'\n';}require(bool(report),"write report");theory_report_slots("flip-certificate",derived);std::cout<<(diagram_path.empty()?"Experimental guarded targets proven; generated=":"Experimental diagram contradiction proven; generated=")<<generated<<" exported="<<record_proof_steps()<<'\n';
    if(!batch)delete cover_definitions;
    diagram_native_end();
    diagram_compatibility_end();
    if(!batch&&compiled_flips){four_color_flip_proofs_end(flip_proofs);four_color_flips_end(flip_definitions);}
    if(!batch&&proved_counts){four_color_scan_proofs_end(count_proofs);four_color_scans_end(count_definitions);definitions_end(definition_state);}
    Theorem result=theory_retain(final);
    if(bound_fact){theory_release(bound_fact);bound_fact=0;}
    if(reflection_fact){theory_release(reflection_fact);reflection_fact=0;}
    // These mutable caches/facts are private to a completed diagram. Their
    // recorded dependencies remain in the exporter; kernel slots can be reused.
    auto discard=[](Theorem t){if(t&&theory_is_reserved(t)){theory_retain(t);theory_release(t);}};
    for(auto& b:boundaries)discard(b.fact);
    for(size_t i=0;i<cache.size();++i)discard(cache_pool+i);
    for(size_t i=0;i<count_cache.size();++i)discard(count_pool+i);
    if(cover_definitions)for(auto& r:rules)if(r.law)theory_release(r.law);
    // These recipes belong to this diagram, unlike the shared scan/flip
    // libraries. Some entries borrow those libraries' laws, so every cache
    // entry owns a reference; releasing it must not discard the shared owner.
    const size_t private_entries=decomposed.size()+truth_preimages.size()+
        2*block_rules.size()+count_rules.size()+(true_self!=0);
    const size_t private_before=theory_reserved_count();
    for(auto [symbol,t]:decomposed){(void)symbol;theory_release(t);}decomposed.clear();
    for(auto [symbol,t]:truth_preimages){(void)symbol;theory_release(t);}truth_preimages.clear();
    for(auto [key,r]:block_rules){(void)key;theory_release(r.law);theory_release(r.shape);}block_rules.clear();
    for(auto [key,r]:count_rules){(void)key;theory_release(r.law);}count_rules.clear();
    theory_release(true_self);true_self=0;
    delete sufficient;sufficient=nullptr;
    std::ofstream retention(prefix+".retention.json");
    retention<<"{\"private_recipe_references\":"<<private_entries
        <<",\"reserved_before\":"<<private_before
        <<",\"reserved_after\":"<<theory_reserved_count()<<"}\n";
    require(bool(retention),"write diagram retention report");
    diagram_context_destroy(diagram_context);diagram_context=nullptr;
    if(assembly_roots){theory_roots_end(assembly_roots);assembly_roots=nullptr;}
    return result;
}
~FlipExperiment(){
    // A resumed producer discards prepared coloring clients without running
    // prove(). Their roots must not outlive the objects containing them.
    if(assembly_roots)theory_roots_end(assembly_roots);
    if(diagram_context)diagram_context_destroy(diagram_context);
    if(structure)structure_destroy(structure);
    theory_release(good_identity);theory_release(and_tt);
}
};
static Theorem batch_admit(Symbol o,Symbol f,Symbol x,Symbol y,const char* k){
    if(combinatorial_export)throw std::runtime_error(std::string("missing ordinary four-color provider: ")+k);
    return active_experiment->assume(o,f,x,y,k);
}
static Theorem batch_uncons(Symbol l,unsigned* c,Symbol* t){return active_experiment->diagram_uncons(l,c,t);}
static void snapshot(const std::string& path,TheoremMetadata& metadata,Symbol challenge){
    theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",challenge);
    FILE* f=fopen(path.c_str(),"wb");theory_require(f&&dump_theorem_snapshot_metadata(f,&metadata)&&!fclose(f),"save experimental snapshot");
}
static Theorem shared_consumer_schema(Symbol out,Symbol f,Symbol x,Symbol y,const char* label){
    if(combinatorial_export)throw std::runtime_error(std::string("missing ordinary four-color provider: ")+label);
    auto& store=fourcolor::shared_interfaces.admissions;auto key=std::array<Symbol,4>{out,f,x,y};
    auto found=store.find(key);if(found!=store.end())return found->second;
    theory_require(!fourcolor::shared_interfaces.sealed,"new consumer admission after fixed prefix was sealed");
    Theorem t=theory_reserve(1);theory_require(_set_thm(out,f,x,y,t),label);
    store.emplace(key,theory_retain(t));return t;
}
// Shared automata and cover syntax outlive each diagram. Root their actual
// vocabulary, not every symbol ever created by a coloring compiler.
static void shared_coloring_roots(std::vector<Symbol>& roots){
    for(size_t i=0;i<four_color_count_size(batch_library.scans);++i)
        roots.push_back(four_color_count_view(batch_library.scans,i).symbol);
    for(size_t i=0;i<four_color_flip_size(batch_library.flips);++i){
        auto v=four_color_flip_view(batch_library.flips,i);roots.push_back(v.symbol);roots.push_back(v.program);
    }
    for(const auto&[n,space]:batch_library.covers->spaces){
        (void)n;
        for(const auto&r:space.rows)roots.push_back(r.symbol);
        for(const auto&t:space.trees)roots.push_back(t.symbol);
        for(const auto&[key,s]:space.factors){(void)key;roots.push_back(s);}
    }
    for(const auto&c:batch_library.covers->covers){roots.push_back(c.sum);roots.push_back(c.body);roots.push_back(c.closed);}
}
static void collect_coloring_temporaries(){
    std::vector<Symbol> roots;
    shared_coloring_roots(roots);
    TheoryRoots* keep=theory_roots(roots.data(),roots.size());
    theory_collect_temporary_definitions(true);
    theory_roots_end(keep);
}
// Loading restores the actual kernel, not merely its display metadata. The
// prepared C handles are usable only for this exact experimental prefix: all
// theorem bodies, roles and extension bytes must match before restoring it.
static FILE* matching_prefix(const std::string& input,const std::string& expected){
    FILE* source=fopen(input.c_str(),"rb");
    theory_require(source!=nullptr,"open supplied experimental prefix");
    FILE* built=fopen(expected.c_str(),"rb");
    theory_require(built!=nullptr,"open prepared experimental prefix");
    unsigned char a[16384],b[16384];bool same=true;
    for(;;){size_t na=fread(a,1,sizeof(a),source),nb=fread(b,1,sizeof(b),built);
        if(na!=nb||memcmp(a,b,na)){same=false;break;}
        if(!na)break;
    }
    same=same&&!ferror(source)&&!ferror(built);bool closed=fclose(built)==0;
    theory_require(same&&closed,"supplied prefix differs from the expected challenge snapshot");
    theory_require(fseek(source,0,SEEK_SET)==0,"rewind supplied prefix");
    return source;
}
static void restore_prefix(const std::string& input,const std::string& expected){
    FILE* source=matching_prefix(input,expected);
    TheoremMetadata loaded{};bool ok=load_theorem_snapshot(source,&loaded);
    bool closed=fclose(source)==0;
    theory_require(ok&&closed,"load supplied experimental prefix");
    free_theorem_metadata(&loaded);
}
static GroundCheckFamily catalog_reflection_family(){
    return {"catalog-reflection","UM4CT-REFLECTION-1",RF_OPS,RF_CHECK,RF_CONCLUSION,
            four_color_reflection_require,four_color_reflection_name,four_color_reflection_fold};
}
struct FixtureChallenge {
    std::string structure,reflection,bound,degree,uniform;
    bool active()const{return !structure.empty()||!degree.empty()||!uniform.empty();}
};
static bool write_fixture_challenge(const FixtureChallenge& fixture,FILE* output){
    if(!init())return false;
    axioms_declare_fragment(AXIOMS_FINITARY);
    TheoremMetadata metadata{};
    size_t count;
    const AxiomIdentifier* ids=axiom_identifiers(&count);
    for(size_t i=0;i<count;++i){
        const auto& id=ids[i];
        bool ok=id.theorem?theorem_metadata_add_theorem_id(&metadata,id.key,id.value):
            theorem_metadata_add_symbol_id(&metadata,id.key,id.value);
        theory_require(ok,"exclusion challenge axiom identifier");
    }
    DefinitionState* s=definitions_begin(&metadata,nullptr);
    Symbol target;
    if(!fixture.degree.empty()){
        ClosedPresentationFamily family;
        target=structure_closed_fixture_challenge(s,metadata,fixture.degree,family.family);
    }else if(!fixture.uniform.empty())target=structure_closed_fixture_challenge(s,metadata,fixture.uniform,uniform_bound_family(true,true));
    else if(!fixture.bound.empty())target=structure_closed_fixture_challenge(s,metadata,fixture.bound,semantic_bound_family(true));
    else if(!fixture.reflection.empty())target=structure_closed_fixture_challenge(s,metadata,fixture.reflection,catalog_reflection_family());
    else target=structure_exclusion_challenge(s,metadata,fixture.structure);
    definitions_end(s);
    metadata.roles={boolean.True,boolean.False,target};
    bool ok=dump_theorem_snapshot_metadata(output,&metadata)&&!fflush(output);
    free_theorem_metadata(&metadata);
    return ok;
}
static bool audit_fixture_challenge(const FixtureChallenge& fixture,FILE* supplied){
    FILE* expected=tmpfile();
    if(!expected)return false;
    bool same=write_fixture_challenge(fixture,expected)&&!fseek(expected,0,SEEK_SET);
    while(same){
        unsigned char a[16384],b[16384];
        size_t na=fread(a,1,sizeof(a),supplied),nb=fread(b,1,sizeof(b),expected);
        if(na!=nb||memcmp(a,b,na)){same=false;break;}
        if(!na)break;
    }
    same=same&&!ferror(supplied)&&!ferror(expected);
    return !fclose(expected)&&same;
}
static FILE* clean_challenge(const std::string& input,const std::string& output,const FixtureChallenge& fixture,
                            const DefinitionChallenge* topological){
    namespace fs=std::filesystem;
    if(!fs::exists(output)||!fs::equivalent(input,output))
        fs::copy_file(input,output,fs::copy_options::overwrite_existing);
    FILE* source=fopen(output.c_str(),"rb");
    theory_require(source,"open supplied combinatorial challenge");
    // The audit independently reconstructs the definitions using the bare
    // kernel. Isolate that construction from the prover's kernel registry.
    pid_t audit=fork();
    theory_require(audit>=0,"start combinatorial challenge audit");
    if(audit==0)_exit((topological?four_color_audit_one_universe_challenge(source,topological):
                      fixture.active()?audit_fixture_challenge(fixture,source):four_color_audit_combinatorial_challenge(source))?0:1);
    int status=0;pid_t done;
    do {done=waitpid(audit,&status,0);} while(done<0&&errno==EINTR);
    theory_require(done==audit&&WIFEXITED(status)&&WEXITSTATUS(status)==0,
                   topological?"expected the exact definitions-only one-universe topological challenge":
                   fixture.active()?"expected the definitions-only finitary fixture":
                                    "expected the definitions-only finitary four-color-combinatorial challenge");
    theory_require(fseek(source,0,SEEK_SET)==0,"rewind audited combinatorial challenge");
    return source;
}

/* Apply an ordinary kernel implication to its exact premise. Re-emit the
 * resulting endpoint because a proof cache can return an earlier fact. */
static Theorem finish_topological(Theorem implication,Theorem premise,Symbol target){
    ThmBody given=*get_thm(premise);
    fourcolor::FinalAssembly::exact(implication,term(boolean.Impl,given.f,target));
    fourcolor::FinalAssembly::exact(premise,given.f);
    Theorem applied=proof_equation(logic_close(logic_apply(logic_from_truth(boolean.True,implication),
                                                          logic_from_truth(boolean.True,premise))));
    fourcolor::FinalAssembly::exact(applied,target);
    Theorem end=theory_scratch_reserve(4);
    theory_require(rule_proj1(X,Y,end)&&rule_proj2(X,Y,end+1)&&rule_refl(boolean.True,end+2)&&
        rule_substitute1(applied,end,end+1,end+2,end+3),"emit exact topological endpoint");
    return end+3;
}

int main(int argc,char** argv){try{
    fourcolor::install_crash_diagnostics();
    TheoremMetadata metadata{};
    if(argc>=2&&(std::string(argv[1])=="--build-exclusion-challenge"||std::string(argv[1])=="--build-degree-challenge"||std::string(argv[1])=="--build-uniform-challenge")){
        FixtureChallenge fixture;
        bool degree=std::string(argv[1])=="--build-degree-challenge";
        bool uniform=std::string(argv[1])=="--build-uniform-challenge";
        theory_require(argc==4||argc==6,"--build-exclusion-challenge STRUCTURE OUT [--reflections FILE | --bound-fixture FILE]");
        if(degree){
            theory_require(argc==4,"--build-degree-challenge PRESENTATION OUT");
            fixture.degree=argv[2];
        }else if(uniform){
            theory_require(argc==4,"--build-uniform-challenge UNIFORM OUT");
            fixture.uniform=argv[2];
        }else fixture.structure=argv[2];
        if(argc==6){
            std::string option=argv[4];
            if(option=="--reflections")fixture.reflection=argv[5];
            else if(option=="--bound-fixture")fixture.bound=argv[5];
            else throw std::runtime_error("unknown exclusion challenge consumer: "+option);
        }
        FILE* output=fopen(argv[3],"wb");
        theory_require(output&&write_fixture_challenge(fixture,output)&&!fclose(output),
                       "write definitions-only fixture challenge");
        return 0;
    }
    bool semantic_batch=argc>1&&std::string(argv[1])=="--batch-exclusions";
    if(argc<2||(std::string(argv[1])!="--batch"&&!semantic_batch)){
        FlipExperiment e{};Symbol challenge=e.prepare(argc,argv,metadata,false);
        snapshot(e.prefix+".umd",metadata,challenge);e.prove();return 0;
    }
    // Semantic manifest adds structural data as a fourth column. Paths are
    // whitespace-free. Every result is generated in this same recording.
    theory_require(argc>=4,"Usage: flip-certificate --batch|--batch-exclusions MANIFEST PREFIX [PRESENTATION|--uniform-bound FILE [--degree-cap]] [--reflections FILE] [--raw]");
    std::string presentation_path,reflection_input,uniform_input,load_prefix,clean_input,target_profile;
    FixtureChallenge fixture;
    std::string prefix=argv[3];bool batch_raw=false,degree_cap=false,prefix_only=false;
    std::vector<std::string> final_presentations;
    for(int i=4;i<argc;++i){std::string arg=argv[i];
        if(arg=="--raw")batch_raw=true;
        else if(arg=="--prefix-only")prefix_only=true;
        else if(arg=="--load-prefix"&&i+1<argc&&load_prefix.empty())load_prefix=argv[++i];
        else if(arg=="--challenge"&&i+1<argc&&clean_input.empty())clean_input=argv[++i];
        else if(arg=="--target"&&i+1<argc&&target_profile.empty())target_profile=argv[++i];
        else if(arg=="--exclusion-fixture"&&i+1<argc&&fixture.structure.empty())fixture.structure=argv[++i];
        else if(arg=="--bound-fixture"&&i+1<argc&&fixture.bound.empty())fixture.bound=argv[++i];
        else if(arg=="--degree-fixture"&&i+1<argc&&fixture.degree.empty())fixture.degree=argv[++i];
        else if(arg=="--uniform-fixture"&&i+1<argc&&fixture.uniform.empty())fixture.uniform=argv[++i];
        else if(arg=="--degree-cap"&&semantic_batch)degree_cap=true;
        else if(arg=="--reflections"&&semantic_batch&&i+1<argc)reflection_input=argv[++i];
        else if(arg=="--uniform-bound"&&semantic_batch&&i+1<argc&&uniform_input.empty())uniform_input=argv[++i];
        else if(arg=="--four-color"&&semantic_batch&&final_presentations.empty()){
            theory_require(i+7<argc,"--four-color requires presentations 5 through 11, in order");
            for(unsigned j=0;j<7;++j)final_presentations.push_back(argv[++i]);
            degree_cap=true;
        }
        else if(arg=="--four-color-prefix"&&semantic_batch&&final_presentations.empty()&&i+1<argc){
            unsigned count=std::stoul(argv[++i]);theory_require(count>=1&&count<7&&i+count<unsigned(argc),"--four-color-prefix requires count 1..6 and that many presentations");
            for(unsigned j=0;j<count;++j)final_presentations.push_back(argv[++i]);
            degree_cap=true;
        }
        else{theory_require(semantic_batch&&presentation_path.empty()&&arg.rfind("--",0)!=0,"batch consumer option");presentation_path=arg;}
    }
    theory_require(presentation_path.empty()||uniform_input.empty(),"choose a presentation or uniform bound consumer");
    theory_require(!degree_cap||!uniform_input.empty(),"degree cap needs uniform bound data");
    theory_require(final_presentations.empty()||presentation_path.empty(),"final assembly uses seven degree presentations");
    theory_require(!prefix_only||load_prefix.empty(),"--prefix-only and --load-prefix are mutually exclusive");
    bool topological_export=target_profile=="topological";
    theory_require(target_profile.empty()||target_profile=="geometric"||target_profile=="combinatorial"||topological_export,"four-color target profile");
    theory_require(final_presentations.size()!=7||!target_profile.empty(),"select a four-color target profile");
    bool bounded_exclusion=!fixture.structure.empty();
    bool topological_fixture=topological_export&&bounded_exclusion;
    theory_require(!fixture.active()||((target_profile.empty()||topological_fixture)&&final_presentations.empty()&&uniform_input.empty()&&presentation_path.empty()),
                   "bounded fixture expects one supplied challenge");
    theory_require(!topological_fixture||(fixture.bound.empty()&&fixture.degree.empty()&&fixture.uniform.empty()&&reflection_input.empty()),
                   "bounded topological fixture expects one configuration exclusion");
    theory_require(fixture.degree.empty()||(!bounded_exclusion&&fixture.bound.empty()),"degree fixture has a single presentation");
    if(!fixture.uniform.empty()){
        theory_require(!bounded_exclusion&&fixture.degree.empty(),"uniform fixture has a single bound");
        degree_cap=true;uniform_input=fixture.uniform;
    }
    fixture.reflection=reflection_input;
    combinatorial_export=target_profile=="combinatorial"||topological_export||fixture.active();
    theory_require(combinatorial_export==!clean_input.empty(),"ordinary export requires --challenge FILE");
    if(combinatorial_export){
        theory_require(semantic_batch&&load_prefix.empty()&&presentation_path.empty()&&
            (prefix_only||fixture.active()||final_presentations.size()==7),"combinatorial export expects the clean challenge and all seven degree inputs");
        theory_require(prefix_only||(batch_raw&&getenv("MICROMATH_PROOF_WINDOW_STEPS")),
                       "combinatorial export requires a bounded raw proof window");
        theory_require(setenv("UM4CT_STRICT_NATIVE","1",1)==0&&setenv("UM4CT_SEMANTIC_BOUNDS","1",1)==0,
                       "configure finitary native proof providers");
    }
    if(!load_prefix.empty()){
        std::filesystem::path dest=std::string(argv[3])+".umd";
        theory_require(std::filesystem::weakly_canonical(load_prefix)!=std::filesystem::weakly_canonical(dest)&&
            (!std::filesystem::exists(dest)||!std::filesystem::equivalent(load_prefix,dest)),
            "supplied prefix must differ from output snapshot path");
    }
    const char* checkpoint_env=getenv("UM4CT_CHECKPOINT_DIR");
    theory_require(fixture.bound.empty()||(bounded_exclusion&&!checkpoint_env),
                   "bounded source consumer uses a single uninterrupted finitary fixture");
    const char* resume_env=getenv("UM4CT_RESUME_STATE");
    const char* stage_env=getenv("UM4CT_RESUME_STAGE");
    const char* resume_bytes=getenv("UM4CT_RESUME_BYTES");
    unsigned resume_stage=resume_env&&stage_env?std::stoul(stage_env):0;
    theory_require(!resume_env||(checkpoint_env&&stage_env&&resume_bytes&&(combinatorial_export||resume_stage>=1)&&resume_stage<=10),
                   "resume checkpoint options");
    bool resume_after_graphs=resume_env&&resume_stage>=1;
    FILE *destination=nullptr,*discard=nullptr;
    std::unique_ptr<fourcolor::BatchCheckpoint> checkpoint;
    auto start_caches=[&](){proof_cache_begin(8192);proof_cache_identities(65536);lemma_store_begin(&metadata,false);proof_recipes_begin_standard(256,true);};
    auto stop_caches=[&](){fourcolor::shared_interfaces.clear_proofs();proof_recipes_end();proof_cache_end();};
    auto open_recording=[&](){
        if(checkpoint_env){
            theory_require(semantic_batch&&batch_raw&&getenv("MICROMATH_PROOF_WINDOW_STEPS")&&
                std::getenv("UM4CT_COLLECT_TEMPORARIES")&&!std::getenv("UM4CT_KEEP_COLOR_STATE"),"checkpoint mode needs semantic raw windows and coloring retirement");
            auto original=std::filesystem::path(checkpoint_env)/"prefix.umd";
            if(std::filesystem::exists(original)){
                if(combinatorial_export)theory_require(!fclose(matching_prefix(original.string(),prefix+".umd")),"close checkpoint challenge");
                else restore_prefix(original.string(),prefix+".umd");
            }else{
                theory_require(!resume_env,"resumed checkpoint requires its original challenge");
                std::filesystem::copy_file(prefix+".umd",original);
            }
        }
        destination=fopen((prefix+".ump").c_str(),"wb");theory_require(destination,"batch proof output");
        if(checkpoint_env)checkpoint=std::make_unique<fourcolor::BatchCheckpoint>(checkpoint_env,destination);
        FILE* proof=checkpoint?checkpoint->output():destination;
        if(combinatorial_export&&resume_env){
            // Recreate pending consumer handles before restoring the complete
            // producer state. The journal already holds these proof steps.
            discard=fopen("/dev/null","wb");theory_require(discard,"open resumed preparation sink");
            proof=discard;
        }
        if(!resume_env||discard){
            theory_require(batch_raw?record_proof_begin_raw(proof):record_proof_begin(proof),"batch recording");
            start_caches();
        }
    };
    size_t prefix_kernel_slots=0;
    uint64_t finitary_startup=0;
    Symbol supplied_challenge=0;
    const DefinitionChallenge* bridge=nullptr;
    if(topological_export)bridge=jordan_challenge("four-color-from-combinatorial");
    fourcolor::shared_interfaces.enabled=true;
    if(combinatorial_export){
        const DefinitionChallenge* audited=topological_export?
            (topological_fixture?bridge:four_color_challenge("four-color")):nullptr;
        FILE* input=clean_challenge(clean_input,prefix+".umd",fixture,audited);
        if(prefix_only){
            theory_require(!fclose(input),"close audited combinatorial challenge");
            std::cout<<(topological_export?"Audited exact ordinary one-universe topological challenge\n":
                                            "Audited definitions-only finitary combinatorial challenge\n");
            return 0;
        }
        theory_require(prover_state_load(input,&metadata,AXIOMS_FINITARY),"attach audited combinatorial challenge");
        theory_require(!fclose(input),"close audited combinatorial challenge");
        supplied_challenge=metadata.roles.challenge;
        prefix_kernel_slots=theory_import_input_limit(get_thm_used_space());
        open_recording();
        if(!topological_export)axioms_prove_metadata();
    }else{
        theory_require(init(),"batch kernel initialization");
        if(final_presentations.empty())axioms_init();
        else{
            axioms_declare();axioms_declare_universes("1");
            theory_import_begin(axioms_theorem_limit());
            for(Symbol s=2;s<=get_last_const();++s)theory_import_node(s,nullptr,theory_import_theorem(axioms_definition(s)));
            axioms_prove_metadata();
        }
        size_t n;const AxiomIdentifier* ids=axiom_identifiers(&n);
        for(size_t i=0;i<n;++i)if(!ids[i].theorem)theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value);
        prover_library_attach(&metadata);
    }
    batch_library.state=prover_definitions_begin(&metadata);
    Symbol bridge_symbol=topological_export?definition_require(batch_library.state,&bridge->recipe):0;
    const std::string bridge_key=topological_export?
        std::string("theorem.topology.")+bridge->name+strrchr(bridge->recipe.key,'.'):"";
    if(bridge){
        // Establish the bridge before preparing the native finitary consumers.
        // On resume this preparation recreates the original symbol layout in
        // the discard sink before loading the saved producer and proof stream.
        (void)require_topology_theorem(batch_library.state,bridge);
        axioms_prove_metadata();
    }
    std::unique_ptr<fourcolor::FinalAssembly> final_assembly;
    if(!final_presentations.empty())final_assembly=std::make_unique<fourcolor::FinalAssembly>(
        batch_library.state,shared_consumer_schema,!combinatorial_export);
    batch_library.scans=four_color_scans_begin(batch_library.state,14);
    batch_library.flips=four_color_flips_begin(batch_library.state,batch_library.scans);
    batch_library.covers=new fourcolor::CoverDefinitions(batch_library.state);
    std::ifstream manifest(argv[2]);std::string w,d,l;
    std::vector<FlipExperiment*> graphs;std::vector<Symbol> challenges;
    // The closed consumer supplies the challenge independently of coloring
    // witnesses. Only the first graph establishes the fixed coloring schemas.
    // Remaining graphs introduce definitions and proofs inside the recording.
    const bool lazy_graphs=combinatorial_export||(semantic_batch&&!std::getenv("UM4CT_EAGER_BATCH")&&
        (final_assembly||!presentation_path.empty()||!uniform_input.empty()));
    std::vector<std::vector<std::string>> graph_args;
    StructureSourceStore source_facts;
    theory_require(bool(manifest),"open batch manifest");
    while(manifest>>w){
        theory_require(bool(manifest>>d>>l),"complete batch manifest row: witness bundle lrat");
        std::vector<std::string> args={argv[0],w,prefix+"-"+std::to_string(graph_args.size()),"--diagram",d,"--lrat",l,"--edge-traces","--tail-sharing","--adaptive-blocks","--count-cache","65536"};
        if(semantic_batch){
            std::string structural;
            theory_require(bool(manifest>>structural),"semantic batch manifest needs structural data");
            if(bounded_exclusion)theory_require(graph_args.empty()&&std::filesystem::equivalent(structural,fixture.structure),
                                               "bounded exporter requires its challenge's single structural input");
            args.push_back("--structure");args.push_back(structural);
        }
        graph_args.push_back(args);
        if(combinatorial_export||(lazy_graphs&&graph_args.size()>1)){
            auto* e=new FlipExperiment{};
            if(!combinatorial_export)e->structure=structure_prepare_graph_schemas(
                batch_library.state,metadata,args[2]+".structure",shared_consumer_schema);
            graphs.push_back(e);continue;
        }
        std::cerr<<"Batch prepare graph "<<graphs.size()+1<<" "<<w<<'\n';
        auto* e=new FlipExperiment{};
        std::vector<char*> av;for(auto& a:args)av.push_back(a.data());
        challenges.push_back(e->prepare(av.size(),av.data(),metadata,true));graphs.push_back(e);
        std::cerr<<"Batch prepared graph "<<graphs.size()<<": symbols="<<theory_symbol_count()
                 <<" reserved_slots="<<theory_reserved_count()<<" kernel_capacity="<<get_thm_limit()
                 <<" kernel_MiB="<<get_thm_limit()*(double)sizeof(ThmBody)/1048576.<<'\n';
        theory_report_slots("batch-prepare",graphs.size());
        if(e->structure)structure_set_source_store(e->structure,&source_facts);
    }
    theory_require(manifest.eof()&&(!graphs.empty()||(bounded_exclusion&&!reflection_input.empty())),"nonempty batch manifest");
    if(topological_export)theory_require(graphs.size()==(topological_fixture?1:633),"exact topological input configuration count");
    std::vector<FlipExperiment::Tree> tree;unsigned root=0;Symbol challenge=supplied_challenge;
    if(!combinatorial_export){
        root=graphs[0]->tree_build(tree,challenges,0,challenges.size());challenge=tree[root].symbol;
    }
    std::unique_ptr<fourcolor::ExclusionCatalog> catalog;
    if(semantic_batch)catalog=std::make_unique<fourcolor::ExclusionCatalog>(batch_library.state);
    GroundCheckFamily reflection_family{};StructureProof* reflections=nullptr;
    if(!reflection_input.empty()){
        reflection_family=catalog_reflection_family();
        reflection_family.exclusion=fourcolor::ExclusionCatalog::resolve;reflection_family.exclusion_data=catalog.get();
        reflections=ground_check_prepare(batch_library.state,metadata,reflection_input,prefix+".reflections",&reflection_family,true,shared_consumer_schema);
        if(bounded_exclusion&&fixture.bound.empty())
            theory_require(structure_challenge(reflections)==challenge,"exact reflected exclusion challenge");
        if(!combinatorial_export){
            challenges.push_back(structure_challenge(reflections));tree.clear();
            root=graphs[0]->tree_build(tree,challenges,0,challenges.size());challenge=tree[root].symbol;
        }
    }
    ClosedPresentationFamily presentation_family;StructureProof* presentation=nullptr;
    presentation_family.family.source_store=&source_facts;
    std::array<StructureProof*,7> degree_proofs{};
    GroundCheckFamily uniform_family=uniform_bound_family(degree_cap,std::getenv("UM4CT_SEMANTIC_BOUNDS")!=nullptr);
    StructureProof* uniform=nullptr;
    uniform_family.source_store=&source_facts;
    GroundCheckFamily bound_family{};
    StructureProof* bound=nullptr;
    if(!fixture.bound.empty()){
        bound_family=semantic_bound_family(true);
        bound_family.exclusion=fourcolor::ExclusionCatalog::resolve;
        bound_family.exclusion_data=catalog.get();
        bound_family.source_store=&source_facts;
        bound=ground_check_prepare(batch_library.state,metadata,fixture.bound,prefix+".bound",&bound_family,true,shared_consumer_schema);
        theory_require(structure_challenge(bound)==challenge,"exact guarded bound fixture challenge");
    }
    if(!fixture.degree.empty())presentation_path=fixture.degree;
    if(!presentation_path.empty()){
        require_discharge_map_exact_fit(batch_library.state);require_discharge_part_fit(batch_library.state);
        presentation_family.family.exclusion=fourcolor::ExclusionCatalog::resolve;
        presentation_family.family.exclusion_data=catalog.get();
        presentation=ground_check_prepare(batch_library.state,metadata,presentation_path,prefix+".presentation",&presentation_family.family,true,shared_consumer_schema);
        if(!fixture.degree.empty())theory_require(structure_challenge(presentation)==challenge,"exact degree fixture challenge");
        else challenge=structure_challenge(presentation);
    }
    if(!uniform_input.empty()){
        require_discharge_map_exact_fit(batch_library.state);require_discharge_part_fit(batch_library.state);
        uniform_family.exclusion=fourcolor::ExclusionCatalog::resolve;uniform_family.exclusion_data=catalog.get();
        uniform=lazy_graphs&&(final_assembly||!fixture.uniform.empty())?
            ground_check_prepare_deferred(batch_library.state,metadata,uniform_input,prefix+".uniform",&uniform_family,
                final_assembly?final_assembly->outside:supplied_challenge,shared_consumer_schema):
            ground_check_prepare(batch_library.state,metadata,uniform_input,prefix+".uniform",&uniform_family,true,shared_consumer_schema);
        challenge=structure_challenge(uniform);
    }
    if(final_assembly){
        presentation_family.family.exclusion=fourcolor::ExclusionCatalog::resolve;
        presentation_family.family.exclusion_data=catalog.get();
        for(unsigned i=0;i<final_presentations.size();++i){
            // Cheap format/consumer preflight; the full input and every
            // mathematical obligation are still checked during proving.
            std::ifstream input(final_presentations[i]);std::string magic,p,n;unsigned count=0,degree=0;
            bool header=bool(input>>magic>>count>>p>>n>>degree);
            if(!header||magic!="UM4CT-SCOPED-PRESENTATION-1"||count!=1||p!="p"||n!="n"||degree!=5+i)
                throw std::runtime_error("final presentation root has wrong degree, multiple roots or retained hypotheses at degree "+std::to_string(5+i));
            degree_proofs[i]=lazy_graphs?
                ground_check_prepare_deferred(batch_library.state,metadata,final_presentations[i],
                    prefix+".degree"+std::to_string(5+i),&presentation_family.family,final_assembly->degrees[i],shared_consumer_schema):
                ground_check_prepare(batch_library.state,metadata,final_presentations[i],
                    prefix+".degree"+std::to_string(5+i),&presentation_family.family,true,shared_consumer_schema);
            if(structure_challenge(degree_proofs[i])!=final_assembly->degrees[i])
                throw std::runtime_error("final presentation root has wrong degree, multiple roots or retained hypotheses at degree "+std::to_string(5+i));
        }
        theory_require(structure_challenge(uniform)==final_assembly->outside,"final uniform input must conclude the degree range");
        challenge=final_assembly->challenge(final_presentations.size());
        std::ofstream inventory(prefix+".final-assumptions");
        std::array<Theorem,6> laws={final_assembly->laws.empty,final_assembly->laws.step,final_assembly->laws.cover,
            final_assembly->laws.eliminate,final_assembly->laws.geometric,final_assembly->positive};
        const char*names[]={"empty-interval","extend-interval","degree-cover","positive-hub-elimination","drawing-color-transport","Euler-positive-charge"};
        if(!combinatorial_export){
            for(unsigned i=0;i<laws.size();++i){ThmBody h=*get_thm(laws[i]);inventory<<names[i]<<' '<<h.out<<' '<<h.f<<' '<<h.x<<' '<<h.y<<'\n';}
        }else if(!topological_export)theory_require(challenge==supplied_challenge,"exact combinatorial challenge symbol");
        theory_require(bool(inventory),"write final mathematical inventory");
    }
    size_t fixed_assumptions=fourcolor::shared_interfaces.admissions.size();
    if(topological_export)theory_require(!fixed_assumptions,"topological replay requires zero admissions");
    const size_t expected_fixed_assumptions=0;
    if(!presentation&&!uniform&&fixed_assumptions!=expected_fixed_assumptions)
        fprintf(stderr,"Shared admission inventory: expected %zu, got %zu\n",expected_fixed_assumptions,fixed_assumptions);
    theory_require(presentation||uniform||fixed_assumptions==expected_fixed_assumptions,"exact fixed shared global schema inventory");
    {std::ofstream inventory(prefix+".fixed-assumptions");
     for(const auto&[shape,t]:fourcolor::shared_interfaces.admissions){
        inventory<<t;for(Symbol s:shape)inventory<<' '<<s;inventory<<'\n';
     }
     theory_require(bool(inventory),"write fixed assumption bodies");}
    if(!combinatorial_export){
        snapshot(prefix+".umd",metadata,challenge);
        prefix_kernel_slots=get_thm_used_space();
    }
    if(prefix_only){
        std::cout<<"Experimental prefix prepared: "<<fixed_assumptions
                 <<" fixed assumptions; computational results not proved\n";return 0;
    }
    if(!load_prefix.empty())restore_prefix(load_prefix,prefix+".umd");
    // Pending graph compilers still reference prepared definitions which need
    // not occur in the final SAT challenge. Protect the bounded batch prefix.
    std::vector<Symbol> prepared_symbols;for(Symbol s=2;s<=get_last_const();++s)prepared_symbols.push_back(s);
    TheoryRoots* prepared_roots=theory_roots(prepared_symbols.data(),prepared_symbols.size());
    if(!combinatorial_export)open_recording();
    else finitary_startup=record_proof_input_steps();
    if(discard){
        stop_caches();
        if(bridge)lemma_store_end();
        theory_require(record_proof_end()&&!fclose(discard),"finish resumed handle preparation");
    }
    fourcolor::CheckpointState checkpoint_state;
    checkpoint_state.startup_calls=finitary_startup;
    auto&facts=checkpoint_state.facts;
    uint64_t&streamed_preparation_calls=checkpoint_state.preparation_calls;
    uint64_t&finitary_assembly_preparation=checkpoint_state.assembly_preparation_calls;
    fourcolor::shared_interfaces.sealed=true;
    const size_t graph_count=graph_args.size();
    auto save_checkpoint=[&](unsigned stage){if(checkpoint){
        stop_caches();checkpoint_state.stage=stage;checkpoint->save(checkpoint_state,source_facts,*catalog);start_caches();
    }};
    auto save_topological_premise=[&](Theorem premise){
        if(topological_export&&checkpoint){
            facts.push_back(theory_retain(premise));
            save_checkpoint(10);
        }
    };
    auto restore_checkpoint=[&](){
        lemma_store_begin(&metadata,false);
        checkpoint->load(resume_env,checkpoint_state,source_facts,*catalog);
        theory_require(checkpoint_state.stage==resume_stage&&checkpoint_state.bytes==std::stoull(resume_bytes),
                       "exact committed checkpoint stage and proof offset");
        start_caches();
    };
    if(resume_env&&!resume_after_graphs)restore_checkpoint();
    else if(combinatorial_export&&!resume_env){
        uint64_t before=record_proof_input_steps();
        fourcolor::FinalAssembly::prepare_finitary(batch_library.state);
        finitary_assembly_preparation=record_proof_input_steps()-before;
        save_checkpoint(0);
    }
    for(size_t i=0;!resume_after_graphs&&i<graph_count;++i){
        ScratchMark graph_scratch=theory_scratch_mark();
        FlipExperiment* e;
        e=graphs[i];
        if(combinatorial_export||(lazy_graphs&&i>0)){
            std::cerr<<"Batch prepare streamed graph "<<i+1<<" "<<graph_args[i][1]<<'\n';
            std::vector<char*> av;
            for(auto& a:graph_args[i])av.push_back(a.data());
            uint64_t before=record_proof_input_steps();e->prepare(av.size(),av.data(),metadata,true);
            streamed_preparation_calls+=record_proof_input_steps()-before;
            if(e->structure)structure_set_source_store(e->structure,&source_facts);
        }
        Theorem fact=e->prove();facts.push_back(checkpoint?theory_retain(fact):fact);if(catalog)catalog->add(fact);
        if(lazy_graphs){
            delete e;if(i<graphs.size())graphs[i]=nullptr;active_experiment=nullptr;
            theory_scratch_reset(graph_scratch);
            collect_coloring_temporaries();
            std::cerr<<"Batch retired graph "<<i+1<<": reserved_slots="<<theory_reserved_count()
                     <<" kernel_capacity="<<get_thm_limit()<<'\n';
        }
    }
    if(batch_library.boundary.empty){
        theory_release(batch_library.boundary.empty);
        theory_release(batch_library.boundary.cons);
        theory_release(batch_library.boundary.transport);
        batch_library.boundary={};
    }
    if(batch_library.occurrence){
        theory_release(batch_library.occurrence);
        batch_library.occurrence=0;
    }
    // No coloring client runs again after this boundary. Protect all vocabulary
    // it may still hold while sequential presentation evaluators reclaim only
    // their own newly generated temporary terms. Future evaluators have already
    // been prepared; their vocabulary is protected by the same root set.
    std::vector<Symbol> collection_symbols;TheoryRoots* collection_roots=nullptr;
    if(std::getenv("UM4CT_COLLECT_TEMPORARIES")){
        if((final_assembly||presentation||uniform||bound||checkpoint)&&!std::getenv("UM4CT_KEEP_COLOR_STATE")){
            // The remaining consumers use only retained exclusion facts and
            // their already-rooted prepared vocabulary. No coloring callback
            // is called again, so retire its host indexes and theorem caches
            // before collecting, rather than rooting all its dead temporaries.
            delete batch_library.coverProofs;batch_library.coverProofs=nullptr;
            four_color_flip_proofs_end(batch_library.flipProofs);batch_library.flipProofs=nullptr;
            four_color_scan_proofs_end(batch_library.scanProofs);batch_library.scanProofs=nullptr;
            fourcolor::shared_interfaces.clear_proofs();
            for(auto*e:graphs)delete e;
            graphs.clear();active_experiment=nullptr;
            size_t before=theory_reserved_count();
            theory_collect_temporary_definitions(true);
            if(std::getenv("UM4CT_TRACE_COMPONENTS"))
                std::cerr<<"Coloring retirement: reserved "<<before<<" -> "<<theory_reserved_count()<<'\n';
        }else{
            for(Symbol s=2;s<=get_last_const();++s)collection_symbols.push_back(s);
            collection_roots=theory_roots(collection_symbols.data(),collection_symbols.size());
        }
        if(reflections)structure_allow_temporary_collection(reflections);
        if(uniform)structure_allow_temporary_collection(uniform);
        if(bound)structure_allow_temporary_collection(bound);
        if(presentation)structure_allow_temporary_collection(presentation);
        for(auto*p:degree_proofs)if(p)structure_allow_temporary_collection(p);
    }
    if(resume_after_graphs){
        // Dispose of already-completed consumers against the fresh prefix,
        // before restoring the ownership counts in the checkpoint.
        if(resume_stage>=2&&reflections){structure_destroy(reflections);reflections=nullptr;}
        if(resume_stage>=3&&uniform){structure_destroy(uniform);uniform=nullptr;}
        for(unsigned i=0;i<7;++i)if(resume_stage>=4+i&&degree_proofs[i]){structure_destroy(degree_proofs[i]);degree_proofs[i]=nullptr;}
        restore_checkpoint();
        theory_require(facts.size()>=graph_count,"resumed graph facts");
    }
    if(!resume_after_graphs)save_checkpoint(1);
    uint64_t&reflection_calls=checkpoint_state.reflection_calls;
    if(reflections){uint64_t before=record_proof_input_steps();
        Theorem fact=structure_prove(reflections);facts.push_back(checkpoint?theory_retain(fact):fact);catalog->load(fact);
        reflection_calls=record_proof_input_steps()-before;
        structure_report(reflections,false);structure_destroy(reflections);reflections=nullptr;
        save_checkpoint(2);
    }
    uint64_t&presentation_calls=checkpoint_state.presentation_calls;uint64_t&uniform_calls=checkpoint_state.uniform_calls;
    uint64_t final_calls=0,minimality_preparation=0;Theorem result;
    if(final_assembly){
        uint64_t before=record_proof_input_steps();auto&cap=checkpoint_state.cap;
        if(uniform){cap=theory_retain(structure_prove(uniform));
            uniform_calls=record_proof_input_steps()-before;structure_report(uniform,false);structure_destroy(uniform);uniform=nullptr;save_checkpoint(3);}
        auto&degree_facts=checkpoint_state.degrees;
        for(unsigned i=0;i<final_presentations.size();++i){if(degree_facts[i])continue;before=record_proof_input_steps();
            std::cerr<<"Starting presentation degree "<<5+i<<"; generated="<<before
                     <<" reserved_slots="<<theory_reserved_count()<<'\n';
            try{degree_facts[i]=theory_retain(structure_prove(degree_proofs[i]));}
            catch(const std::exception&e){throw std::runtime_error("degree "+std::to_string(5+i)+": "+e.what());}
            presentation_calls+=record_proof_input_steps()-before;
            structure_report(degree_proofs[i],false);structure_destroy(degree_proofs[i]);degree_proofs[i]=nullptr;
            if(!topological_export||i<6)save_checkpoint(4+i);
        }
        if(topological_export&&resume_env&&resume_stage==10){
            result=facts.back();
            fourcolor::FinalAssembly::exact(result,challenge);
        }else{
            before=record_proof_input_steps();result=final_assembly->finish(degree_facts,cap,final_presentations.size());
            minimality_preparation=final_assembly->minimality_preparation;
            final_calls=record_proof_input_steps()-before-minimality_preparation;
            save_topological_premise(result);
        }
        for(Theorem t:degree_facts)if(t)theory_release(t);
        theory_release(cap);
    }else if(presentation){
        uint64_t before=record_proof_input_steps();
        result=structure_prove(presentation);presentation_calls=record_proof_input_steps()-before;
        structure_report(presentation,false);structure_destroy(presentation);presentation=nullptr;
    }else if(uniform||!fixture.uniform.empty()){
        result=checkpoint_state.cap;
        if(uniform){
            uint64_t before=record_proof_input_steps();
            result=structure_prove(uniform);uniform_calls=record_proof_input_steps()-before;
            structure_report(uniform,false);structure_destroy(uniform);uniform=nullptr;
            if(!fixture.uniform.empty()){
                checkpoint_state.cap=theory_retain(result);
                save_checkpoint(3);
            }
        }
        if(!fixture.uniform.empty()){
            Theorem end=theory_scratch_reserve(4);
            theory_require(rule_proj1(X,Y,end)&&rule_proj2(X,Y,end+1)&&rule_refl(boolean.True,end+2)&&
                rule_substitute1(checkpoint_state.cap,end,end+1,end+2,end+3),"emit exact bounded uniform degree exclusion");
            result=end+3;
            theory_release(checkpoint_state.cap);
        }
    }else if(bound){
        result=structure_prove(bound);
        structure_report(bound,false);structure_destroy(bound);
    }else if(bounded_exclusion){
        if(topological_fixture&&resume_env&&resume_stage==10){
            result=facts.back();
        }else{
            Theorem end=theory_scratch_reserve(4);
            theory_require(!facts.empty()&&rule_proj1(X,Y,end)&&rule_proj2(X,Y,end+1)&&
                rule_refl(boolean.True,end+2)&&rule_substitute1(facts.back(),end,end+1,end+2,end+3),
                "emit exact bounded configuration exclusion");
            result=end+3;
            save_topological_premise(result);
        }
    }else{
        if(checkpoint){
            Theorem tt=proof_as_application(proof_symm(bool_and_idempotent(boolean.True)),boolean.And,boolean.True,boolean.True);
            std::function<Theorem(unsigned)> join=[&](unsigned node){const auto&t=tree[node];if(t.leaf>=0)return facts[t.leaf];
                ScratchMark mark=theory_scratch_mark();Theorem a=join(t.left),b=join(t.right),r=theory_scratch_reserve(1);
                theory_require(rule_substitute2(t.definition,a,b,tt,r),"checkpoint conjunction");return theory_scratch_return(mark,r);};
            result=join(root);
        }else result=graphs[0]->join(tree,root,facts);
        // A one-leaf conjunction only returns an existing fact. Catalog
        // bookkeeping may have emitted helpers since it was proved, so select
        // the actual endpoint using kernel rules before ending the stream.
        if(tree[root].leaf>=0){
            Theorem end=theory_scratch_reserve(4);
            theory_require(rule_proj1(X,Y,end)&&rule_proj2(X,Y,end+1)&&
                rule_refl(boolean.True,end+2)&&
                rule_substitute1(result,end,end+1,end+2,end+3),"final single-source exclusion");
            result=end+3;
        }
    }
    if(topological_export){
        const ThmBody expected={boolean.True,bridge_symbol,X,Y};
        Theorem fact=lemma_find(bridge_key.c_str(),&expected);
        theory_require(fact!=0,"missing checked step-7 implication in producer checkpoint");
        Symbol comb=require_combinatorial_four_color(batch_library.state);
        Symbol public_challenge=definition_require(batch_library.state,&four_color_challenge("four-color")->recipe);
        Theorem implication=proof_equation(proof_trans(proof_equation(fact),topology_opened(bridge_symbol,X,Y)));
        fourcolor::FinalAssembly::exact(implication,term(boolean.Impl,comb,public_challenge));
        // The small replay has the conditional theorem as its exact endpoint.
        // Discharge the proved exclusion through the same application path.
        if(topological_fixture)implication=proof_equation(logic_from_truth(get_thm(result)->f,fact));
        else fourcolor::FinalAssembly::exact(result,comb);
        size_t before=record_proof_input_steps();
        result=finish_topological(implication,result,supplied_challenge);
        final_calls+=record_proof_input_steps()-before;
        challenge=supplied_challenge;
    }
    ThmBody h=*get_thm(result);
    theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"batch conjunction conclusion");
    uint64_t generated=record_proof_input_steps();theory_require(fourcolor::shared_interfaces.admissions.size()==fixed_assumptions,"no admissions during batch proving");theory_require(record_proof_end(),"batch export");checkpoint.reset();theory_require(!fclose(destination),"close batch export");
    if(semantic_batch){std::ofstream assembly(prefix+".assembly.json");assembly<<"{\"presentation_calls\":"<<presentation_calls<<",\"uniform_calls\":"<<uniform_calls<<",\"final_calls\":"<<final_calls<<",\"minimality_preparation_calls\":"<<minimality_preparation<<",\"reflection_calls\":"<<reflection_calls<<",\"catalog_sources\":"<<catalog->size()<<",\"fixed_assumptions\":"<<fixed_assumptions
        <<",\"lazy_graphs\":"<<(lazy_graphs?"true":"false")<<",\"resident_coloring_compilers\":"<<(lazy_graphs?1:graph_count)
        <<",\"prefix_kernel_slots\":"<<prefix_kernel_slots<<",\"streamed_preparation_calls\":"<<streamed_preparation_calls
        <<",\"finitary_startup_calls\":"<<checkpoint_state.startup_calls<<",\"finitary_assembly_preparation_calls\":"<<finitary_assembly_preparation
        <<",\"target\":\""<<(!fixture.degree.empty()?"degree-exclusion":!fixture.bound.empty()?"source-bound":
            topological_fixture?"topological-conditional-fixture":topological_export?"topological":
            bounded_exclusion?"configuration-exclusion":combinatorial_export?"combinatorial":final_assembly?"geometric":"fixture")<<"\"}\n";
        theory_require(bool(assembly),"write presentation assembly report");}
    std::ofstream report(prefix+".json");report<<"{\"generated\":"<<generated<<",\"exported\":"<<record_proof_steps()<<",\"graphs\":"<<graph_count<<",\"shared_hits\":"<<fourcolor::shared_interfaces.hits<<",\"shared_entries\":"<<fourcolor::shared_interfaces.reductions.size()<<",\"rule_hits\":"<<fourcolor::shared_interfaces.rule_hits<<",\"rule_builds\":"<<fourcolor::shared_interfaces.rule_builds<<",\"count_hits\":"<<fourcolor::shared_interfaces.count_hits<<",\"admissions\":"<<fourcolor::shared_interfaces.admissions.size()<<",\"slots\":"<<get_thm_used_space()<<"}\n";
    if(collection_roots)theory_roots_end(collection_roots);
    theory_roots_end(prepared_roots);
    catalog.reset();
    fourcolor::shared_interfaces.clear_proofs();
    delete batch_library.coverProofs;
    four_color_flip_proofs_end(batch_library.flipProofs);
    four_color_scan_proofs_end(batch_library.scanProofs);
    for(auto* e:graphs)delete e;
    four_color_flips_end(batch_library.flips);four_color_scans_end(batch_library.scans);
    delete batch_library.covers;definitions_end(batch_library.state);
    fourcolor::shared_interfaces.clear_admissions();
    std::cout<<"Batch proven: generated="<<generated<<" exported="<<record_proof_steps()<<"\n";
    return 0;
}catch(const std::exception& e){std::cerr<<"flip-certificate: "<<e.what()<<'\n';return 2;}}
