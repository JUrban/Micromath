/* Experimental single-diagram integration. Generic semantic interfaces are
 * explicitly admitted, but no witness coloring, target goodness, or SAT input
 * exclusion is admitted as a true concrete fact. */
#include "diagram-certificate.h"
#include "extension-interface.h"
#include "schema-fingerprint.h"
#include "prover/four-color/diagram-input.h"
#include "prover/four-color/candidate-input.h"
#include <algorithm>
#include <array>
#include <cerrno>
#include <cstdlib>
#include <tuple>
#include <fstream>
#include <functional>
#include <map>
#include <set>
#include <sstream>
#include <vector>
extern "C" {
#include "prover/logic/bool.h"
#include "prover/logic/meet.h"
#include "prover/logic/signed.h"
#include "prover/logic/boolean-prover.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/recipes.h"
#include "sat/lrat.h"
#include "sat/equality.h"
#include "prover/core/export.h"
#include "definitions/four-color/color-constraints.h"
}

// Each diagram owns its weights, SAT atoms and temporary proof caches.
struct DiagramContext {
DiagramAdmission admit; DiagramUncons uncons;
FourColorCompatibilities* compatibility_definitions=nullptr;
FourColorScanProofs* compatibility_proofs=nullptr;
uint64_t compatibility_schema_steps=0,compatibility_repeat_steps=0;
size_t compatibility_nodes=0,compatibility_suffixes=0;
DefinitionState* native_definitions=nullptr;
FourColorScans* native_scans=nullptr;
FourColorObservationProofs* native_proofs=nullptr;
uint64_t native_library_steps=0,native_schema_steps=0,native_repeat_steps=0;
Symbol good,cons[4],bad,challenge;
TheoryRoots* challenge_root=nullptr;
unsigned nv,width;
std::vector<unsigned> ring,inside,order;
std::vector<std::pair<unsigned,unsigned>> edges,contracts;
std::vector<std::array<Symbol,4>> atoms;
std::vector<std::array<Symbol,2>> color_bits;
struct GateClause {size_t clause;unsigned branch,mode;std::array<Symbol,6> args;};
std::vector<GateClause> gate_clauses;
std::map<std::pair<unsigned,unsigned>,BooleanLemma*> gate_lemmas;
uint64_t gate_calls=0;
std::vector<Symbol> variables;
struct Clause {std::vector<int64_t> literals;Symbol node;Theorem fact=0;};
std::vector<Clause> clauses;
size_t base_count;
struct Family {std::vector<unsigned> colors,masks;Symbol check;unsigned state;Theorem law,shape,check_fact=0,reduced_law=0;};
std::vector<Family> families;
std::map<std::string,unsigned> seed_family;
struct Target {Symbol list;Theorem fact;};
std::map<std::string,Target> targets;
struct Image {std::string canonical;unsigned palette;std::string word;};
std::vector<Image> images;
std::vector<Clause> image_clauses;
uint64_t family_calls=0,family_proofs=0;
std::vector<std::pair<size_t,unsigned>> broad_clauses;
Theorem extension_schema=0;
DefinitionState* extension_definitions=nullptr;
fourcolor::ExtensionCode* extension_code=nullptr;
fourcolor::ExtensionInterface* extension_interface=nullptr;
std::string witness_compilation_report="{}";
Symbol extension_proper=0;
fourcolor::DiagramInput* selected_input=nullptr;
bool select_input=true;
uint64_t selection_prepare_calls=0,selection_evaluate_calls=0,selection_close_calls=0;
bool admitted_extension=false,admitted_observations=false;
uint64_t observation_compile_calls=0,observation_compile_repeat=0,goodness_compile_calls=0;
Symbol seed_code=0;
uint64_t extension_calls=0,extension_repeat_calls=0;
size_t extension_applications=0;
// Expose seed inclusion in the definition: good = checkedSeeds OR residualGood.
// A shared Boolean inclusion theorem replaces every generated family admission.
// The graph interpretation of goodness remains in the other admitted interfaces.
bool admitted_seed_families=false,seed_interfaces_ready=false;
Symbol seed_residual;
struct SeedUnion {Symbol symbol;unsigned left,right;int family;};
std::vector<SeedUnion> seed_unions;
unsigned seed_union_root=0;
uint64_t seed_interface_calls=0,seed_interface_library_calls=0,seed_interface_repeat_calls=0;
BooleanLemma* seed_union_inclusion[2]{};
std::vector<Theorem> observation_absorption;
Theorem bad_unit=0;
bool native_inputs=false,direct_seeds=true;
uint64_t seed_recipe_preparation=0;
uint64_t native_eval_calls=0,native_input_calls=0;
uint64_t native_cells=0,native_hits=0,native_observe_count=0;
uint64_t native_uncons_calls=0,native_compose_calls=0,native_transition_calls=0;
uint64_t native_good_calls=0,native_finish_calls=0;
uint64_t native_order_calls=0,native_order_preparation=0,native_ordered=0;
uint64_t native_once=0,native_multiple=0,native_unused=0,native_use_total=0,native_use_max=0,native_conflict_only=0,native_unit_inputs=0;
std::vector<std::array<unsigned,4>> palettes;
uint64_t seed_calls=0,observation_calls=0,base_calls=0,sat_calls=0,seed_check_calls=0;
uint64_t mask_evaluations=0,match_evaluations=0;
void need(bool b,const char*s){theory_require(b,s);}
Symbol out(Theorem t){return get_thm(t)->out;}
Theorem def(Symbol f,Symbol x,Symbol y){return theory_define(f,x,y);}
Symbol app(Symbol f,Symbol x,Symbol y){return out(def(f,x,y));}
Theorem sub1(Theorem m,Theorem a,Theorem b,Theorem x){Theorem t=theory_scratch_reserve(1);if(!rule_substitute1(m,a,b,x,t)){for(Theorem z:{m,a,b,x})theory_diagnose_theorem("diagram substitute1 input",z);need(false,"diagram substitute1");}return t;}
Theorem sub2(Theorem m,Theorem a,Theorem b,Theorem x){Theorem t=theory_scratch_reserve(1);if(!rule_substitute2(m,a,b,x,t)){for(Theorem z:{m,a,b,x})theory_diagnose_theorem("diagram substitute2 input",z);need(false,"diagram substitute2");}return t;}
Theorem constant(Symbol s){auto n=theory_node(s);if(n.constant)return n.constant;
    need(n.definition,"diagram constant definition");ThmBody h=*get_thm(n.definition);Theorem a=constant(h.x),b=constant(h.y),t=theory_reserve(2);
    need(rule_substitute2(n.definition,a,b,n.definition,t)&&rule_substitute2(n.definition,a+1,b+1,n.definition,t+1),"diagram constancy");theory_constant(s,t);return t;}
Theorem at(Symbol s,Symbol x){Theorem t=theory_scratch_reserve(3);subst_const(constant(s),x,x,t,t+1);return t;}
Symbol opaque_constant(const char*name){Symbol f=theory_opaque(name);Symbol s=app(f,boolean.True,boolean.False);constant(s);return s;}
Symbol neg(Symbol x){return app(boolean.Not,x,x);}
Symbol balanced(Symbol f,const std::vector<Symbol>& xs,size_t lo,size_t hi){need(lo<hi,"nonempty balanced expression");if(hi-lo==1)return xs[lo];size_t mid=(lo+hi)/2;
    Symbol a=balanced(f,xs,lo,mid),b=balanced(f,xs,mid,hi);return app(f,a,b);}
Symbol literal(int64_t i){return i>0?variables[i-1]:neg(variables[-i-1]);}
Symbol clause_node(const std::vector<int64_t>& ls){need(!ls.empty(),"nonempty input clause");Symbol n=literal(ls.back());for(size_t i=ls.size()-1;i-->0;)n=app(boolean.Or,literal(ls[i]),n);return n;}
void add(std::vector<int64_t> ls){clauses.push_back({ls,selected_input||!select_input?clause_node(ls):boolean.False,0});}
int64_t atom(unsigned v,unsigned c){return 4*v+c+1;}
bool contracted(unsigned a,unsigned b){if(a>b)std::swap(a,b);return std::find(contracts.begin(),contracts.end(),std::make_pair(a,b))!=contracts.end();}
std::string canonical(const std::string& w){std::string result;std::array<int,4> map{-1,-1,-1,-1};int next=0;for(char c:w){need(c>='0'&&c<='3',"image color");if(map[c-'0']<0)map[c-'0']=next++;result+=char('0'+map[c-'0']);}return result;}

// Compatibility predicates reconstruct vertex colors from a proper cyclic XOR
// trace, anchored at zero. The states share remaining mask suffixes.
struct Mask {std::vector<unsigned> masks;unsigned compiled,color;Symbol symbol;Theorem base;std::array<unsigned,4> next;std::array<Theorem,4> laws;};
std::vector<Mask> masks;
std::map<std::pair<std::vector<unsigned>,unsigned>,unsigned> mask_ids;
unsigned mask_id(const std::vector<unsigned>& m,unsigned c){auto key=std::make_pair(m,c);auto it=mask_ids.find(key);if(it!=mask_ids.end())return it->second;
    unsigned i=masks.size();Mask s{};s.masks=m;s.color=c;if(compatibility_definitions){s.compiled=four_color_compatibility(compatibility_definitions,m.data(),m.size(),c);s.symbol=four_color_compatibility_view(compatibility_definitions,s.compiled).symbol;}else s.symbol=theory_opaque("experiment.compatibilityState");masks.push_back(s);mask_ids[key]=i;return i;}
void prepare_masks(){for(size_t i=0;i<masks.size();++i){Mask s=masks[i];if(!compatibility_definitions)masks[i].base=admit(s.masks.empty()&&s.color==0?boolean.True:boolean.False,s.symbol,boolean.False,boolean.False,"compatibility-empty");
    for(unsigned c=0;c<4;++c){Symbol next=boolean.False;unsigned j=UINT32_MAX;
        if(!s.masks.empty()&&(s.masks[0]>>s.color&1)&&c<3){auto rest=s.masks;rest.erase(rest.begin());j=mask_id(rest,s.color^(c+1));next=masks[j].symbol;}
        masks[i].next[c]=j;if(!compatibility_definitions)masks[i].laws[c]=admit(next,s.symbol,cons[c],cons[c],"compatibility-cons (one transition)");}}}
// Build a law only when a seed evaluation needs it. The shared DAG cache
// owns the returned handle; no temporary proof escapes eval_mask's scratch.
Theorem mask_law(unsigned id,unsigned mode){
    Mask& m=masks[id];Theorem& saved=mode?m.laws[mode-1]:m.base;if(saved)return saved;
    need(compatibility_proofs!=nullptr,"compatibility proof provider attached");
    uint64_t before=record_proof_input_steps();
    saved=mode?four_color_compatibility_cons(compatibility_proofs,compatibility_definitions,m.compiled,mode-1):
        four_color_compatibility_empty(compatibility_proofs,compatibility_definitions,m.compiled);
    compatibility_schema_steps+=record_proof_input_steps()-before;before=record_proof_input_steps();
    Theorem repeated=mode?four_color_compatibility_cons(compatibility_proofs,compatibility_definitions,m.compiled,mode-1):
        four_color_compatibility_empty(compatibility_proofs,compatibility_definitions,m.compiled);
    need(repeated==saved,"stable cached compatibility law");
    compatibility_repeat_steps+=record_proof_input_steps()-before;return saved;
}
// Equal compiled predicates use the same node, so their applications share
// proofs even when reached from different mask/color parameter tuples.
std::map<std::pair<Symbol,Symbol>,Theorem> mask_cache;
Theorem eval_mask(unsigned id,Symbol l){if(l==boolean.False)return mask_law(id,0);auto key=std::make_pair(masks[id].symbol,l);auto old=mask_cache.find(key);if(old!=mask_cache.end())return old->second;
    ScratchMark mark=theory_scratch_mark();unsigned c;Symbol tail;Theorem d=uncons(l,&c,&tail);auto s=masks[id];Theorem result=s.next[c]==UINT32_MAX?at(boolean.False,tail):eval_mask(s.next[c],tail);
    Theorem t=sub1(mask_law(id,c+1),d,d,result);t=theory_retain(t);mask_cache[key]=t;++mask_evaluations;theory_scratch_reset(mark);return t;}

// A color-observation state returns the OR of all mismatches with a palette
// image of the trace. It is evaluated, not replaced by a host-generated clause.
struct Match {unsigned pos,color,palette;Symbol symbol;Theorem base;std::array<unsigned,4> next;std::array<Theorem,4> law,shape;};
std::vector<Match> matches;
std::map<std::array<unsigned,3>,unsigned> match_ids;
std::vector<unsigned> match_start;
std::vector<Theorem> observations,observation_defs;
unsigned match_id(unsigned pos,unsigned c,unsigned p){std::array<unsigned,3> key{pos,c,p};auto it=match_ids.find(key);if(it!=match_ids.end())return it->second;
    unsigned i=matches.size();Match m{};m.pos=pos;m.color=c;m.palette=p;m.symbol=theory_opaque("experiment.boundaryMismatchState");matches.push_back(m);match_ids[key]=i;return i;}
void prepare_matches(){for(unsigned p=0;p<24;++p)match_start.push_back(match_id(0,0,p));
    for(size_t i=0;i<matches.size();++i){Match m=matches[i];matches[i].base=admit(m.pos==width&&m.color==0?boolean.False:boolean.True,m.symbol,boolean.False,boolean.False,"mismatch-empty");
        for(unsigned e=0;e<4;++e){if(m.pos==width||e==3){matches[i].next[e]=UINT32_MAX;matches[i].law[e]=admit(boolean.True,m.symbol,cons[e],cons[e],"mismatch-invalid-length-or-edge");continue;}
            unsigned j=match_id(m.pos+1,m.color^(e+1),m.palette);Symbol a=neg(atoms[ring[m.pos]][palettes[m.palette][m.color]]);
            constant(a);Theorem shape=def(boolean.Or,a,matches[j].symbol);matches[i].shape[e]=shape;matches[i].next[e]=j;
            matches[i].law[e]=admit(out(shape),m.symbol,cons[e],cons[e],"mismatch-cons (one comparison)");}}
    for(unsigned p=0;p<24;++p){Theorem d=def(boolean.Impl,bad,matches[match_start[p]].symbol);observation_defs.push_back(d);
        observations.push_back(admit(good,boolean.And,good,out(d),"semantic observation: good boundary excluded under counterexample, any palette"));}}
std::map<std::pair<unsigned,Symbol>,Theorem> match_cache;
std::map<Symbol,Theorem> or_zero;
Theorem eval_match(unsigned id,Symbol l){if(l==boolean.False)return matches[id].base;auto key=std::make_pair(id,l);auto old=match_cache.find(key);if(old!=match_cache.end())return old->second;
    ScratchMark mark=theory_scratch_mark();unsigned c;Symbol tail;Theorem d=uncons(l,&c,&tail);Match m=matches[id];Theorem result;
    if(m.next[c]==UINT32_MAX)result=at(boolean.True,tail);
    else{ThmBody h=*get_thm(m.shape[c]);Theorem rest=eval_match(m.next[c],tail),value;
        if(out(rest)==boolean.False){auto it=or_zero.find(h.x);if(it==or_zero.end()){value=theory_keep(proof_as_application(proof_symm(bool_or_false(h.x)),boolean.Or,h.x,boolean.False));or_zero[h.x]=value;}else value=it->second;}
        else value=def(boolean.Or,h.x,out(rest));
        Theorem a=at(h.x,tail);result=sub2(m.shape[c],a,rest,value);}
    Theorem t=sub1(m.law[c],d,d,result);t=theory_retain(t);match_cache[key]=t;++match_evaluations;theory_scratch_reset(mark);return t;}

// Native observation carries the same counterexample guard through the mask
// argument. State recurrences are proved by the ordinary scan provider; only
// goodness-to-observation semantics remain admitted. The comparison switch
// retains the old opaque state interfaces explicitly.
struct NativeState {FourColorObservation compiled{};unsigned pos,color,palette;Symbol symbol;Theorem base;std::array<unsigned,4> next;std::array<Theorem,4> law,shape,filter;};
std::vector<NativeState> native_states;
std::map<std::array<unsigned,3>,unsigned> native_ids;
std::vector<unsigned> native_starts;
std::vector<Theorem> native_observations;
Theorem diagonal_cons[4],diagonal_good;
std::map<std::tuple<unsigned,Symbol,unsigned>,Theorem> native_cache;
bool native_direct_transitions=!(getenv("UM4CT_NATIVE_TRANSITIONS")&&std::string(getenv("UM4CT_NATIVE_TRANSITIONS"))=="0");
bool native_use_blocks=!(getenv("MICROMATH_DIAGRAM_BLOCKS")&&std::string(getenv("MICROMATH_DIAGRAM_BLOCKS"))=="0");
struct NativeArguments {Theorem head,mask;};
std::map<std::array<Symbol,3>,NativeArguments> native_heads;
std::map<std::tuple<Symbol,Symbol,unsigned>,Theorem> native_values;
uint64_t native_head_hits=0,native_value_hits=0,native_head_preparation=0,native_value_preparation=0;
size_t native_transition_limit=32768;
size_t native_head_entries=0,native_value_entries=0;
unsigned native_id(unsigned pos,unsigned c,unsigned p){std::array<unsigned,3> key{pos,c,p};auto it=native_ids.find(key);if(it!=native_ids.end())return it->second;
    unsigned id=native_states.size();NativeState n{};n.pos=pos;n.color=c;n.palette=p;
    if(!native_definitions)n.symbol=theory_opaque("experiment.nativeBoundaryState");
    native_states.push_back(n);native_ids[key]=id;
    if(native_definitions){
        if(pos==width)n.compiled=four_color_observation_terminal(native_definitions,native_scans,c==0);
        else{FourColorObservation children[3];
            for(unsigned e=0;e<3;++e){unsigned child=native_id(pos+1,c^(e+1),p);children[e]=native_states[child].compiled;}
            Symbol weight=app(boolean.And,bad,atoms[ring[pos]][palettes[p][c]]);constant(weight);
            n.compiled=four_color_observation_step(native_definitions,native_scans,weight,children);
        }
        n.symbol=n.compiled.symbol;native_states[id]=n;
    }
    return id;
}
Theorem native_law(unsigned id,unsigned mode){
    NativeState& n=native_states[id];Theorem& saved=mode?n.law[mode-1]:n.base;if(saved)return saved;
    need(native_proofs!=nullptr,"native proof provider attached");uint64_t before=record_proof_input_steps();
    saved=four_color_observation_law(native_proofs,n.compiled,mode);
    native_schema_steps+=record_proof_input_steps()-before;before=record_proof_input_steps();
    need(four_color_observation_law(native_proofs,n.compiled,mode)==saved,"stable observer law");
    native_repeat_steps+=record_proof_input_steps()-before;return saved;
}
void prepare_native(){
    if(const char* setting=getenv("UM4CT_NATIVE_CACHE")){
        char* end;errno=0;unsigned long long n=std::strtoull(setting,&end,10);
        need(!errno&&*setting&&*setting!='-'&&!*end&&n<=32768,"native transition cache limit (0..32768)");native_transition_limit=n;
    }
    for(unsigned c=0;c<4;++c)diagonal_cons[c]=def(cons[c],X,X);
    diagonal_good=def(good,X,X);
    for(unsigned p=0;p<24;++p)native_starts.push_back(native_id(0,0,p));
    for(size_t i=0;i<native_states.size();++i){NativeState n=native_states[i];
        if(!native_definitions)native_states[i].base=admit(n.pos==width&&n.color==0?Symbol(Y):boolean.False,n.symbol,boolean.False,Y,"native boundary empty: return mask only at the closed endpoint");
        for(unsigned e=0;e<4;++e){if(n.pos==width||e==3){native_states[i].next[e]=UINT32_MAX;if(!native_definitions)native_states[i].law[e]=admit(boolean.False,n.symbol,out(diagonal_cons[e]),Y,"native boundary invalid transition");continue;}
            unsigned j=native_id(n.pos+1,n.color^(e+1),n.palette);Symbol p=app(boolean.And,bad,atoms[ring[n.pos]][palettes[n.palette][n.color]]);constant(p);
            native_states[i].filter[e]=def(boolean.And,p,Y);native_states[i].shape[e]=def(boolean.And,p,native_states[j].symbol);native_states[i].next[e]=j;
            if(!native_definitions)native_states[i].law[e]=admit(out(native_states[i].shape[e]),n.symbol,out(diagonal_cons[e]),Y,"native boundary transition: intersect the mask with the guarded color");}}
    for(unsigned p=0;p<24;++p)native_observations.push_back(admitted_observations||!native_definitions?admit(boolean.False,boolean.And,out(diagonal_good),native_states[native_starts[p]].symbol,"good boundary annihilates the counterexample matching filter, any palette and mask"):0);
    if(!admitted_observations&&native_definitions){extension_interface->prepare_observations(native_scans,seed_code,good,extension_proper);constant(extension_interface->model());}
}
// Shared literal commutation, proved from Boolean algebra. Concrete evaluations
// insert a passive literal behind only the requested output prefix; they never
// build a full boundary-order filter and then convert that finished equation.
Theorem native_swap_template=0,native_left_unit=0;
Theorem native_left_identity(){
    if(!native_left_unit)native_left_unit=theory_retain(sub2(boolean.commutative,
        proof_app(Y,boolean.True,X),proof_app(X,boolean.True,X),boolean.identity));
    return native_left_unit;
}
std::map<std::pair<Symbol,Symbol>,Theorem> native_swaps;
Theorem native_swap(Symbol head,Symbol front){auto key=std::make_pair(head,front);auto it=native_swaps.find(key);if(it!=native_swaps.end())return it->second;
    uint64_t start=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();
    if(!native_swap_template){Symbol p=unary(boolean.P0,X),q=unary(boolean.P1,X),a[]={p,q,Y};
        Symbol hp=app(boolean.And,p,Y),hq=app(boolean.And,q,Y);
        Symbol lhs=app(boolean.And,q,hp),rhs=app(boolean.And,p,hq);
        Theorem eq=boolean_equation(lhs,rhs,3,a);
        native_swap_template=theory_retain(proof_as_application(eq,boolean.And,p,hq));}
    Theorem h=theory_node(head).definition,q=theory_node(front).definition;ThmBody hb=*get_thm(h),qb=*get_thm(q);
    need(hb.f==boolean.And&&qb.f==boolean.And&&hb.y==Y&&qb.y==Y,"native literal filter form");
    Theorem source=def(head,X,front),target=def(front,X,head);
    Theorem p_at=proof_app(hb.x,X,front),y_at=proof_app(Y,X,front);
    Theorem first=sub1(h,p_at,y_at,source);
    Theorem second=sub1(q,proof_app(qb.x,X,head),proof_app(Y,X,head),target);
    Theorem facts[]={first,second,h,q};Symbol packed=app(boolean.Pair,hb.x,qb.x);
    Theorem eq=proof_application_instantiate_facts(native_swap_template,packed,Y,4,facts);
    Theorem result=sub2(h,p_at,y_at,eq);need(out(result)==out(target),"native swap exact composed output");
    result=theory_retain(result);native_swaps[key]=result;
    native_order_preparation+=record_proof_input_steps()-start;theory_scratch_reset(mark);return result;
}
Theorem native_insert(Symbol head,Symbol suffix,unsigned active){
    if(!active)return def(head,X,suffix);
    Theorem d=theory_node(suffix).definition;need(d!=0,"native active suffix definition");ThmBody b=*get_thm(d);
    Symbol front,tail;
    if(b.f==boolean.And&&b.y==Y){front=suffix;tail=Y;}
    else{need(b.x==X,"native composition spine");front=b.f;tail=b.y;}
    Theorem inside=native_insert(head,tail,active-1),target=def(front,X,out(inside));
    Theorem swap=native_swap(head,front),x=proof_app(X,X,tail);
    Theorem target_at=sub2(theory_node(out(swap)).definition,x,inside,target);
    return sub1(swap,x,proof_app(front,X,tail),target_at);
}
struct NativeBlock {
    unsigned end;
    Theorem law;
    // Own the first definition; tail entries borrow from cached child recipes.
    std::vector<Theorem> steps;
};
std::map<std::pair<unsigned,Symbol>,NativeBlock> native_blocks;
uint64_t native_block_preparation=0,native_block_uses=0;
NativeBlock native_block(unsigned id,Symbol prefix){
    auto key=std::make_pair(id,prefix);auto found=native_blocks.find(key);
    if(found!=native_blocks.end())return found->second;
    uint64_t before=record_proof_input_steps(),nested=native_block_preparation,schemas=diagram_native_calls();
    ScratchMark mark=theory_scratch_mark();
    unsigned c=0;while(c<4&&cons[c]!=prefix)++c;
    bool single=c<4;ThmBody body{};
    if(!single){body=*get_thm(theory_node(prefix).definition);c=0;while(c<4&&cons[c]!=body.f)++c;
        need(c<4&&body.x==body.y,"native block constructor");}
    NativeState n=native_states[id];need(n.next[c]!=UINT32_MAX,"native valid block transition");
    NativeBlock tail;
    if(single){tail.end=n.next[c];tail.law=proof_refl(native_states[tail.end].symbol);}
    else tail=native_block(n.next[c],body.x);
    Theorem q=def(out(n.filter[c]),out(tail.law),out(tail.law));
    Theorem value=sub2(native_transition(id,c),tail.law,tail.law,q);
    Theorem head;Symbol argument=X;
    if(single)head=proof_refl(out(diagonal_cons[c]));
    else{
        Theorem dt=def(body.x,X,X),dp=def(prefix,X,X);argument=out(dt);
        Theorem expanded=sub1(theory_node(prefix).definition,dt,dt,dp);
        Theorem x=proof_app(X,argument,Y);head=sub2(diagonal_cons[c],x,x,expanded);
    }
    NativeBlock result{tail.end,theory_retain(sub1(native_law(id,c+1),head,proof_app(Y,argument,Y),value)),{}};
    result.steps.push_back(theory_retain(q));
    result.steps.insert(result.steps.end(),tail.steps.begin(),tail.steps.end());
    native_blocks.emplace(key,result);
    native_block_preparation+=record_proof_input_steps()-before-(native_block_preparation-nested)-(diagram_native_calls()-schemas);
    theory_scratch_reset(mark);return result;
}
Theorem native_eval_block(unsigned id,Symbol list){
    uint64_t start=record_proof_input_steps(),schemas=diagram_native_calls();
    Theorem source=theory_node(list).definition;ThmBody h=*get_thm(source);
    need(h.x==h.y,"native block list tail");
    NativeBlock r=native_block(id,h.f);
    native_compose_calls+=record_proof_input_steps()-start-(diagram_native_calls()-schemas);
    Theorem result=native_eval(r.end,h.x,0);start=record_proof_input_steps();
    for(auto i=r.steps.rbegin();i!=r.steps.rend();++i){
        ThmBody q=*get_thm(*i);Symbol suffix=out(result);
        Theorem literal=theory_node(q.f).definition,value;
        if(native_direct_transitions)value=native_value(literal,suffix,0);
        else if(suffix==Y)value=native_diagonal(literal);
        else{Theorem root=def(q.f,X,suffix),y=proof_app(Y,X,suffix);
            value=sub1(native_diagonal(literal),y,y,root);}
        result=sub2(*i,result,result,value);
    }
    native_compose_calls+=record_proof_input_steps()-start;start=record_proof_input_steps();
    NativeArguments arguments=native_arguments(source);
    result=sub1(r.law,arguments.head,arguments.mask,result);
    native_transition_calls+=record_proof_input_steps()-start;++native_block_uses;return result;
}
// A list head is independent of the observer state/palette. Retain its exact
// application at (tail,Y), together with the unchanged mask projection.
NativeArguments native_arguments(Theorem source){
    ThmBody h=*get_thm(source);need(h.x==h.y,"native diagonal constructor source");
    auto key=std::array<Symbol,3>{h.out,h.f,h.x};
    if(native_direct_transitions){auto old=native_heads.find(key);if(old!=native_heads.end()){++native_head_hits;return old->second;}}
    uint64_t start=record_proof_input_steps();
    Theorem x=proof_app(X,h.x,Y),diagonal=def(h.f,X,X);
    NativeArguments result{sub2(diagonal,x,x,source),proof_app(Y,h.x,Y)};
    if(native_direct_transitions&&native_heads.size()<native_transition_limit){result.head=theory_retain(result.head);result.mask=theory_retain(result.mask);native_heads.emplace(key,result);native_head_entries=native_heads.size();}
    native_head_preparation+=record_proof_input_steps()-start;return result;
}
// Cache the native diagonal filter application, already in the exact requested
// SAT order. Its key includes the selected-prefix length, never just a clause.
Theorem native_value(Theorem filter,Symbol suffix,unsigned active){
    if(suffix==Y)return native_diagonal(filter);
    Symbol f=out(filter);auto key=std::make_tuple(f,suffix,active);
    auto old=native_values.find(key);if(old!=native_values.end()){++native_value_hits;return old->second;}
    uint64_t start=record_proof_input_steps(),order=start;
    Theorem root=native_insert(f,suffix,active);native_order_calls+=record_proof_input_steps()-order;
    Theorem y=proof_app(Y,X,suffix),value=sub1(native_diagonal(filter),y,y,root);
    if(native_values.size()<native_transition_limit){value=theory_retain(value);native_values.emplace(key,value);native_value_entries=native_values.size();}
    native_value_preparation+=record_proof_input_steps()-start;return value;
}
Theorem native_eval(unsigned id,Symbol list,unsigned wanted){if(list==boolean.False)return native_law(id,0);
    // A selected prefix is already in boundary order. Its evaluation theorem is
    // identical to the unselected case; do not duplicate the suffix cache.
    unsigned local=wanted>>native_states[id].pos;if(!(local&(local+1)))wanted=0;
    auto key=std::make_tuple(id,list,wanted>>native_states[id].pos);auto it=native_cache.find(key);if(it!=native_cache.end()){++native_hits;return it->second;}
    ++native_cells;
    bool use_block=!wanted&&native_use_blocks;
    // A single constructor already has a native transition law. Do not wrap
    // it in a block recipe; reserve block compilation for genuine prefixes.
    if(use_block){
        ThmBody source=*get_thm(theory_node(list).definition);
        for(Symbol constructor:cons)if(source.f==constructor)use_block=false;
    }
    if(use_block){
        ScratchMark mark=theory_scratch_mark();Theorem result=theory_retain(native_eval_block(id,list));
        native_cache[key]=result;theory_scratch_reset(mark);return result;
    }
    uint64_t start=record_proof_input_steps();
    ScratchMark mark=theory_scratch_mark();unsigned c;Symbol tail;Theorem d=uncons(list,&c,&tail);
    NativeState n=native_states[id];Theorem result;
    native_uncons_calls+=record_proof_input_steps()-start;
    if(n.next[c]==UINT32_MAX){start=record_proof_input_steps();result=proof_app(boolean.False,tail,Y);native_compose_calls+=record_proof_input_steps()-start;}
    else{Theorem rest=native_eval(n.next[c],tail,wanted);start=record_proof_input_steps();Symbol r=out(rest);ThmBody f=*get_thm(n.filter[c]);Theorem value;
        unsigned active=(wanted&(1u<<n.pos))?0:__builtin_popcount(wanted>>(n.pos+1));
        if(native_direct_transitions)value=native_value(n.filter[c],r,active);
        else if(r==Y)value=native_diagonal(n.filter[c]);
        else{uint64_t order_start=record_proof_input_steps();
            Theorem root=native_insert(f.out,r,active);native_order_calls+=record_proof_input_steps()-order_start;
            Theorem y=proof_app(Y,X,r);value=sub1(native_diagonal(n.filter[c]),y,y,root);}
        result=sub2(native_transition(id,c),rest,rest,value);
        native_compose_calls+=record_proof_input_steps()-start;}
    Theorem law=native_law(id,c+1);start=record_proof_input_steps();
    NativeArguments arguments=native_arguments(d);
    result=sub1(law,arguments.head,arguments.mask,result);result=theory_retain(result);native_cache[key]=result;
    native_transition_calls+=record_proof_input_steps()-start;theory_scratch_reset(mark);return result;
}
Theorem native_observe(size_t i,unsigned wanted,bool unit_input){unsigned export_scope=proof_export_profile_scope(10);++native_observe_count;auto image=images[i];auto it=targets.find(image.canonical);need(it!=targets.end(),"native target has a proven Kempe fact");Target t=it->second;
    Theorem evaluated=native_eval(native_starts[image.palette],t.list,wanted);uint64_t start=record_proof_input_steps();Theorem x=proof_app(X,t.list,Y);
    uint64_t prepared=observation_compile_calls;
    Theorem g=sub2(diagonal_good,x,x,t.fact);
    if(!native_observations[image.palette]){
        native_observations[image.palette]=extension_interface->observation(image.palette,native_states[native_starts[image.palette]].symbol);
        observation_compile_calls=extension_interface->observation_calls;
        uint64_t before=record_proof_input_steps();need(extension_interface->observation(image.palette,native_states[native_starts[image.palette]].symbol)==native_observations[image.palette],"observation compiler reuse");observation_compile_repeat+=record_proof_input_steps()-before;
    }
    Theorem zero=sub1(native_observations[image.palette],g,evaluated,proof_app(boolean.False,t.list,Y));
    // Observation theorem preparation has its own counter. Keep it separate
    // from concrete uses, just as native schema preparation is separated.
    native_good_calls+=record_proof_input_steps()-start-(observation_compile_calls-prepared);start=record_proof_input_steps();
    if(unit_input){proof_export_profile_scope(export_scope);return zero;}
    Symbol f=out(evaluated);
    Theorem unit=proof_instantiate(native_left_identity(),f,Y);
    Theorem result=theory_scratch_reserve(3);unique_out(zero,unit,result,result+1);
    Theorem answer=proof_as_application(result,f,X,Y);native_finish_calls+=record_proof_input_steps()-start;proof_export_profile_scope(export_scope);return answer;
}

// Compile the pointwise constant color predicate into a diagonal filter once.
// A concrete transition then substitutes the SAME tail fact twice; no per-list
// reconstruction of And(p,tail), and no extra result symbol, is necessary.
std::map<std::pair<unsigned,unsigned>,Theorem> native_transitions;
std::map<Symbol,Theorem> native_diagonals;
Theorem native_diagonal(Theorem h){Symbol f=out(h);auto old=native_diagonals.find(f);if(old!=native_diagonals.end())return old->second;
    ThmBody b=*get_thm(h);Theorem result=sub2(h,proof_app(b.x,Y,Y),proof_app(Y,Y,Y),h);
    result=theory_retain(result);native_diagonals[f]=result;return result;
}
Theorem native_transition(unsigned id,unsigned c){auto key=std::make_pair(id,c);auto old=native_transitions.find(key);if(old!=native_transitions.end())return old->second;
    NativeState n=native_states[id];ThmBody h=*get_thm(n.filter[c]);Symbol next=native_states[n.next[c]].symbol;
    Theorem result=sub2(n.filter[c],proof_app(h.x,next,next),proof_app(Y,next,next),n.shape[c]);
    result=theory_retain(result);native_transitions[key]=result;return result;
}
// Host-only DAG accounting. This neither evaluates a Boolean nor supplies a
// proof; bool_evaluate below remains the source of every checked result.
std::map<Symbol,uint64_t> seed_check_visits;
std::set<Symbol> seed_check_roots;
uint64_t seed_check_occurrences=0,seed_check_requests=0;
uint64_t seed_check_size(Symbol s){
    if(s==boolean.True||s==boolean.False)return 0;
    auto found=seed_check_visits.find(s);if(found!=seed_check_visits.end())return found->second;
    Theorem d=theory_node(s).definition;need(d!=0,"profile closed Boolean definition");
    ThmBody h=*get_thm(d);uint64_t count=1+seed_check_size(h.x);
    if(h.x!=h.y)count+=seed_check_size(h.y);
    seed_check_visits.emplace(s,count);return count;
}
Theorem truth_of_check(Symbol check){
    if(getenv("UM4CT_PROFILE_GOODNESS")){
        ++seed_check_requests;seed_check_roots.insert(check);seed_check_occurrences+=seed_check_size(check);
    }
    Theorem ev=bool_evaluate(check);return proof_symm(ev);
}
Theorem seed_good_identity=0,seed_true_self=0;
std::map<Symbol,Theorem> seed_truth_preimages;
Theorem seed_truth_at(Theorem fact){
    ThmBody h=*get_thm(fact);need(h.out==boolean.True,"true seed compatibility");
    auto old=seed_truth_preimages.find(h.f);
    if(old==seed_truth_preimages.end())old=seed_truth_preimages.emplace(h.f,theory_retain(at(boolean.True,h.f))).first;
    if(!seed_true_self)seed_true_self=theory_retain(at(boolean.True,boolean.True));
    return sub2(old->second,fact,fact,seed_true_self);
}
Theorem seed_close(Family& family,Theorem g,Theorem compatible){
    uint64_t start=record_proof_input_steps();
    if(!family.reduced_law){
        Symbol predicate=masks[family.state].symbol;
        Theorem identity=proof_instantiate(native_left_identity(),predicate,Y);
        Theorem reduced=sub2(family.shape,family.check_fact,proof_refl(predicate),identity);
        family.reduced_law=theory_retain(sub1(family.law,proof_refl(good),reduced,reduced));
    }
    if(!seed_good_identity)seed_good_identity=theory_retain(proof_instantiate(boolean.identity,good,Y));
    Theorem both=sub1(family.reduced_law,g,compatible,compatible);
    Theorem result=sub2(seed_good_identity,g,seed_truth_at(compatible),both);
    seed_recipe_preparation+=record_proof_input_steps()-start-3;
    return result;
}
Theorem close_true(Theorem law,Theorem g,Theorem p){Theorem a=sub1(law,g,p,p);Theorem identity=proof_instantiate(boolean.identity,out(g),Y);Theorem t=theory_scratch_reserve(3);unique_out(a,identity,t,t+1);return proof_as_application(t,good,get_thm(g)->x,get_thm(g)->y);}


void diagram_native_setup(DefinitionState*s,FourColorScans*scans){
    need(native_states.empty()&&!native_definitions,"native setup precedes states");native_definitions=s;native_scans=scans;
}
void diagram_native_bind_proofs(FourColorScanProofs*p){
    if(!native_definitions)return;
    uint64_t before=record_proof_input_steps();
    native_proofs=four_color_observation_proofs_begin(native_scans,p);
    native_library_steps=record_proof_input_steps()-before;
}
uint64_t diagram_native_calls(){return native_library_steps+native_schema_steps+native_repeat_steps;}
void diagram_native_end(){four_color_observation_proofs_end(native_proofs);native_proofs=nullptr;native_definitions=nullptr;native_scans=nullptr;}

void diagram_compatibility_setup(DefinitionState*s,FourColorScans*scans){
    need(!compatibility_definitions&&masks.empty(),"compatibility setup precedes states");
    compatibility_definitions=four_color_compatibilities_begin(s,scans);
}
void diagram_compatibility_bind_proofs(FourColorScanProofs*p){
    if(!compatibility_definitions)return;
    compatibility_proofs=p;
    std::set<Symbol> nodes;for(auto& m:masks)nodes.insert(m.symbol);
    compatibility_nodes=nodes.size();compatibility_suffixes=four_color_compatibility_suffixes(compatibility_definitions);
}
uint64_t diagram_compatibility_calls(){return compatibility_schema_steps+compatibility_repeat_steps;}
void diagram_compatibility_end(){four_color_compatibilities_end(compatibility_definitions);compatibility_definitions=nullptr;compatibility_proofs=nullptr;}

fourcolor::ExtensionInterface* diagram_global_interfaces(){return native_inputs&&!admitted_observations&&native_definitions?extension_interface:nullptr;}
uint64_t admission_fingerprint=0;
uint64_t diagram_global_fingerprint(){return admission_fingerprint;}
size_t diagram_audit_admissions(const std::vector<Theorem>& admissions){
    if(admitted_extension)return 0;
    need(diagram_global_interfaces(),"global admission audit requires compiled diagram interfaces");
    std::set<Symbol> forbidden={extension_code->graph,extension_interface->model(),bad,good,seed_code};
    for(auto bits:color_bits)for(Symbol s:bits){forbidden.insert(s);auto d=theory_node(s).definition;if(d&&!selected_input)forbidden.insert(get_thm(d)->f);}
    if(selected_input){forbidden.insert(selected_input->witness);forbidden.insert(selected_input->predicate);}
    std::set<Symbol> visited;Theorem current=0;
    std::function<void(Symbol)> visit=[&](Symbol s){
        if(forbidden.count(s)){theory_diagnose_theorem("nonuniform admission",current);theory_diagnose_terms("concrete dependency",s,s);}
        need(!forbidden.count(s),"global admission references concrete graph, seed or color data");
        if(s<=Y||!visited.insert(s).second)return;
        if(auto d=theory_node(s).definition){ThmBody h=*get_thm(d);visit(h.f);visit(h.x);visit(h.y);}
    };
    for(Theorem t:admissions){current=t;ThmBody h=*get_thm(t);visit(h.out);visit(h.f);visit(h.x);visit(h.y);}
    // Diagnostic only, never proof evidence: ignore allocation IDs and names,
    // unfold definitions, and number opaque primitives by first occurrence.
    // This lets tests compare the fixed schemas across different diagrams.
    admission_fingerprint=schema_fingerprint(admissions);
    return admissions.size();
}
void diagram_extension_setup(DefinitionState* state){extension_definitions=state;}
void diagram_setup(const std::string& path,Symbol goodness,const Symbol* constructors,DiagramAdmission admission,DiagramUncons view){
    if(const char* setting=getenv("MICROMATH_DIAGRAM_SEEDS")){
        need(std::string(setting)=="0"||std::string(setting)=="1","diagram seed option is 0 or 1");
        direct_seeds=*setting=='1';
    }
    if(const char* setting=getenv("MICROMATH_DIAGRAM_ADMITTED_EXTENSION")){
        need(std::string(setting)=="0"||std::string(setting)=="1","admitted extension option is 0 or 1");admitted_extension=*setting=='1';
    }
    if(const char* setting=getenv("MICROMATH_DIAGRAM_ADMITTED_OBSERVATIONS")){
        need(std::string(setting)=="0"||std::string(setting)=="1","admitted observation option is 0 or 1");admitted_observations=*setting=='1';}
    if(const char* setting=getenv("MICROMATH_DIAGRAM_SELECTED")){
        need(std::string(setting)=="0"||std::string(setting)=="1","diagram selection option is 0 or 1");select_input=*setting=='1';
    }
    good=goodness;admit=admission;uncons=view;std::copy(constructors,constructors+4,cons);
    std::ifstream f(path);std::string magic;unsigned ne,nc,nf,ni;need(bool(f>>magic>>nv>>width>>ne>>nc>>nf>>ni)&&(magic=="UMDIAGRAM1"||magic=="UMDIAGRAM2"||magic=="UMDIAGRAM4"||magic=="UMDIAGRAM5")&&nv<=100&&width>=2&&width<=14&&nf<=1000&&ni<=100000,"diagram bundle header");
    native_inputs=magic=="UMDIAGRAM5";
    ring.resize(width);for(auto&v:ring)need(bool(f>>v)&&v<nv,"ring vertex");need(std::set<unsigned>(ring.begin(),ring.end()).size()==width,"distinct ring vertices");
    for(unsigned i=0;i<ne;++i){unsigned a,b;need(bool(f>>a>>b)&&a<nv&&b<nv&&a!=b,"diagram edge");if(a>b)std::swap(a,b);edges.emplace_back(a,b);}
    for(unsigned i=0;i<nc;++i){unsigned a,b;need(bool(f>>a>>b)&&a<nv&&b<nv&&a!=b,"contract edge");if(a>b)std::swap(a,b);need(std::find(edges.begin(),edges.end(),std::make_pair(a,b))!=edges.end(),"contraction is an edge");contracts.emplace_back(a,b);}
    std::set<std::pair<unsigned,unsigned>> boundary_edges,cycle;
    for(auto[a,b]:edges)if(std::find(ring.begin(),ring.end(),a)!=ring.end()&&std::find(ring.begin(),ring.end(),b)!=ring.end())boundary_edges.emplace(a,b);
    for(unsigned i=0;i<width;++i){unsigned a=ring[i],b=ring[(i+1)%width];if(a>b)std::swap(a,b);cycle.emplace(a,b);}
    need(boundary_edges==cycle,"extension interface requires exactly the boundary cycle (no chords)");
    for(unsigned v=0;v<nv;++v)if(std::find(ring.begin(),ring.end(),v)==ring.end())inside.push_back(v);
    std::array<unsigned,4> perm{0,1,2,3};do{palettes.push_back(perm);}while(std::next_permutation(perm.begin(),perm.end()));
    // Symbolic color atoms use two Boolean bits. One-hot constraints remain in
    // the explicit contracted-coloring premise; no truth is assumed for them.
    if(!select_input){atoms.resize(nv);for(unsigned v=0;v<nv;++v){
        Symbol lo=opaque_constant("experiment.colorLow"),hi=opaque_constant("experiment.colorHigh");color_bits.push_back({lo,hi});
        for(unsigned c=0;c<4;++c){Symbol a=c&1?lo:neg(lo),b=c&2?hi:neg(hi);
            atoms[v][c]=app(boolean.And,a,b);constant(atoms[v][c]);variables.push_back(atoms[v][c]);}}}
    for(unsigned v=0;v<nv;++v){add({atom(v,0),atom(v,1),atom(v,2),atom(v,3)});for(unsigned a=0;a<4;++a)for(unsigned b=a+1;b<4;++b)add({-atom(v,a),-atom(v,b)});}
    for(auto[a,b]:edges)if(!contracted(a,b))for(unsigned c=0;c<4;++c)add({-atom(a,c),-atom(b,c)});
    for(auto[a,b]:contracts)for(unsigned c=0;c<4;++c){add({-atom(a,c),atom(b,c)});add({atom(a,c),-atom(b,c)});}
    order.push_back(0);for(unsigned v:ring)if(v!=0)order.push_back(v);for(unsigned v=0;v<nv;++v)if(std::find(order.begin(),order.end(),v)==order.end())order.push_back(v);
    for(size_t i=0;i<order.size();++i)for(unsigned c=1;c<4;++c){std::vector<int64_t> row{-atom(order[i],c)};for(size_t j=0;j<i;++j)row.push_back(atom(order[j],c-1));add(row);}
    base_count=clauses.size();std::vector<Symbol> base;for(auto&c:clauses)base.push_back(c.node);
    Symbol proper=select_input?boolean.False:balanced(boolean.And,base,0,base.size());
    need(extension_definitions,"diagram extension definitions attached");
    extension_code=new fourcolor::ExtensionCode(extension_definitions,nv,ring,edges);
    if(select_input){
        std::vector<std::vector<int64_t>> source;for(const auto& c:clauses)source.push_back(c.literals);
        selected_input=new fourcolor::DiagramInput(*extension_code,nv,ring,source);
        color_bits=selected_input->bits;atoms=selected_input->atoms;variables.clear();
        for(auto a:atoms)for(Symbol v:a){constant(v);variables.push_back(v);}
        for(size_t i=0;i<clauses.size();++i)clauses[i].node=selected_input->clauses[i];
        proper=selected_input->proper;
    }
    extension_proper=proper;
    Symbol boundary=extension_code->boundary_bits(color_bits,ring);constant(extension_code->graph);constant(boundary);
    extension_interface=new fourcolor::ExtensionInterface(*extension_code,boundary,admit);
    if(native_inputs&&native_definitions)good=extension_interface->residual();
    Symbol counterexample=extension_interface->occurrence();constant(counterexample);bad=app(boolean.And,counterexample,proper);constant(bad);need(!selected_input||selected_input->bad==bad,"selected coloring exact Boolean premise");
    challenge=selected_input?selected_input->excluded:neg(bad);challenge_root=theory_roots(&challenge,1);
    std::map<std::vector<unsigned>,unsigned> seen;
    for(unsigned i=0;i<nf;++i){std::vector<unsigned> original(inside.size());for(auto&c:original)need(bool(f>>c)&&c<4,"interior witness color");
        for(auto p:palettes){std::vector<unsigned>w;for(unsigned c:original)w.push_back(p[c]);if(seen.count(w))continue;seen[w]=families.size();Family family{};family.colors=w;family.masks.assign(width,15);
            std::vector<int> values(nv,-1);for(unsigned j=0;j<inside.size();++j)values[inside[j]]=w[j];std::vector<Symbol> checks;
            for(auto[a,b]:edges){if(values[a]>=0&&values[b]>=0){unsigned x=values[a],y=values[b];Symbol bit0=x&1?boolean.True:boolean.False,bit1=x&2?boolean.True:boolean.False;
                    Symbol y0=y&1?boolean.True:boolean.False,y1=y&2?boolean.True:boolean.False;Symbol test0=app(boolean.Or,app(boolean.And,bit0,y0),app(boolean.And,neg(bit0),neg(y0))),test1=app(boolean.Or,app(boolean.And,bit1,y1),app(boolean.And,neg(bit1),neg(y1)));Symbol equal=app(boolean.And,test0,test1);checks.push_back(neg(equal));}
                else if((values[a]>=0)!=(values[b]>=0)){unsigned v=values[a]<0?a:b,c=values[a]<0?values[b]:values[a];auto it=std::find(ring.begin(),ring.end(),v);family.masks[it-ring.begin()]&=~(1u<<c);}}
            family.check=checks.empty()?boolean.True:balanced(boolean.And,checks,0,checks.size());constant(family.check);family.state=UINT32_MAX;families.push_back(family);}}
    for(unsigned i=0;i<ni;++i){std::string w;need(bool(f>>w)&&w.size()==width,"target image");std::string canon=canonical(w);unsigned p=0;for(;p<24;++p){bool ok=true;for(unsigned j=0;j<width;++j)ok&=palettes[p][canon[j]-'0']==unsigned(w[j]-'0');if(ok)break;}need(p<24,"target palette");images.push_back({canon,p,w});std::vector<int64_t> row;for(unsigned j=0;j<width;++j)row.push_back(-atom(ring[j],w[j]-'0'));image_clauses.push_back({row,clause_node(row),0});add(row);}
    if(magic=="UMDIAGRAM2"||magic=="UMDIAGRAM4"||magic=="UMDIAGRAM5"){
        unsigned count;need(bool(f>>count)&&count<=100000,"DAG size");std::vector<Symbol> nodes{boolean.False,boolean.True};
        for(unsigned i=0;i<count;++i){unsigned level;std::array<unsigned,4> children;need(bool(f>>level)&&level<width,"DAG level");
            for(auto&c:children)need(bool(f>>c)&&c<i+2,"earlier DAG child");
            std::array<Symbol,6> args{color_bits[ring[level]][0],color_bits[ring[level]][1],nodes[children[0]],nodes[children[1]],nodes[children[2]],nodes[children[3]]};
            std::vector<Symbol> branches;for(unsigned c=0;c<4;++c)branches.push_back(app(boolean.And,atoms[ring[level]][c],args[c+2]));
            Symbol value=balanced(boolean.Or,branches,0,4);constant(value);nodes.push_back(value);variables.push_back(value);int64_t v=variables.size();
            for(unsigned c=0;c<4;++c){int64_t selected=atom(ring[level],c);unsigned child=children[c];
                if(child<2){gate_clauses.push_back({clauses.size(),c,child,args});add({-selected,child?v:-v});}
                else{int64_t child_var=4*nv+child-1;
                    gate_clauses.push_back({clauses.size(),c,2,args});add({-selected,-v,child_var});
                    gate_clauses.push_back({clauses.size(),c,3,args});add({-selected,v,-child_var});}}
        }
    }
    if(magic=="UMDIAGRAM4"||native_inputs){unsigned n;need(bool(f>>n)&&n<=families.size(),"broad family count");for(unsigned k=0;k<n;++k){unsigned id;need(bool(f>>id)&&id<families.size(),"broad family id");
        std::vector<int64_t> row;for(unsigned j=0;j<width;++j)for(unsigned c=0;c<4;++c)if(!(families[id].masks[j]>>c&1))row.push_back(atom(ring[j],c));
        broad_clauses.emplace_back(clauses.size(),id);add(row);}}
    std::string extra;need(!(f>>extra)&&f.eof(),"end diagram bundle");
}

void diagram_seed_prepare(const std::string&w){for(unsigned i=0;i<families.size();++i){bool ok=true;for(unsigned j=0;j<width;++j)ok&=bool(families[i].masks[j]>>(w[j]-'0')&1);if(ok){seed_family[w]=i;if(families[i].state==UINT32_MAX)families[i].state=mask_id(families[i].masks,0);return;}}need(false,"seed has no supplied interior witness");}

void projections(Symbol root,size_t n,std::vector<Symbol>&out){if(n==1){out.push_back(root);return;}size_t m=(n+1)/2;
    Symbol a=unary(boolean.P0,root),b=unary(boolean.P1,root);projections(a,m,out);projections(b,n-m,out);}
Symbol pack_bits(const std::vector<Symbol>& a,size_t lo,size_t hi){if(hi-lo==1)return a[lo];size_t mid=(lo+hi+1)/2;
    Symbol l=pack_bits(a,lo,mid),r=pack_bits(a,mid,hi);return term(boolean.Pair,l,r);}
Symbol bit_equal(Symbol a,Symbol b){Symbol yes=app(boolean.And,a,b),no=app(boolean.And,neg(a),neg(b));return app(boolean.Or,yes,no);}
void prepare_extension(){if(broad_clauses.empty())return;
    need(!inside.empty(),"interior assignment schema");for(auto [a,b]:contracts)need(std::find(inside.begin(),inside.end(),a)!=inside.end()||std::find(inside.begin(),inside.end(),b)!=inside.end(),"uncontracted boundary ring");
    std::vector<Symbol> bits;projections(X,2*inside.size(),bits);std::vector<int> index(nv,-1);std::vector<std::array<Symbol,4>> colors(inside.size());
    for(unsigned i=0;i<inside.size();++i){index[inside[i]]=i;for(unsigned c=0;c<4;++c){Symbol l=c&1?bits[2*i]:neg(bits[2*i]),h=c&2?bits[2*i+1]:neg(bits[2*i+1]);colors[i][c]=app(boolean.And,l,h);}}
    std::vector<Symbol> checks,cross;
    for(auto[a,b]:edges){int i=index[a],j=index[b];if(i>=0&&j>=0){Symbol l=bit_equal(bits[2*i],bits[2*j]),h=bit_equal(bits[2*i+1],bits[2*j+1]);checks.push_back(neg(app(boolean.And,l,h)));}}
    // Group by boundary coordinate and color *before* specializing. All repeated
    // interior-neighbor colors are combined as closed Boolean predicates, so
    // specialization produces the final SAT clause in its exact leaf order.
    for(unsigned v:ring)for(unsigned c=0;c<4;++c){std::vector<Symbol> neighbors;
        for(auto[a,b]:edges){if(a==v&&index[b]>=0)neighbors.push_back(colors[index[b]][c]);if(b==v&&index[a]>=0)neighbors.push_back(colors[index[a]][c]);}
        if(!neighbors.empty()){Symbol present=balanced(boolean.Or,neighbors,0,neighbors.size());cross.push_back(app(boolean.And,present,atoms[v][c]));}}
    need(!cross.empty(),"nonempty boundary/interior interface");Symbol check=checks.empty()?boolean.True:balanced(boolean.And,checks,0,checks.size());Symbol collision=cross.back();
    for(size_t i=cross.size()-1;i-->0;)collision=app(boolean.Or,cross[i],collision);
    Symbol conclusion=app(boolean.Impl,bad,collision);Symbol law=app(boolean.Impl,check,conclusion);
    if(admitted_extension)extension_schema=admit(boolean.True,law,X,Y,"fixed-graph extension for arbitrary interior bit tuple: comparison only");
    else extension_interface->prepare(check,collision,extension_proper,bad);
}
std::map<Symbol,Theorem> simplifications;
Theorem simplify_bits(Symbol s){auto it=simplifications.find(s);if(it!=simplifications.end())return it->second;
    if(s==bad||s==boolean.True||s==boolean.False)return proof_refl(s);
    for(auto a:atoms)for(Symbol v:a)if(s==v)return proof_refl(s);
    auto n=theory_node(s);if(!n.definition)return proof_refl(s);ThmBody h=*get_thm(n.definition);
    if(h.f!=boolean.Not&&h.f!=boolean.And&&h.f!=boolean.Or&&h.f!=boolean.Impl)return proof_refl(s);
    ScratchMark mark=theory_scratch_mark();Theorem a=simplify_bits(h.x),b=h.f==boolean.Not?a:simplify_bits(h.y);Symbol x=get_thm(a)->f,y=get_thm(b)->f;
    Theorem eq=proof_congruence(h.f,a,b);Symbol v=get_thm(eq)->f;Theorem reduce=0;bool xc=x==boolean.True||x==boolean.False,yc=y==boolean.True||y==boolean.False;
    if(xc&&yc)reduce=bool_evaluate(v);
    else if(h.f==boolean.And||h.f==boolean.Or){if(xc||yc||x==y){Symbol other=xc?y:x,target=other;
        if(h.f==boolean.And&&(x==boolean.False||y==boolean.False))target=boolean.False;
        if(h.f==boolean.Or&&(x==boolean.True||y==boolean.True))target=boolean.True;
        reduce=boolean_equation(v,target,1,&other);}}
    else if(h.f==boolean.Impl&&x==boolean.True)reduce=boolean_equation(v,y,1,&y);
    if(reduce)eq=proof_trans(eq,reduce);
    eq=theory_retain(eq);simplifications[s]=eq;theory_scratch_reset(mark);return eq;
}
Theorem broad_exclusion(unsigned id,size_t clause){ScratchMark mark=theory_scratch_mark();std::vector<Symbol> bits;
    if(!extension_schema){
        extension_schema=theory_retain(extension_interface->prove());extension_calls=extension_interface->calls;
        uint64_t before=record_proof_input_steps();need(extension_interface->prove()==extension_schema,"extension interface reuse");extension_repeat_calls+=record_proof_input_steps()-before;
        extension_applications=extension_interface->cached_applications();
    }
    for(unsigned c:families[id].colors){bits.push_back(c&1?boolean.True:boolean.False);bits.push_back(c&2?boolean.True:boolean.False);}
    Symbol tuple=pack_bits(bits,0,bits.size());Theorem instance=proof_template_instantiate(extension_schema,tuple,Y);
    Theorem reduced=proof_trans(instance,simplify_bits(get_thm(instance)->f));ThmBody h=*get_thm(theory_node(get_thm(reduced)->f).definition);
    need(h.f==boolean.Impl&&h.x==bad,"checked proper interior before family exclusion");
    need(h.y==clauses[clause].node,"direct family specialization matches SAT clause");
    reduced=proof_as_application(reduced,boolean.Impl,bad,h.y);
    return theory_scratch_return(mark,meet_from_implication(reduced));
}


unsigned seed_union_build(const std::vector<unsigned>& ids,size_t lo,size_t hi){
    if(hi-lo==1){unsigned id=seed_unions.size();seed_unions.push_back({out(families[ids[lo]].shape),0,0,int(ids[lo])});return id;}
    size_t mid=(lo+hi)/2;unsigned l=seed_union_build(ids,lo,mid),r=seed_union_build(ids,mid,hi);
    unsigned id=seed_unions.size();seed_unions.push_back({app(boolean.Or,seed_unions[l].symbol,seed_unions[r].symbol),l,r,-1});return id;
}
Symbol seed_code_build(unsigned id){
    auto n=seed_unions[id];
    if(n.family>=0){std::vector<Symbol> bits;for(unsigned c:families[n.family].colors){bits.push_back(c&1?boolean.True:boolean.False);bits.push_back(c&2?boolean.True:boolean.False);}
        Symbol tuple=pack_bits(bits,0,bits.size());return app(extension_code->cons,tuple,boolean.False);}
    Symbol l=seed_code_build(n.left),r=seed_code_build(n.right);return app(extension_code->concat,l,r);
}
// Parent is S=And(S,good). Every child inclusion is a Boolean theorem;
// the interior check remains in the leaf until truth_of_check proves it.
void seed_union_derive(unsigned id,Theorem parent){
    ScratchMark mark=theory_scratch_mark();const SeedUnion n=seed_unions[id];
    if(n.family>=0){
        Theorem commuted=proof_trans(proof_equation(parent),proof_equation(proof_instantiate(boolean.commutative,n.symbol,good)));
        families[n.family].law=theory_retain(proof_as_application(commuted,boolean.And,good,n.symbol));
    }else{
        Symbol args[]={seed_unions[n.left].symbol,seed_unions[n.right].symbol};
        for(unsigned c=0;c<2;++c){
            Theorem inc=boolean_lemma_apply(seed_union_inclusion[c],2,args);
            inc=proof_as_application(inc,boolean.And,args[c],n.symbol);
            seed_union_derive(c?n.right:n.left,meet_chain(inc,parent));
        }
    }
    theory_scratch_reset(mark);
}
void seed_interfaces(){
    if(admitted_seed_families||seed_interfaces_ready)return;
    ScratchMark mark=theory_scratch_mark();uint64_t start=record_proof_input_steps();
    Symbol atoms[]={X,Y},sum=term(boolean.Or,X,Y);
    for(unsigned c=0;c<2;++c){Symbol rhs=term(boolean.And,atoms[c],sum);
        need(boolean_equation_acquire(atoms[c],rhs,2,atoms,BOOLEAN_DEFAULT_BUDGET,&seed_union_inclusion[c])==BOOLEAN_PROVED,"seed union injection template");}
    seed_interface_library_calls=record_proof_input_steps()-start;
    Symbol seeds=seed_unions[seed_union_root].symbol;
    Symbol arguments[]={seeds,seed_residual};
    Theorem root=proof_as_application(boolean_lemma_apply(seed_union_inclusion[0],2,arguments),boolean.And,seeds,good);
    ThmBody body=*get_thm(root);need(body.out==seeds&&body.f==boolean.And&&body.x==seeds&&body.y==good,"seed inclusion instance");
    seed_union_derive(seed_union_root,root);
    for(auto& lemma:seed_union_inclusion){boolean_lemma_release(lemma);lemma=nullptr;}
    seed_interface_calls=record_proof_input_steps()-start;
    seed_interfaces_ready=true;theory_scratch_reset(mark);
}

Symbol diagram_prepare(Symbol* goodness){
    if(const char* setting=getenv("MICROMATH_DIAGRAM_ADMITTED_SEEDS")){
        need(std::string(setting)=="0"||std::string(setting)=="1","admitted seed option is 0 or 1");admitted_seed_families=*setting=='1';
    }
    prepare_masks();std::vector<unsigned> used;
    for(unsigned i=0;i<families.size();++i){auto& f=families[i];if(f.state==UINT32_MAX)continue;
        f.shape=def(boolean.And,f.check,masks[f.state].symbol);used.push_back(i);
        if(admitted_seed_families)f.law=admit(out(f.shape),boolean.And,good,out(f.shape),"fixed-graph extension interface: interior inequalities and boundary compatibility imply goodness");
    }
    need(!used.empty(),"nonempty extension witness family");
    if(!admitted_seed_families){
        seed_union_root=seed_union_build(used,0,used.size());seed_code=seed_code_build(seed_union_root);constant(seed_code);
        // Keep the residual predicate opaque. The seed disjunction includes
        // the interior checks, not merely host-approved boundary masks.
        seed_residual=good;
        good=app(boolean.Or,seed_unions[seed_union_root].symbol,seed_residual);
    }
    if(admitted_seed_families||!compatibility_definitions)admitted_observations=true;
    *goodness=good;
    if(native_inputs)prepare_native();else prepare_matches();
    prepare_extension();return challenge;
}
Theorem diagram_seed(const std::string&w,Symbol l,Theorem g){uint64_t before=record_proof_input_steps(),schemas=diagram_compatibility_calls();ScratchMark mark=theory_scratch_mark();auto&family=families[seed_family.at(w)];
    seed_interfaces();
    uint64_t repeated=record_proof_input_steps();seed_interfaces();seed_interface_repeat_calls+=record_proof_input_steps()-repeated;
    if(!family.check_fact){uint64_t start=record_proof_input_steps();Theorem checked;
        const char* mode=getenv("UM4CT_WITNESS_FACTS");
        if(extension_interface&&native_inputs&&native_definitions&&!admitted_observations&&(!mode||std::string(mode)!="0")){
            std::vector<Symbol> bits;for(unsigned c:family.colors){bits.push_back(c&1?boolean.True:boolean.False);bits.push_back(c&2?boolean.True:boolean.False);}
            Symbol tuple=pack_bits(bits,0,bits.size());checked=extension_interface->witness_check(tuple,family.check);
        }else checked=truth_of_check(family.check);
        family.check_fact=theory_keep(checked);seed_check_calls+=record_proof_input_steps()-start;}
    if(direct_seeds){
        need(out(family.check_fact)==boolean.True,"kernel-checked seed witness and compatibility");
        Theorem compatible=eval_mask(family.state,l);
        Theorem result=seed_close(family,g,compatible);
        seed_calls+=record_proof_input_steps()-before-(diagram_compatibility_calls()-schemas);return theory_scratch_return(mark,result);
    }
    // Instantiate the closed check equality at the list, preserving its result.
    Theorem checked=proof_instantiate(family.check_fact,l,l),compatible=eval_mask(family.state,l);
    need(out(checked)==boolean.True&&out(compatible)==boolean.True,"kernel-checked seed witness and compatibility");
    Theorem both=proof_instantiate(boolean.identity,boolean.True,Y);Theorem p=sub2(family.shape,checked,compatible,both);Theorem result=close_true(family.law,g,p);
    seed_calls+=record_proof_input_steps()-before-(diagram_compatibility_calls()-schemas);return theory_scratch_return(mark,result);}
void diagram_target(const std::string&w,Symbol l,Theorem fact){targets[w]={l,fact};}

// Prove a concrete exclusion from its actual Kempe theorem. The same result
// can feed LRAT directly or serve as a leaf in a checked compression proof.
Theorem observe(size_t i){uint64_t before=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();
    auto image=images[i];auto it=targets.find(image.canonical);need(it!=targets.end(),"target image has a proven Kempe target");Target t=it->second;
    Theorem mismatch=eval_match(match_start[image.palette],t.list);need(out(mismatch)==image_clauses[i].node,"computed boundary exclusion matches SAT clause");
    if(observation_absorption.empty())observation_absorption.resize(24);
    if(!observation_absorption[image.palette]){
        Theorem down=meet_projection(bad,good,true);Theorem premise=meet_chain(down,observations[image.palette]);
        Theorem p=meet_projection(bad,good,false);observation_absorption[image.palette]=theory_keep(meet_apply(premise,p));
    }
    if(!bad_unit)bad_unit=theory_keep(proof_instantiate(boolean.identity,bad,Y));
    Theorem facts[]={t.fact,mismatch,bad_unit};
    Theorem result=proof_application_instantiate_facts(observation_absorption[image.palette],t.list,t.list,3,facts);
    ThmBody check=*get_thm(result);if(!(check.out==bad&&check.f==boolean.And&&check.x==bad&&check.y==image_clauses[i].node)){theory_diagnose_terms("observation guard",bad,check.out);theory_diagnose_theorem("observation result",result);theory_diagnose_theorem("observation template",observation_absorption[image.palette]);for(auto t:facts)theory_diagnose_theorem("observation fact",t);need(false,"direct observation absorption");}
    result=theory_scratch_return(mark,result);observation_calls+=record_proof_input_steps()-before;return result;
}

Theorem diagram_replay(const std::string& path){for(auto [key,t]:mask_cache){(void)key;theory_release(t);}mask_cache.clear();proof_cache_clear();proof_recipes_retain_boolean();proof_recipes_add_constructor(good);
    FILE*input=fopen(path.c_str(),"rb");need(input,"open diagram LRAT");signed_begin();signed_prepare();sat_lrat_begin(bad,variables.size(),variables.data());
    for(size_t i=0;i<clauses.size();++i)sat_lrat_declare(i+1,clauses[i].literals.data(),clauses[i].literals.size());
    need(sat_lrat_plan(input,path.c_str()),"plan diagram LRAT");
    uint64_t before=record_proof_input_steps();MeetDescent descent=meet_prepare_descent();Theorem initial=meet_projection(get_thm(theory_node(bad).definition)->x,get_thm(theory_node(bad).definition)->y,true);
    std::function<void(size_t,size_t,Theorem)> descend=[&](size_t lo,size_t hi,Theorem fact){if(hi-lo==1){if(sat_lrat_needed(lo+1))sat_lrat_add(lo+1,clauses[lo].literals.data(),clauses[lo].literals.size(),clauses[lo].node,fact,false);return;}size_t mid=(lo+hi)/2;Symbol n=get_thm(fact)->y;Theorem children=meet_descend_both(&descent,fact,theory_node(n).definition);descend(lo,mid,children);descend(mid,hi,children+1);};
    descend(0,base_count,initial);base_calls=record_proof_input_steps()-before;
    bool boundary_order=false;
    if(const char* setting=std::getenv("MICROMATH_DIAGRAM_BOUNDARY_ORDER")){
        need(std::string(setting)=="0"||std::string(setting)=="1","diagram boundary-order option is 0 or 1");boundary_order=*setting=='1';}
    bool unit_inputs=true;
    if(const char* setting=std::getenv("MICROMATH_DIAGRAM_UNIT")){
        need(std::string(setting)=="0"||std::string(setting)=="1","diagram unit option is 0 or 1");unit_inputs=*setting=='1';}
    for(size_t i=0;i<images.size();++i){size_t id=base_count+i;if(!sat_lrat_needed(id+1))continue;ScratchMark mark=theory_scratch_mark();
        if(native_inputs){std::vector<size_t> positions(width);size_t active=sat_lrat_filter_order(id+1,width,positions.data());unsigned wanted=0;
            uint64_t uses;bool conflict;need(sat_lrat_input_usage(id+1,&uses,&conflict),"diagram native use plan");
            native_use_total+=uses;native_use_max=std::max(native_use_max,uses);
            if(uses==1)++native_once;else if(uses)++native_multiple;else ++native_unused;
            if(conflict&&!active)++native_conflict_only;
            bool unit=unit_inputs&&uses==1&&!conflict&&active==1;
            if(boundary_order||unit){for(unsigned j=0;j<width;++j)positions[j]=j;active=0;}
            for(size_t j=0;j<active;++j)wanted|=1u<<positions[j];
            for(unsigned j=0;j<width;++j)if(positions[j]!=j){++native_ordered;break;}
            uint64_t start=record_proof_input_steps(),schemas=diagram_native_calls(),observations=observation_compile_calls;
            Theorem zero=native_observe(i,wanted,unit);
            native_eval_calls+=record_proof_input_steps()-start-(diagram_native_calls()-schemas)-(observation_compile_calls-observations);
            start=record_proof_input_steps();
            if(unit){++native_unit_inputs;sat_lrat_add_filter_unit(id+1,clauses[id].literals.data(),clauses[id].literals.size(),positions.data(),zero);}
            else sat_lrat_add_filter_ordered(id+1,clauses[id].literals.data(),clauses[id].literals.size(),positions.data(),zero);
            native_input_calls+=record_proof_input_steps()-start;
        }else{Theorem absorption=observe(i);sat_lrat_add(id+1,clauses[id].literals.data(),clauses[id].literals.size(),clauses[id].node,absorption,false);}theory_scratch_reset(mark);}
    before=record_proof_input_steps();for(auto [id,family]:broad_clauses){if(!sat_lrat_needed(id+1))continue;ScratchMark mark=theory_scratch_mark();
        Theorem fact=broad_exclusion(family,id);++family_proofs;sat_lrat_add(id+1,clauses[id].literals.data(),clauses[id].literals.size(),clauses[id].node,fact,false);theory_scratch_reset(mark);}
    family_calls=record_proof_input_steps()-before;
    if(extension_schema&&!admitted_extension){theory_release(extension_schema);extension_schema=0;}
    goodness_compile_calls=extension_interface->goodness_calls;
    witness_compilation_report=extension_interface->witness_report();
    delete extension_interface;extension_interface=nullptr;delete extension_code;extension_code=nullptr;
    for(auto[key,t]:simplifications){(void)key;theory_release(t);}simplifications.clear();
    before=record_proof_input_steps();
    for(const auto& gate:gate_clauses){if(!sat_lrat_needed(gate.clause+1))continue;ScratchMark mark=theory_scratch_mark();auto key=std::make_pair(gate.branch,gate.mode);auto it=gate_lemmas.find(key);
        if(it==gate_lemmas.end()){
            std::array<Symbol,6> a;for(auto&v:a)v=theory_opaque("experiment.gateFormal");std::vector<Symbol> bs;std::array<Symbol,4> selectors;
            for(unsigned c=0;c<4;++c){Symbol lo=c&1?a[0]:neg(a[0]),hi=c&2?a[1]:neg(a[1]);selectors[c]=app(boolean.And,lo,hi);
                Symbol child=c==gate.branch&&gate.mode<2?(gate.mode?boolean.True:boolean.False):a[c+2];bs.push_back(app(boolean.And,selectors[c],child));}
            Symbol value=balanced(boolean.Or,bs,0,4),tail=gate.mode==0?neg(value):value;
            if(gate.mode==2)tail=app(boolean.Or,neg(value),a[gate.branch+2]);
            if(gate.mode==3)tail=app(boolean.Or,value,neg(a[gate.branch+2]));
            Symbol clause=app(boolean.Or,neg(selectors[gate.branch]),tail);BooleanLemma* lemma=nullptr;
            need(boolean_lemma_acquire(clause,6,a.data(),BOOLEAN_DEFAULT_BUDGET,&lemma)==BOOLEAN_PROVED,"DAG definition schema");gate_lemmas[key]=lemma;it=gate_lemmas.find(key);
        }
        Theorem truth=boolean_lemma_apply(it->second,6,gate.args.data());truth=proof_as_application(truth,clauses[gate.clause].node,X,Y);
        sat_lrat_add(gate.clause+1,clauses[gate.clause].literals.data(),clauses[gate.clause].literals.size(),clauses[gate.clause].node,truth,true);theory_scratch_reset(mark);
    }
    gate_calls=record_proof_input_steps()-before;
    for(auto[key,lemma]:gate_lemmas){(void)key;boolean_lemma_release(lemma);}gate_lemmas.clear();

    for(auto [key,t]:match_cache){(void)key;theory_release(t);}match_cache.clear();
    for(auto[key,t]:native_cache){(void)key;theory_release(t);}native_cache.clear();
    for(auto [list,h]:native_heads){(void)list;theory_release(h.head);theory_release(h.mask);}native_heads.clear();
    for(auto [key,t]:native_values){(void)key;theory_release(t);}native_values.clear();
    // Each block owns its law and its first step only; later steps borrow
    // child recipes. No observer will be evaluated during SAT replay.
    for(auto& [key,block]:native_blocks){(void)key;theory_release(block.law);theory_release(block.steps.front());}
    native_blocks.clear();
    for(auto[key,t]:native_swaps){(void)key;theory_release(t);}native_swaps.clear();
    theory_release(native_swap_template);native_swap_template=0;
    before=record_proof_input_steps();Theorem false_bad=sat_lrat_replay(input,path.c_str());sat_calls=record_proof_input_steps()-before;
    Theorem answer;
    if(selected_input){
        fourcolor::DiagramSelectionCost cost;
        answer=theory_keep(fourcolor::diagram_input_refute(extension_definitions,*selected_input,false_bad,&cost));
        selection_prepare_calls=cost.preparation;selection_evaluate_calls=cost.evaluation;selection_close_calls=cost.closure;
    }else{
        Theorem conclusion=proof_rewrite_arguments(sat_not(boolean.False),false_bad,false_bad);
        Theorem refl=proof_refl(bad);answer=theory_keep(sub2(theory_node(challenge).definition,refl,refl,conclusion));
    }
    for(auto& f:families){theory_release(f.reduced_law);if(!admitted_seed_families)theory_release(f.law);}
    for(auto [key,t]:seed_truth_preimages){(void)key;theory_release(t);}seed_truth_preimages.clear();
    theory_release(seed_good_identity);theory_release(seed_true_self);
    for(auto [key,t]:native_transitions){(void)key;theory_release(t);}native_transitions.clear();
    for(auto [key,t]:native_diagonals){(void)key;theory_release(t);}native_diagonals.clear();
    theory_release(native_left_unit);native_left_unit=0;
    if(getenv("UM4CT_PROFILE_GOODNESS"))fprintf(stderr,"Seed check DAG: requests=%llu roots=%zu operator_visits=%llu distinct_operator_nodes=%zu kernel_calls=%llu\n",(unsigned long long)seed_check_requests,seed_check_roots.size(),(unsigned long long)seed_check_occurrences,seed_check_visits.size(),(unsigned long long)seed_check_calls);
    sat_lrat_end();signed_end();fclose(input);theory_roots_end(challenge_root);challenge_root=nullptr;return answer;}
std::string diagram_report(){unsigned used=0;for(const auto& f:families)used+=f.state!=UINT32_MAX;std::ostringstream s;s<<"{\"selected_input\":"<<(selected_input?"true":"false")<<",\"selection_prepare_calls\":"<<selection_prepare_calls<<",\"selection_evaluate_calls\":"<<selection_evaluate_calls<<",\"selection_close_calls\":"<<selection_close_calls<<",\"compiled_observations\":"<<(!admitted_observations&&native_definitions?"true":"false")<<",\"goodness_compile_calls\":"<<goodness_compile_calls<<",\"observation_compile_calls\":"<<observation_compile_calls<<",\"observation_compile_repeat\":"<<observation_compile_repeat<<",\"compiled_extension\":"<<(admitted_extension?"false":"true")<<",\"extension_calls\":"<<extension_calls<<",\"extension_repeat_calls\":"<<extension_repeat_calls<<",\"extension_applications\":"<<extension_applications<<",\"admitted_seed_families\":"<<(admitted_seed_families?"true":"false")<<",\"seed_interface_calls\":"<<seed_interface_calls<<",\"seed_interface_library_calls\":"<<seed_interface_library_calls<<",\"seed_interface_repeat_calls\":"<<seed_interface_repeat_calls<<",\"proved_native\":"<<(native_definitions?"true":"false")<<",\"native_library_steps\":"<<native_library_steps<<",\"native_schema_steps\":"<<native_schema_steps<<",\"native_repeat_steps\":"<<native_repeat_steps<<",\"native_states\":"<<native_states.size()<<",\"proved_compatibility\":"<<(compatibility_definitions?"true":"false")<<",\"compatibility_states\":"<<masks.size()<<",\"compatibility_nodes\":"<<compatibility_nodes<<",\"compatibility_suffixes\":"<<compatibility_suffixes<<",\"compatibility_schema_steps\":"<<compatibility_schema_steps<<",\"compatibility_repeat_steps\":"<<compatibility_repeat_steps<<",\"scope\":\"Experimental generic semantic interfaces; one checked seed/Kempe/SAT proof, not ordinary-theory reducibility\",\"seed_calls\":"<<seed_calls<<",\"direct_seed_recipes\":"<<(direct_seeds?"true":"false")<<",\"seed_recipe_preparation\":"<<seed_recipe_preparation<<",\"used_seed_families\":"<<used<<",\"interior_check_calls\":"<<seed_check_calls<<",\"mask_evaluations\":"<<mask_evaluations<<",\"observation_calls\":"<<observation_calls<<",\"match_evaluations\":"<<match_evaluations<<",\"native_eval_calls\":"<<native_eval_calls<<",\"native_input_calls\":"<<native_input_calls<<",\"native_block_preparation\":"<<native_block_preparation<<",\"native_block_uses\":"<<native_block_uses<<",\"native_blocks_enabled\":"<<(native_use_blocks?"true":"false")<<",\"native_sharing_enabled\":"<<(native_direct_transitions?"true":"false")<<",\"native_cache_limit\":"<<native_transition_limit<<",\"native_head_entries\":"<<native_head_entries<<",\"native_value_entries\":"<<native_value_entries<<",\"native_head_hits\":"<<native_head_hits<<",\"native_value_hits\":"<<native_value_hits<<",\"native_head_preparation\":"<<native_head_preparation<<",\"native_value_preparation\":"<<native_value_preparation<<",\"native_cells\":"<<native_cells<<",\"native_hits\":"<<native_hits<<",\"native_observations\":"<<native_observe_count<<",\"native_uncons_calls\":"<<native_uncons_calls<<",\"native_compose_calls\":"<<native_compose_calls<<",\"native_transition_calls\":"<<native_transition_calls<<",\"native_good_calls\":"<<native_good_calls<<",\"native_finish_calls\":"<<native_finish_calls<<",\"native_order_calls\":"<<native_order_calls<<",\"native_order_preparation\":"<<native_order_preparation<<",\"native_ordered\":"<<native_ordered<<",\"native_once\":"<<native_once<<",\"native_multiple\":"<<native_multiple<<",\"native_unused\":"<<native_unused<<",\"native_use_total\":"<<native_use_total<<",\"native_use_max\":"<<native_use_max<<",\"native_unit_inputs\":"<<native_unit_inputs<<",\"native_conflict_only\":"<<native_conflict_only<<",\"family_calls\":"<<family_calls<<",\"family_clauses\":"<<broad_clauses.size()<<",\"family_proofs\":"<<family_proofs<<",\"dag_definition_calls\":"<<gate_calls<<",\"sat_input_calls\":"<<base_calls<<",\"sat_replay_calls\":"<<sat_calls<<",\"input_clauses\":"<<clauses.size()<<",\"witness_compilation\":"<<(extension_interface?extension_interface->witness_report():witness_compilation_report)<<"}";return s.str();}

};

DiagramContext* diagram_context_create(){return new DiagramContext{};}
static DiagramContext* active_diagram=nullptr;
void diagram_context_select(DiagramContext* p){active_diagram=p;}
void diagram_context_destroy(DiagramContext* p){
    if(active_diagram==p)active_diagram=nullptr;
    if(p->challenge_root)theory_roots_end(p->challenge_root);
    p->diagram_native_end();p->diagram_compatibility_end();
    delete p->extension_interface;delete p->extension_code;delete p->selected_input;delete p;
}
static DiagramContext& current(){if(!active_diagram)active_diagram=diagram_context_create();return *active_diagram;}
fourcolor::ExtensionInterface* diagram_global_interfaces(){return current().diagram_global_interfaces();}
uint64_t diagram_global_fingerprint(){return current().diagram_global_fingerprint();}
size_t diagram_audit_admissions(const std::vector<Theorem>& t){return current().diagram_audit_admissions(t);}
void diagram_extension_setup(DefinitionState* s){return current().diagram_extension_setup(s);}
void diagram_setup(const std::string& p,Symbol g,const Symbol* c,DiagramAdmission a,DiagramUncons u){return current().diagram_setup(p,g,c,a,u);}
void diagram_native_setup(DefinitionState* s,FourColorScans* c){return current().diagram_native_setup(s,c);}
void diagram_native_bind_proofs(FourColorScanProofs* p){return current().diagram_native_bind_proofs(p);}
uint64_t diagram_native_calls(){return current().diagram_native_calls();}
void diagram_native_end(){return current().diagram_native_end();}
void diagram_compatibility_setup(DefinitionState* s,FourColorScans* c){return current().diagram_compatibility_setup(s,c);}
void diagram_compatibility_bind_proofs(FourColorScanProofs* p){return current().diagram_compatibility_bind_proofs(p);}
uint64_t diagram_compatibility_calls(){return current().diagram_compatibility_calls();}
void diagram_compatibility_end(){return current().diagram_compatibility_end();}
void diagram_seed_prepare(const std::string& w){return current().diagram_seed_prepare(w);}
Symbol diagram_prepare(Symbol* g){return current().diagram_prepare(g);}
Theorem diagram_seed(const std::string& w,Symbol l,Theorem g){return current().diagram_seed(w,l,g);}
void diagram_target(const std::string& w,Symbol l,Theorem t){return current().diagram_target(w,l,t);}
Theorem diagram_replay(const std::string& p){return current().diagram_replay(p);}
std::string diagram_report(){return current().diagram_report();}

Symbol diagram_encoding_code(){auto&d=current();d.need(d.extension_code,"prepared diagram code");return d.extension_code->graph;}
Symbol diagram_encoding_contracts(){
 auto&d=current();d.need(d.extension_code,"prepared diagram contracts");auto&code=*d.extension_code;
 std::vector<Symbol> names(d.nv);
 auto name=[&](Symbol tag,const std::array<Symbol,2>&p){Symbol paths=d.app(boolean.Pair,p[0],p[1]);return d.app(boolean.Pair,tag,paths);};
 for(size_t i=0;i<code.inside.size();++i)names[code.inside[i]]=name(boolean.False,code.interior_paths[i]);
 for(size_t i=0;i<d.ring.size();++i)names[d.ring[i]]=name(boolean.True,code.boundary_paths[i]);
 Symbol result=boolean.False;
 for(size_t i=d.contracts.size();i-->0;){auto[a,b]=d.contracts[i];Symbol edge=d.app(boolean.Pair,names[a],names[b]);result=d.app(code.cons,edge,result);}
 return result;
}
Symbol diagram_candidate_challenge(StructureProof*p){
 auto&d=current();d.need(d.selected_input,"semantic endpoint requires selected input");
 auto graph=structure_color_input(p);auto palette=structure_palette_input(p);
 Symbol args=term(boolean.Pair,d.extension_code->graph,term(boolean.Pair,graph.contract_set,palette.order));
 Symbol candidate=term(require_diagram_color_candidate(d.extension_definitions),args,Y);
 return unary(boolean.Not,candidate);
}
Theorem diagram_candidate_compile(StructureProof*p,fourcolor::BoundaryLemmas laws,
                                  fourcolor::CandidateInputCost*cost){
 auto&d=current();d.need(d.selected_input&&d.extension_interface,"prepared semantic input");
 laws.paths=d.extension_interface->path_lemmas();
 return fourcolor::compile_candidate_input(d.extension_definitions,p,*d.extension_code,*d.selected_input,Y,laws,cost);
}
