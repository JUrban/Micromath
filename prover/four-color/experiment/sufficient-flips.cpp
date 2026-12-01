#include "shared-interfaces.h"
#include "sufficient-flips.h"
#include "extension-interface.h"
#include "application-frame.h"
#include <algorithm>
#include <functional>
#include <tuple>
#include <sstream>
#include <set>
#include <cerrno>
#include <cstdlib>
extern "C" {
#include "definitions/lists.h"
#include "definitions/four-color/masks.h"
#include "definitions/four-color/matching-code.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
#include "prover/core/cache.h"
#include "prover/logic/fol.h"
#include "prover/four-color/mask-laws.h"
#include "prover/four-color/mask-program.h"
#include "prover/four-color/predecessor-laws.h"
#include "prover/four-color/counted-trace.h"
#include "prover/four-color/matching-folds.h"
#include "prover/four-color/sufficient-laws.h"
}
namespace fourcolor {
namespace {
Symbol rhs(Theorem t){return get_thm(t)->f;}
Theorem retain(Theorem t){return theory_retain(t);}
void need(bool b,const char* s){theory_require(b,s);}
struct Schema {std::vector<Symbol> vars;Theorem theorem=0;Symbol lhs=0;const char* label="derived";unsigned contextual=0;ThmBody target{},proofTarget{};int proved=-1;};
static Symbol out(Theorem t){return get_thm(t)->out;}
static Theorem sub2(Theorem d,Theorem a,Theorem b,Theorem v){Theorem t=theory_scratch_reserve(1);need(rule_substitute2(d,a,b,v,t),"compiler application substitution");return t;}
static Theorem sub1(Theorem d,Theorem a,Theorem b,Theorem v){Theorem t=theory_scratch_reserve(1);need(rule_substitute1(d,a,b,v,t),"compiler template specialization");return t;}
struct Reduced {Symbol value;Theorem proof=0;};
// One rule construction, including lazy first-use model preparation. Results
// borrowed from this scope must be retained before its destructor releases
// them. No eviction: nested template frames can still refer to any cache hit.
constexpr size_t ruleSharingLimit=262144;
struct RuleSharing {
    bool owns=false;
    RuleSharing(){
        const char* control=std::getenv("MM4CT_RULE_SHARING");
        if(!proof_share_active()&&(!control||std::string(control)!="0")){
            proof_share_begin_bounded(ruleSharingLimit);owns=true;
        }
    }
    ~RuleSharing(){if(owns)proof_share_end();}
};
}
struct SufficientFlips::Impl {
    DefinitionState *state;FourColorScans *scans;FourColorFlips *flips;CoverDefinitions *covers;
    ExtensionInterface* interfaces;Symbol model=0,goodView=0,genericPred[3]{},buildingModel=0;bool freeze=false,buildingGeneric=false,openModel=false;
    DiagramAdmission admit;Symbol good,cons,append,tail,empty,run,norm;
    Symbol headCode,tailCode,appendCode,ports,factor,partners,sum,cover,semanticCover,closedCover,validMask;
    Symbol count[3][4],build[3][6],pred[3];unsigned palettes[6];Symbol palette[6];
    Schema globalPred[3][8],globalSound[3];
    Schema countLaw[3][4][4],buildLaw[3][6][3],predLaw[3][8],sound[3];
    Schema normLaw[3],headLaw[2],tailLaw[2],appendLaw[2],portsLaw[2],factorLaw[2],partnerLaw[3],sumLaw[3],coverLaw,coverReflection;
    Schema validMaskLaw[3];
    Schema bitPartners[2][2][2];
    std::map<Symbol,Reduced> memo;
    std::map<std::array<unsigned,4>,Theorem> countProof;
    std::map<std::array<unsigned,3>,Schema> specializedSound;
    std::map<std::array<unsigned,3>,Schema> genericSound;
    bool directSound=true;
    uint64_t genericSoundPreparation=0,constructorPreparation=0;
    std::map<std::pair<Theorem,Symbol>,Schema> specializedFirst;
    std::map<Symbol,Theorem> coverageConcat;
    bool directCoverage=true;
    uint64_t concatPreparation=0,concatCalls=0,concatInstances=0;
    Theorem predecessorConcat[3]{};
    Theorem pairRebuildIndependent=0;
    std::map<Symbol,Theorem> pairRebuildValues;
    bool directPredecessors=true;
    uint64_t predConcatPreparation=0,predConcatCalls=0,predConcatInstances=0;
    std::map<std::array<Symbol,3>,Theorem> applications;
    uint64_t nativeOwner=0,nativeAccounted=0;
    enum NativeKind {NativeNone,NativeCoverage,NativeMatching,NativeCode,NativeFlip,NativePredecessor,NativeKinds};
    struct NativeCost {uint64_t calls=0,own=0,hits=0,repeated=0,reference_own=0;};
    std::array<NativeCost,NativeKinds> nativeCost{};
    // Only the fixed substitution (X, model) used to specialize shared rules.
    // No eviction inside an instance: its local map may still refer to a hit.
    // Stop admitting entries at the bound; release all ownership with this
    // compiler, before concrete boundary replay starts.
    std::map<Symbol,Theorem> modelApplications;
    size_t modelApplicationLimit=32768;
    uint64_t modelApplicationHits=0,modelApplicationMisses=0;
    uint64_t modelGoodCalls=0,modelGoodPreparationCalls=0,modelPredCalls=0,modelPlainCalls=0;
    std::set<Symbol> atoms;
    uint64_t templateCost=0;std::map<std::string,std::array<uint64_t,2>> cost;
    std::map<std::array<Symbol,3>,Theorem> simple;
    std::map<std::array<uint64_t,4>,Theorem> facts;
    std::vector<Symbol> vocabulary,moveRoots;std::vector<Theorem> modelLaws;
    CoverProofs* activeProofs=nullptr;unsigned activePairs=0;FourColorScanProofs* scanProofs=nullptr;
    Impl(DefinitionState*s,FourColorScans*c,FourColorFlips*f,CoverDefinitions*v,Symbol g,DiagramAdmission a,ExtensionInterface* iface)
        :state(s),scans(c),flips(f),covers(v),interfaces(iface),admit(a),good(g){
        nativeOwner=++shared_interfaces.native_owner;
        if(const char* mode=std::getenv("MM4CT_DIRECT_COVER_CONCAT"))directCoverage=std::string(mode)!="0";
        if(const char* mode=std::getenv("MM4CT_DIRECT_PRED_CONCAT"))directPredecessors=std::string(mode)!="0";
        if(const char* mode=std::getenv("MM4CT_DIRECT_SOUND"))directSound=std::string(mode)!="0";
        if(const char* setting=std::getenv("MM4CT_MODEL_APPLICATION_CACHE")){
            char* end;errno=0;unsigned long long limit=std::strtoull(setting,&end,10);
            need(!errno&&*setting&&*setting!='-'&&!*end&&limit<=262144,"model application cache limit (0..262144)");
            modelApplicationLimit=static_cast<size_t>(limit);
        }
        cons=require_list_cons(s);norm=require_to_list(s);append=require_list_concat(s);tail=require_list_tail(s);
        empty=four_color_scan_empty(c);run=require_color_program_run(s);
        headCode=defined(require_color_code_head(s));tailCode=defined(require_list_tail(s));appendCode=defined(require_color_code_append(s));
        ports=defined(require_color_mask_ports(s));factor=defined(require_color_matching_factor(s));partners=defined(require_color_matching_choices(s));
        sum=defined(require_color_move_coverage(s));cover=defined(require_color_move_cover(s));
        semanticCover=defined(require_color_semantic_move_cover(s));
        closedCover=defined(require_color_closed_move_cover(s));
        validMask=defined(require_color_mask_valid(s));
        unsigned p=0;for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b)for(unsigned z=1;z<4;++z)if(z!=a&&z!=b){
            palettes[p]=(a<<2)|(b<<4)|(z<<6);
            palette[p]=four_color_flip_view(f,four_color_flip(f,1,palettes[p],0)).program;++p;
        }
        for(unsigned d=0;d<3;++d){pred[d]=interfaces?defined(define_color_move_predecessors(s,d+1,interfaces->goodness_operation())):opaque("experiment.movePredecessors");
            for(unsigned x=0;x<4;++x)count[d][x]=defined(require_color_parameterized_count(s,d+1,x));
            for(unsigned p=0;p<6;++p)build[d][p]=defined(require_color_mask_program(s,d+1,palettes[p]));}
        if(interfaces){model=interfaces->model();goodView=interfaces->goodness_operation();
            for(unsigned d=0;d<3;++d){genericPred[d]=pred[d];
                pred[d]=t(genericPred[d],pair(model,X),Y);}}
        declare();
        if(interfaces)for(unsigned d=0;d<3;++d){
            globalSound[d]=sound[d];globalSound[d].vars.resize(sound[d].vars.size()+1);
            for(unsigned j=0;j<8;++j){globalPred[d][j]=predLaw[d][j];globalPred[d][j].vars.resize(predLaw[d][j].vars.size()+1);}
        }
    }
    Symbol t(Symbol f,Symbol x,Symbol y){
        if(buildingGeneric){if(f==good)return term(goodView,buildingModel,pair(x,y));
            for(unsigned d=0;d<3;++d){if(f==pred[d])return term(genericPred[d],pair(buildingModel,x),y);}}
        return term(f,x,y);
    }
    Symbol u(Symbol f,Symbol x){return t(f,x,x);}
    Symbol pair(Symbol x,Symbol y){return t(boolean.Pair,x,y);}
    Symbol p0(Symbol x){return u(boolean.P0,x);}Symbol p1(Symbol x){return u(boolean.P1,x);}
    Symbol zero(){return boolean.False;}Symbol one(){return boolean.True;}
    Symbol And(Symbol a,Symbol b){return t(boolean.And,a,b);}Symbol Or(Symbol a,Symbol b){return t(boolean.Or,a,b);}
    Symbol cell(Symbol a,Symbol b){return t(cons,a,b);}Symbol tick(Symbol a){return cell(zero(),a);}
    Symbol defined(Symbol v){vocabulary.push_back(v);return v;}
    unsigned opaqueIndex=0;
    Symbol opaque(const char*n){Symbol v=shared_interfaces.opaque("sufficient",opaqueIndex++,n);vocabulary.push_back(v);return v;}
    Schema schema(unsigned n,const char* name,const std::function<std::pair<Symbol,Symbol>(const std::vector<Symbol>&)>& fn,bool direct=false,int proved=-1){
        Schema r;r.proved=proved;r.label=name;Symbol v=X;for(unsigned i=2;i<n;++i){r.vars.push_back(p0(v));v=p1(v);}r.vars.push_back(v);if(n>1)r.vars.push_back(Y);
        auto [l,h]=fn(r.vars);r.lhs=l;Symbol side=direct?h:l;
        Theorem def=theory_node(side).definition;ThmBody body=def?*get_thm(def):ThmBody{side,side,X,Y};
        r.target={direct?l:h,body.f,body.x,body.y};
        if(interfaces&&(std::string(name).find("move predecessors")==0||std::string(name).find("sufficient flips")==0)){
            std::vector<Symbol> vv;Symbol v=X;for(unsigned i=2;i<n+1;++i){vv.push_back(p0(v));v=p1(v);}vv.push_back(v);vv.push_back(Y);
            buildingModel=vv.front();buildingGeneric=true;vv.erase(vv.begin());auto generic=fn(vv);buildingModel=0;buildingGeneric=false;
            l=generic.first;h=generic.second;side=direct?h:l;def=theory_node(side).definition;body=def?*get_thm(def):ThmBody{side,side,X,Y};r.contextual=n;
        }
        r.proofTarget={direct?l:h,body.f,body.x,body.y};
        if(proved<0)r.theorem=admit(direct?l:h,body.f,body.x,body.y,name);
        return r;
    }
    Symbol pack(const std::vector<Symbol>& a){need(!a.empty(),"schema arguments");Symbol v=a.back();for(size_t i=a.size()-1;i-->0;)v=pair(a[i],v);return v;}
    Theorem apply(Symbol,Symbol,Symbol,ApplicationFrame&);
    Theorem eval(Symbol,Symbol,Symbol);
    // Match only semantic operations whose result is independent of a
    // concrete graph. Model-specific/frozen application results stay local.
    NativeKind native_kind(Symbol op)const{
        if(freeze)return NativeNone;
        if(op==sum||op==cover)return NativeCoverage;
        if(op==factor||op==partners||op==ports)return NativeMatching;
        if(op==headCode||op==tailCode||op==appendCode||op==norm||op==validMask)return NativeCode;
        for(unsigned d=0;d<3;++d){
            for(unsigned p=0;p<6;++p)if(op==build[d][p])return NativeFlip;
            if(openModel&&op==genericPred[d])return NativePredecessor;
        }
        return NativeNone;
    }
    Theorem coverage_concat(Symbol width,Symbol moves,Symbol l,Symbol r,Symbol rows){
        uint64_t start=record_proof_input_steps();
        Theorem& law=coverageConcat[width];
        if(!law){
            Symbol params=pack({width,boolean.P0,boolean.P1});
            law=retain(proof_application_instantiate_facts(sumLaw[2].theorem,params,Y,0,nullptr));
        }
        concatPreparation+=record_proof_input_steps()-start;
        Symbol la=pair(l,rows),ra=pair(r,rows);
        Theorem left=eval(sum,width,la),right=eval(sum,width,ra);
        Theorem joined=activeProofs->canonical_union(activePairs,out(left),out(right));
        start=record_proof_input_steps();
        ThmBody h=*get_thm(law),body{},ld{},rd{},arg{};
        need(h.f==sum&&h.x==width&&binary(h.out,boolean.Or,body)&&
             binary(body.x,sum,ld)&&binary(body.y,sum,rd)&&binary(h.y,boolean.Pair,arg),"direct coverage template");
        Symbol packed=pair(l,r);
        Theorem lp=proof_app(boolean.P0,packed,rows),rp=proof_app(boolean.P1,packed,rows);
        Theorem y=proof_app(Y,packed,rows),w=proof_app(width,packed,rows);
        Theorem larg=sub2(theory_node(ld.y).definition,lp,y,theory_node(la).definition);
        Theorem rarg=sub2(theory_node(rd.y).definition,rp,y,theory_node(ra).definition);
        Theorem lc=sub2(theory_node(body.x).definition,w,larg,left);
        Theorem rc=sub2(theory_node(body.y).definition,w,rarg,right);
        Theorem value=sub2(theory_node(h.out).definition,lc,rc,joined);
        Theorem cat=sub2(theory_node(arg.x).definition,lp,rp,theory_node(moves).definition);
        Symbol parent=pair(moves,rows);
        Theorem input=sub2(theory_node(h.y).definition,cat,y,theory_node(parent).definition);
        Theorem result=sub1(law,w,input,value);
        uint64_t own=record_proof_input_steps()-start;concatCalls+=own;++concatInstances;
        templateCost+=own;auto& stat=cost["direct coverage concatenation"];++stat[0];stat[1]+=own;
        return result;
    }
    Theorem predecessor_concat(unsigned d,Symbol data,Symbol moves,Symbol l,Symbol r){
        uint64_t start=record_proof_input_steps();Theorem& law=predecessorConcat[d];
        if(!law){
            Symbol model=p0(Y),word=p1(Y),params=pack({model,boolean.P0,boolean.P1});
            law=retain(proof_application_instantiate_facts(globalPred[d][1].theorem,params,word,0,nullptr));
        }
        predConcatPreparation+=record_proof_input_steps()-start;
        Theorem left=eval(genericPred[d],data,l),right=eval(genericPred[d],data,r);
        Theorem joined=eval(boolean.And,out(left),out(right));
        ThmBody h=*get_thm(law),body{},parts{};
        need(h.f==genericPred[d]&&binary(h.out,boolean.And,body)&&binary(h.x,boolean.Pair,parts),"direct predecessor template");
        start=record_proof_input_steps();
        if(!pairRebuildIndependent){
            pairRebuildIndependent=retain(proof_template_substitute(h.x,Y,Y));
            need(out(pairRebuildIndependent)==h.x,"pair rebuild ignores first argument");
        }
        Theorem& known=pairRebuildValues[data];
        if(!known){
            known=retain(proof_template_substitute(h.x,data,data));
            need(out(known)==data,"rebuild a known pair");
        }
        predConcatPreparation+=record_proof_input_steps()-start;
        start=record_proof_input_steps();
        Symbol packed=pair(l,r);
        Theorem lp=proof_app(boolean.P0,packed,data),rp=proof_app(boolean.P1,packed,data);
        Theorem y=proof_app(Y,packed,data);
        // Reconstruct this known pair from its projections, never arbitrary eta.
        Theorem dp=sub2(pairRebuildIndependent,y,y,known);
        Theorem lc=sub2(theory_node(body.x).definition,dp,lp,left);
        Theorem rc=sub2(theory_node(body.y).definition,dp,rp,right);
        Theorem value=sub2(theory_node(h.out).definition,lc,rc,joined);
        Theorem cat=sub2(theory_node(h.y).definition,lp,rp,theory_node(moves).definition);
        Theorem result=sub1(law,dp,cat,value);
        uint64_t own=record_proof_input_steps()-start;predConcatCalls+=own;++predConcatInstances;
        templateCost+=own;auto& stat=cost["direct predecessor concatenation"];++stat[0];stat[1]+=own;
        return result;
    }
    Theorem instance(const Schema&r,const std::vector<Symbol>& a){
        // Freeze closed prefix parameters once. Later applications only pack
        // the remaining parameters; no global assumption is added here.
        if(a.size()>2&&theory_node(a[0]).constant){
            auto key=std::make_pair(r.theorem,a[0]);auto found=specializedFirst.find(key);
            if(found==specializedFirst.end()){
                Schema specialized;specialized.label=r.label;Symbol v=X;
                for(size_t i=2;i<a.size()-1;++i){specialized.vars.push_back(p0(v));v=p1(v);}
                specialized.vars.push_back(v);specialized.vars.push_back(Y);
                std::vector<Symbol> args={a[0]};args.insert(args.end(),specialized.vars.begin(),specialized.vars.end()-1);
                Symbol packed=pack(args);
                specialized.theorem=retain(proof_application_instantiate_facts(r.theorem,packed,Y,0,nullptr));
                found=specializedFirst.emplace(key,specialized).first;
            }
            return instance(found->second,std::vector<Symbol>(a.begin()+1,a.end()));
        }
        uint64_t before=record_proof_input_steps(),nested=templateCost;
        need(a.size()==r.vars.size(),"global schema arity");Symbol x=a.size()==1?a[0]:pack(std::vector<Symbol>(a.begin(),a.end()-1)),y=a.size()==1?Symbol(Y):a.back();ThmBody h=*get_thm(r.theorem);
        ApplicationFrame local;
        Theorem u=apply(h.x,x,y,local),v=apply(h.y,x,y,local),value=apply(h.out,x,y,local);
        Theorem result=sub1(r.theorem,u,v,value);
        uint64_t own=record_proof_input_steps()-before-(templateCost-nested);templateCost+=own;auto& stat=cost[r.label];++stat[0];stat[1]+=own;return result;
    }
    bool binary(Symbol n,Symbol op,ThmBody& b){if(n==op){b={n,op,X,Y};return true;}auto d=theory_node(n).definition;if(!d)return false;b=*get_thm(d);return b.f==op;}
    Theorem closed(Symbol n){
        auto v=theory_node(n);if(v.constant)return v.constant;
        need(v.definition,"closed code definition");ThmBody h=*get_thm(v.definition);
        Theorem a=closed(h.x),b=h.x==h.y?a:closed(h.y),r=theory_reserve(2);
        need(rule_substitute2(v.definition,a,b,v.definition,r)&&rule_substitute2(v.definition,a+1,b+1,v.definition,r+1),"closed code substitution");
        theory_constant(n,r);return r;
    }
    Symbol num(unsigned n){Symbol v=zero();while(n--)v=tick(v);closed(v);return v;}
    Symbol mask(unsigned bits){if(!bits)return zero();Symbol rest=mask(bits>>1);return cell(bits&1?one():zero(),rest);}
    unsigned number(Symbol n){unsigned k=0;ThmBody b{};while(n!=zero()){need(binary(n,cons,b)&&b.x==zero(),"natural code");++k;n=b.y;need(k<128,"bounded count code");}return k;}
    unsigned pi(Symbol p){for(unsigned i=0;i<6;++i)if(palette[i]==p)return i;need(false,"zero-fixing palette code");return 0;}
    void declare();
    Reduced reduce(Symbol);
    Theorem equality(Symbol n,Reduced r){return r.proof?r.proof:proof_refl(n);}
    bool shareable(Symbol source){
        auto d=theory_node(source).definition;if(!d)return false;Symbol f=get_thm(d)->f;
        if(f==headCode||f==tailCode||f==appendCode||f==ports||f==factor||f==partners||f==sum||f==cover||f==semanticCover||f==validMask)return true;
        for(unsigned d=0;d<3;++d){for(unsigned x=0;x<4;++x)if(f==count[d][x])return true;
            for(unsigned p=0;p<6;++p)if(f==build[d][p])return true;}
        return false;
    }
    Reduced save(Symbol n,Theorem eq){need(get_thm(eq)->out==n&&get_thm(eq)->x==X&&get_thm(eq)->y==Y,"compiler equality source");Reduced r{rhs(eq),retain(eq)};memo[n]=r;if(shareable(n))shared_interfaces.save(n,eq);
        auto d=theory_node(n).definition;if(d){ThmBody h=*get_thm(d);auto key=std::array<Symbol,3>{h.f,h.x,h.y};
            auto old=applications.find(key);if(old!=applications.end())theory_release(old->second);
            applications[key]=retain(proof_as_application(proof_symm(eq),h.f,h.x,h.y));}
        return r;}
    Theorem count_compile(unsigned d,unsigned x,unsigned n,unsigned r);
    const Schema& sound_for(unsigned d,unsigned n,unsigned r){
        auto key=std::array<unsigned,3>{d,n,r};auto found=specializedSound.find(key);if(found!=specializedSound.end())return found->second;
        ScratchMark mark=theory_scratch_mark();Theorem counter=count_compile(d,0,n,r);ThmBody h=*get_thm(counter);
        if(!theory_node(h.out).unary)theory_unary(h.out,four_color_scan_unary_law(scanProofs,h.out));
        Symbol word=boolean.P0,moves=boolean.P1;
        Theorem countAt=sub1(counter,proof_app(X,word,word),proof_app(h.y,word,word),proof_app(h.out,word,word));
        Symbol args=pack({word,num(n),num(r),moves});
        Theorem t=proof_application_instantiate_facts(sound[d].theorem,args,Y,1,&countAt);
        Schema result;result.vars.resize(3);result.theorem=retain(t);result.label="specialized sufficient flips";
        auto inserted=specializedSound.emplace(key,result);theory_scratch_reset(mark);return inserted.first->second;
    }
    const Schema& generic_sound_for(unsigned d,unsigned n,unsigned r){
        auto key=std::array<unsigned,3>{d,n,r};auto old=genericSound.find(key);
        if(old!=genericSound.end())return old->second;
        uint64_t start=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();
        Symbol model=boolean.P0,word=boolean.P1;
        Symbol params=pack({model,word,num(n),num(r),Y});
        Theorem law=proof_application_instantiate_facts(globalSound[d].theorem,params,word,0,nullptr);
        Schema result;result.vars.resize(2);result.theorem=retain(law);
        result.label="fixed dimension sufficient flips";
        auto inserted=genericSound.emplace(key,result);
        genericSoundPreparation+=record_proof_input_steps()-start;
        theory_scratch_reset(mark);return inserted.first->second;
    }
    // Simplify the two mask bits BEFORE specializing a port interval. In the
    // unequal case the matching branch disappears, so its submatchings are
    // never compiled. All eight templates are derived from the general law.
    const Schema& bit_partner(unsigned next,unsigned bit,unsigned other){
        Schema& result=bitPartners[next][bit][other];if(result.theorem)return result;
        ScratchMark mark=theory_scratch_mark();unsigned n=next?5:3;Symbol v=X;
        for(unsigned i=2;i<n;++i){result.vars.push_back(p0(v));v=p1(v);}result.vars.push_back(v);result.vars.push_back(Y);
        auto a=result.vars;std::vector<Symbol> args=a;args[0]=pair(bit?one():zero(),a[0]);args[1]=pair(other?one():zero(),a[1]);
        Symbol packed=pack(std::vector<Symbol>(args.begin(),args.end()-1));
        Theorem raw=proof_application_instantiate_facts(partnerLaw[next+1].theorem,packed,args.back(),0,nullptr);ThmBody h=*get_thm(raw);
        Symbol inside=a[next?4:2],rest=next?cell(a[2],a[3]):zero();
        Symbol fi=u(factor,inside),fr=u(factor,rest),chord=p0(a[0]);
        Symbol branch=bit==other?And(chord,And(fi,fr)):zero();
        Symbol continuation=zero();if(next){Symbol remaining=t(appendCode,inside,cell(args[1],cell(a[2],zero())));
            continuation=t(partners,pair(bit?one():zero(),p1(p1(a[0]))),pair(a[3],remaining));}
        Symbol reduced=next?(branch==zero()?continuation:Or(branch,continuation)):branch;
        Symbol atoms[]={chord,fi,fr,continuation};Theorem equal=boolean_equation(reduced,h.out,4,atoms);
        Theorem t=theory_scratch_reserve(3);eq_unfold(equal,raw,t,t+1);
        result.theorem=retain(t);result.label="bit-specialized matching partner";theory_scratch_reset(mark);return result;
    }
    Symbol move_tree(const std::vector<std::array<unsigned,2>>& a,size_t lo,size_t hi){
        if(hi-lo==1)return cell(pair(mask(a[lo][0]),palette[pi_code(a[lo][1])]),zero());
        size_t mid=(lo+hi)/2;Symbol l=move_tree(a,lo,mid),r=move_tree(a,mid,hi);return t(append,l,r);
    }
    unsigned pi_code(unsigned code){for(unsigned i=0;i<6;++i)if(palettes[i]==code)return i;need(false,"edge palette fixes zero");return 0;}
};
void SufficientFlips::Impl::declare(){
    // Soundness applies to binary masks. Do not rely on the C constructor's
    // choice of 0/1 cells as evidence of this hypothesis.
    validMaskLaw[0]=schema(1,"binary mask empty (global)",[&](auto){return std::make_pair(u(validMask,zero()),one());},false,FC_MASK_EMPTY);
    // Freeze unary templates at the formal X in the definition convention.
    // Later graphs already know the unary laws learned by the first graph.
    for(unsigned bit=0;bit<2;++bit)validMaskLaw[bit+1]=schema(1,"binary mask cons (global)",[&,bit](auto a){
        return std::make_pair(u(validMask,cell(bit?one():zero(),a[0])),definition_unary(state,validMask,a[0]));
    },false,FC_MASK_ZERO+bit);
    normLaw[0]=schema(1,"list normalization empty (global)",[&](auto){return std::make_pair(u(norm,zero()),zero());},false,FC_MASK_NORMAL_EMPTY);
    normLaw[1]=schema(2,"list normalization cons (global)",[&](auto a){Symbol v=cell(a[0],a[1]);return std::make_pair(u(norm,v),v);},false,FC_MASK_NORMAL_CONS);
    normLaw[2]=schema(2,"list normalization concatenation (global)",[&](auto a){Symbol v=t(append,a[0],a[1]);return std::make_pair(u(norm,v),v);},false,FC_MASK_NORMAL_CONCAT);
    headLaw[0]=schema(1,"code head empty (global)",[&](auto){return std::make_pair(u(headCode,zero()),zero());},false,FC_MASK_HEAD_EMPTY);
    headLaw[1]=schema(2,"code head cons (global)",[&](auto a){return std::make_pair(u(headCode,cell(a[0],a[1])),a[0]);},false,FC_MASK_HEAD_CONS);
    tailLaw[0]=schema(1,"code tail empty (global)",[&](auto){return std::make_pair(u(tailCode,zero()),zero());},false,FC_MASK_TAIL_EMPTY);
    tailLaw[1]=schema(2,"code tail cons (global)",[&](auto a){return std::make_pair(u(tailCode,cell(a[0],a[1])),u(norm,a[1]));},false,FC_MASK_TAIL_CONS);
    appendLaw[0]=schema(1,"code append empty (global)",[&](auto a){return std::make_pair(t(appendCode,zero(),a[0]),a[0]);},false,FC_MASK_APPEND_EMPTY);
    appendLaw[1]=schema(3,"code append cons (global)",[&](auto a){return std::make_pair(t(appendCode,cell(a[0],a[1]),a[2]),cell(a[0],t(appendCode,a[1],a[2])));},false,FC_MASK_APPEND_CONS);
    portsLaw[0]=schema(1,"mask ports empty (global)",[&](auto a){return std::make_pair(t(ports,zero(),a[0]),zero());},false,FC_MASK_PORTS_EMPTY);
    portsLaw[1]=schema(3,"mask ports successor (global)",[&](auto a){
        Symbol entry=pair(u(headCode,a[1]),p0(a[2]));Symbol rest=t(ports,a[0],pair(u(tailCode,a[1]),p1(a[2])));
        return std::make_pair(t(ports,tick(a[0]),pair(a[1],a[2])),cell(entry,rest));},false,FC_MASK_PORTS_CONS);
    factorLaw[0]=schema(1,"matching factor empty (global)",[&](auto){return std::make_pair(u(factor,zero()),one());},false,FC_MATCHING_FACTOR_EMPTY);
    factorLaw[1]=schema(2,"matching factor first port (global)",[&](auto a){return std::make_pair(u(factor,cell(a[0],a[1])),t(partners,a[0],pair(a[1],zero())));},false,FC_MATCHING_FACTOR_CONS);
    partnerLaw[0]=schema(2,"matching partners exhausted (global)",[&](auto a){return std::make_pair(t(partners,a[0],pair(zero(),a[1])),zero());},false,FC_MATCHING_PARTNERS_EMPTY);
    auto branch=[&](Symbol v,Symbol w,Symbol rest,Symbol inside){
        Symbol b=p0(v),c=p0(w);Symbol same=Or(And(b,c),And(u(boolean.Not,b),u(boolean.Not,c)));
        return And(same,And(p0(p1(v)),And(u(factor,inside),u(factor,rest))));};
    partnerLaw[1]=schema(3,"matching last partner (global)",[&](auto a){return std::make_pair(t(partners,a[0],pair(cell(a[1],zero()),a[2])),branch(a[0],a[1],zero(),a[2]));},false,FC_MATCHING_PARTNER_LAST);
    partnerLaw[2]=schema(5,"matching next odd partner (global)",[&](auto a){
        Symbol rest=cell(a[2],a[3]),inside=t(appendCode,a[4],cell(a[1],cell(a[2],zero())));
        Symbol next=t(partners,pair(p0(a[0]),p1(p1(p1(a[0])))),pair(a[3],inside));
        return std::make_pair(t(partners,a[0],pair(cell(a[1],rest),a[4])),Or(branch(a[0],a[1],rest,a[4]),next));},false,FC_MATCHING_PARTNER_NEXT);
    sumLaw[0]=schema(2,"move coverage empty (global)",[&](auto a){return std::make_pair(t(sum,a[0],pair(zero(),a[1])),zero());},false,FC_COVERAGE_EMPTY);
    sumLaw[1]=schema(4,"move coverage cons (global)",[&](auto a){
        Symbol f=u(factor,t(ports,a[0],pair(p0(a[1]),a[3])));
        return std::make_pair(t(sum,a[0],pair(cell(a[1],a[2]),a[3])),Or(f,t(sum,a[0],pair(a[2],a[3]))));},false,FC_COVERAGE_CONS);
    sumLaw[2]=schema(4,"move coverage concatenation (global)",[&](auto a){return std::make_pair(t(sum,a[0],pair(t(append,a[1],a[2]),a[3])),Or(t(sum,a[0],pair(a[1],a[3])),t(sum,a[0],pair(a[2],a[3]))));},false,FC_COVERAGE_CONCAT);
    coverLaw=schema(3,"pointwise matching coverage interpretation (global)",[&](auto a){
        Symbol full=u(factor,t(ports,a[0],pair(zero(),a[2])));
        Symbol selected=t(sum,a[0],pair(a[1],a[2]));
        return std::make_pair(t(cover,a[0],pair(a[1],a[2])),t(boolean.Impl,full,selected));},false,FC_COVERAGE_DEFINITION);
    coverReflection=schema(2,"polynomial cover semantic soundness (global)",[&](auto a){
        Symbol premise=t(closedCover,a[0],a[1]),result=t(semanticCover,a[0],a[1]);
        return std::make_pair(t(boolean.Impl,premise,result),one());},false,FC_COVERAGE_REFLECTION);
    for(unsigned d=0;d<3;++d){
        for(unsigned x=0;x<4;++x)for(unsigned form=0;form<4;++form){
            countLaw[d][x][form]=schema(3,"parameterized count recurrence (global)",[&,d,x,form](auto a){
                Symbol n=form&2?tick(a[1]):zero(),r=form&1?tick(a[2]):zero(),value=zero();
                if(!(form&2)){if(!(form&1)&&!x)value=u(empty,a[0]);}
                else for(int c=2;c>=0;--c){Symbol rem=c==int(d)?r:a[2];if(c!=int(d)&&!(form&1))continue;
                    Symbol child=t(count[d][x^unsigned(c+1)],u(tail,a[0]),pair(a[1],rem));
                    Symbol select=u(four_color_scan_selector(scans,c),a[0]);
                    value=value==zero()?And(select,child):Or(And(select,child),value);
                }
                return std::make_pair(t(count[d][x],a[0],pair(n,r)),value);},false,int(form));
        }
        for(unsigned p=0;p<6;++p){
            buildLaw[d][p][0]=schema(1,"flip program empty mask (global)",[&,d,p](auto){return std::make_pair(u(build[d][p],zero()),palette[p]);},false,2);
            for(unsigned bit=0;bit<2;++bit)buildLaw[d][p][bit+1]=schema(1,"flip program mask bit (global)",[&,d,p,bit](auto a){
                Symbol tail=definition_unary(state,build[d][p],a[0]);
                Symbol rows[4];for(unsigned c=0;c<4;++c){bool active=c<3&&c!=d;unsigned e=c==3?0:(c+1)^(active&&bit?d+1:0);
                    unsigned color=c==3?3:((palettes[p]>>(2*e))&3)-1;
                    rows[c]=pair(four_color_scan_color(scans,color),pair(active?zero():one(),active?tail:zero()));}
                return std::make_pair(u(build[d][p],cell(bit?one():zero(),a[0])),pair(pair(rows[0],rows[1]),pair(rows[2],rows[3])));},false,bit);
        }
        predLaw[d][0]=schema(1,"move predecessors empty (global)",[&,d](auto a){return std::make_pair(t(pred[d],a[0],zero()),one());},false,interfaces?0:-1);
        predLaw[d][1]=schema(3,"move predecessors concatenation (global)",[&,d](auto a){return std::make_pair(t(pred[d],a[2],t(append,a[0],a[1])),And(t(pred[d],a[2],a[0]),t(pred[d],a[2],a[1])));},false,interfaces?1:-1);
        for(unsigned p=0;p<6;++p)predLaw[d][p+2]=schema(3,"move predecessors palette (global)",[&,d,p](auto a){
            Symbol value=t(run,a[2],u(build[d][p],a[0]));
            return std::make_pair(t(pred[d],a[2],cell(pair(a[0],palette[p]),a[1])),And(And(u(validMask,a[0]),u(good,value)),t(pred[d],a[2],a[1])));},false,interfaces?2:-1);
        sound[d]=schema(5,"sufficient flips (global direction schema)",[&,d](auto a){
            Symbol q=And(t(semanticCover,a[2],a[3]),And(t(count[d][0],a[0],pair(a[1],a[2])),t(pred[d],a[0],a[3])));
            return std::make_pair(q,And(t(good,a[0],a[4]),q));},true,interfaces?0:-1);
    }
}
// A template evaluation is out = template(parameters). Child evaluations are
// fed directly into the kernel substitution rule; no congruence/equality chain.
Theorem SufficientFlips::Impl::apply(Symbol f,Symbol x,Symbol y,ApplicationFrame& local){
    auto found=local.terms.find(f);if(found!=local.terms.end())return found->second;
    const bool fixedModel=modelApplicationLimit&&freeze&&!openModel&&x==X&&y==model;
    if(fixedModel){
        auto hit=modelApplications.find(f);
        if(hit!=modelApplications.end()){++modelApplicationHits;local.terms[f]=hit->second;return hit->second;}
        ++modelApplicationMisses;
    }
    auto n=theory_node(f);Theorem result;
    if(f==X||f==Y||n.constant)result=local.ordinary(f,x,y);
    else if(atoms.count(f)||!n.definition)result=eval(f,x,y);
    else {ThmBody h=*get_thm(n.definition);Theorem a=apply(h.x,x,y,local),b=h.x==h.y?a:apply(h.y,x,y,local);
        Theorem value=eval(h.f,out(a),out(b));result=sub2(n.definition,a,b,value);}
    if(fixedModel&&modelApplications.size()<modelApplicationLimit)
        modelApplications.emplace(f,retain(result));
    local.terms[f]=result;return result;
}
Theorem SufficientFlips::Impl::count_compile(unsigned d,unsigned x,unsigned n,unsigned r){
    auto key=std::array<unsigned,4>{d,x,n,r};auto it=countProof.find(key);if(it!=countProof.end())return it->second;
    auto sharedKey=std::array<uint64_t,4>{d,x,n,r};
    if(shared_interfaces.enabled){auto old=shared_interfaces.counts.find(sharedKey);if(old!=shared_interfaces.counts.end()){
        ++shared_interfaces.count_hits;countProof[key]=retain(old->second);atoms.insert(out(old->second));return old->second;}}
    ScratchMark mark=theory_scratch_mark();Symbol data=pair(num(n),num(r));closed(data);
    Theorem result=instance(countLaw[d][x][(n?2:0)|(r?1:0)],{X,num(n?n-1:0),num(r?r-1:0)});
    Symbol expected=four_color_count_view(scans,four_color_count(scans,d+1,n,r,x)).symbol;
    if(out(result)!=expected){theory_diagnose_terms("count compiler",expected,out(result));need(false,"count compiler endpoints");}
    result=retain(result);countProof[key]=result;if(shared_interfaces.enabled)shared_interfaces.counts.emplace(sharedKey,retain(result));atoms.insert(expected);proof_recipes_add_constructor(expected);
    theory_scratch_reset(mark);return result;
}
Theorem SufficientFlips::Impl::eval(Symbol op,Symbol a,Symbol b){
    auto key=std::array<Symbol,3>{op,a,b};auto old=applications.find(key);if(old!=applications.end())return old->second;
    NativeKind kind=native_kind(op);
    Symbol context=kind&&(op==sum||op==cover||op==factor||op==partners||op==ports)?(activeProofs?activePairs:0):0;
    auto sharedKey=std::array<Symbol,4>{op,a,b,context};
    if(kind){
        uint64_t hits=shared_interfaces.native_hits,prior_own=0;
        Theorem cached=shared_interfaces.native_find(sharedKey,nativeOwner,prior_own);
        nativeCost[kind].repeated+=shared_interfaces.native_hits-hits;
        nativeCost[kind].reference_own+=prior_own;
        if(cached){++nativeCost[kind].hits;applications[key]=retain(cached);return cached;}
    }
    uint64_t nativeStart=record_proof_input_steps(),nativeChildren=nativeAccounted;
    ScratchMark mark=theory_scratch_mark();Symbol current=t(op,a,b);Theorem step=0;ThmBody aa{},bb{};
    if(freeze){
        uint64_t before=record_proof_input_steps();
        if(op==goodView){
            need(a==model&&binary(b,boolean.Pair,bb),"generic goodness arguments");
            uint64_t preparation=interfaces->goodness_preparation_calls;
            step=interfaces->goodness(bb.x,bb.y);
            modelGoodPreparationCalls+=interfaces->goodness_preparation_calls-preparation;
        }
        modelGoodCalls+=record_proof_input_steps()-before;before=record_proof_input_steps();
        for(unsigned d=0;d<3;++d)if(op==genericPred[d]){
            need(binary(a,boolean.Pair,aa)&&aa.x==model,"generic model arguments");Symbol local=pred[d];Theorem def=theory_node(local).definition;ThmBody h=*get_thm(def);
            step=sub1(def,proof_template_substitute(h.x,aa.y,b),proof_app(h.y,aa.y,b),proof_app(local,aa.y,b));}
        modelPredCalls+=record_proof_input_steps()-before;before=record_proof_input_steps();
        if(!step)step=proof_app(op,a,b);
        modelPlainCalls+=record_proof_input_steps()-before;
    }else if(op==boolean.P0||op==boolean.P1){if(binary(a,boolean.Pair,aa))step=proof_app(op,a,b);}
    else if(op==boolean.Not){if(a==zero()||a==one())step=proof_as_application(proof_symm(bool_evaluate(current)),op,a,b);}
    else if(op==boolean.And||op==boolean.Or){
        unsigned side=a==zero()||(op==boolean.And&&a==one())?0:1;
        Symbol fixed=side?b:a,arg=side?a:b;auto small=simple.find({op,side,fixed});
        if(small!=simple.end()){
            ThmBody h=*get_thm(small->second);Theorem x=proof_app(h.x,arg,Y),y=proof_app(h.y,arg,Y),v=proof_app(h.out,arg,Y);
            step=sub1(small->second,x,y,v);
        }else {
        Theorem eq=0;
        if(op==boolean.And){
            if(a==zero())eq=proof_trans(proof_equation(proof_instantiate(boolean.commutative,a,b)),bool_and_false(b));
            else if(b==zero())eq=bool_and_false(a);
            else if(a==one())eq=proof_trans(proof_equation(proof_instantiate(boolean.commutative,a,b)),proof_equation_symm(proof_instantiate(boolean.identity,b,Y)));
            else if(b==one())eq=proof_equation_symm(proof_instantiate(boolean.identity,a,Y));
        }else {if(a==zero())eq=proof_trans(bool_or_commutative(a,b),bool_or_false(b));else if(b==zero())eq=bool_or_false(a);}
        if(eq)step=proof_as_application(proof_symm(eq),op,a,b);
        }
    }else if(op==boolean.Impl&&a==b){step=proof_as_application(proof_symm(bool_implies_refl(a)),op,a,b);
    }else if(op==norm){
        if(a==zero())step=instance(normLaw[0],{zero()});
        else if(binary(a,cons,aa))step=instance(normLaw[1],{aa.x,aa.y});
        else {need(binary(a,append,aa),"normalized code list");step=instance(normLaw[2],{aa.x,aa.y});}
    }else if(op==validMask){
        if(a==zero())step=instance(validMaskLaw[0],{zero()});
        else {need(binary(a,cons,aa)&&(aa.x==zero()||aa.x==one()),"valid binary mask");step=instance(validMaskLaw[aa.x==one()?2:1],{aa.y});}
    }else if(op==headCode||op==tailCode){
        auto& table=op==headCode?headLaw:tailLaw;
        if(a==zero())step=instance(table[0],{zero()});
        else if(binary(a,cons,aa))step=instance(table[1],{aa.x,aa.y});
    }else if(op==appendCode){
        if(a==zero())step=instance(appendLaw[0],{b});
        else {need(binary(a,cons,aa),"concrete code append");step=instance(appendLaw[1],{aa.x,aa.y,b});}
    }else if(op==ports){
        if(a==zero())step=instance(portsLaw[0],{b});
        else {need(binary(a,cons,aa)&&aa.x==zero()&&binary(b,boolean.Pair,bb),"concrete port parameters");step=instance(portsLaw[1],{aa.y,bb.x,bb.y});}
    }else if(op==factor){
        if(a==zero())step=instance(factorLaw[0],{zero()});
        else {need(binary(a,cons,aa),"concrete factor ports");step=instance(factorLaw[1],{aa.x,aa.y});}
    }else if(op==partners){
        need(binary(b,boolean.Pair,bb),"partner arguments");Symbol remaining=bb.x,inside=bb.y;
        if(remaining==zero())step=instance(partnerLaw[0],{a,inside});
        else {need(binary(remaining,cons,aa),"partner ports");Symbol w=aa.x,rest=aa.y;
            ThmBody av{},wv{};need(binary(a,boolean.Pair,av)&&binary(w,boolean.Pair,wv),"matching port records");
            need((av.x==zero()||av.x==one())&&(wv.x==zero()||wv.x==one()),"matching port bits");
            if(rest==zero())step=instance(bit_partner(0,av.x==one(),wv.x==one()),{av.y,wv.y,inside});
            else {need(binary(rest,cons,aa),"second partner port");step=instance(bit_partner(1,av.x==one(),wv.x==one()),{av.y,wv.y,aa.x,aa.y,inside});}}
    }else if(op==sum){
        need(binary(b,boolean.Pair,bb),"move coverage arguments");Symbol m=bb.x,rows=bb.y;
        if(m==zero())step=instance(sumLaw[0],{a,rows});
        else if(binary(m,append,aa))step=directCoverage&&activeProofs?
            coverage_concat(a,m,aa.x,aa.y,rows):instance(sumLaw[2],{a,aa.x,aa.y,rows});
        else {need(binary(m,cons,aa),"move coverage list");step=instance(sumLaw[1],{a,aa.x,aa.y,rows});}
    }else if(op==cover){
        need(binary(b,boolean.Pair,bb),"coverage parameters");
        Symbol generic=pair(bb.x,X);auto old=applications.find({cover,a,generic});
        if(bb.y!=X&&old!=applications.end()){
            Theorem av=proof_app(a,bb.y,Y);
            Theorem bv=proof_template_substitute(generic,bb.y,Y);
            Theorem value=proof_app(out(old->second),bb.y,Y);
            step=sub1(old->second,av,bv,value);
        }else step=instance(coverLaw,{a,bb.x,bb.y});
    }
    else for(unsigned d=0;d<3;++d){
        for(unsigned x=0;x<4;++x)if(op==count[d][x]){
            need(binary(b,boolean.Pair,bb),"count parameters");unsigned n=number(bb.x),rem=number(bb.y);
            Theorem canonical=count_compile(d,x,n,rem);
            ThmBody h=*get_thm(canonical);
            step=a==X?canonical:sub1(canonical,proof_app(X,a,a),proof_app(b,a,a),proof_app(h.out,a,a));
            // Child counters stay folded: do not normalize their definitions.
        }
        for(unsigned p=0;p<6;++p)if(op==build[d][p]){
            if(a==zero())step=instance(buildLaw[d][p][0],{zero()});
            else {need(binary(a,cons,aa)&&(aa.x==zero()||aa.x==one()),"mask bit");step=instance(buildLaw[d][p][aa.x==one()?2:1],{aa.y});}
        }
        if(openModel&&op==genericPred[d]){
            need(binary(a,boolean.Pair,aa),"open predecessor model and trace");Symbol m=aa.x,word=aa.y;
            if(b==zero())step=instance(globalPred[d][0],{m,word});
            else if(binary(b,append,bb))step=directPredecessors?
                predecessor_concat(d,a,b,bb.x,bb.y):instance(globalPred[d][1],{m,bb.x,bb.y,word});
            else {need(binary(b,cons,bb),"open predecessor moves");Symbol rest=bb.y;need(binary(bb.x,boolean.Pair,aa),"open predecessor move");step=instance(globalPred[d][pi(aa.y)+2],{m,aa.x,rest,word});}
        }
        if(op==pred[d]){
            if(b==zero())step=instance(predLaw[d][0],{a});
            else if(binary(b,append,bb))step=instance(predLaw[d][1],{bb.x,bb.y,a});
            else {need(binary(b,cons,bb),"predecessor list");Symbol rest=bb.y;need(binary(bb.x,boolean.Pair,aa),"move record");step=instance(predLaw[d][pi(aa.y)+2],{aa.x,rest,a});}
        }
    }

    if(!step)step=proof_app(op,a,b);
    ThmBody h=*get_thm(step);
    if(h.f==op&&h.x==a&&h.y==a&&a!=b){
        Theorem unary_law=op==validMask?fol_prove_unary(op):theory_node(op).unary;
        if(unary_law){
            Theorem arg=proof_app(X,a,b);
            step=sub2(unary_law,arg,arg,step);h=*get_thm(step);
        }
    }
    if(h.f!=op||h.x!=a||h.y!=b){fprintf(stderr,"expected application %s %llu %llu %llu\n",theory_node(op).name?theory_node(op).name:"?",(unsigned long long)op,(unsigned long long)a,(unsigned long long)b);theory_diagnose_theorem("actual compiler application",step);}need(h.f==op&&h.x==a&&h.y==b,"compiler application endpoints");
    bool wholeFactor=false;
    if(op==factor&&activeProofs){Symbol tail=a;unsigned length=0;ThmBody cell{};
        while(binary(tail,cons,cell)){++length;tail=cell.y;}
        wholeFactor=tail==zero()&&length==2*activePairs;
    }
    if((op==sum||wholeFactor)&&activeProofs)step=activeProofs->canonical_application(activePairs,step);
    step=retain(step);applications[key]=step;
    uint64_t own=record_proof_input_steps()-nativeStart-(nativeAccounted-nativeChildren);nativeAccounted+=own;
    if(kind){auto& stat=nativeCost[kind];++stat.calls;stat.own+=own;
        shared_interfaces.native_save(sharedKey,step,nativeOwner,own);}
    theory_scratch_reset(mark);return step;
}
Reduced SufficientFlips::Impl::reduce(Symbol source){
    auto found=memo.find(source);if(found!=memo.end())return found->second;
    if(shareable(source))if(Theorem t=shared_interfaces.find(source))return save(source,t);
    ScratchMark mark=theory_scratch_mark();ApplicationFrame local;
    Theorem result=apply(source,X,Y,local);Reduced r=out(result)==source?Reduced{source}:save(source,proof_equation_symm(result));
    if(!r.proof)memo[source]=r;
    theory_scratch_reset(mark);return r;
}
SufficientFlips::SufficientFlips(DefinitionState*s,FourColorScans*c,FourColorFlips*f,CoverDefinitions*v,Symbol g,DiagramAdmission a,ExtensionInterface* iface):impl(new Impl(s,c,f,v,g,a,iface)){}
SufficientFlips::~SufficientFlips(){
    for(auto [f,t]:impl->modelApplications){(void)f;theory_release(t);}
    for(auto [n,r]:impl->memo){(void)n;if(r.proof)theory_release(r.proof);}
    for(auto [k,t]:impl->countProof){(void)k;theory_release(t);}for(auto [k,t]:impl->applications){(void)k;theory_release(t);}
    for(auto [k,t]:impl->facts){(void)k;theory_release(t);}
    for(auto& next:impl->bitPartners)for(auto& bit:next)for(auto& r:bit)if(r.theorem)theory_release(r.theorem);
    for(auto [k,s]:impl->specializedFirst){(void)k;theory_release(s.theorem);}
    for(auto [k,t]:impl->coverageConcat){(void)k;theory_release(t);}
    for(Theorem t:impl->predecessorConcat)if(t)theory_release(t);
    if(impl->pairRebuildIndependent)theory_release(impl->pairRebuildIndependent);
    for(auto [s,t]:impl->pairRebuildValues){(void)s;theory_release(t);}
    for(auto [k,s]:impl->specializedSound){(void)k;theory_release(s.theorem);}
    for(auto [k,s]:impl->genericSound){(void)k;theory_release(s.theorem);}
    for(auto [k,t]:impl->simple){(void)k;theory_release(t);}
    for(Theorem t:impl->modelLaws)theory_release(t);
    delete impl;
}
Symbol SufficientFlips::moves(const std::vector<std::array<unsigned,2>>& a){need(!a.empty(),"nonempty sufficient move family");Symbol result=impl->move_tree(a,0,a.size());impl->moveRoots.push_back(result);return result;}
void SufficientFlips::begin(FourColorScanProofs* scans){
    impl->scanProofs=scans;
    // These equations are proved once after recording begins, never admitted
    // into the prefix. Their application shapes and hot-path code are unchanged.
    uint64_t constructorStart=record_proof_input_steps();
    const std::pair<Schema*,unsigned> groups[]={{impl->validMaskLaw,3},{impl->normLaw,3},
        {impl->headLaw,2},{impl->tailLaw,2},{impl->appendLaw,2},{impl->portsLaw,2}};
    for(auto group:groups)
        for(unsigned i=0;i<group.second;++i){auto& r=group.first[i];
            need(r.proved>=0,"proved mask constructor interface");
            r.theorem=four_color_mask_native(impl->state,r.proved,r.target);
        }
    for(auto* r:{&impl->factorLaw[0],&impl->factorLaw[1],&impl->partnerLaw[0],&impl->partnerLaw[1],&impl->partnerLaw[2],&impl->sumLaw[0],&impl->sumLaw[1],&impl->sumLaw[2],&impl->coverLaw,&impl->coverReflection})
        r->theorem=four_color_coverage_native(impl->state,r->proved,r->target);
    for(unsigned d=0;d<3;++d)for(unsigned p=0;p<6;++p)for(unsigned bit=0;bit<3;++bit){
        auto& r=impl->buildLaw[d][p][bit];
        r.theorem=four_color_mask_program_native(impl->state,d+1,impl->palettes[p],r.proved,r.target);
    }
    if(impl->interfaces)for(unsigned d=0;d<3;++d)for(unsigned row=0;row<8;++row){
        auto& r=impl->predLaw[d][row];
        r.theorem=four_color_predecessors_native(impl->state,d+1,impl->goodView,
            r.proved,row<2?0:impl->palettes[row-2],r.proofTarget);
        impl->globalPred[d][row].theorem=r.theorem;
    }
    if(impl->interfaces)for(unsigned d=0;d<3;++d){
        auto& r=impl->sound[d];
        r.theorem=four_color_sufficient_native(impl->state,d+1,impl->goodView,r.proofTarget);
        impl->globalSound[d].theorem=r.theorem;
    }
    for(unsigned d=0;d<3;++d)for(unsigned x=0;x<4;++x)for(unsigned form=0;form<4;++form){
        auto& r=impl->countLaw[d][x][form];
        r.theorem=form<2?four_color_count_zero_native(impl->state,d+1,x,form,r.target)
                        :four_color_count_positive_native(impl->state,d+1,x,form,r.target);
    }
    impl->constructorPreparation=record_proof_input_steps()-constructorStart;
    for(Symbol n:impl->moveRoots)impl->closed(n);
    for(Symbol op:{boolean.And,boolean.Or})for(unsigned side=0;side<2;++side)for(Symbol fixed:{boolean.False,boolean.True}){
        if(op==boolean.Or&&fixed==boolean.True)continue;
        ScratchMark mark=theory_scratch_mark();Theorem t=impl->eval(op,side?Symbol(X):fixed,side?fixed:Symbol(X));
        impl->simple[{op,side,fixed}]=retain(t);theory_scratch_reset(mark);
    }
    theory_unary(impl->empty,four_color_scan_unary_law(scans,impl->empty));
    for(unsigned c=0;c<3;++c){Symbol sel=four_color_scan_selector(impl->scans,c);theory_unary(sel,four_color_scan_unary_law(scans,sel));}
    fol_prove_unary(impl->tail);
    for(Symbol s:impl->vocabulary)proof_recipes_add_constructor(s);
    for(Symbol s:impl->vocabulary)impl->atoms.insert(s);
    for(Symbol s:{boolean.And,boolean.Or,boolean.Not,boolean.Impl,boolean.Pair,boolean.P0,boolean.P1,impl->norm,impl->cons,impl->append,impl->tail,impl->empty,impl->run,impl->good})impl->atoms.insert(s);
    for(Symbol s:{impl->cons,impl->append,impl->tail,impl->empty,impl->run,impl->good})proof_recipes_add_constructor(s);
    for(size_t i=0;i<four_color_count_size(impl->scans);++i){Symbol s=four_color_count_view(impl->scans,i).symbol;proof_recipes_add_constructor(s);impl->atoms.insert(s);}
    for(unsigned c=0;c<4;++c){Symbol s=four_color_scan_selector(impl->scans,c);proof_recipes_add_constructor(s);impl->atoms.insert(s);}
    if(impl->interfaces){
        impl->atoms.insert(impl->goodView);proof_recipes_add_constructor(impl->goodView);
        for(unsigned d=0;d<3;++d)for(Symbol s:{impl->genericPred[d]}){impl->atoms.insert(s);proof_recipes_add_constructor(s);}
        if(shared_interfaces.enabled)return;
        impl->freeze=true;
        auto specialize=[&](Schema& r){if(!r.contextual)return;ScratchMark mark=theory_scratch_mark();
            std::vector<Symbol> args={impl->model};args.insert(args.end(),r.vars.begin(),r.vars.end());
            Schema gen=r;gen.vars.resize(args.size());Theorem result=impl->instance(gen,args);
            if(r.target.f!=get_thm(result)->f){Theorem d=theory_node(r.target.f).definition;if(!d){fprintf(stderr,"schema %s target %llu=%llu(%llu,%llu) model %llu\n",r.label,(unsigned long long)r.target.out,(unsigned long long)r.target.f,(unsigned long long)r.target.x,(unsigned long long)r.target.y,(unsigned long long)impl->model);theory_diagnose_theorem("specialized global",result);}
                need(d,"closed predecessor definition");ThmBody h=*get_thm(d);
                result=sub2(d,proof_template_substitute(h.x,r.target.x,r.target.y),proof_app(h.y,r.target.x,r.target.y),result);}
            ThmBody h=*get_thm(result);
            if(h.f==r.target.f&&(h.x!=r.target.x||h.y!=r.target.y)){
                Theorem x=fol_equal(h.x,r.target.x),y=fol_equal(h.y,r.target.y);
                result=proof_rewrite_arguments(result,x,y);h=*get_thm(result);
            }
            if(h.out!=r.target.out||h.f!=r.target.f||h.x!=r.target.x||h.y!=r.target.y){fprintf(stderr,"schema %s expected %llu=%llu(%llu,%llu)\n",r.label,(unsigned long long)r.target.out,(unsigned long long)r.target.f,(unsigned long long)r.target.x,(unsigned long long)r.target.y);theory_diagnose_theorem("actual",result);theory_diagnose_terms("specialized output argument",r.target.x,h.x);}
            need(h.out==r.target.out&&h.f==r.target.f&&h.x==r.target.x&&h.y==r.target.y,"global schema exact specialization");
            r.theorem=retain(result);impl->modelLaws.push_back(r.theorem);r.contextual=0;theory_scratch_reset(mark);
        };
        for(unsigned d=0;d<3;++d){for(auto& r:impl->predLaw[d])specialize(r);specialize(impl->sound[d]);}
        impl->freeze=false;
    }
}
Theorem SufficientFlips::prove(unsigned direction,unsigned length,unsigned pairs,Symbol moves,Symbol expected,CoverProofs& proofs){
    need(direction>=1&&direction<=3&&pairs>=1&&pairs<=7,"sufficient-flips parameters");
    auto& p=*impl;auto key=std::array<uint64_t,4>{direction,length,pairs,moves};auto old=p.facts.find(key);
    if(old!=p.facts.end()){
        ThmBody h=*get_thm(old->second);
        need(h.out==expected&&h.f==boolean.And&&h.x==p.good&&h.y==expected,"cached sufficient-flips endpoints");
        return old->second;
    }
    RuleSharing sharing;
    uint64_t before=record_proof_input_steps();ScratchMark mark=theory_scratch_mark();Symbol ports=p.num(2*pairs);
    // First prove the actual (possibly balanced/reordered) mask union. The
    // ordinary Boolean cover prover still rejects an incomplete cover.
    Symbol cov=p.t(p.cover,ports,p.pair(moves,X));
    if(!p.memo.count(cov))if(Theorem t=shared_interfaces.find(cov))p.save(cov,t);
    auto known=p.memo.find(cov);
    if(known==p.memo.end()||known->second.value!=boolean.True){
        uint64_t phase=record_proof_input_steps();
        uint64_t nested=proofs.library_calls+proofs.normalize_calls+proofs.closure_calls;
        p.activeProofs=&proofs;p.activePairs=pairs;
        Reduced sum=p.reduce(p.t(p.sum,ports,p.pair(moves,X)));
        Symbol fullSource=p.u(p.factor,p.t(p.ports,ports,p.pair(p.zero(),X)));
        Reduced full=p.reduce(fullSource);
        Symbol canonicalFull=proofs.defs.space(pairs).trees[proofs.defs.space(pairs).all].symbol;
        if(full.value!=canonicalFull){
            ThmBody h=*get_thm(theory_node(fullSource).definition);
            Theorem normalized=proofs.canonical_application(pairs,p.applications.at({h.f,h.x,h.y}));
            if(full.proof)theory_release(full.proof);
            p.memo.erase(fullSource);full=p.save(fullSource,proof_equation_symm(normalized));
        }
        // Canonical forms are obtained by checked Boolean equalities, not by
        // trusting the host support computation. Reject incomplete covers.
        need(sum.value==full.value,"incomplete matching cover");
        nested=proofs.library_calls+proofs.normalize_calls+proofs.closure_calls-nested;
        polynomial_steps+=record_proof_input_steps()-phase-nested;cover_steps+=nested;
        phase=record_proof_input_steps();
        // Consume the two compiled applications without reinterpreting their
        // bodies. Imp(F,F) is true; the primitive soundness step can now use
        // this pointwise theorem at every matching assignment.
        Symbol a=ports;
        ThmBody h=*get_thm(p.coverLaw.theorem);
        Symbol packed=p.pack({a,moves});ApplicationFrame local;
        Theorem lhs=p.apply(h.x,packed,X,local),rhs=p.apply(h.y,packed,X,local);
        Theorem value=p.apply(h.out,packed,X,local);
        Theorem result=sub1(p.coverLaw.theorem,lhs,rhs,value);
        need(out(result)==boolean.True,"pointwise coverage is true");
        p.save(cov,proof_equation_symm(result));
        coverage_steps+=record_proof_input_steps()-phase;
    }
    Symbol semantic=p.t(p.semanticCover,ports,moves);
    if(!p.memo.count(semantic))if(Theorem t=shared_interfaces.find(semantic))p.save(semantic,t);
    if(!p.memo.count(semantic)){
        uint64_t phase=record_proof_input_steps();
        Theorem pointwise=proof_symm(p.memo.at(cov).proof);
        Theorem body=proof_equation(proof_instantiate(pointwise,context.Bvar0,context.Bvar0));
        if(!proofs.all_true)proofs.all_true=retain(logic_close(fol_all_intro(
            unary(quantifiers.All,boolean.True),logic_assume(boolean.True))));
        Theorem universal=proof_trans(proof_equation(proofs.all_true),
            proof_diagonal_congruence(quantifiers.All,body));
        Symbol closed=p.t(p.closedCover,ports,moves);
        FolFold fold;fol_fold_begin(&fold,p.cover);
        Theorem conversion=fol_equal(get_thm(universal)->f,closed);
        universal=proof_trans(universal,conversion);
        fol_fold_end(&fold);
        proof_recipes_add_constructor(p.closedCover);
        proof_recipes_add_constructor(p.semanticCover);
        Theorem reflection=proof_application_instantiate_facts(p.coverReflection.theorem,ports,moves,0,nullptr);
        Theorem result=logic_close(logic_apply(logic_from_truth(boolean.True,proof_equation(reflection)),
            logic_from_truth(boolean.True,universal)));
        p.save(semantic,proof_symm(proof_equation(result)));
        coverage_steps+=record_proof_input_steps()-phase;
    }
    uint64_t phase=record_proof_input_steps();
    Theorem rule;
    if(shared_interfaces.enabled){
        Theorem count=p.count_compile(direction-1,0,length,2*pairs);Symbol predicate=out(count);
        if(!theory_node(predicate).unary)theory_unary(predicate,four_color_scan_unary_law(p.scanProofs,predicate));
        auto old=shared_interfaces.rules.find(key);Theorem generic;
        if(old==shared_interfaces.rules.end()){
            p.openModel=true;
            if(p.directSound){
                const Schema& law=p.generic_sound_for(direction-1,length,2*pairs);
                generic=p.instance(law,{p.pair(Y,X),moves});
            }else generic=p.instance(p.globalSound[direction-1],{Y,X,p.num(length),ports,moves,X});
            p.openModel=false;
            generic=retain(generic);shared_interfaces.rules.emplace(key,generic);++shared_interfaces.rule_builds;
        }else {generic=old->second;++shared_interfaces.rule_hits;}
        // The stored rule has arbitrary model Y and trace X. Only this final
        // application compiles Good(model,trace) into the graph's folded view.
        Schema instantiate;instantiate.theorem=generic;instantiate.vars.resize(2);instantiate.label="shared rule model specialization";
        p.freeze=true;rule=p.instance(instantiate,{X,p.model});p.freeze=false;
        ThmBody h=*get_thm(rule);
        if(h.x!=p.good){fol_prove_unary(p.good);Theorem eq=fol_equal(h.x,p.good);rule=proof_rewrite_arguments(rule,eq,proof_refl(h.y));}
    }else{
        const Schema& specialized=p.sound_for(direction-1,length,2*pairs);
        rule=p.instance(specialized,{X,moves,Y});
    }
    ThmBody h=*get_thm(rule);
    if(h.out!=expected||h.x!=p.good||h.y!=expected){theory_diagnose_theorem("compiled rule",rule);theory_diagnose_terms("compiled premise",expected,h.out);}
    need(h.out==expected&&h.f==boolean.And&&h.x==p.good&&h.y==expected,"sufficient-flips compiled endpoints");
    Theorem result=retain(rule);p.facts[key]=result;
    rule_steps+=record_proof_input_steps()-phase;
    calls+=record_proof_input_steps()-before;theory_scratch_reset(mark);return result;
}
std::string SufficientFlips::report() const {
    std::ostringstream s;s<<"{\"polynomial_steps\":"<<polynomial_steps<<",\"cover_steps\":"<<cover_steps
      <<",\"coverage_steps\":"<<coverage_steps<<",\"rule_steps\":"<<rule_steps
      <<",\"instances\":"<<impl->facts.size()<<",\"memo_entries\":"<<impl->memo.size()
      <<",\"count_instances\":"<<impl->countProof.size()
      <<",\"direct_coverage_preparation\":"<<impl->concatPreparation
      <<",\"direct_coverage_calls\":"<<impl->concatCalls
      <<",\"direct_coverage_instances\":"<<impl->concatInstances
      <<",\"direct_predecessor_preparation\":"<<impl->predConcatPreparation
      <<",\"direct_predecessor_calls\":"<<impl->predConcatCalls
      <<",\"direct_predecessor_instances\":"<<impl->predConcatInstances
      <<",\"direct_sound_preparation\":"<<impl->genericSoundPreparation
      <<",\"constructor_preparation\":"<<impl->constructorPreparation
      <<",\"rule_sharing_limit\":"<<ruleSharingLimit
      <<",\"model_application_cache_limit\":"<<impl->modelApplicationLimit
      <<",\"model_application_cache_entries\":"<<impl->modelApplications.size()
      <<",\"model_application_cache_hits\":"<<impl->modelApplicationHits
      <<",\"model_application_cache_misses\":"<<impl->modelApplicationMisses
      <<",\"model_constant\":"<<(impl->model&&theory_node(impl->model).constant?"true":"false")
      <<",\"model_goodness_calls\":"<<impl->modelGoodCalls
      <<",\"model_goodness_preparation_calls\":"<<impl->modelGoodPreparationCalls
      <<",\"model_goodness_application_calls\":"<<impl->modelGoodCalls-impl->modelGoodPreparationCalls
      <<",\"model_predecessor_calls\":"<<impl->modelPredCalls
      <<",\"model_plain_calls\":"<<impl->modelPlainCalls<<",\"template_costs\":{";
    bool first=true;for(auto [label,c]:impl->cost){if(!first)s<<",";first=false;s<<"\""<<label<<"\":["<<c[0]<<","<<c[1]<<"]";}s<<"},\"native_cache\":{\"capacity\":"<<shared_interfaces.native.size()<<",\"entries\":"<<shared_interfaces.native_entries<<",\"shadow\":"<<(shared_interfaces.native_shadow?"true":"false")<<",\"cross_hits_total\":"<<shared_interfaces.native_cross_hits<<",\"evictions_total\":"<<shared_interfaces.native_evictions<<",\"operations\":{";
    const char* labels[]={"","coverage","matching","code","flip program","generic predecessors"};
    for(unsigned i=1;i<Impl::NativeKinds;++i){auto c=impl->nativeCost[i];if(i>1)s<<",";s<<"\""<<labels[i]<<"\":{\"builds\":"<<c.calls<<",\"own_calls\":"<<c.own<<",\"hits\":"<<c.hits<<",\"repeated\":"<<c.repeated<<",\"reference_own_calls\":"<<c.reference_own<<"}";}
    s<<"}}}";return s.str();
}

}
