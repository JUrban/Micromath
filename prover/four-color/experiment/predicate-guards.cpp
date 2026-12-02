#include "predicate-guards.h"
#include <map>
#include <set>
#include <algorithm>
#include <cstdlib>
extern "C" {
#include "definitions/four-color/scalar-count.h"
#include "definitions/four-color/semantic-bound.h"
#include "definitions/four-color/structure.h"
#include "definitions/lists.h"
#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/lemma-store.h"
#include "prover/logic/ite.h"
}
namespace {
Symbol A(Symbol f,Symbol x,Symbol y){return term(f,x,y);}
Symbol P(Symbol x,Symbol y){return A(boolean.Pair,x,y);}
Symbol H(Symbol x){return unary(boolean.P0,x);}
Symbol T(Symbol x){return unary(boolean.P1,x);}
Symbol B(Symbol x,Symbol y){return A(boolean.And,x,y);}
Symbol N(Symbol x){return unary(boolean.Not,x);}
Symbol O(Symbol x,Symbol y){return A(boolean.Or,x,y);}
Symbol R(Symbol x){return unary(conditional.RoundBool,x);}
struct Symbols {
 Symbol allows,fit,upper,meet,sub,len,lt,listed,apart,empty,cover;
 explicit Symbols(DefinitionState*s):allows(require_local_state_allows(s)),fit(four_color_parts_require(s,PT_FIT)),
 upper(require_pattern_count_upper(s)),meet(four_color_local_bound_require(s,LB_MEET)),sub(four_color_local_bound_require(s,LB_SUB)),
 len(require_list_length(s)),lt(four_color_structure_require(s,SC_LT)),listed(require_local_pattern_listed(s)),
 apart(require_local_pattern_apart(s)),empty(require_local_state_empty_at(s)),cover(require_local_box_cover(s)){}
 Symbol fits(Symbol box,Symbol obs)const{return A(fit,box,obs);}
 Symbol width(Symbol box,Symbol obs)const{return A(equality_axioms.Eq,unary(len,obs),unary(len,box));}
 Symbol zero(Symbol box,Symbol obs)const{return A(upper,R(fits(box,obs)),boolean.False);}
};
}
std::vector<GroundEquation> predicate_guard_equations(DefinitionState*s){
 Symbols z(s);std::vector<GroundEquation>out;
 auto law=[&](const char*n,Symbol a,Symbol b){out.push_back({n,a,b});};
 auto implies=[&](const char*n,Symbol a,Symbol b){law(n,a,B(a,b));};
 auto when=[&](const char*n,Symbol a,Symbol b,Symbol condition){law(n,a,A(conditional.Ite,condition,P(b,a)));};
 Symbol g=A(z.allows,X,Y);
 implies("predicate-root-positive",g,z.fits(H(X),Y));
 implies("predicate-root-width",g,z.width(H(X),Y));
 Symbol state=H(X),target=H(T(X)),index=T(T(X)),gt=A(z.allows,state,Y);
 implies("predicate-root-negative",B(gt,A(z.listed,state,P(target,index))),N(z.fits(target,Y)));
 implies("predicate-negative-zero",N(z.fits(X,Y)),z.zero(X,Y));
 Symbol box=H(X),other=H(T(X)),third=T(T(X));
 implies("predicate-apart-zero",B(z.fits(box,Y),A(z.apart,P(box,other),third)),z.zero(other,Y));
 // Only this direction is needed. Meet truncates to the left box, so it is
 // valid even if the right box is longer. Never assert the converse here.
 Symbol pair=T(X),parent=H(X);
 implies("predicate-meet-positive",B(B(parent,z.fits(H(pair),Y)),z.fits(T(pair),Y)),z.fits(A(z.meet,H(pair),T(pair)),Y));
 // localSubset reads absent source coordinates as the universal interval.
 // Thus it already checks all constraints of the excluded box, even when
 // that box is longer. An additional width inequality is unnecessary.
 Symbol condition=A(z.sub,A(z.meet,box,other),third);
 implies("predicate-exclusion-zero",B(B(z.fits(box,Y),N(z.fits(third,Y))),condition),z.zero(other,Y));
 Symbol v=H(X),e=T(X),both=B(z.fits(v,Y),N(z.fits(e,Y)));
 when("predicate-subset-impossible",both,boolean.False,A(z.sub,v,e));
 if(std::getenv("UM4CT_SIGNED_COUNTS")){
  Symbol fit=z.fits(v,Y),missing=A(z.upper,R(N(z.fits(e,Y))),boolean.False);
  implies("predicate-source-missing-zero",B(fit,A(z.sub,v,e)),missing);
 }
 when("predicate-empty-impossible",z.fits(H(X),Y),boolean.False,A(z.empty,P(H(X),boolean.False),T(X)));
 Symbol sides=T(X),premise=B(z.width(H(X),Y),z.fits(H(X),Y));
 implies("predicate-coordinate-cover",B(premise,A(z.cover,H(X),sides)),O(z.fits(H(sides),Y),z.fits(T(sides),Y)));
 return out;
}
struct PredicateGuards::Impl {
 StructureProof*p;Symbols z;Symbol root,obs;
 std::function<int(Symbol,Symbol)> separating;
 PredicateSupport support;
 struct Edge{Symbol parent,box,literal;bool negative;};
 std::map<Symbol,Symbol>guards;
 std::map<Symbol,Edge>edges;
 std::map<std::pair<Symbol,Symbol>,Theorem>refs,positives,negatives;
 std::map<Symbol,Theorem>box_facts;
 std::set<Symbol>root_exclusions;
 std::vector<Theorem>owned;
 Theorem lift,trans,extend,meet_positive,join,project[2],partition,distribute;
 enum class Law {Lift,ReverseAssociate,Exchange,Associate,Left,Right,Partition,Distribute};
 static Theorem associate(Symbol a,Symbol b,Symbol c){return proof_equation(proof_instantiate3(boolean.associative,a,b,c));}
 static Theorem commute(Symbol a,Symbol b){return proof_equation(proof_instantiate(boolean.commutative,a,b));}
 static Theorem derive(Law law){
  if(law==Law::Lift)return proof_equation(boolean.identity);
  if(law==Law::Associate)return proof_equation(boolean.associative);
  if(law==Law::ReverseAssociate)return proof_equation_symm(boolean.associative);
  if(law==Law::Distribute)return proof_equation(boolean.distributive);
  if(law==Law::Exchange){Symbol a=H(X),b=T(X);
   Theorem t=associate(a,Y,b);
   t=proof_trans(t,proof_congruence(boolean.And,proof_refl(a),commute(Y,b)));
   return proof_trans(t,proof_symm(associate(a,b,Y)));
  }
  if(law==Law::Right){
   Theorem t=associate(X,Y,Y);
   t=proof_trans(t,proof_congruence(boolean.And,proof_refl(X),bool_and_idempotent(Y)));
   return proof_symm(t);
  }
  if(law==Law::Left){
   Theorem t=associate(X,Y,X);
   t=proof_trans(t,proof_congruence(boolean.And,proof_refl(X),commute(Y,X)));
   t=proof_trans(t,proof_symm(associate(X,X,Y)));
   t=proof_trans(t,proof_congruence(boolean.And,bool_and_idempotent(X),proof_refl(Y)));
   return proof_symm(t);
  }
  Theorem t=proof_equation(boolean.identity);
  t=proof_trans(t,proof_congruence(boolean.And,proof_refl(X),proof_symm(bool_or_complement(Y))));
  return proof_trans(t,proof_equation(proof_instantiate3(boolean.distributive,X,Y,N(Y))));
 }
 Theorem own(Theorem t){t=theory_retain(t);owned.push_back(t);return t;}
 Symbol guard(Symbol st)const{auto i=guards.find(st);theory_require(i!=guards.end(),"missing Boolean branch guard");return i->second;}
 Symbol box(Symbol st)const{return ground_check_pair_item(p,st,false);}
 Symbol ex(Symbol st)const{return ground_check_pair_item(p,st,true);}
 Theorem bool_schema(const char*key,Symbol a,Symbol b,Law recipe){
  auto build=+[](void*data){return derive(*static_cast<Law*>(data));};
  Theorem t=lemma_store_active()?lemma_require(key,{a,b,X,Y},build,&recipe):build(&recipe);
  ThmBody h=*get_thm(t);theory_require(h.out==a&&h.f==b&&h.x==X&&h.y==Y,"predicate Boolean schema endpoint");
  return own(t);
 }
 Theorem native(Theorem eq,Symbol g,Symbol property){
  Theorem t=proof_as_application(eq,boolean.And,g,property);ThmBody h=*get_thm(t);
  theory_require(h.out==g,"predicate absorption endpoint");return t;
 }
 Theorem apply(const char*name,Symbol x,Symbol y,const std::vector<Theorem>&facts={}){
  return proof_template_instantiate_facts(ground_check_symbolic_law(p,name),x,y,facts.size(),facts.data());
 }
 Theorem lift_true(Symbol g){return proof_as_application(proof_template_instantiate(lift,g,Y),boolean.And,g,boolean.True);}
 Theorem transport(Theorem ab,Theorem bc){
  ThmBody a=*get_thm(ab),b=*get_thm(bc);
  theory_require(a.f==boolean.And&&a.out==a.x&&b.f==boolean.And&&b.out==b.x&&a.y==b.out,"predicate transport inputs");
  Theorem facts[]={ab,bc};return proof_application_instantiate_facts(trans,P(a.out,b.out),b.y,2,facts);
 }
 Theorem combine(Theorem a,Theorem b){
  ThmBody x=*get_thm(a),y=*get_thm(b);theory_require(x.out==y.out,"predicate join guard");
  Theorem facts[]={a,b};Theorem t=proof_template_instantiate_facts(join,P(x.out,x.y),y.y,2,facts);
  return native(t,x.out,B(x.y,y.y));
 }
 Theorem truth(Symbol f,Symbol a,Symbol b){Theorem t=ground_check_apply(p,f,a,b);theory_require(get_thm(t)->out==boolean.True,"predicate geometry witness");return t;}
 Impl(StructureProof*p,Symbol root,Symbol obs,const std::function<int(Symbol,Symbol)>&separating,const PredicateSupport&support):p(p),z(ground_check_definitions(p)),root(root),obs(obs),separating(separating),support(support){
  uint64_t start=record_proof_input_steps();guards[root]=A(z.allows,root,obs);
  auto exclusions=ground_check_list(p,ex(root));root_exclusions.insert(exclusions.begin(),exclusions.end());
  lift=bool_schema("lemma.fourcolor.guard.lift.v1",X,B(X,boolean.True),Law::Lift);
  Symbol a=H(X),b=T(X);
  Theorem assoc=bool_schema("lemma.fourcolor.guard.refine.v1",B(a,B(b,Y)),B(B(a,b),Y),Law::ReverseAssociate);
  trans=own(proof_as_application(assoc,boolean.And,B(a,b),Y));
  Theorem exchange=bool_schema("lemma.fourcolor.predicate.extend.v1",B(B(a,Y),b),B(B(a,b),Y),Law::Exchange);
  extend=own(proof_as_application(exchange,boolean.And,B(a,b),Y));
  join=bool_schema("lemma.fourcolor.predicate.join.v1",B(B(a,b),Y),B(a,B(b,Y)),Law::Associate);
  project[0]=bool_schema("lemma.fourcolor.predicate.left.v1",B(X,Y),B(B(X,Y),X),Law::Left);
  project[1]=bool_schema("lemma.fourcolor.predicate.right.v1",B(X,Y),B(B(X,Y),Y),Law::Right);
  partition=bool_schema("lemma.fourcolor.predicate.partition.v1",X,O(B(X,Y),B(X,N(Y))),Law::Partition);
  distribute=bool_schema("lemma.fourcolor.predicate.distribute.v1",B(a,O(b,Y)),O(B(a,b),B(a,Y)),Law::Distribute);
  Theorem meeting=ground_check_symbolic_law(p,"predicate-meet-positive");ThmBody h=*get_thm(meeting),rhs=*get_thm(theory_node(h.f).definition);
  theory_require(rhs.f==boolean.And,"predicate meet implication shape");
  meet_positive=own(proof_as_application(meeting,boolean.And,rhs.x,rhs.y));
  ground_check_note_cost(p,"predicate-preparation",record_proof_input_steps()-start);
 }
 ~Impl(){for(Theorem t:owned)theory_release(t);}
 void child(Symbol st,Symbol parent,Symbol b,bool negative){
  Symbol literal=negative?N(z.fits(b,obs)):z.fits(b,obs),g=B(guard(parent),literal);
  auto old=guards.find(st);theory_require(old==guards.end()||old->second==g,"distinct Boolean paths need explicit merged-state transport");
  guards[st]=g;edges.emplace(st,Edge{parent,b,literal,negative});
 }
 Theorem refinement(Symbol st,Symbol ancestor){
  if(st==ancestor)return proof_as_application(proof_symm(bool_and_idempotent(guard(st))),boolean.And,guard(st),guard(st));
  auto key=std::make_pair(st,ancestor);auto old=refs.find(key);if(old!=refs.end())return old->second;
  auto e=edges.at(st);Theorem direct;
  auto dk=std::make_pair(st,e.parent);auto di=refs.find(dk);
  if(di==refs.end())direct=refs[dk]=own(native(proof_template_instantiate(project[0],guard(e.parent),e.literal),guard(st),guard(e.parent)));
  else direct=di->second;
  return ancestor==e.parent?direct:refs[key]=own(transport(direct,refinement(e.parent,ancestor)));
 }
 Theorem literal(Symbol st){auto e=edges.at(st);return native(proof_template_instantiate(project[1],guard(e.parent),e.literal),guard(st),e.literal);}
 Theorem inherit(Symbol st,Theorem fact){
  auto e=edges.at(st);ThmBody h=*get_thm(fact);
  theory_require(h.f==boolean.And&&h.out==h.x&&h.out==guard(e.parent),"Boolean extension premise");
  Theorem facts[]={fact,theory_node(guard(st)).definition};
  Theorem t=proof_application_instantiate_facts(extend,P(h.out,e.literal),h.y,2,facts);ThmBody r=*get_thm(t);
  theory_require(r.out==guard(st)&&r.f==boolean.And&&r.x==r.out&&r.y==h.y,"Boolean extension endpoint");return t;
 }
 Theorem positive(Symbol st,Symbol wanted){
  auto key=std::make_pair(st,wanted);auto old=positives.find(key);if(old!=positives.end())return old->second;
  Theorem t;
  if(st==root){theory_require(wanted==box(root),"missing root positive predicate");t=native(apply("predicate-root-positive",root,obs),guard(root),z.fits(wanted,obs));}
  else{auto e=edges.at(st);if(!e.negative&&e.box==wanted)t=literal(st);
   else if(std::getenv("UM4CT_ROOT_FACTS")&&wanted==box(root))t=transport(refinement(st,root),positive(root,wanted));
   else t=inherit(st,positive(e.parent,wanted));}
  return positives[key]=own(t);
 }
 Theorem negative(Symbol st,Symbol wanted){
  auto key=std::make_pair(st,wanted);auto old=negatives.find(key);if(old!=negatives.end())return old->second;
  Theorem t;
  if(st==root){auto es=ground_check_list(p,ex(root));size_t j=0;while(j<es.size()&&es[j]!=wanted)++j;
   theory_require(j<es.size(),"missing root exclusion predicate");Symbol index=ground_check_number(p,j);
   uint64_t begin=record_proof_input_steps();
   Theorem w=truth(z.listed,root,P(wanted,index));
   ground_check_note_cost(p,"predicate-negative-root-witness",record_proof_input_steps()-begin);begin=record_proof_input_steps();
   t=native(apply("predicate-root-negative",P(root,P(wanted,index)),obs,{w,lift_true(guard(root))}),guard(root),N(z.fits(wanted,obs)));
   ground_check_note_cost(p,"predicate-negative-root-close",record_proof_input_steps()-begin);
  }else{auto e=edges.at(st);if(e.negative&&e.box==wanted)t=literal(st);
   else if(std::getenv("UM4CT_ROOT_FACTS")&&root_exclusions.count(wanted))t=transport(refinement(st,root),negative(root,wanted));
   else {Theorem previous=negative(e.parent,wanted);uint64_t begin=record_proof_input_steps();t=inherit(st,previous);
    ground_check_note_cost(p,"predicate-negative-inherit",record_proof_input_steps()-begin);}}
  return negatives[key]=own(t);
 }
 Theorem positive_box(Symbol st){
  auto old=box_facts.find(st);if(old!=box_facts.end())return old->second;
  Theorem t;
  if(st==root)t=positive(st,box(st));
  else{auto e=edges.at(st);
   if(!e.negative&&e.box==box(st))t=positive(st,e.box); // coordinate child
   else if(e.negative)t=inherit(st,positive_box(e.parent));
   else{
    Theorem previous=positive_box(e.parent);
    Theorem facts[]={previous,theory_node(guard(st)).definition};
    t=proof_application_instantiate_facts(meet_positive,P(guard(e.parent),P(box(e.parent),e.box)),obs,2,facts);
    ThmBody h=*get_thm(t);theory_require(h.out==guard(st)&&h.f==boolean.And&&h.x==h.out&&h.y==z.fits(box(st),obs),"positive intersection endpoint");
   }
  }
  return box_facts[st]=own(t);
 }
 Theorem split(Symbol st,Symbol target,Symbol yes,Symbol no){
  uint64_t start=record_proof_input_steps();child(yes,st,target,false);child(no,st,target,true);
  Theorem eq=proof_template_instantiate(partition,guard(st),z.fits(target,obs));
  Theorem t=proof_as_application(eq,boolean.Or,guard(yes),guard(no));
  ground_check_note_cost(p,"predicate-target-split",record_proof_input_steps()-start);return t;
 }
 std::pair<Symbol,Theorem> supported_box(Symbol st,Symbol target,Symbol excluded){
  if(std::getenv("UM4CT_FULL_PREDICATE_SUPPORT"))return {box(st),positive_box(st)};
  std::vector<Symbol> candidates;
  for(Symbol s=st;s!=root;){auto e=edges.at(s);if(!e.negative)candidates.push_back(e.box);s=e.parent;}
  candidates.push_back(box(root));std::reverse(candidates.begin(),candidates.end());
  auto chosen=support(candidates,target,excluded);
  theory_require(!chosen.empty(),"empty positive support");
  for(Symbol s:chosen)theory_require(std::find(candidates.begin(),candidates.end(),s)!=candidates.end(),"foreign positive support");
  for(size_t i=0;i<candidates.size();++i)ground_check_note_cost(p,"predicate-support-input",0);
  for(size_t i=0;i<chosen.size();++i)ground_check_note_cost(p,"predicate-support-used",0);
  Symbol v=chosen.front();Theorem t=positive(st,v);
  for(size_t i=1;i<chosen.size();++i){
   Theorem next=positive(st,chosen[i]);Theorem facts[]={t,next};
   t=proof_application_instantiate_facts(meet_positive,P(guard(st),P(v,chosen[i])),obs,2,facts);
   v=A(z.meet,v,chosen[i]);
   ThmBody h=*get_thm(t);theory_require(h.out==guard(st)&&h.f==boolean.And&&h.x==h.out&&h.y==z.fits(v,obs),"positive support endpoint");
  }
  return {v,t};
 }
 Theorem coordinate(Symbol st,Symbol yes,Symbol no,Theorem cover){
  uint64_t start=record_proof_input_steps();Symbol a=box(yes),b=box(no),v=box(st),g=guard(st);
  child(yes,st,a,false);child(no,st,b,false);
  Theorem length=ground_check_apply(p,z.len,box(root),box(root));
  Theorem other=ground_check_apply(p,z.len,v,v);theory_require(get_thm(length)->out==get_thm(other)->out,"coordinate branch width");
  Theorem width=native(apply("predicate-root-width",root,obs,{length}),guard(root),A(equality_axioms.Eq,unary(z.len,obs),get_thm(length)->out));
  if(st!=root)width=transport(refinement(st,root),width);
  Theorem both=combine(width,positive_box(st));Symbol prop=get_thm(both)->y,disj=O(z.fits(a,obs),z.fits(b,obs));
  Theorem law=native(apply("predicate-coordinate-cover",P(v,P(a,b)),obs,{other,cover,lift_true(prop)}),prop,disj);
  Theorem all=transport(both,law);
  Theorem eq=proof_template_instantiate_facts(distribute,P(g,z.fits(a,obs)),z.fits(b,obs),1,&all);
  Theorem t=proof_as_application(eq,boolean.Or,guard(yes),guard(no));
  ground_check_note_cost(p,"predicate-coordinate-split",record_proof_input_steps()-start);return t;
 }
 Theorem zero(Symbol st,Symbol target,unsigned kind,unsigned index){
  uint64_t start=record_proof_input_steps();Symbol result=z.zero(target,obs);Theorem t;
  if(kind==1){Theorem neg=negative(st,target);Symbol n=N(z.fits(target,obs));
   t=transport(neg,native(apply("predicate-negative-zero",target,obs),n,result));
  }else if(kind==0){
   // A boundary of an interval intersection came from an original positive
   // operand. Find that witness without proving every intervening meet.
   Symbol owner=st,source=box(root);int at=-1;
   while(owner!=root){auto e=edges.at(owner);if(!e.negative&&(at=separating(e.box,target))>=0){source=e.box;break;}owner=e.parent;}
   if(at<0)at=separating(source,target);
   if(at<0){source=box(st);at=index;}
   Theorem pos=source==box(st)?positive_box(st):positive(st,source);
   Symbol j=ground_check_number(p,at),f=z.fits(source,obs);Theorem w=truth(z.apart,P(source,target),j);
   Theorem law=native(apply("predicate-apart-zero",P(source,P(target,j)),obs,{w,lift_true(f)}),f,result);
   t=transport(pos,law);
  }else{
   auto es=ground_check_list(p,ex(st));theory_require(index<es.size(),"exclusion witness index");Symbol e=es[index];
   auto selected=supported_box(st,target,e);Symbol v=selected.first;
   Theorem both=combine(selected.second,negative(st,e));Symbol f=get_thm(both)->y;
   uint64_t stage=record_proof_input_steps();
   ground_check_note_cost(p,"predicate-exclusion-properties",stage-start);
   // The containment is an actual native fact, not the host witness check.
   Symbol m=get_thm(ground_check_apply(p,z.meet,v,target))->out;Theorem sub=truth(z.sub,m,e);
   ground_check_note_cost(p,"predicate-exclusion-subset",record_proof_input_steps()-stage);stage=record_proof_input_steps();
   Theorem law=native(apply("predicate-exclusion-zero",P(v,P(target,e)),obs,{sub,lift_true(f)}),f,result);
   t=transport(both,law);
   ground_check_note_cost(p,"predicate-exclusion-close",record_proof_input_steps()-stage);
  }
  ground_check_note_cost(p,kind==0?"predicate-zero-coordinate":kind==1?"predicate-zero-listed":"predicate-zero-intersection",record_proof_input_steps()-start);
  return t;
 }
 Theorem source_zero(Symbol st,Symbol source){
  uint64_t start=record_proof_input_steps();
  Symbol v=box(st),fit=z.fits(v,obs),missing=A(z.upper,R(N(z.fits(source,obs))),boolean.False);
  Theorem positive=positive_box(st),subset=truth(z.sub,v,source);
  Theorem law=native(apply("predicate-source-missing-zero",P(v,source),obs,{subset,lift_true(fit)}),fit,missing);
  Theorem result=transport(positive,law);
  ground_check_note_cost(p,st==root?"predicate-source-zero-root":"predicate-source-zero-branch",0);
  ground_check_note_cost(p,"predicate-source-missing-zero",record_proof_input_steps()-start);return result;
 }
 Theorem impossible(Symbol st,bool excluded,unsigned index){
  Symbol v=box(st),g=guard(st);Theorem positive=positive_box(st),zero;
  if(!excluded){Symbol j=ground_check_number(p,index);Theorem w=truth(z.empty,P(v,boolean.False),j);
   Symbol f=z.fits(v,obs);Theorem it=proof_as_application(proof_symm(ite_true(boolean.False,f)),conditional.Ite,boolean.True,P(boolean.False,f));
   zero=proof_symm(apply("predicate-empty-impossible",P(v,j),obs,{w,it}));
  }else{
   auto es=ground_check_list(p,ex(st));theory_require(index<es.size(),"impossible exclusion index");Symbol e=es[index];
   positive=combine(positive,negative(st,e));Symbol f=get_thm(positive)->y;
   Theorem sub=truth(z.sub,v,e);
   Theorem it=proof_as_application(proof_symm(ite_true(boolean.False,f)),conditional.Ite,boolean.True,P(boolean.False,f));
   zero=proof_symm(apply("predicate-subset-impossible",P(v,e),obs,{sub,it}));
  }
  Theorem product=proof_rewrite_arguments(positive,proof_refl(g),proof_symm(zero));
  return proof_trans(proof_symm(bool_and_false(g)),proof_equation_symm(product));
 }
};
PredicateGuards::PredicateGuards(StructureProof*p,Symbol r,Symbol o,const std::function<int(Symbol,Symbol)>&s,const PredicateSupport&support):p(new Impl(p,r,o,s,support)){}
PredicateGuards::~PredicateGuards()=default;
Symbol PredicateGuards::guard(Symbol s)const{return p->guard(s);}
Theorem PredicateGuards::split(Symbol s,Symbol t,Symbol a,Symbol b){return p->split(s,t,a,b);}
Theorem PredicateGuards::coordinate(Symbol s,Symbol a,Symbol b,Theorem c){return p->coordinate(s,a,b,c);}
Theorem PredicateGuards::refinement(Symbol s,Symbol a){return p->refinement(s,a);}
Theorem PredicateGuards::zero(Symbol s,Symbol t,unsigned k,unsigned i){return p->zero(s,t,k,i);}
Theorem PredicateGuards::source_zero(Symbol s,Symbol t){return p->source_zero(s,t);}
Theorem PredicateGuards::impossible(Symbol s,bool e,unsigned i){return p->impossible(s,e,i);}
