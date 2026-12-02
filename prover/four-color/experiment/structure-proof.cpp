/* ISOLATED structural-certificate experiment. Fixed, input-independent
 * recurrence/soundness schemas are admitted before reading any graph data.
 * Every concrete computation is kernel replay. No host validation is evidence. */
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
#ifdef __linux__
#include <sys/resource.h>
#endif
#include "definitions/four-color/extension-code.h"
#include "structure-proof.h"
#include "direct-ground.h"
#include "ground-table-rules.h"
#include "schema-fingerprint.h"
extern "C" {
#include "definitions/four-color/structure.h"
#include "definitions/four-color/reflection.h"
#include "definitions/four-color/hubcap-assembly.h"
#include "definitions/four-color/uniform-bound.h"
#include "definitions/four-color/presentation-root.h"
#include "definitions/four-color/bulk-tables.h"
#include "definitions/four-color/encoding.h"
#include "definitions/four-color/semantic-input.h"
#include "definitions/four-color/exclusion.h"
#include "definitions/four-color/color-constraints.h"
#include "definitions/four-color/decoded.h"
#include "definitions/four-color/finitary.h"
#include "definitions/lists.h"
#include "definitions/auxiliary.h"
#include "definitions/arithmetic.h"
#include "definitions/set-theory.h"
#include "prover/core/setup.h"
#include "prover/core/lemma-store.h"
#include "prover/four-color/structural-laws.h"
#include "prover/core/definition-state.h"
#include "prover/core/library.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/profile.h"
#include "prover/core/cache.h"
#include "prover/core/constants.h"
#include "prover/logic/boolean-prover.h"
#include "prover/logic/eq.h"
#include "prover/logic/fol.h"
#include "axiom-declarations.h"
#include "snapshot.h"
}
using Clock=std::chrono::steady_clock;
bool structure_color_sparse_enabled(){
 const char*setting=std::getenv("UM4CT_COLOR_SPARSE");
 return !setting||std::string(setting)!="0";
}
struct StructureProof {
 TheoremMetadata& metadata;DefinitionState*s;
 bool source_mode=false;std::map<Symbol,Symbol> source_witnesses;std::set<Symbol> proven_sources;uint64_t source_checks=0,source_reuses=0,source_calls=0,quiz_local_calls=0,source_transport_calls=0;
 StructureSourceStore local_source_facts;
 StructureSourceStore *source_store=&local_source_facts;
 uint64_t shared_readback_hits=0;
 bool sparse=false,indexed=false,propose_color_incidence=false;Symbol sparse_data=0,orbit_data=0;std::vector<Symbol> sp,oc;
 bool cardinal_euler=false;std::array<Symbol,CE_OPS> ce{};
 std::unique_ptr<DirectGround> direct;DirectGroundStats direct_stats;
 const GroundCheckFamily* family=nullptr;std::vector<Symbol> cases,targets;
 std::string prefix;Symbol data=0,core_challenge=0,encoding_data=0,encoding_challenge=0,challenge=0;
 Symbol supplied_code=0,supplied_contracts=0;
 uint64_t generated=0,boolean_preparation=0,constant_calls=0,evaluation_calls=0,encoding_calls=0,component_calls=0;
 Clock::time_point start;
 std::array<Symbol,SV_COUNT> sorted_view{};
 std::array<Symbol,NS_COUNT> sorted_summary{};
 Symbol numeric_sorted=0;
 Symbol count_same=0;
 std::array<Symbol,IV_OPS> indexed_view{};
 Symbol natural_keys=0,index_full_count=0;
 std::array<Symbol,NR_COUNT> numeric_range{};
 std::array<Symbol,OT_OPS> ordered{};
 std::array<std::array<Symbol,OS_OPS>,OK_KINDS> order_summary{};
 std::array<Symbol,BT_COUNT> bulk{};
 std::vector<Symbol>op;Symbol succ,norm,cons,len,concat,listnorm;Symbol absent=0;bool balanced,encoding;bool native_boxes=false;Symbol run_prefix=0;
 std::string encoding_file,write_encoding;
 const char *opname(unsigned i){return i<SC_OPS?four_color_structure_name(i):family?family->opname(i-SC_OPS):four_color_encoding_name(i-SC_OPS);}
 bool fold_info(unsigned i,unsigned *row,unsigned *mode){
  if(!op[i])return false;
  if(family&&i>=SC_OPS){if(!family->fold(i-SC_OPS,row,mode))return false;*row+=SC_OPS;return true;}
  if(i<SC_OPS){bool count;if(!four_color_structure_fold(i,row,&count))return false;*mode=count;return true;}
  if(!four_color_encoding_fold(i-SC_OPS,row,mode))return false;
  *row+=SC_OPS;return true;
 }
 std::map<Symbol,unsigned> operation,numbers;
 std::vector<Symbol> numerals;
 std::set<Symbol> values;
 std::map<Symbol,std::pair<Symbol,Symbol>> lists,joins;
 std::map<Symbol,Theorem> cache;
 std::set<Symbol> component_facts;
 std::map<std::pair<Symbol,Symbol>,Theorem> native_components;
 // Proposals only: the fixed orbit-count law rechecks the table theorem and
 // representative lookup. No host membership/uniqueness claim is evidence.
 std::map<Symbol,Symbol> orbit_count_witnesses;
 bool orbit_counts=false;
 bool orbit_reference=false;
 uint64_t orbit_count_queries=0,orbit_count_calls=0,orbit_prepare_calls=0,orbit_verified=0;
 std::map<std::tuple<Symbol,Symbol,Symbol>,Theorem> semantic_facts;
 std::map<std::array<Symbol,4>,Theorem> model_facts;
 std::set<Symbol> semantic_ops;
 uint64_t cache_released=0,cache_trims=0;
 size_t next_cache_report=500000;
 std::vector<Theorem> admissions;
 StructureAdmission shared_admission=nullptr;
 bool collection_boundary=false;
 bool color_queries=false;Symbol edge_query=0,contract_query=0,color_rule=0;
 bool palette_queries=false;
 Theorem encoding_truth=0,structural_truth=0,structural_conclusion=0,color_template=0;
 Symbol exclusion_operator=0,closed_conclusion=0,closed_premise=0;
 uint64_t exclusion_calls=0,exclusion_queries=0;
 std::vector<Symbol> prepared_symbols;TheoryRoots* prepared_roots=nullptr;
 std::string deferred_input;
 void pin_prepared(){
  need(!prepared_roots,"prepared structural roots installed once");
  prepared_symbols={challenge,closed_conclusion,closed_premise};
  for(const auto&law:pending_laws){prepared_symbols.push_back(law.lhs);prepared_symbols.push_back(law.rhs);}
  for(const auto&entry:source_witnesses){prepared_symbols.push_back(entry.first);prepared_symbols.push_back(entry.second);}
  for(Symbol v:cases)prepared_symbols.push_back(v);
  for(const auto&entry:numbers)prepared_symbols.push_back(entry.first);
  if(encoding_data)prepared_symbols.push_back(encoding_data);
  prepared_roots=theory_roots(prepared_symbols.data(),prepared_symbols.size());
 }
 struct PendingLaw {std::string name,key;Symbol lhs,rhs;Theorem slot;std::string premise;bool conditional;std::string model;};
 std::vector<PendingLaw> pending_laws;
 std::map<Theorem,ThmBody> law_shapes;
 uint64_t input_preparation=0,schema_preparation=0;bool laws_only=false,bulk_laws_only=false,map_laws_only=false,summary_laws_only=false,query_laws_only=false,reindex_laws_only=false;
 std::map<std::string,Theorem> laws;
 std::set<std::string> symbolic_laws;
 std::function<Theorem(Symbol,Symbol,Symbol)> query_override;
 std::ofstream inventory; bool recording=false;
 uint64_t hits=0,cells=0;std::string failure;
 unsigned lookup_benchmark=0,fold_benchmark=0;uint64_t benchmark_calls=0;
 Theorem boolean_left[2][2]{},negation[2]{};
 std::vector<uint64_t> children;std::map<Symbol,uint64_t> costs,counts;
 std::map<std::string,std::pair<uint64_t,uint64_t>> component_costs;
 void need(bool b,const char*m){if(!b)throw std::runtime_error(m);}
 bool definitions_only=false;
 Symbol app(Symbol f,Symbol x,Symbol y){return definitions_only?definition_term(s,f,x,y):term(f,x,y);}
 Symbol u(Symbol f,Symbol x){return app(f,x,x);}
 Symbol pair(Symbol x,Symbol y){return app(boolean.Pair,x,y);}
 Symbol eq(Symbol x,Symbol y){return app(equality_axioms.Eq,x,y);}
 Symbol and_(Symbol x,Symbol y){return app(boolean.And,x,y);}
 Symbol p0(Symbol x){return u(boolean.P0,x);} Symbol p1(Symbol x){return u(boolean.P1,x);}
 const char *proof_provider(const std::string& name){
  if(name=="consumer-transport"&&family&&family->require==four_color_hubcap_assembly_require&&
     family->intermediate==HA_SCORE_STAGE&&family->conclusion==HA_CONCLUSION)
   return "hubcap-score-composition";
  if(name=="checker-soundness"&&family&&family->require==four_color_hubcap_assembly_require&&
     family->check==HA_PREMISE&&family->intermediate==HA_SCORE_STAGE)
   return "hubcap-count-to-score";
  if(name=="checker-soundness"&&family&&family->require==four_color_hubcap_require&&
     family->check==HC_CHECK&&family->conclusion==HC_CONCLUSION&&!family->intermediate)
   return "hubcap-weighted-aggregation";
  if(name=="checker-soundness"&&family&&family->require==four_color_uniform_bound_require&&
     family->check==UB_CAP_PREMISE&&family->conclusion==UB_CAP_CONCLUSION&&!family->intermediate)
   return "uniform-charge-range";
  if(name=="checker-soundness"&&family&&family->require==four_color_uniform_bound_require&&
     family->check==UB_PREMISE&&family->conclusion==UB_CONCLUSION&&!family->intermediate)
   return "uniform-source-coverage";
  if(name=="checker-soundness"&&family&&family->require==four_color_presentation_root_require&&
     family->check==PR_PREMISE&&family->conclusion==PR_CONCLUSION&&!family->intermediate)
   return "presentation-degree-root";
  if(name=="checker-soundness"&&family&&family->require==four_color_reflection_require&&
     family->check==RF_CHECK&&family->conclusion==RF_CONCLUSION&&!family->intermediate)
   return "reflection-soundness";
  return name.c_str();
 }
 void admit(const std::string&name,Symbol lhs,Symbol rhs,bool must_prove=false){
  need(!recording,"late admission");Theorem t=0;
  if(reindex_laws_only&&name!="sorted-view-count"&&name!="sorted-view-inter-left"&&name!="sorted-view-inter-right")return;
  const char *reindex_parent=four_color_reindex_law_premise(name.c_str());
  bool reindex_instance=reindex_parent&&(!laws_only||reindex_laws_only||(!bulk_laws_only&&!map_laws_only&&!summary_laws_only&&!query_laws_only&&four_color_structural_law_available(reindex_parent)));
  bool index_instance=name=="numeric-sorted-count-at"&&(!laws_only||query_laws_only);
  bool bulk_instance=four_color_bulk_law_available(name.c_str())&&(!laws_only||bulk_laws_only);
  const char *map_parent=four_color_map_law_premise(name.c_str());
  bool map_instance=map_parent&&(!laws_only||map_laws_only||(!bulk_laws_only&&!summary_laws_only&&!query_laws_only&&four_color_structural_law_available(map_parent)));
  const char *summary_parent=four_color_summary_law_premise(name.c_str());
  bool summary_instance=summary_parent&&(!laws_only||summary_laws_only||(!bulk_laws_only&&!map_laws_only&&!query_laws_only&&four_color_structural_law_available(summary_parent)));
  const char *query_parent=four_color_query_law_premise(name.c_str());
  bool query_instance=query_parent&&(!laws_only||query_laws_only);
  bool model_foundation=(name.rfind("summary-leaf-",0)==0||name=="summary-model-0-valid"||name=="summary-model-1-valid"||(name=="summary-model-2-valid"&&four_color_structural_law_available("bit-order-transitive")))&&!bulk_laws_only&&!map_laws_only&&!summary_laws_only;
  bool model_instance=four_color_model_law_available(name.c_str())&&(!laws_only||query_laws_only||model_foundation);
  bool order_instance=four_color_order_law_available(name.c_str())&&(!laws_only||query_laws_only||(!bulk_laws_only&&!map_laws_only&&!summary_laws_only&&(name!="summary-order-2-strict"||four_color_structural_law_available("bit-order-transitive"))));
  const char *provider=proof_provider(name);
  bool foundation=(!query_laws_only||name=="bit-order-transitive"||name=="numeric-sorted-summary"||name=="summary-query-count-zero"||name=="summary-query-count-one"||name=="summary-query-inter-zero"||name=="summary-query-inter-right")&&four_color_structural_law_available(provider)&&(!bulk_laws_only||name=="bulk-readback"||name=="bulk-fold-leaf"||name=="bulk-fold-fork")&&(!map_laws_only||name.rfind("list-map-",0)==0)&&(!summary_laws_only||name=="summary-fold-empty"||name=="summary-fold-singleton"||name=="summary-join-associative"||name=="summary-fold-prefix"||name=="summary-fold-suffix"||name=="summary-fold-endpoints"||name=="summary-fold-concat");
  if(foundation||bulk_instance||map_instance||summary_instance||query_instance||model_instance||order_instance||reindex_instance||index_instance){
   // The evaluator may temporarily retain a pending schema as a cached
   // result. Keep our own reference until destruction, including after its
   // cache is cleared on the non-color path.
   t=theory_retain(theory_reserve(1));laws[name]=t;
   ThmBody definition=*get_thm(theory_node(lhs).definition);
   std::string operation_key;
   for(size_t i=0;i<metadata.symbol_id_count;++i)if(metadata.symbol_ids[i].value==definition.f){operation_key=metadata.symbol_ids[i].key;break;}
   need(!operation_key.empty(),"proved schema operation identifier");
   std::string key="lemma.fourcolor.structural."+operation_key+"."+name+".v1";
   // Truth-valued adapters share lhs=True and a local name across families.
   // Their checked providers identify different reusable implications.
   if(name!=provider){key+='.';key+=provider;}
   // The old admission name is shared by two different native antecedents.
   // Keep their proved adapters separate when both formats use one state.
   if(name=="structure-soundness")key+=indexed?".indexed":".dense";
   if(name=="source-quiz-checked")key+=".factors";
   std::string premise;
   if(bulk_instance)premise=name.find("leaf")!=std::string::npos?"bulk-fold-leaf":"bulk-fold-fork";
   if(map_instance)premise=map_parent;
   if(reindex_instance)premise=reindex_parent;
   if(summary_instance)premise=summary_parent;
   if(order_instance&&name=="summary-order-2-strict")premise="bit-order-transitive";
   std::string model;
   if(index_instance){premise="ordered-0-count-one";model="numeric-sorted-summary";}
   if(query_instance){premise=query_parent;model="summary-model-"+name.substr(8,1)+"-valid";}
   if(model_instance&&name.rfind("summary-model-",0)==0){
    premise="summary-order-"+name.substr(14,1)+"-strict";
    model=name[14]=='0'?"summary-leaf-natural":"summary-leaf-identity";
   }
   auto conditional_dependency=[&](const std::string& dependency){
    if(dependency.empty())return false;
    for(const auto& parent:pending_laws)if(parent.name==dependency)return parent.conditional;
    return true; // a declared assumption, rather than a pending derivation
   };
   bool conditional=conditional_dependency(premise)||conditional_dependency(model);
   pending_laws.push_back({name,key,lhs,rhs,t,premise,conditional,model});law_shapes[t]={lhs,rhs,X,Y};return;
  }
  if(must_prove)throw std::runtime_error("required structural proof provider is unavailable: "+name);
  // The checked signed profile uses ordinary providers. Optional rules
  // have no prefix slot, so a consumer requesting one needs a proof.
  if(std::getenv("UM4CT_STRICT_NATIVE"))return;
  if(laws_only&&!((reindex_laws_only&&name=="sorted-view-count")||(bulk_laws_only&&(name=="bulk-fold-leaf"||name=="bulk-fold-fork"))||(summary_laws_only&&name=="summary-fold-concat")||(query_laws_only&&(name.rfind("summary-query-",0)==0||name=="bit-order-transitive"||name=="numeric-sorted-summary"))))return;
  if(shared_admission){
   t=shared_admission(lhs,rhs,X,Y,name.c_str());ThmBody h=*get_thm(t);
   need(h.out==lhs&&h.f==rhs&&h.x==X&&h.y==Y,"exact shared schema declaration");
  }else{t=theory_reserve(1);need(_set_thm(lhs,rhs,X,Y,t),"global schema declaration");}
  laws[name]=t;admissions.push_back(t);
  inventory<<name<<' '<<lhs<<' '<<rhs<<' '<<X<<' '<<Y<<'\n';
 }
 Theorem constant(Symbol v){Theorem t=proof_constant_definition(v);
  if(!t){Theorem d=theory_node(v).definition;ThmBody h=d?*get_thm(d):ThmBody{};
   throw std::runtime_error("closed structural constant "+std::to_string(v)+" body "+std::to_string(h.f)+" "+std::to_string(h.x)+" "+std::to_string(h.y));}
  return t;}
 Symbol number(unsigned n){while(numerals.size()<=n){Symbol v=u(succ,numerals.back());numbers[v]=numerals.size();numerals.push_back(v);values.insert(v);}return numerals[n];}
 bool input_body(Symbol v,ThmBody& body){
  if(definitions_only)return definition_body(s,v,&body);
  Theorem definition=theory_node(v).definition;
  if(!definition)return false;
  body=*get_thm(definition);
  return true;
 }
 bool interval_vector(const std::vector<Symbol>&a){
  if(a.empty())return false;
  for(Symbol v:a){ThmBody h;if(!input_body(v,h))return false;
   if(h.f!=boolean.Pair||!numbers.count(h.x)||!numbers.count(h.y))return false;
  }
  return true;
 }
 Symbol list(const std::vector<Symbol>&a){
  bool uniform=!std::getenv("UM4CT_MIXED_TABLES");
  // The hubcap consumer scans interval vectors against generated cons vectors
  // in lockstep. Keep that separate sequential interface; indexed input tables
  // split down to singleton leaves. The alternate layout is measurable.
  bool sequential=native_boxes&&!std::getenv("UM4CT_BALANCED_INTERVALS")&&interval_vector(a);
  if(balanced&&a.size()>(uniform?1:4)&&!sequential){
   size_t mid=a.size()/2;
   Symbol x=list(std::vector<Symbol>(a.begin(),a.begin()+mid));
   Symbol y=list(std::vector<Symbol>(a.begin()+mid,a.end()));
   Symbol v=app(concat,x,y);joins[v]={x,y};values.insert(v);return v;
  }
  Symbol v=boolean.False;
  Symbol universal=run_prefix&&sequential?pair(boolean.False,boolean.False):0;
  for(size_t i=a.size();i;){
   size_t end=i;
   if(universal)while(i&&a[i-1]==universal)--i;
   if(end-i>=2){v=app(run_prefix,number(end-i),v);values.insert(v);continue;}
   i=end-1;Symbol old=v;v=app(cons,a[i],old);lists[v]={a[i],old};values.insert(v);
  }
  return v;
 }
 Symbol tuple(const std::vector<Symbol>&a){Symbol v=boolean.False;for(size_t i=a.size();i-->0;){v=pair(a[i],v);values.insert(v);}return v;}
 StructureProof(DefinitionState* state,TheoremMetadata& meta,const GroundCheckFamily* input_family=nullptr):
    metadata(meta),s(state),family(input_family),balanced(true),encoding(false),definitions_only(true){
  succ=require_natural_successor(s);cons=require_list_cons(s);concat=require_list_concat(s);
  native_boxes=family&&family->box_subset&&!std::getenv("UM4CT_BALANCED_BOXES");
  if(family&&family->interval_run)run_prefix=family->interval_run(s);
  numerals.push_back(boolean.False);
  numbers[boolean.False]=0;
 }
 StructureProof(DefinitionState* state,TheoremMetadata& meta,const std::string& output,bool balance,bool encode,const GroundCheckFamily* fam=nullptr,bool sparse_mode=false,bool orbit_mode=false,bool native_mode=false,unsigned only_laws=0,bool color_mode=false,bool palette_mode=false,StructureAdmission shared=nullptr):metadata(meta),s(state),family(fam),prefix(output),balanced(balance),encoding(encode),shared_admission(shared) {
  // The standalone encoding already prepares sorted-count queries; on those
  // small inputs their application is cheaper than the orbit adapter. Enable
  // the shortcut by default only on the lightweight source-checking path.
  orbit_counts=native_mode&&fam&&fam->full_index_count&&!std::getenv("UM4CT_SORTED_INDEX_COUNTS");
  if(const char*mode=std::getenv("UM4CT_ORBIT_COUNTS"))orbit_counts=std::string(mode)!="0";
  color_queries=color_mode;need(!color_mode||(encode&&native_mode&&!fam&&!only_laws&&!orbit_mode),"semantic coloring requires native non-indexed encoding proof");
  palette_queries=palette_mode;need(!palette_mode||color_mode,"palette compilation requires semantic coloring");
  laws_only=only_laws!=0;bulk_laws_only=only_laws==2;map_laws_only=only_laws==3;summary_laws_only=only_laws==4;query_laws_only=only_laws==5;reindex_laws_only=only_laws==6;
  native_boxes=native_mode&&family&&family->box_subset&&!std::getenv("UM4CT_BALANCED_BOXES");
  propose_color_incidence=color_mode&&!sparse_mode&&!orbit_mode&&structure_color_sparse_enabled();
  sparse=sparse_mode||orbit_mode||propose_color_incidence;indexed=orbit_mode;source_mode=native_mode&&fam&&fam->source_check;
  cardinal_euler=native_mode&&(indexed||source_mode);
  if(const char*mode=std::getenv("UM4CT_CARDINAL_EULER"))cardinal_euler=cardinal_euler&&std::string(mode)!="0";
  if(fam&&fam->source_store)source_store=fam->source_store;
  if(std::getenv("UM4CT_NO_SHARED_READBACKS"))source_store=nullptr;
  if(source_mode)need(fam->source_local&&fam->source_check<fam->count&&fam->source_local<fam->count,"source consumer operation range");
  if(fam&&fam->exclusion){
   need(native_mode,"exclusion assembly requires native proof mode");
   exclusion_operator=require_configuration_excluded(s);
   Symbol f=fam->require(s,fam->conclusion);ThmBody body=*get_thm(theory_node(f).definition);
   need(body.f==boolean.Impl,"exclusion consumer is a conditional conclusion");
   closed_conclusion=body.y;closed_premise=body.x;
  }
  op.resize(SC_OPS+(family?family->count:encoding?AD_OPS:0));
  for(unsigned i=0;i<op.size();++i){
   if(indexed&&(i==SC_CYCLE_ROW||i==SC_CYCLE_ALL||i==SC_CYCLE||i==SC_DART_ROW||i==SC_DART_ALL||
       i==SC_ADJ_ROW||i==SC_ADJ_COUNT||i==SC_PAIR_ROW||i==SC_PAIR_ALL||i==SC_VERTEX_ROW||i==SC_VERTEX_ALL||i==SC_CHECK))continue;
   bool count_library=native_mode&&family&&family->full_index_count&&
     (i==SC_LIST_COUNT||i==SC_COUNT||i==SC_COUNT_ROW||
      (std::getenv("UM4CT_SORTED_INDEX_COUNTS")&&(i==SC_INTER||i==SC_INTER_ROW)));
   if(family&&i<SC_OPS&&i!=SC_AT&&i!=SC_LT&&i!=SC_ADD&&i!=SC_SUB&&!count_library)continue;
   op[i]=i<SC_OPS?four_color_structure_require(s,i):family?family->require(s,i-SC_OPS):four_color_encoding_require(s,i-SC_OPS);operation[op[i]]=i;
  }
  succ=require_natural_successor(s);norm=require_to_nat(s);cons=require_list_cons(s);len=require_list_length(s);concat=require_list_concat(s);listnorm=require_to_list(s);
  if(family&&family->interval_run){
   need(native_boxes,"run boxes require native box input");
   run_prefix=family->interval_run(s);
  }
  inventory.open(prefix+".assumptions");need(bool(inventory),"open inventory");
  // These schemas have only X/Y and fixed library operations, no graph symbols.
  Symbol z=boolean.False,t=boolean.True,sx=u(succ,X);
  (void)u(succ,Y); // Preserve the table schemas' existing symbol allocation order.
  Symbol nx=u(norm,X),ny=u(norm,Y);
  ground_table_rules({op[SC_AT],op[SC_LT],op[SC_ADD],op[SC_SUB],succ,norm,cons,len,concat,listnorm},
    [this](const char*name,Symbol lhs,Symbol rhs){admit(name,lhs,rhs);});
  Symbol left=p0(X),right=p1(X),leftlen=u(len,left);
  if(op[SC_LIST_COUNT]){
   admit("at-concat-right",app(op[SC_AT],app(concat,left,right),app(op[SC_ADD],leftlen,Y)),app(op[SC_AT],right,Y));
   Symbol full=op[SC_LIST_COUNT],a=p0(X),b=p1(X);
   admit("list-count-empty",app(full,z,Y),z);
   Symbol tail=app(full,b,Y);
   admit("list-count-cons",app(full,app(cons,a,b),Y),ite(eq(a,Y),u(succ,tail),tail));
   admit("list-count-concat",app(full,app(concat,a,b),Y),app(op[SC_ADD],app(full,a,Y),tail));
  }
  if(encoding)admit("encoding-eq-pairs",eq(pair(p0(X),p1(X)),pair(p0(Y),p1(Y))),and_(eq(p0(X),p0(Y)),eq(p1(X),p1(Y))));
  if(encoding||(family&&family->normalize_lists)){
   admit("encoding-list-normal-empty",u(listnorm,z),z);
   admit("encoding-list-normal-cons",u(listnorm,app(cons,X,Y)),app(cons,X,Y));
   admit("encoding-list-normal-concat",u(listnorm,app(concat,X,Y)),app(concat,X,Y));
  }
  if(encoding){
   admit("encoding-list-equality",eq(u(listnorm,X),u(listnorm,Y)),and_(eq(u(len,X),u(len,Y)),app(op[SC_OPS+AD_LIST_EQ_ALL],u(len,X),pair(X,Y))));
   Symbol x0=p0(X),x1=p1(X),y0=p0(Y),y1=p1(Y);
   admit("encoding-eq-cons",eq(app(cons,x0,x1),app(cons,y0,y1)),and_(eq(x0,y0),eq(u(listnorm,x1),u(listnorm,y1))));
   Symbol lhs=eq(app(concat,x0,x1),app(concat,y0,y1));
   Symbol rhs=and_(eq(u(listnorm,x0),u(listnorm,y0)),eq(u(listnorm,x1),u(listnorm,y1)));
   admit("encoding-eq-concat",lhs,ite(eq(u(len,x0),u(len,y0)),rhs,lhs));
  }
  if(native_mode&&family&&family->box_subset){
   for(unsigned i:{family->box_subset,family->box_disjoint,family->range_subset,family->range_disjoint})
    need(i&&i<family->count,"native box operation range");
   Symbol sub=op[SC_OPS+family->box_subset];
   admit("box-subset-reflexive",app(sub,X,X),t);
   for(bool dis:{false,true}){
    Symbol f=op[SC_OPS+(dis?family->box_disjoint:family->box_subset)];
    Symbol range=op[SC_OPS+(dis?family->range_disjoint:family->range_subset)];
    Symbol join=dis?boolean.Or:boolean.And;
    Symbol x0=p0(X),x1=p1(X),y0=p0(Y),y1=p1(Y);
    Symbol lhs=app(f,app(cons,x0,x1),app(cons,y0,y1));
    Symbol rhs=app(join,app(range,x0,y0),app(f,x1,y1));
    admit(dis?"box-disjoint-cons":"box-subset-cons",lhs,rhs);
    lhs=app(f,app(concat,x0,x1),app(concat,y0,y1));
    rhs=app(join,app(f,x0,y0),app(f,x1,y1));
    // Without equal prefix lengths the comparison must retain its original
    // alignment. No equation about mismatched splits is assumed.
    admit(dis?"box-disjoint-concat":"box-subset-concat",lhs,ite(eq(u(len,x0),u(len,y0)),rhs,lhs));
   }
   if(family->index_count){
    need(family->index_count<family->count,"native count operation range");
    Symbol count=op[SC_OPS+family->index_count];
    std::string key="index-prefix-";
    Symbol head=p0(p0(Y)),tail=p1(p0(Y)),value=p1(Y);
    Symbol rest=app(count,nx,pair(tail,value));
    Symbol equal=eq(u(norm,head),u(norm,value));
    admit(key+"cons",app(count,sx,pair(app(cons,head,tail),value)),ite(equal,u(succ,rest),rest));
    Symbol width=u(len,head),leftcount=app(count,nx,pair(head,value));
    Symbol wholeleft=app(count,width,pair(head,value));
    Symbol rightcount=app(count,app(op[SC_SUB],nx,width),pair(tail,value));
    admit(key+"concat",app(count,nx,pair(app(concat,head,tail),value)),
      ite(app(op[SC_LT],width,nx),app(op[SC_ADD],wholeleft,rightcount),leftcount));
   }
  }
  if(native_mode&&family&&family->box_meet){
   need(family->box_meet<family->count&&family->range_meet&&family->range_meet<family->count,"native meet operation range");
   Symbol meet=op[SC_OPS+family->box_meet],range=op[SC_OPS+family->range_meet];
   Symbol x0=p0(X),x1=p1(X),y0=p0(Y),y1=p1(Y);
   admit("box-meet-empty",app(meet,z,Y),z);
   admit("box-meet-cons",app(meet,app(cons,x0,x1),app(cons,y0,y1)),
     app(cons,app(range,x0,y0),app(meet,x1,y1)));
   admit("box-meet-pad",app(meet,app(cons,x0,x1),z),
     app(cons,app(range,x0,pair(z,z)),app(meet,x1,z)));
  }
  for(unsigned i=0;i<op.size();++i){unsigned row,mode;if(!fold_info(i,&row,&mode))continue;
   // Sparse replay never evaluates the old all-pairs adjacency search.
   if(sparse&&(i==SC_ADJ_COUNT||i==SC_PAIR_ALL||i==SC_VERTEX_ALL))continue;
   if(indexed&&(i==SC_CYCLE_ALL||i==SC_DART_ALL))continue;
   if(source_mode){
    bool old=false;for(unsigned id:{SC_ADJ_COUNT,SC_PAIR_ALL,SC_VERTEX_ALL,SC_CYCLE_ALL,SC_DART_ALL})
     if(op[i]==four_color_structure_require(s,id)){old=true;break;}
    if(old)continue;
   }
   auto key=std::to_string(i);Symbol a=app(op[i],nx,Y),b=app(op[row],nx,Y);
   admit(key+"-zero",app(op[i],z,Y),mode?z:t);
   admit(key+"-step",app(op[i],sx,Y),mode==4?app(cons,b,a):mode==3?app(concat,a,b):mode==2?app(op[SC_ADD],a,b):mode==1?ite(b,u(succ,a),a):and_(a,b));
  }
  if(family){
   if(family->equations)for(const auto&e:family->equations(s))admit(e.name,e.lhs,e.rhs);
   if(family->symbolic_equations)for(const auto&e:family->symbolic_equations(s)){
    need(!laws.count(e.name),"duplicate symbolic schema name");
    admit(e.name,e.lhs,e.rhs);symbolic_laws.insert(e.name);
   }
   if(family->semantic_folds){unsigned k=0;for(const auto&f:family->semantic_folds(s)){
    auto key="semantic-fold-"+std::to_string(k++);Symbol acc=app(f.operation,nx,Y),row=app(f.row,nx,Y);
    need(f.mode==0||f.mode==3||f.mode==4,"semantic fold mode");
    admit(key+"-zero",app(f.operation,z,Y),f.mode?z:t);
    admit(key+"-step",app(f.operation,sx,Y),f.mode==3?app(concat,acc,row):f.mode==4?app(cons,row,acc):and_(acc,row));
   }}
   for(unsigned i=0;i<family->rule_count;++i){const auto&r=family->rules[i];
    need(r.premise<family->count&&r.conclusion<family->count,"component operation range");
    need(!laws.count(r.name),"duplicate component schema name");
    admit(r.name,t,app(boolean.Impl,u(op[SC_OPS+r.premise],X),u(op[SC_OPS+r.conclusion],X)));
   }
   if(family->check!=family->conclusion){
    unsigned middle=family->intermediate?family->intermediate:family->conclusion;
    admit("checker-soundness",t,app(boolean.Impl,u(op[SC_OPS+family->check],X),u(op[SC_OPS+middle],X)));
    if(family->intermediate)admit("consumer-transport",t,app(boolean.Impl,u(op[SC_OPS+middle],X),u(op[SC_OPS+family->conclusion],X)));
   }
  }
  else if(!indexed)admit("structure-soundness",t,app(boolean.Impl,u(op[SC_CHECK],X),u(op[SC_CONCLUSION],X)));
  if(encoding&&!indexed)admit("encoding-soundness",t,app(boolean.Impl,and_(u(op[SC_CHECK],p0(X)),u(op[SC_OPS+AD_CHECK],X)),u(op[SC_OPS+AD_CONCLUSION],X)));
  if(sparse||source_mode){
   need(!family||source_mode,"sparse structural mode cannot be a different check family");
   for(unsigned i=0;i<SS_OPS;++i)sp.push_back((indexed||source_mode)&&(i==SS_BASE||i==SS_CHECK)?0:four_color_sparse_structure_require(s,i));
   for(unsigned i=0;i<SS_OPS;++i){unsigned row;if(!four_color_sparse_structure_fold(i,&row))continue;
    std::string key="sparse-"+std::to_string(i);
    admit(key+"-zero",app(sp[i],z,Y),t);
    admit(key+"-step",app(sp[i],sx,Y),and_(app(sp[i],nx,Y),app(sp[row],nx,Y)));
   }
   // BOTH incidence inclusions, plus the unchanged map/orbit/ring checks,
   // imply the original all-pairs checker. Fixed before graph data is read.
   if(!indexed&&!source_mode)admit("sparse-structure-soundness",t,app(boolean.Impl,u(sp[SS_CHECK],X),u(op[SC_CHECK],p0(X))),true);
  }
  if(indexed||source_mode){
   for(unsigned i=0;i<OC_OPS;++i)oc.push_back(four_color_orbit_structure_require(s,i));
   for(unsigned i=0;i<OC_OPS;++i){unsigned row;if(!four_color_orbit_structure_fold(i,&row))continue;
    std::string key="orbit-"+std::to_string(i);
    admit(key+"-zero",app(oc[i],z,Y),t);
    admit(key+"-step",app(oc[i],sx,Y),and_(app(oc[i],nx,Y),app(oc[row],nx,Y)));
   }
   if(cardinal_euler){
    for(unsigned i=0;i<CE_OPS;++i)ce[i]=four_color_cardinality_structure_require(s,i);
    Symbol original=u(oc[OC_CHECK],X);
    // Fixed theorem: the retained ring/quasicubic/partition hypotheses give
    // 3*(nodes-1)+ring=darts, 2*edges=darts, and faces=length(reps).
    // Therefore darts+2*ring+6=6*faces implies the original Euler equation.
    admit("euler-cardinality",original,ite(u(ce[CE_CHECK],X),t,original));
   }
   if(native_mode&&orbit_counts&&op[SC_LIST_COUNT]){
    // X=(checked partition data, dart); Y is an arbitrary queried object.
    // A checked cycle has distinct entries, all in the permutation domain.
    // Two darts share a cycle iff their nonempty cycles have the same head.
    Symbol data=p0(X),dart=p1(X),perm=p0(data),table=p0(p1(data));
    Symbol n=u(len,perm),cycle=app(op[SC_AT],table,dart);
    Symbol lhs=app(op[SC_LIST_COUNT],cycle,Y);
    Symbol other=app(op[SC_AT],table,Y);
    Symbol same=eq(app(op[SC_AT],cycle,z),app(op[SC_AT],other,z));
    Symbol valid=and_(u(oc[OC_TABLE_CHECK],data),app(op[SC_LT],dart,n));
    Symbol occurs=and_(app(op[SC_LT],Y,n),same);
    admit("orbit-count",lhs,ite(valid,ite(occurs,u(succ,z),z),lhs));
   }
   Symbol original=p0(p0(X));
   if(source_mode){
    Symbol quiz=pair(original,Y);
    admit("source-quiz-soundness",t,app(boolean.Impl,and_(u(oc[OC_CHECK],X),u(op[SC_OPS+family->source_local],quiz)),u(op[SC_OPS+family->source_check],quiz)));
    Symbol plain=pair(X,Y),checked=four_color_structure_require(s,SC_CHECK);
    Symbol result=u(op[SC_OPS+family->source_check],plain);
    admit("source-quiz-checked",result,and_(u(checked,X),u(op[SC_OPS+family->source_local],plain)));
   }else admit("structure-soundness",t,app(boolean.Impl,u(oc[OC_CHECK],X),u(op[SC_CONCLUSION],original)));
   if(encoding){
    Symbol q=p0(X),payload=p1(X),actual=pair(p0(p0(q)),payload);
    admit("encoding-soundness",t,app(boolean.Impl,and_(u(oc[OC_CHECK],q),u(op[SC_OPS+AD_CHECK],actual)),u(op[SC_OPS+AD_CONCLUSION],actual)));
   }
  }
  if(native_mode){
  // Fixed tree/readback interface; independent of any graph, size or keys.
  for(unsigned i=0;i<BT_COUNT;++i)bulk[i]=four_color_bulk_require(s,i);
  auto leaf=[&](Symbol x){return u(bulk[BT_LEAF],x);};
  auto fork=[&](Symbol x,Symbol y){return app(bulk[BT_FORK],x,y);};
  Symbol fold=four_color_bulk_fold_require(s),leaf_body=p0(p1(Y)),join_body=p1(p1(Y));
  admit("bulk-fold-leaf",app(fold,leaf(X),Y),app(context.Let,X,leaf_body));
  Symbol left_fold=app(fold,p0(X),Y),right_fold=app(fold,p1(X),Y);
  admit("bulk-fold-fork",app(fold,fork(p0(X),p1(X)),Y),app(context.Let,pair(left_fold,right_fold),join_body));
  for(unsigned which:{BT_VALUES,BT_LIST,BT_RANGE}){
   Symbol f=bulk[which],rhs;
   if(which==BT_VALUES)rhs=p1(X);
   else if(which==BT_LIST)rhs=app(cons,p1(X),z);
   else{Symbol key=p0(X),nat=u(norm,key);rhs=pair(t,pair(nat,u(succ,key)));}
   admit("bulk-leaf-"+std::to_string(which),u(f,leaf(X)),rhs);
   Symbol a=u(f,X),b=u(f,Y);
   if(which==BT_VALUES)rhs=pair(a,b);
   else if(which==BT_LIST)rhs=app(concat,a,b);
   else rhs=pair(and_(p0(a),and_(p0(b),eq(p1(p1(a)),p0(p1(b))))),pair(p0(p1(a)),p1(p1(b))));
   admit("bulk-fork-"+std::to_string(which),u(f,fork(X,Y)),rhs);
  }
  admit("bulk-read-leaf",app(bulk[BT_READ],leaf(X),Y),app(op[SC_AT],Y,p0(X)));
  admit("bulk-read-fork",app(bulk[BT_READ],fork(p0(X),p1(X)),Y),
        pair(app(bulk[BT_READ],p0(X),Y),app(bulk[BT_READ],p1(X),Y)));
  Symbol vals=u(bulk[BT_VALUES],X),valid=u(bulk[BT_VALID],X),table=u(bulk[BT_LIST],X);
  admit("bulk-readback",app(bulk[BT_READ],X,table),ite(valid,vals,app(bulk[BT_READ],X,table)));
  }
  if(native_mode&&op[SC_LIST_COUNT]){
   for(unsigned i=0;i<NR_COUNT;++i)numeric_range[i]=four_color_numeric_range_require(s,i);
   absent=four_color_list_absent_require(s);
   Symbol item=app(op[SC_AT],X,Y),missing=app(absent,X,item);
   admit("list-present-at",missing,ite(app(op[SC_LT],Y,u(len,X)),z,missing));
   admit("list-present-head",app(absent,app(cons,X,Y),X),z);
   Symbol absent_left=app(absent,p0(X),Y),absent_right=app(absent,p1(X),Y);
   Symbol absent_join=app(absent,app(concat,p0(X),p1(X)),Y);
   admit("list-absent-concat-left",absent_join,and_(absent_left,absent_right));
   admit("list-absent-concat-right",absent_join,and_(absent_right,absent_left));
   Symbol r=numeric_range[NR_RANGE],lf=numeric_range[NR_LEAF],join=numeric_range[NR_JOIN];
   if(laws_only){
    auto normalized=[&](Symbol a){return pair(p0(a),pair(u(norm,p0(p1(a))),u(norm,p1(p1(a)))));};
    Symbol leaf=u(lf,X),a=normalized(X),b=normalized(Y),j=app(join,a,b);
    admit("numeric-range-leaf-normalized",normalized(leaf),leaf);
    admit("numeric-range-join-normalized",normalized(j),j);
    a=normalized(p0(X));b=normalized(p1(X));Symbol c=normalized(Y);
    admit("numeric-range-join-associative",app(join,app(join,a,b),c),app(join,a,app(join,b,c)));
   }
   admit("numeric-range-empty",u(r,z),pair(z,pair(z,z)));
   admit("numeric-range-singleton",u(r,app(cons,X,z)),u(lf,X));
   Symbol a=u(r,X),b=u(r,Y),lx=u(len,X),ly=u(len,Y);
   admit("numeric-range-concat",u(r,app(concat,X,Y)),
    ite(eq(lx,z),b,ite(eq(ly,z),a,app(join,a,b))));
   Symbol bounds=u(r,X),lo=p0(p1(bounds)),hi=p1(p1(bounds));
   Symbol outside=app(boolean.Or,app(op[SC_LT],Y,lo),app(op[SC_LT],hi,Y));
   Symbol full=app(op[SC_LIST_COUNT],X,Y);
   admit("numeric-range-count-zero",full,ite(and_(p0(bounds),outside),z,full));
   admit("numeric-range-count-full",full,ite(and_(p0(bounds),and_(eq(lo,Y),eq(hi,Y))),lx,full));
   Symbol map=require_list_map(s),mx=p0(X),my=p1(X);
   admit("list-map-empty",app(map,z,Y),z);
   admit("list-map-cons",app(map,app(cons,mx,my),Y),app(cons,app(context.Let,mx,Y),app(map,my,Y)));
   admit("list-map-concat",app(map,app(concat,mx,my),Y),app(concat,app(map,mx,Y),app(map,my,Y)));
   if(family&&family->full_index_count){
    natural_keys=four_color_natural_keys_require(s);
    index_full_count=family->full_index_count(s);
    admit("natural-keys-empty",u(natural_keys,z),z);
    admit("natural-keys-cons",u(natural_keys,app(cons,X,Y)),app(cons,nx,u(natural_keys,Y)));
    admit("natural-keys-concat",u(natural_keys,app(concat,X,Y)),app(concat,u(natural_keys,X),u(natural_keys,Y)));
    // One input-independent count/map equation; concrete normalization and
    // range certificates are derived, never assumed for an input list.
    admit("index-count-normalized",app(index_full_count,X,Y),app(full,u(natural_keys,X),ny));
   }
   // Exclusion consumers ask for membership, not uniqueness/intersections.
   // Do not eagerly prepare the entire permutation and ordered-key theory for
   // them. The explicit comparison mode measures whether that library pays.
   if(!family||!family->full_index_count||std::getenv("UM4CT_SORTED_INDEX_COUNTS")){
   numeric_sorted=four_color_numeric_sorted_require(s);Symbol sorted=numeric_sorted;
   for(unsigned i=0;i<NS_COUNT;++i)sorted_summary[i]=four_color_sorted_summary_require(s,i);
   Symbol generic_fold=four_color_summary_require(s,GS_FOLD),generic_join=four_color_summary_require(s,GS_JOIN);
   Symbol xa=p0(X),xb=p0(p1(X)),xc=p1(p1(X));
   auto gj=[&](Symbol a,Symbol b){return app(generic_join,pair(a,b),Y);};
   // Useful for proving the generic fold law, but its admitted interface
   // does not consume this preparation in an actual graph certificate.
   if(laws_only)admit("summary-join-associative",gj(gj(xa,xb),xc),gj(xa,gj(xb,xc)));
   admit("summary-fold-empty",app(generic_fold,z,Y),pair(z,pair(z,z)));
   admit("summary-fold-singleton",app(generic_fold,app(cons,X,z),Y),app(context.Let,X,p0(Y)));
   if(summary_laws_only){
    Symbol rec=require_natural_recursion(s),su=require_natural_successor(s),
     shift=u(require_ctx_keep(s),context.Tail),k=p0(context.Bvar0),v=p1(context.Bvar0),
     count=app(op[SC_SUB],u(len,p0(X)),u(su,z));
    auto raw_prefix=[&](Symbol word){
     Symbol next=app(context.Let,app(op[SC_AT],u(context.Lift,word),u(su,k)),app(context.Comp,p0(Y),shift));
     Symbol body=app(generic_join,pair(v,next),app(context.Comp,p1(Y),shift));
     Symbol seed=app(context.Let,app(op[SC_AT],word,z),p0(Y));
     return app(rec,pair(seed,count),body);
    };
    Symbol full=raw_prefix(app(concat,p0(X),p1(X))),left=raw_prefix(p0(X));
    admit("summary-fold-prefix",full,ite(u(boolean.Not,eq(u(len,p0(X)),z)),left,full));
    Symbol a=p0(X),b=p0(p1(X)),n=p1(p1(X)),sum=require_integer_add(s),succ=require_successor(s);
    auto raw_run=[&](Symbol word,Symbol steps){
     Symbol next=app(context.Let,app(op[SC_AT],u(context.Lift,word),u(su,k)),app(context.Comp,p0(Y),shift));
     Symbol body=app(generic_join,pair(v,next),app(context.Comp,p1(Y),shift));
     Symbol seed=app(context.Let,app(op[SC_AT],word,z),p0(Y));
     return app(rec,pair(seed,steps),body);
    };
    Symbol observed=raw_run(p0(X),p1(X)),first=app(context.Let,app(op[SC_AT],p0(X),z),p0(Y)),
     last=app(context.Let,app(op[SC_AT],p0(X),p1(X)),p0(Y)),
     ends=pair(p0(p1(observed)),p1(p1(observed)));
    admit("summary-fold-endpoints",ends,ite(u(require_natural(s),p1(X)),pair(p0(p1(first)),p1(p1(last))),ends));
    Symbol cl=raw_run(app(concat,a,b),u(succ,app(sum,count,n))),
     cr=app(generic_join,pair(raw_run(a,count),raw_run(b,n)),p1(Y));
    admit("summary-fold-suffix",cl,ite(and_(u(boolean.Not,eq(u(len,a),z)),u(require_natural(s),n)),cr,cl));

   }
   Symbol left_summary=app(generic_fold,p0(X),Y),right_summary=app(generic_fold,p1(X),Y);
   admit("summary-fold-concat",app(generic_fold,app(concat,p0(X),p1(X)),Y),
    ite(eq(u(len,p0(X)),z),right_summary,ite(eq(u(len,p1(X)),z),left_summary,app(generic_join,pair(left_summary,right_summary),p1(Y)))));
   Symbol summary=sorted_summary[NS_SUMMARY],merge=sorted_summary[NS_JOIN];
   admit("sorted-summary-empty",u(summary,z),pair(z,pair(z,z)));
   admit("sorted-summary-singleton",u(summary,app(cons,X,z)),u(lf,X));
   Symbol sa=u(summary,X),sb=u(summary,Y);
   admit("sorted-summary-concat",u(summary,app(concat,X,Y)),
    ite(eq(lx,z),sb,ite(eq(ly,z),sa,app(merge,sa,sb))));
   admit("numeric-sorted-summary",u(sorted,X),app(boolean.Or,eq(lx,z),p0(sa)));
   admit("numeric-range-from-sorted",u(r,X),ite(p0(sa),sa,u(r,X)));
   if(!std::getenv("UM4CT_REARRANGED_VIEWS")&&!std::getenv("UM4CT_INDEXED_COVER")){
    for(unsigned i=0;i<SV_COUNT;++i)sorted_view[i]=four_color_sorted_view_require(s,i);
    Symbol scan=sorted_view[SV_ALL],row=sorted_view[SV_ROW],check=sorted_view[SV_CHECK];
    admit("sorted-view-zero",app(scan,z,Y),t);
    admit("sorted-view-step",app(scan,sx,Y),and_(app(scan,nx,Y),app(row,nx,Y)));
    Symbol original=app(op[SC_LIST_COUNT],p0(X),Y),view=app(op[SC_LIST_COUNT],p0(p1(X)),Y);
    admit("sorted-view-count",original,ite(u(check,X),view,original));
   }
   for(unsigned i=0;i<OT_OPS;++i)ordered[i]=four_color_ordered_require(s,i);
   for(unsigned k=0;k<OK_KINDS;++k)for(unsigned i=0;i<OS_OPS;++i)order_summary[k][i]=four_color_ordered_summary_require(s,k,i);
   Symbol bl=ordered[OT_BIT_LESS],bs=ordered[OT_BIT_SCAN];
   Symbol ba=p0(Y),bb=p1(Y),index=app(op[SC_SUB],u(len,ba),sx);
   Symbol av=app(op[SC_AT],ba,index),bv=app(op[SC_AT],bb,index);
   admit("bit-scan-zero",app(bs,z,Y),app(op[SC_LT],u(len,ba),u(len,bb)));
   admit("bit-scan-step",app(bs,sx,Y),ite(app(op[SC_LT],index,u(len,bb)),ite(eq(av,bv),app(bs,nx,Y),and_(eq(av,z),eq(bv,t))),z));
   admit("bit-less-empty",app(bl,z,Y),u(boolean.Not,eq(u(len,Y),z)));
   admit("bit-less-right-empty",app(bl,app(cons,p0(X),p1(X)),z),z);
   Symbol ax=p0(X),ay=p1(X),bx=p0(Y),by=p1(Y);
   admit("bit-less-cons",app(bl,app(cons,ax,ay),app(cons,bx,by)),
    app(boolean.Or,and_(eq(ax,z),eq(bx,t)),and_(eq(ax,bx),app(bl,ay,by))));
   Symbol inter=ordered[OT_INTERSECTION];
   admit("intersection-empty-left",app(inter,z,Y),z);
   admit("intersection-empty-right",app(inter,X,z),z);
   admit("intersection-same",app(inter,X,X),u(len,X));
   admit("intersection-singleton-left",app(inter,app(cons,X,z),Y),ite(app(absent,Y,X),z,u(succ,z)));
   admit("intersection-singleton-right",app(inter,X,app(cons,Y,z)),app(full,X,Y));
   admit("intersection-concat-left",app(inter,app(concat,ax,ay),Y),app(op[SC_ADD],app(inter,ax,Y),app(inter,ay,Y)));
   admit("intersection-cons-left",app(inter,app(cons,ax,ay),Y),
    ite(app(absent,Y,ax),app(inter,ay,Y),u(succ,app(inter,ay,Y))));
   for(unsigned which:{OT_GROUP_KEYS,OT_EDGE_KEYS}){
    Symbol f=ordered[which],value=which==OT_GROUP_KEYS?p0(X):pair(p0(X),p1(X));
    std::string key=which==OT_GROUP_KEYS?"group-keys-":"edge-keys-";
    admit(key+"empty",u(f,z),z);
    admit(key+"cons",u(f,app(cons,X,Y)),app(cons,value,u(f,Y)));
    admit(key+"concat",u(f,app(concat,X,Y)),app(concat,u(f,X),u(f,Y)));
   }
   admit("projected-group-count",app(ordered[OT_GROUP_COUNT],X,Y),app(op[SC_LIST_COUNT],u(ordered[OT_GROUP_KEYS],X),Y));
   Symbol edges=u(ordered[OT_EDGE_KEYS],X),q=pair(p0(Y),p1(Y)),reverse=pair(p1(Y),p0(Y));
   Symbol forward=app(op[SC_LIST_COUNT],edges,q),backward=app(op[SC_LIST_COUNT],edges,reverse);
   admit("projected-edge-count",app(ordered[OT_EDGE_COUNT],X,Y),ite(eq(p0(Y),p1(Y)),forward,app(op[SC_ADD],forward,backward)));
   Symbol il=app(inter,p0(X),Y),ir=app(inter,Y,p0(X));
   if(!std::getenv("UM4CT_REARRANGED_VIEWS")&&!std::getenv("UM4CT_INDEXED_COVER")){
    Symbol check=sorted_view[SV_CHECK];
    admit("sorted-view-inter-left",il,ite(u(check,X),app(inter,p0(p1(X)),Y),il));
    admit("sorted-view-inter-right",ir,ite(u(check,X),app(inter,Y,p0(p1(X))),ir));
   }
   if(std::getenv("UM4CT_REARRANGED_VIEWS")||std::getenv("UM4CT_INDEXED_COVER")){
    count_same=four_color_list_count_same_require(s);
    auto same=[&](Symbol a,Symbol b){return app(count_same,a,b);};
    admit("rearrange-refl",same(X,X),t);
    // Partition a concatenation, preserving both columns' multiplicities.
    // Empty columns are absent in the selected fixed schema, not certified
    // afresh by length/index reasoning. Only mixed children need a premise.
    if(!std::getenv("UM4CT_INDEXED_COVER")){
    Symbol al=p0(p0(Y)),ar=p1(p0(Y)),bl=p0(p1(Y)),br=p1(p1(Y));
    for(unsigned l=1;l<=3;++l)for(unsigned r=1;r<=3;++r){
     if((l==r&&l!=3)||(l==1&&r==2))continue;
     auto row=[&](unsigned k,Symbol a,Symbol b){return k==1?a:k==2?b:app(concat,a,b);};
     Symbol a=l==3?p0(X):row(l,al,ar),b=r==3?p1(X):row(r,bl,br);
     Symbol left=l&1?(r&1?app(concat,al,bl):al):bl;
     Symbol right=l&2?(r&2?app(concat,ar,br):ar):br;
     Symbol result=same(app(concat,a,b),app(concat,left,right)),premise=t;
     if(l==3)premise=same(a,row(l,al,ar));
     if(r==3)premise=l==3?and_(premise,same(b,row(r,bl,br))):same(b,row(r,bl,br));
     admit("rearrange-part-"+std::to_string(l)+std::to_string(r),result,
      l==3||r==3?ite(premise,t,result):t);
    }
    Symbol a=p0(X),l=p0(p1(X)),r=p1(p1(X));
    Symbol result=same(a,app(concat,p0(Y),p1(Y)));
    Symbol premise=and_(same(a,app(concat,l,r)),and_(same(l,p0(Y)),same(r,p1(Y))));
    admit("rearrange-finish",result,ite(premise,t,result));
    }else{
     for(unsigned i=0;i<IV_OPS;++i)indexed_view[i]=four_color_indexed_view_require(s,i);
     Symbol cover=indexed_view[IV_COVER],values=indexed_view[IV_VALUES];
     admit("indexed-cover-empty",app(cover,pair(X,z),Y),t);
     Symbol offset=p0(X),a=p0(p1(X)),b=p1(p1(X));
     Symbol entry=pair(app(op[SC_ADD],offset,z),p1(X));
     admit("indexed-cover-singleton",app(cover,pair(offset,app(cons,p1(X),z)),Y),
      u(boolean.Not,app(absent,Y,entry)));
     admit("indexed-cover-concat",app(cover,pair(offset,app(concat,a,b)),Y),
      and_(app(cover,pair(offset,a),Y),app(cover,pair(app(op[SC_ADD],offset,u(len,a)),b),Y)));
     admit("indexed-values-empty",u(values,z),z);
     admit("indexed-values-cons",u(values,app(cons,X,Y)),app(cons,p1(X),u(values,Y)));
     admit("indexed-values-concat",u(values,app(concat,X,Y)),app(concat,u(values,X),u(values,Y)));
     Symbol result=same(X,u(values,Y));
     Symbol premise=and_(eq(u(len,X),u(len,Y)),app(cover,pair(z,X),Y));
     admit("indexed-cover-counts",result,ite(premise,t,result));
    }
    Symbol valid=same(p0(X),p1(X));
    Symbol original=app(full,p0(X),Y);
    admit("rearrange-count",original,ite(valid,app(full,p1(X),Y),original));
    admit("rearrange-inter-left",il,ite(valid,app(inter,p1(X),Y),il));
    admit("rearrange-inter-right",ir,ite(valid,app(inter,Y,p1(X)),ir));
   }
   // One semantic interface for all key orders. The model certificate is
   // retained as a genuine guard, eliminated only by a supplied kernel law.
   Symbol model_valid=four_color_summary_require(s,GS_VALID),contract=u(model_valid,Y);
   Symbol qa=p0(X),qb=p1(X),qas=app(generic_fold,qa,Y),qbs=app(generic_fold,qb,Y);
   auto compare=[&](Symbol a,Symbol b){return app(context.Let,pair(a,b),p1(Y));};
   auto guarded=[&](Symbol condition,Symbol yes,Symbol no){return ite(and_(contract,condition),yes,no);};
   Symbol qcount=app(op[SC_LIST_COUNT],qa,qb);
   Symbol outside0=compare(qb,p0(p1(qas))),outside1=compare(p1(p1(qas)),qb);
   Symbol qoutside=app(boolean.Or,outside0,outside1);
   Symbol qr=guarded(and_(p0(qas),qoutside),z,qcount);
   admit("summary-query-count-zero",qcount,qr);
   Symbol present=u(boolean.Not,app(absent,qa,qb));
   qr=guarded(and_(p0(qas),present),u(succ,z),qcount);
   admit("summary-query-count-one",qcount,qr);
   Symbol sep0=compare(p1(p1(qas)),p0(p1(qbs))),sep1=compare(p1(p1(qbs)),p0(p1(qas)));
   Symbol separation=app(boolean.Or,sep0,sep1),qi=app(inter,qa,qb);
   qr=guarded(and_(p0(qas),and_(p0(qbs),separation)),z,qi);
   admit("summary-query-inter-zero",qi,qr);
   Symbol qleft=p0(qb),qright=p1(qb),qjoined=app(concat,qleft,qright);
   Symbol qtarget=app(inter,qa,qjoined),qsummary=app(generic_fold,qjoined,Y);
   Symbol ql=app(inter,qa,qleft),qrr=app(inter,qa,qright),qsum=app(op[SC_ADD],ql,qrr);
   qr=guarded(p0(qsummary),qsum,qtarget);
   admit("summary-query-inter-right",qtarget,qr);
   Symbol faithful=four_color_summary_require(s,GS_FAITHFUL),strict=four_color_summary_require(s,GS_STRICT_ORDER);
   for(unsigned k=0;k<2;++k){
    // Use the actual stored body rather than a projection alias, allowing the
    // identity leaf to be shared by both nonnumeric orders.
    ThmBody parts=*get_thm(theory_node(four_color_summary_model(s,k)).definition);
    Symbol leaf=parts.x;
    admit(k==0?"summary-leaf-natural":"summary-leaf-identity",u(faithful,leaf),t);
   }
   for(unsigned k=0;k<OK_KINDS;++k){
    Symbol sum=order_summary[k][OS_SUMMARY],join=order_summary[k][OS_JOIN];
    Symbol less=k==OK_NAT?op[SC_LT]:ordered[k==OK_EDGE?OT_EDGE_LESS:OT_NAME_LESS];
    if(k==OK_NAME){
     admit("bit-order-irreflexive",u(boolean.Not,app(ordered[OT_BIT_LESS],X,X)),t);
     admit("name-order-irreflexive",u(boolean.Not,app(ordered[OT_NAME_LESS],X,X)),t);
     Symbol a=p0(X),b=p0(p1(X)),c=p1(p1(X)),bits=ordered[OT_BIT_LESS];
     admit("bit-order-transitive",app(boolean.Impl,and_(app(bits,a,b),app(bits,b,c)),app(bits,a,c)),t);
    }
    Symbol model=four_color_summary_model(s,k);
    ThmBody parts=*get_thm(theory_node(model).definition);
    admit("summary-order-"+std::to_string(k)+"-strict",u(strict,parts.y),t);
    Symbol certificate=u(model_valid,model);
    admit("summary-model-"+std::to_string(k)+"-valid",certificate,t);
    std::string key="ordered-"+std::to_string(k)+"-";
    Symbol sa=u(sum,X),sb=u(sum,Y);
    if(k!=OK_NAT){
     admit(key+"empty",u(sum,z),pair(z,pair(z,z)));
     admit(key+"singleton",u(sum,app(cons,X,z)),pair(t,pair(X,X)));
     admit(key+"concat",u(sum,app(concat,X,Y)),ite(eq(lx,z),sb,ite(eq(ly,z),sa,app(join,sa,sb))));
    }
    Symbol outside=app(boolean.Or,app(less,Y,p0(p1(sa))),app(less,p1(p1(sa)),Y));
    admit(key+"count-zero",app(full,X,Y),ite(and_(p0(sa),outside),z,app(full,X,Y)));
    admit(key+"count-one",app(full,X,Y),ite(and_(p0(sa),u(boolean.Not,app(absent,X,Y))),u(succ,z),app(full,X,Y)));
    Symbol separated=app(boolean.Or,app(less,p1(p1(sa)),p0(p1(sb))),app(less,p1(p1(sb)),p0(p1(sa))));
    admit(key+"inter-zero",app(inter,X,Y),ite(and_(p0(sa),and_(p0(sb),separated)),z,app(inter,X,Y)));
    Symbol target=app(inter,X,app(concat,bx,by));
    admit(key+"inter-right",target,ite(p0(u(sum,app(concat,bx,by))),app(op[SC_ADD],app(inter,X,bx),app(inter,X,by)),target));
   }
   // Its two summary interfaces have been declared (and are replayed) first.
   Symbol at=app(op[SC_AT],X,Y),count_at=app(op[SC_LIST_COUNT],X,at);
   admit("numeric-sorted-count-at",count_at,
    ite(and_(u(sorted,X),app(op[SC_LT],Y,lx)),u(succ,z),count_at));
   }
  }
  if(color_queries){
   edge_query=require_encoding_edge_query(s);contract_query=require_encoding_contract_query(s);
   color_rule=require_encoding_color_edge_rule(s);
   // The checked provider uses relabelling, names injectivity and list ranges.
   // Its premise contains both the checked encoding conclusion and a checked
   // adjacency query. It says nothing about a particular input graph.
   admit("encoding-color-transport",boolean.True,color_rule,true);
  }
  if(palette_queries){
   // These formulas contain no graph data. Interval recursion is a finite
   // existential split; the transport uses an in-range list lookup and the
   // three defining clauses of palettePrefix. Concrete traversal is proved.
   admit("palette-interval-transport",require_palette_interval(s),require_palette_interval_step(s),true);
   admit("palette-prefix-transport",boolean.True,require_palette_interval_rule(s),true);
  }
  inventory.close();need(bool(inventory),"write inventory");
  numerals.push_back(z);numbers[z]=0;values.insert(z);values.insert(t);
 }
 Theorem emit_challenge(Theorem fact){
  fact=proof_as_application(fact,challenge,X,Y);
  Theorem last=theory_scratch_reserve(4);
  need(rule_proj1(X,Y,last)&&rule_proj2(X,Y,last+1)&&rule_refl(boolean.True,last+2)&&
       rule_substitute1(fact,last,last+1,last+2,last+3),"final structural fact");
  ThmBody h=*get_thm(last+3);
  need(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"final structural endpoint");
  return last+3;
 }
 Symbol laws_target(size_t lo,size_t hi){
  if(hi-lo==1)return eq(pending_laws[lo].lhs,pending_laws[lo].rhs);
  size_t mid=lo+(hi-lo)/2;Symbol a=laws_target(lo,mid),b=laws_target(mid,hi);return and_(a,b);
 }
 Theorem laws_proof(size_t lo,size_t hi){
  if(hi-lo==1)return proof_equation(eq_introduce(pending_laws[lo].slot));
  size_t mid=lo+(hi-lo)/2;Theorem a=laws_proof(lo,mid),b=laws_proof(mid,hi);
  Theorem join=proof_congruence(boolean.And,a,b);
  return proof_trans(proof_symm(bool_evaluate(and_(boolean.True,boolean.True))),join);
 }
 void enable_direct(){
  DirectGroundConfig cfg{succ,norm,cons,len,concat,listnorm,op[SC_AT],op[SC_LT],op[SC_ADD],op[SC_SUB],laws,{},{family?op[SC_OPS+family->check]:indexed?oc[OC_CHECK]:sparse?sp[SS_CHECK]:op[SC_CHECK]},{},{},{}};
  if((indexed||source_mode)&&std::getenv("UM4CT_FACE_RADIUS")){
   Symbol radius=oc[OC_DART_ROW];
   for(unsigned i=0;i<5;++i){ThmBody h=*get_thm(theory_node(radius).definition);
    need(h.f==boolean.And,"indexed dart radius conjunction path");radius=h.y;}
   cfg.factorizations[radius]=four_color_indexed_radius_application(s);
  }
  const char*position_policy=std::getenv("UM4CT_ORBIT_POSITIONS");
  if((indexed||source_mode)&&(!position_policy||std::string(position_policy)!="0")){
   Symbol row=oc[OC_ROW];
   cfg.factorizations[row]=four_color_orbit_position_application(s);
   cfg.factorization_equal=[this,row](Symbol original,Symbol expanded){
    need(original==row,"only the designated orbit row may reorder its tests");
    Symbol atoms[5],tail=row;
    for(unsigned i=0;i<4;++i){ThmBody h=*get_thm(theory_node(tail).definition);
     need(h.f==boolean.And,"orbit row conjunction shape");atoms[i]=h.x;tail=h.y;}
    atoms[4]=tail;
    return boolean_equation(original,expanded,5,atoms);
   };
  }
  cfg.collection_roots=[this](std::vector<Symbol>&roots){
   // These are host-side witnesses, not owning kernel facts. A table check
   // can be trimmed while its (table,index) witness remains cached for a
   // later quiz. Keep both caches usable across collection boundaries.
   for(const auto&[source,witness]:source_witnesses){roots.push_back(source);roots.push_back(witness);}
   for(const auto&[row,witness]:orbit_count_witnesses){roots.push_back(row);roots.push_back(witness);}
  };
  cfg.deferred_equations=law_shapes;
  cfg.count_same=count_same;
  cfg.indexed_view=indexed_view;
  for(const auto&name:symbolic_laws)cfg.equations.erase(name);
  if(family&&family->semantic_operations)for(Symbol f:family->semantic_operations(s)){
   semantic_ops.insert(f);cfg.external.insert(f);cfg.roots.push_back(f);
  }
  if(family&&family->native_operations)for(Symbol f:family->native_operations(s)){
   cfg.external.insert(f);cfg.roots.push_back(f);
  }
  if(family&&family->query_operations)for(Symbol f:family->query_operations(s)){
   cfg.query_operations.insert(f);cfg.roots.push_back(f);
  }
  if(family&&family->reference_roots)for(Symbol f:family->reference_roots(s))cfg.roots.push_back(f);
  cfg.query=[this](Symbol f,Symbol a,Symbol b){
   if(!orbit_reference&&f==op[SC_LIST_COUNT]){
    auto witness=orbit_count_witnesses.find(a);
    if(witness!=orbit_count_witnesses.end()){
     uint64_t begin=record_proof_input_steps();
     Theorem result=direct->equation("orbit-count",witness->second,b);
     ++orbit_count_queries;orbit_count_calls+=record_proof_input_steps()-begin;
     if(std::getenv("UM4CT_VERIFY_ORBIT_COUNTS")){
      orbit_reference=true;Theorem reference=direct->apply(f,a,b);orbit_reference=false;
      need(get_thm(result)->out==get_thm(reference)->out,"orbit count disagrees with constructor counter");
      ++orbit_verified;
     }
     return result;
    }
   }
   if(query_override){Theorem t=query_override(f,a,b);if(t)return t;}
   return family&&family->query?family->query(this,f,a,b):Theorem(0);
  };
  if(source_store&&family&&family->shared_readbacks){
   for(Symbol f:family->shared_readbacks(s))cfg.shared_operations.insert(f);
   std::set<Symbol> model_queries;
   if(family->shared_model_readbacks)for(Symbol f:family->shared_model_readbacks(s)){
    model_queries.insert(f);cfg.shared_operations.insert(f);
   }
   cfg.shared_lookup=[this](Symbol f,Symbol a,Symbol b){
    Theorem t=source_store->readback(f,a,b);if(!t)return Theorem(0);
    ThmBody h=*get_thm(t);need(h.f==f&&h.x==a&&h.y==b,"shared readback endpoint");
    visit_value(h.out);++shared_readback_hits;return t;
   };
   cfg.shared_remember=[this,model_queries](Theorem t){
    ThmBody h=*get_thm(t);
    if(!model_queries.count(h.f)||source_store->is_model_input(h.x))source_store->remember(t);
   };
  }
  if(family&&family->semantic_folds){unsigned k=0;for(const auto&f:family->semantic_folds(s))cfg.folds[f.operation]="semantic-fold-"+std::to_string(k++);}
  if(family&&family->box_subset&&!std::getenv("UM4CT_INDEXED_BOXES")){
   cfg.box_subset=op[SC_OPS+family->box_subset];cfg.box_disjoint=op[SC_OPS+family->box_disjoint];
  }
  if(family&&family->box_meet&&!std::getenv("UM4CT_INDEXED_MEETS")&&!std::getenv("UM4CT_BALANCED_BOXES"))cfg.box_meet=op[SC_OPS+family->box_meet];
  if(family&&family->index_count&&!std::getenv("UM4CT_INDEXED_COUNTS")){
   cfg.prefix_counts[op[SC_OPS+family->index_count]]="index-prefix-";
  }
  if(std::getenv("UM4CT_DROP_INDEX_COUNTS"))cfg.retained_index_counts=0;
  cfg.verify_list_recipes=std::getenv("UM4CT_VERIFY_LIST_RECIPES");
  cfg.shared_applications=!std::getenv("UM4CT_LEGACY_APPLICATIONS");
  cfg.block_naturals=!std::getenv("UM4CT_UNARY_NATURALS");
  cfg.direct_booleans=!std::getenv("UM4CT_GATED_BOOLEANS");
  cfg.bulk=bulk;
  cfg.numeric_range=numeric_range;cfg.ordered=ordered;cfg.order_summary=order_summary;cfg.prefix_inter=op[SC_INTER];
  if(encoding){cfg.prefix_group=op[SC_OPS+AD_GROUP_MEMBER_COUNT];cfg.prefix_edge=op[SC_OPS+AD_EDGE_MATCH_COUNT];}
  cfg.ordered_queries=ordered[OT_BIT_SCAN]&&!std::getenv("UM4CT_SCAN_ORDERED");
  cfg.absent=absent;cfg.witness_membership=!std::getenv("UM4CT_COUNT_MEMBERSHIP");
  cfg.prepared_membership=!std::getenv("UM4CT_GENERIC_MEMBERSHIP");
  cfg.numeric_sorted=numeric_sorted;
  cfg.sorted_summary=sorted_summary;
  cfg.sorted_view=sorted_view;
  cfg.sorted_views=(sorted_view[SV_CHECK]||count_same)&&!std::getenv("UM4CT_NO_SORTED_VIEWS");
  if(sorted_view[SV_ALL])cfg.folds[sorted_view[SV_ALL]]="sorted-view";
  cfg.sorted_counts=numeric_sorted&&!std::getenv("UM4CT_SCAN_SORTED");
  cfg.range_counts=!std::getenv("UM4CT_SCAN_COUNTS");
  const char* bulk_mode=std::getenv("UM4CT_BULK_LOOKUPS");
  cfg.bulk_lookups=(!bulk_mode||std::string(bulk_mode)!="0")&&!std::getenv("UM4CT_PAIR_ADAPTERS")&&!std::getenv("UM4CT_NUMERIC_LOOKUPS");
  cfg.bulk_min_size=bulk_mode&&std::string(bulk_mode)=="1"?2:64;
  cfg.constructive_lookups=!std::getenv("UM4CT_SUBTRACT_LOOKUPS");
  cfg.constructor_list_equality=!std::getenv("UM4CT_INDEXED_LIST_EQUALITY");
  cfg.shared_head_equality=!std::getenv("UM4CT_GENERAL_HEAD_EQUALITY");
  if(!std::getenv("UM4CT_NUMERIC_LOOKUPS"))cfg.table_view=[this](unsigned n){return four_color_table_view(s,n);};
  cfg.table_length_views=true;cfg.eager_length_min=2;
  if(const char*mode=std::getenv("UM4CT_TABLE_LENGTHS")){
   cfg.table_length_views=std::string(mode)!="0";
   cfg.eager_length_min=std::string(mode)=="lazy"?0:std::string(mode)=="1"?2:std::stoul(mode);
  }
  if(op[SC_LIST_COUNT]&&!std::getenv("UM4CT_INDEXED_LIST_COUNTS")){
   cfg.full_count=op[SC_LIST_COUNT];cfg.prefix_count=op[SC_COUNT];
  }
  cfg.natural_keys=natural_keys;cfg.index_full_count=index_full_count;
  if(family&&family->index_count)cfg.index_prefix_count=op[SC_OPS+family->index_count];
  cfg.normalized_index_counts=cfg.full_count&&!std::getenv("UM4CT_PREFIX_INDEX_COUNTS")&&!std::getenv("UM4CT_INDEXED_COUNTS");
  cfg.incremental_cache_trim=!std::getenv("UM4CT_FULL_CACHE_TRIM");
  cfg.verify_cache_trim=std::getenv("UM4CT_VERIFY_CACHE_TRIM");
  if(ordered[OT_BIT_SCAN])cfg.folds[ordered[OT_BIT_SCAN]]="bit-scan";
  if(encoding)cfg.roots.push_back(op[SC_OPS+AD_CHECK]);
  if(closed_premise)cfg.roots.push_back(closed_premise);
  if(color_queries){cfg.roots.push_back(edge_query);cfg.roots.push_back(contract_query);}
  for(unsigned i=0;i<op.size();++i){unsigned row,mode;if(fold_info(i,&row,&mode))cfg.folds[op[i]]=std::to_string(i);}
  if(sparse||source_mode)for(unsigned i=0;i<SS_OPS;++i){unsigned row;if(four_color_sparse_structure_fold(i,&row))cfg.folds[sp[i]]="sparse-"+std::to_string(i);}
  if(indexed||source_mode)for(unsigned i=0;i<OC_OPS;++i){unsigned row;if(four_color_orbit_structure_fold(i,&row))cfg.folds[oc[i]]="orbit-"+std::to_string(i);}
  if(source_mode){
   cfg.external.insert(op[SC_OPS+family->source_check]);
   cfg.external.insert(four_color_structure_require(s,SC_CHECK));
   cfg.roots.push_back(oc[OC_CHECK]);cfg.roots.push_back(op[SC_OPS+family->source_local]);
  }
  if(cardinal_euler&&(indexed||source_mode)){
   cfg.external.insert(oc[OC_CHECK]);cfg.roots.push_back(ce[CE_CHECK]);
  }
  if(family)for(unsigned i=0;i<family->rule_count;++i){
   const auto&r=family->rules[i];cfg.external.insert(op[SC_OPS+r.conclusion]);
   cfg.roots.push_back(op[SC_OPS+r.premise]);
  }
  cfg.resolve=[this](Symbol f,Symbol a,Symbol b){
   if(cardinal_euler&&(indexed||source_mode)&&f==oc[OC_CHECK]){
    need(a==b,"unary cardinality structure input");
    prepare_orbit_counts(a);
    Theorem checked=direct->apply(ce[CE_CHECK],a,a);
    need(get_thm(checked)->out==boolean.True,"structural certificate rejected (cardinality Euler)");
    return direct->equation("euler-cardinality",a,a);
   }
   auto semantic=semantic_facts.find({f,a,b});
   if(semantic!=semantic_facts.end())return semantic->second;
   if(f==exclusion_operator){
    need(a==b&&family&&family->exclusion,"unary exclusion consumer");++exclusion_queries;
    Theorem fact=family->exclusion(family->exclusion_data,a);ThmBody h=*get_thm(fact);
    need(h.out==boolean.True&&h.f==f&&h.x==a&&h.y==b,"exact proved source exclusion");
    return fact;
   }
   if(source_mode&&f==op[SC_OPS+family->source_check])return resolve_source(f,a,b);
   if(source_mode&&f==four_color_structure_require(s,SC_CHECK)){
    Theorem t=source_store?source_store->get(a):0;
    need(t&&a==b&&get_thm(t)->f==f&&get_thm(t)->x==a&&get_thm(t)->y==b,"missing shared source check");return t;
   }
   if(family&&family->native_apply){Theorem t=family->native_apply(this,f,a,b);if(t)return t;}
   auto found=native_components.find({f,a});
   if(a!=b||found==native_components.end())throw std::runtime_error("missing proved native component (no semantic unfolding): "+std::to_string(f)+" "+std::to_string(a)+" "+std::to_string(b));
   return found->second;
  };
  if(exclusion_operator)cfg.external.insert(exclusion_operator);
  if(std::getenv("UM4CT_PROFILE_DIRECT")){
   for(unsigned i=0;i<op.size();++i)if(op[i])cfg.profile_names[op[i]]=opname(i);
   for(unsigned i=0;i<sp.size();++i)if(sp[i])cfg.profile_names[sp[i]]="sparse-"+std::to_string(i);
   for(unsigned i=0;i<oc.size();++i)if(oc[i])cfg.profile_names[oc[i]]="orbit-"+std::to_string(i);
   if(cardinal_euler)for(Symbol f:ce)if(f)cfg.profile_consumers.insert(f);
   for(unsigned i=0;i<OT_OPS;++i)if(ordered[i])cfg.profile_names[ordered[i]]="ordered-op-"+std::to_string(i);
   for(unsigned k=0;k<OK_KINDS;++k)for(unsigned i=0;i<OS_OPS;++i)if(order_summary[k][i])cfg.profile_names[order_summary[k][i]]="order-summary-"+std::to_string(k)+"-"+std::to_string(i);
   for(unsigned i=0;i<NR_COUNT;++i)if(numeric_range[i])cfg.profile_names[numeric_range[i]]="numeric-range-"+std::to_string(i);
   if(absent)cfg.profile_names[absent]="listAbsent";
   if(numeric_sorted)cfg.profile_names[numeric_sorted]="numeric-sorted";
   for(unsigned i=0;i<NS_COUNT;++i)if(sorted_summary[i])cfg.profile_names[sorted_summary[i]]="sorted-summary-"+std::to_string(i);
   for(unsigned i=0;i<SV_COUNT;++i)if(sorted_view[i])cfg.profile_names[sorted_view[i]]="sorted-view-"+std::to_string(i);
   for(auto [f,name]:std::map<Symbol,std::string>{{X,"X"},{Y,"Y"},{boolean.Pair,"pair"},{boolean.P0,"p0"},{boolean.P1,"p1"},{equality_axioms.Eq,"eq"},{len,"length"},{cons,"cons"},{concat,"concat"},{norm,"toNat"},{listnorm,"toList"},{succ,"succ"}})cfg.profile_names[f]=name;
   if(natural_keys)cfg.profile_names[natural_keys]="listNaturalKeys";
   if(index_full_count)cfg.profile_names[index_full_count]="localFullIndexCount";
   // Defined witness/query operators need names too. Otherwise their work
   // is folded into "outside", hiding precisely the semantic consumer.
   for(size_t i=0;i<metadata.name_count;++i)
    cfg.profile_names.emplace(metadata.names[i].symbol,metadata.names[i].name);
  }
  if(std::getenv("UM4CT_PROFILE_ROUTING")){
   need(!cfg.profile_names.empty(),"routing profile requires UM4CT_PROFILE_DIRECT");
   cfg.profile_routing=true;
   for(Symbol root:cfg.roots)if(root>Y)cfg.profile_consumers.insert(root);
   for(auto&[f,name]:cfg.profile_names)if(name.size()>=3&&name.substr(name.size()-3)=="Row"&&
      name!="structureCountRow"&&name!="structureIntersectionRow"&&name!="encodingGroupMemberRow"&&name!="encodingEdgeMatchRow"&&name!="encodingListEqualityRow")cfg.profile_consumers.insert(f);
   if(sparse||source_mode)for(unsigned i:{SS_VERTEX_ROW,SS_NEIGHBOR_ROW,SS_SOURCE_ROW,SS_DART_ROW,SS_BASE})cfg.profile_consumers.insert(sp[i]);
   if(indexed||source_mode)for(unsigned i:{OC_ROW,OC_DART_ROW,OC_BASE,OC_TABLE_CHECK})cfg.profile_consumers.insert(oc[i]);
   if((indexed||source_mode)&&std::getenv("UM4CT_PROFILE_SOURCE_PARTS")){
    // Inspect the existing expression DAG only: no new definition, rewrite,
    // or proof operation. These disjoint consumer owners expose whether a
    // construction certificate would replace enough work to justify itself.
    Symbol body=oc[OC_DART_ROW];
    const char*names[]={"dart-heads","dart-permutations","dart-labels-bridgeless",
                       "dart-connectivity","dart-quasicubic"};
    for(const char*name:names){
     ThmBody h=*get_thm(theory_node(body).definition);
     need(h.f==boolean.And,"indexed dart profiling conjunction path");
     if(h.x!=boolean.True){cfg.profile_names[h.x]=name;cfg.profile_consumers.insert(h.x);}
     body=h.y;
    }
    cfg.profile_names[body]="dart-radius";cfg.profile_consumers.insert(body);
   }
   cfg.profile_consumers.erase(X);cfg.profile_consumers.erase(Y); // absent optional roots use 0
  }
  direct=std::make_unique<DirectGround>(cfg,numbers,values,lists,joins,[this](unsigned n){return number(n);},[this](Symbol v){return constant(v);});
 }
 Theorem instance(const std::string&key,Symbol x= X,Symbol y=Y){
  if(x!=X&&x!=Y)constant(x);
  if(y!=X&&y!=Y)constant(y);
  auto found=laws.find(key);
  if(found==laws.end())throw std::runtime_error("required structural proof provider is unavailable: "+key);
  return proof_template_instantiate(found->second,x,y);
 }
 Theorem open(Symbol f,Symbol x,Symbol y) {
  ThmBody d=*get_thm(theory_node(f).definition);
  Theorem a=proof_template_substitute(d.x,x,y),b=d.x==d.y?a:proof_template_substitute(d.y,x,y);
  Theorem application=proof_app(d.f,get_thm(a)->out,get_thm(b)->out),r=theory_scratch_reserve(1);
  need(rule_substitute2(theory_node(f).definition,a,b,application,r),"definition application");return proof_equation_symm(r);
 }
 Symbol right(Theorem t){return get_thm(t)->f;}
 bool small_value(Symbol v){
  if(numbers.count(v)||v==boolean.True)return true;
  Theorem d=theory_node(v).definition;if(!d)return false;
  ThmBody body=*get_thm(d);
  return body.f==boolean.Pair&&numbers.count(body.x)&&numbers.count(body.y);
 }
 bool truth(Symbol v){need(v==boolean.True||v==boolean.False,"expected concrete Boolean");return v==boolean.True;}
 Theorem finish(Theorem t){Symbol v=right(t);if(v==get_thm(t)->out)return t;return proof_trans(t,evaluate(v));}
 Theorem reduce(Symbol f,Symbol a,Symbol b){
  auto ni=numbers.find(a),nj=numbers.find(b);
  if(f==boolean.Pair){Symbol v=pair(a,b);values.insert(v);return proof_refl(v);}
  if(f==boolean.P0||f==boolean.P1)return proof_equation_symm(proof_app(f,a,b));
  if(f==succ){need(ni!=numbers.end(),"successor expects natural");Symbol v=number(ni->second+1);return proof_refl(v);}
  if(f==norm){need(ni!=numbers.end(),"normalization expects natural");return ni->second?instance("nat-normal-successor",number(ni->second-1)):instance("nat-normal-zero");}
  if((encoding||(family&&family->normalize_lists))&&f==listnorm){if(a==boolean.False)return instance("encoding-list-normal-empty");if(joins.count(a))return instance("encoding-list-normal-concat",joins[a].first,joins[a].second);auto it=lists.find(a);need(it!=lists.end(),"list normalization requires a list");return instance("encoding-list-normal-cons",it->second.first,it->second.second);}
  if(f==len){if(a==boolean.False)return instance("length-empty");if(joins.count(a))return finish(instance("length-concat",joins[a].first,joins[a].second));auto it=lists.find(a);need(it!=lists.end(),"length expects list");return finish(instance("length-cons",it->second.first,it->second.second));}
  if(f==cons){Symbol v=app(cons,a,b);need(values.count(b),"cons tail value");lists[v]={a,b};values.insert(v);return proof_refl(v);}
  if(f==concat){Symbol v=app(concat,a,b);need(values.count(a)&&values.count(b),"concat values");joins[v]={a,b};values.insert(v);return proof_refl(v);}
  if(f==equality_axioms.Eq){
   if(a==b)return proof_symm(proof_equation(eq_reflexive(a)));
   if(a==boolean.True&&b==boolean.False)return instance("eq-true-false");
   if(a==boolean.False&&b==boolean.True)return instance("eq-false-true");
   if(encoding){
    auto ispair=[&](Symbol v){Theorem d=theory_node(v).definition;return d&&get_thm(d)->f==boolean.Pair;};
    if(ispair(a)&&ispair(b))return finish(instance("encoding-eq-pairs",a,b));
    auto islist=[&](Symbol v){return v==boolean.False||lists.count(v)||joins.count(v);};
    if(islist(a)&&islist(b)){Theorem schema=instance("encoding-list-equality",a,b);Theorem na=evaluate(u(listnorm,a)),nb=evaluate(u(listnorm,b));Theorem lhs=proof_congruence(equality_axioms.Eq,na,nb);return finish(proof_trans(proof_symm(lhs),schema));}
   }
   need(ni!=numbers.end()&&nj!=numbers.end(),"equality expects numbers or identical values");
   if(!ni->second)return instance("eq-zero-successor",number(nj->second-1));
   if(!nj->second)return instance("eq-successor-zero",number(ni->second-1));
   return finish(instance("eq-successors",number(ni->second-1),number(nj->second-1)));
  }
  if(f==op[SC_LT]){
   need(ni!=numbers.end()&&nj!=numbers.end(),"comparison expects naturals");
   if(!ni->second&&!nj->second)return instance("lt-zero-zero");
   if(!ni->second)return instance("lt-zero-successor",number(nj->second-1));
   if(!nj->second)return instance("lt-successor-zero",number(ni->second-1));
   return finish(instance("lt-successors",number(ni->second-1),number(nj->second-1)));
  }
  if(f==op[SC_SUB]){need(ni!=numbers.end()&&nj!=numbers.end(),"subtraction expects naturals");if(!nj->second)return finish(instance("subtract-zero",a));if(!ni->second)return instance("subtract-from-zero",X,number(nj->second-1));return finish(instance("subtract-successors",number(ni->second-1),number(nj->second-1)));}
  if(f==op[SC_ADD]){need(ni!=numbers.end(),"addition expects natural");return finish(ni->second?instance("add-successor",number(ni->second-1),b):instance("add-zero",X,b));}
  if(f==op[SC_AT]){
   if(a==boolean.False)return instance("at-empty",X,b);
   need(nj!=numbers.end(),"index expects natural");if(joins.count(a)){Symbol packed=pair(joins[a].first,joins[a].second);values.insert(packed);return finish(instance("at-concat",packed,b));}auto it=lists.find(a);need(it!=lists.end(),"index expects list");
   if(!nj->second)return instance("at-head",it->second.first,it->second.second);
   Symbol packed=pair(it->second.first,it->second.second);values.insert(packed);
   return finish(instance("at-tail",packed,number(nj->second-1)));
  }
  auto id=operation.find(f);if(id!=operation.end()){
   unsigned row,mode;if(fold_info(id->second,&row,&mode)){
    need(ni!=numbers.end(),"fold bound expects natural");std::string key=std::to_string(id->second);
    return finish(ni->second?instance(key+"-step",number(ni->second-1),b):instance(key+"-zero",X,b));
   }
   constant(a);constant(b);Theorem t;
   try{t=finish(open(f,a,b));}catch(const std::exception&e){
    std::string message=e.what();if(message.size()<1200)message+="\n  in "+std::string(opname(id->second))+"("+std::to_string(a)+","+std::to_string(b)+")";
    throw std::runtime_error(message);
   }
   if(failure.empty()&&right(t)==boolean.False&&
      ((family&&id->second>=SC_OPS&&id->second<SC_OPS+family->check&& !((id->second-SC_OPS)&1))||id->second==SC_DART_ROW||id->second==SC_RING_ROW||id->second==SC_END_ROW||
       id->second==SC_CONTRACT_ROW||id->second==SC_VERTEX_ROW||id->second==SC_PAIR_ROW||
       id->second==SC_CYCLE_ROW||id->second==SC_BOUND_ROW||
       (!family&&id->second>=SC_OPS+AD_VERTEX_ROW&&id->second<SC_OPS+AD_CHECK&&!((id->second-SC_OPS)&1))))
    failure=std::string(opname(id->second))+" at index "+(ni==numbers.end()?"?":std::to_string(ni->second));
   return t;
  }
  if(f==boolean.Not)return negation[truth(a)?1:0];
  if(theory_node(f).definition){constant(a);constant(b);return finish(open(f,a,b));}
  throw std::runtime_error("unsupported ground operator "+std::to_string(f));
 }
 Theorem evaluate(Symbol v){
  if(direct){auto d=theory_node(v).definition;need(d,"direct root application");ThmBody h=*get_thm(d);return proof_equation_symm(direct->apply(h.f,h.x,h.y));}
  if(values.count(v))return proof_refl(v);
  auto found=cache.find(v);if(found!=cache.end()){++hits;return found->second;}
  ++cells;uint64_t start=record_proof_input_steps();children.push_back(0);ScratchMark mark=theory_scratch_mark();auto node=theory_node(v);need(node.definition,"ground expression has no definition");ThmBody d=*get_thm(node.definition);
  Theorem result;
  if(d.f==conditional.Ite){
   Theorem c=evaluate(d.x);ThmBody branches=*get_thm(theory_node(d.y).definition);need(branches.f==boolean.Pair,"ite branches");
   result=proof_congruence(d.f,c,proof_refl(d.y));bool b=truth(right(c));
   result=proof_trans(result,b?ite_true(branches.x,branches.y):ite_false(branches.x,branches.y));result=proof_trans(result,evaluate(b?branches.x:branches.y));
  }else if(d.f==boolean.And||d.f==boolean.Or){
   Theorem a=evaluate(d.x);bool b=truth(right(a));result=proof_congruence(d.f,a,proof_refl(d.y));
   bool shorted=(d.f==boolean.And&&!b)||(d.f==boolean.Or&&b);Symbol answer=shorted?right(a):d.y;
   (void)answer;result=proof_trans(result,proof_template_instantiate(boolean_left[d.f==boolean.Or][b],d.y,Y));
   if(!shorted)result=proof_trans(result,evaluate(d.y));
  }else{
   Theorem a=evaluate(d.x),b=d.x==d.y?a:evaluate(d.y);Symbol x=right(a),y=right(b);
   result=proof_congruence(d.f,a,b);
   // Numeric and interval operations recur under many different row contexts.
   // Share their normalized calls. Do not retain a second cache entry for
   // whole rows/maps, which usually occur only once in normalized form.
   // Congruence supplies the equality to the shared node.
   Symbol normalized=right(result);
   auto known=cache.find(normalized);
   if(known!=cache.end()){++hits;result=proof_trans(result,known->second);}
   else result=proof_trans(result,normalized!=v&&small_value(x)&&small_value(y)?evaluate(normalized):reduce(d.f,x,y));
  }
  need(get_thm(result)->out==v,"evaluation endpoint");Theorem saved=theory_retain(result);theory_scratch_reset(mark);cache[v]=saved;uint64_t total=record_proof_input_steps()-start;costs[d.f]+=total-children.back();counts[d.f]++;children.pop_back();if(!children.empty())children.back()+=total;return saved;
 }
 void derive(const char*name,Symbol v){
  need(recording&&family,"component derivation outside proof");
  const GroundCheckRule*r=nullptr;
  for(unsigned i=0;i<family->rule_count;++i)if(std::string(name)==family->rules[i].name)r=family->rules+i;
  need(r,"unknown component rule");
  Symbol premise=u(op[SC_OPS+r->premise],v),conclusion=u(op[SC_OPS+r->conclusion],v);
  Symbol consumer=op[SC_OPS+r->conclusion];
  if(direct?native_components.count({consumer,v}):cache.count(conclusion)){component_facts.insert(conclusion);return;}
  uint64_t before=record_proof_input_steps();
  if(std::getenv("UM4CT_TRACE_COMPONENTS"))std::cerr<<"Component "<<name
    <<" calls="<<before<<" cache="<<(direct?direct->stats().cache:cache.size())
    <<" reserved="<<theory_reserved_count()<<std::endl;
  ScratchMark mark=theory_scratch_mark();Theorem checked=evaluate(premise);
  if(right(checked)!=boolean.True)throw std::runtime_error(std::string("component certificate rejected: ")+name);
  Theorem rule=instance(name,v,v);
  // A consumer newly used inside another definition can expose a unary
  // alias prepared before its diagonal law. Match that checked equation;
  // ordinary exact applications take no additional proof steps.
  Symbol expected=app(boolean.Impl,premise,conclusion);
  Symbol actual=get_thm(rule)->f;
  if(actual!=expected)rule=proof_trans(rule,fol_equal(actual,expected));
  rule=proof_as_application(rule,boolean.Impl,premise,conclusion);
  Theorem result=logic_close(logic_change_guard(rule,checked));
  result=proof_symm(proof_equation(result));ThmBody body=*get_thm(result);
  need(body.out==conclusion&&body.f==boolean.True&&body.x==X&&body.y==Y,"component result endpoint");
  if(direct){Theorem native=proof_as_application(proof_symm(result),consumer,v,v);
   ThmBody h=*get_thm(native);need(h.out==boolean.True&&h.f==consumer&&h.x==v&&h.y==v,"native component endpoint");
   native_components[{consumer,v}]=theory_retain(native);
  }else cache[conclusion]=theory_retain(result);
  theory_scratch_reset(mark);
  component_facts.insert(conclusion);
  auto&cost=component_costs[name];++cost.first;cost.second+=record_proof_input_steps()-before;
 }
 void trim(const unsigned*ops,unsigned count){
  need(recording&&family&&children.empty(),"cache trimming during evaluation");
  std::set<Symbol> keep;
  for(unsigned i=0;i<count;++i){need(ops[i]<family->count,"cache operation range");keep.insert(op[SC_OPS+ops[i]]);}
  if(direct){
   cache_released+=direct->trim([&](Symbol f,Symbol a,Symbol b){
    // Numeric operands do not make arbitrary applications worth retaining:
    // constant/projection adapters otherwise accumulate for every row index.
    bool arithmetic=f==equality_axioms.Eq||f==op[SC_LT]||f==op[SC_ADD]||f==op[SC_SUB]||f==succ||f==norm;
    return f==len||keep.count(f)||(source_mode&&f==oc[OC_CHECK])||(arithmetic&&small_value(a)&&small_value(b));
   },&keep);++cache_trims;
   if(std::getenv("UM4CT_COLLECT_TEMPORARIES")&&(!shared_admission||collection_boundary)){
    direct->collect_temporaries();
   }
   if(std::getenv("UM4CT_TRACE_COMPONENTS")&&direct->stats().cache>=next_cache_report){
    std::vector<std::pair<size_t,Symbol>> counts;
    for(auto [f,n]:direct->cache_counts())counts.emplace_back(n,f);
    std::sort(counts.rbegin(),counts.rend());
    std::cerr<<"Retained applications:";
    for(size_t i=0;i<std::min(size_t(8),counts.size());++i){auto[n,f]=counts[i];
     auto op=operation.find(f);std::cerr<<' '<<(op!=operation.end()?opname(op->second):f==len?"length":f==norm?"toNat":f==succ?"succ":f==equality_axioms.Eq?"eq":"other")
       <<'['<<f<<"]="<<n;
    }
    std::cerr<<std::endl;next_cache_report=direct->stats().cache+500000;
   }
   return;
  }
  for(auto i=cache.begin();i!=cache.end();){
   if(component_facts.count(i->first)){++i;continue;}
   Theorem d=theory_node(i->first).definition;
   if(d){ThmBody b=*get_thm(d);if(b.f==len||keep.count(b.f)||(small_value(b.x)&&small_value(b.y))){++i;continue;}}
   theory_release(i->second);i=cache.erase(i);++cache_released;
  }
  ++cache_trims;
 }
 // Strict recursive input grammar; only constructors, never proof facts.
 // Complete presentations 7 and 8 exceed the old 4096-node fixture limit.
 static constexpr unsigned input_limit=65536;
 Symbol read(std::istream&in,unsigned depth=0){need(depth<256,"input nesting limit");std::string tag;need(bool(in>>tag),"truncated data");
  // Explicit source record: its lists have the same layout as in the
  // original structural/color proof. A list of contraction-edge pairs must
  // not be mistaken for an interval vector by an enclosing box consumer.
  if(tag=="s"){bool saved=native_boxes;native_boxes=false;
   Symbol v=read(in,depth+1);native_boxes=saved;return v;}
  if(tag=="t")return boolean.True;
  if(tag=="n"){unsigned n;need(bool(in>>n)&&n<=input_limit,"natural range");return number(n);}
  if(tag=="p"){Symbol a=read(in,depth+1),b=read(in,depth+1),v=pair(a,b);values.insert(v);return v;}
  if(tag=="l"){unsigned n;need(bool(in>>n)&&n<=input_limit,"list size");std::vector<Symbol>a;for(unsigned i=0;i<n;++i)a.push_back(read(in,depth+1));return list(a);}
  throw std::runtime_error("unknown input constructor");
 }
 // The producer below only constructs candidate data. The encodingCheck proof
 // checks it independently, including when --encoding-file bypasses this code.
 Symbol value_pair(Symbol a,Symbol b){Symbol v=pair(a,b);values.insert(v);return v;}
 void visit_value(Symbol v){
  if(values.count(v))return;
  auto node=theory_node(v);need(node.definition,"encoded value definition");ThmBody d=*get_thm(node.definition);
  if(d.f==succ){visit_value(d.x);need(numbers.count(d.x)&&d.x==d.y,"imported numeral constructor");numbers[v]=numbers.at(d.x)+1;values.insert(v);return;}
  if(family&&family->deferred_value&&family->deferred_value(s,d.f)){
   visit_value(d.x);visit_value(d.y);constant(v);values.insert(v);return;
  }
  need(d.f==boolean.Pair||d.f==cons||d.f==concat,"encoded value constructor");
  visit_value(d.x);visit_value(d.y);
  if(d.f==cons)lists[v]={d.x,d.y};else if(d.f==concat)joins[v]={d.x,d.y};
  values.insert(v);
 }
 void flatten_into(Symbol v,std::vector<Symbol>&out){
  if(v==boolean.False)return;
  if(run_prefix){auto d=theory_node(v).definition;if(d){ThmBody h=*get_thm(d);
   if(h.f==run_prefix){need(numbers.count(h.x),"encoded universal run length");
    out.insert(out.end(),numbers.at(h.x),pair(boolean.False,boolean.False));flatten_into(h.y,out);return;}
  }}
  auto j=joins.find(v);if(j!=joins.end()){flatten_into(j->second.first,out);flatten_into(j->second.second,out);return;}
  auto l=lists.find(v);need(l!=lists.end(),"expected encoded list");out.push_back(l->second.first);flatten_into(l->second.second,out);
 }
 std::vector<Symbol> flatten(Symbol v){std::vector<Symbol> out;flatten_into(v,out);return out;}
 std::pair<Symbol,Symbol> unpack(Symbol v){
  ThmBody d;
  need(input_body(v,d),"expected pair definition");
  need(d.f==boolean.Pair,"expected encoded pair");return {d.x,d.y};
 }
 // Untrusted proposal from constructors. Missing witnesses are zero, then
 // the kernel-evaluated bounds/lookup equations decide whether they suffice.
 Symbol propose_incidence(Symbol d){
  std::vector<Symbol> fields;Symbol tail=d;
  for(unsigned i=0;i<SC_FIELDS;++i){auto cell=unpack(tail);fields.push_back(cell.first);tail=cell.second;}
  auto edge=flatten(fields[SC_EDGE]),labels=flatten(fields[SC_LABEL]),ns=flatten(fields[SC_NEIGHBORS]);
  auto natural=[this](Symbol x)->size_t{auto i=numbers.find(x);return i==numbers.end()?SIZE_MAX:i->second;};
  auto nth=[this](const std::vector<Symbol>&v,size_t i){return i<v.size()?v[i]:boolean.False;};
  std::map<std::pair<Symbol,Symbol>,Symbol> darts;
  for(size_t i=0;i<edge.size();++i)darts.emplace(std::make_pair(nth(labels,i),nth(labels,natural(edge[i]))),number(i));
  std::vector<Symbol> forward,backward;
  std::vector<std::vector<Symbol>> neighbors;for(Symbol row:ns)neighbors.push_back(flatten(row));
  for(size_t u=0;u<neighbors.size();++u){std::vector<Symbol> row;
   for(Symbol v:neighbors[u]){auto hit=darts.find({number(u),v});row.push_back(hit==darts.end()?boolean.False:hit->second);}
   forward.push_back(list(row));
  }
  for(size_t i=0;i<edge.size();++i){Symbol pos=boolean.False;size_t u=natural(nth(labels,i));
   if(u<neighbors.size()){Symbol v=nth(labels,natural(edge[i]));auto at=std::find(neighbors[u].begin(),neighbors[u].end(),v);if(at!=neighbors[u].end())pos=number(at-neighbors[u].begin());}
   backward.push_back(pos);
  }
  Symbol fw=list(forward),bw=list(backward),incidence=value_pair(fw,bw);
  return value_pair(d,incidence);
 }
 Symbol propose_source(Symbol d){
  auto hit=source_witnesses.find(d);if(hit!=source_witnesses.end())return hit->second;
  Symbol w=propose_incidence(d);
  std::vector<Symbol> fields;Symbol tail=d;
  for(unsigned i=0;i<SC_FIELDS;++i){auto cell=unpack(tail);fields.push_back(cell.first);tail=cell.second;}
  std::vector<Symbol> np,fp;
  for(unsigned field:{SC_NODE_ORBITS,SC_FACE_ORBITS}){std::vector<Symbol>&positions=field==SC_NODE_ORBITS?np:fp;auto rows=flatten(fields[field]);
   for(size_t i=0;i<rows.size();++i){auto row=flatten(rows[i]);auto at=std::find(row.begin(),row.end(),number(i));positions.push_back(at==row.end()?boolean.False:number(at-row.begin()));}
  }
  Symbol nps=list(np),fps=list(fp),positions=value_pair(nps,fps);
  Symbol q=value_pair(w,positions);
  source_witnesses[d]=q;return q;
 }
 void prepare_orbit_counts(Symbol q){
  if(!orbit_counts||!op[SC_LIST_COUNT])return;
  uint64_t begin=record_proof_input_steps();
  auto root=unpack(q),sparse=unpack(root.first),positions=unpack(root.second);
  std::vector<Symbol> fields;Symbol tail=sparse.first;
  for(unsigned i=0;i<SC_FIELDS;++i){auto cell=unpack(tail);fields.push_back(cell.first);tail=cell.second;}
  for(unsigned kind=0;kind<2;++kind){
   Symbol table=fields[kind?SC_FACE_ORBITS:SC_NODE_ORBITS];
   Symbol body=value_pair(table,kind?positions.second:positions.first);
   Symbol data=value_pair(fields[kind?SC_FACE:SC_NODE],body);
   Theorem checked=direct->apply(oc[OC_TABLE_CHECK],data,data);
   need(get_thm(checked)->out==boolean.True,"orbit count table prerequisite rejected");
   auto rows=flatten(table);
   for(unsigned i=0;i<rows.size();++i)if(!orbit_count_witnesses.count(rows[i]))
    orbit_count_witnesses.emplace(rows[i],value_pair(data,number(i)));
   if(std::getenv("UM4CT_VERIFY_ORBIT_COUNTS")&&!rows.empty()){
    // Exercise the domain guard explicitly, including zero and the first
    // excluded index; the callback checks against the original counter.
    for(unsigned x:{0u,unsigned(rows.size()),unsigned(rows.size()+1)})
     (void)direct->apply(op[SC_LIST_COUNT],rows.front(),number(x));
   }
  }
  orbit_prepare_calls+=record_proof_input_steps()-begin;
 }
 Theorem resolve_source(Symbol f,Symbol quiz,Symbol second){
  need(source_mode&&f==op[SC_OPS+family->source_check]&&quiz==second,"direct source consumer endpoint");
  auto parts=unpack(quiz);uint64_t begin=record_proof_input_steps();
  Theorem structural=source_store?source_store->get(parts.first):0;
  bool reused=structural||proven_sources.count(parts.first);if(reused)++source_reuses;else ++source_checks;
  bool plain=structural&&get_thm(structural)->f==four_color_structure_require(s,SC_CHECK);
  Symbol q=structural?get_thm(structural)->x:propose_source(parts.first);
  if(!structural){if(!cardinal_euler)prepare_orbit_counts(q);structural=direct->apply(oc[OC_CHECK],q,q);}
  ThmBody sh=*get_thm(structural);
  need(sh.f==(plain?four_color_structure_require(s,SC_CHECK):oc[OC_CHECK])&&sh.x==q&&sh.y==q&&
    (plain?q:unpack(unpack(q).first).first)==parts.first,"shared source theorem endpoint");
  need(get_thm(structural)->out==boolean.True,(std::string(family->name)+" certificate rejected (indexed source)").c_str());
  if(source_store)source_store->add(sh.f,structural,!plain);
  proven_sources.insert(parts.first);source_calls+=record_proof_input_steps()-begin;begin=record_proof_input_steps();
  Symbol local=op[SC_OPS+family->source_local];Theorem local_fact=direct->apply(local,quiz,quiz);
  need(get_thm(local_fact)->out==boolean.True,(std::string(family->name)+" certificate rejected (quiz local)").c_str());
  quiz_local_calls+=record_proof_input_steps()-begin;begin=record_proof_input_steps();
  if(plain){
   Theorem factor=instance("source-quiz-checked",q,parts.second);
   Theorem facts=proof_congruence(boolean.And,proof_symm(proof_equation(structural)),proof_symm(proof_equation(local_fact)));
   Theorem joined=proof_trans(factor,facts);
   Theorem both_true=proof_template_instantiate(boolean_left[0][1],boolean.True,Y);
   Theorem result=proof_as_application(proof_symm(proof_trans(joined,both_true)),f,quiz,quiz);
   source_transport_calls+=record_proof_input_steps()-begin;return result;
  }
  Theorem a=proof_equation(structural),b=proof_equation(local_fact);
  Theorem conjunction=proof_congruence(boolean.And,a,b);
  Theorem tt=proof_template_instantiate(boolean_left[0][1],boolean.True,Y);
  Theorem premise=proof_symm(proof_trans(proof_symm(tt),conjunction));
  Theorem rule=instance("source-quiz-soundness",q,parts.second);
  rule=proof_as_application(rule,boolean.Impl,get_thm(premise)->out,u(f,quiz));
  Theorem result=logic_close(logic_change_guard(rule,premise));
  result=proof_as_application(result,f,quiz,quiz);
  source_transport_calls+=record_proof_input_steps()-begin;return result;
 }
 void write_value(std::ostream&out,Symbol v){
  if(v==boolean.True){out<<"t ";return;}
  auto n=numbers.find(v);if(n!=numbers.end()){out<<"n "<<n->second<<' ';return;}
  auto def=theory_node(v).definition;
  if(lists.count(v)||joins.count(v)||(run_prefix&&def&&get_thm(def)->f==run_prefix)){auto a=flatten(v);out<<"l "<<a.size()<<' ';for(Symbol x:a)write_value(out,x);return;}
  auto [a,b]=unpack(v);out<<"p ";write_value(out,a);write_value(out,b);
 }
 Symbol prepare_encoding(Symbol data,const std::vector<Symbol>&fields){
  Symbol payload;
  if(!encoding_file.empty()){
   std::ifstream in(encoding_file);std::string magic;need(bool(in>>magic)&&magic=="UM4CT-ENCODING-1","encoding input header");
   payload=read(in);std::string extra;need(!(in>>extra)&&in.eof(),"trailing encoding input");
  }else{
   unsigned nv=flatten(fields[SC_REPS]).size();std::vector<unsigned> ring;
   for(Symbol v:flatten(fields[SC_RING_LABELS]))ring.push_back(numbers.at(v));
   std::set<std::pair<unsigned,unsigned>> edge_set;auto rows=flatten(fields[SC_NEIGHBORS]);
   for(unsigned a=0;a<rows.size();++a)for(Symbol v:flatten(rows[a]))edge_set.insert(std::minmax(a,numbers.at(v)));
   std::vector<std::pair<unsigned,unsigned>> edges(edge_set.begin(),edge_set.end());
   fourcolor::ExtensionCode code(s,nv,ring,edges);visit_value(code.graph);
   std::vector<Symbol> names(nv),inside,internal,groups,contracts;std::set<unsigned> is_inside(code.inside.begin(),code.inside.end());
   for(unsigned i=0;i<code.inside.size();++i){unsigned v=code.inside[i];auto path=code.interior_paths[i];
    names[v]=value_pair(boolean.False,value_pair(path[0],path[1]));inside.push_back(number(v));}
   for(unsigned i=0;i<ring.size();++i){unsigned v=ring[i];auto path=code.boundary_paths[i];
    names[v]=value_pair(boolean.True,value_pair(path[0],path[1]));std::vector<Symbol> ns;
    for(auto[a,b]:edges){if(a==v&&is_inside.count(b))ns.push_back(number(b));if(b==v&&is_inside.count(a))ns.push_back(number(a));}
    groups.push_back(value_pair(number(v),list(ns)));}
   for(auto[a,b]:edges)if(is_inside.count(a)&&is_inside.count(b))internal.push_back(value_pair(number(a),number(b)));
   for(Symbol c:flatten(fields[SC_CONTRACT_LABELS])){auto[a,b]=unpack(c);contracts.push_back(value_pair(names.at(numbers.at(a)),names.at(numbers.at(b))));}
   Symbol il=list(internal),gl=list(groups),vl=list(inside),nl=list(names),cl=list(contracts);
   Symbol layout=value_pair(il,value_pair(gl,vl));
   if(supplied_code){visit_value(supplied_code);visit_value(supplied_contracts);cl=supplied_contracts;}
   payload=value_pair(nl,value_pair(layout,value_pair(supplied_code?supplied_code:code.graph,cl)));
  }
  Symbol code=unpack(unpack(unpack(payload).second).second).first;
  std::string code_key="experiment.fourcolor.encoding.code";
  if(shared_admission)code_key+=".s"+std::to_string(code);
  Symbol previous;
  if(theorem_metadata_symbol_id(&metadata,code_key.c_str(),&previous))need(previous==code,"code metadata agreement");
  else need(theorem_metadata_add_symbol_id(&metadata,code_key.c_str(),code),"code metadata");
  if(!write_encoding.empty()){std::ofstream out(write_encoding);need(bool(out),"open encoding output");out<<"UM4CT-ENCODING-1\n";write_value(out,payload);out<<'\n';out.close();need(bool(out),"write encoding output");}
  return value_pair(data,payload);
 }
 Symbol tree(size_t lo,size_t hi){if(hi-lo==1)return targets[lo];size_t m=(lo+hi)/2;Symbol a=tree(lo,m),b=tree(m,hi);return and_(a,b);}
 std::vector<Symbol> read_structure(const std::string& input,Symbol& forwards,Symbol& backwards,Symbol& np,Symbol& fp){
  std::ifstream in(input);
  need(bool(in),"cannot open structural data");
  std::string magic;
  need(bool(in>>magic)&&magic==(indexed?"UM4CT-STRUCTURE-ORBITS-1":sparse&&!propose_color_incidence?"UM4CT-STRUCTURE-SPARSE-1":"UM4CT-STRUCTURE-1"),"structural input header");
  std::vector<Symbol> fields;
  for(unsigned i=0;i<SC_FIELDS;++i)fields.push_back(read(in));
  if(sparse&&!propose_color_incidence){forwards=read(in);backwards=read(in);}
  if(indexed){np=read(in);fp=read(in);}
  std::string extra;
  need(!(in>>extra)&&in.eof(),"trailing structural input");
  return fields;
 }
 void prepare(const std::string&input){
  if(family){
   std::ifstream in(input);std::string magic;unsigned count;
   need(bool(in>>magic>>count)&&magic==family->header&&count&&count<=4096,"checker input header/count");
   for(unsigned i=0;i<count;++i){cases.push_back(read(in));
    targets.push_back(closed_conclusion&&family->closed_result?family->closed_result(s,this,cases.back()):
                      u(closed_conclusion?closed_conclusion:op[SC_OPS+family->conclusion],cases.back()));}
   std::string extra;need(!(in>>extra)&&in.eof(),"trailing checker input");challenge=tree(0,targets.size());
   theorem_metadata_add_property(&metadata,"experiment.groundCheckGlobalSchemas",admissions.size()+pending_laws.size());return;
  }
  Symbol forwards=0,backwards=0,np=0,fp=0;
  std::vector<Symbol> fields=read_structure(input,forwards,backwards,np,fp);
  data=tuple(fields);
  if(propose_color_incidence){sparse_data=propose_incidence(data);auto witnesses=unpack(unpack(sparse_data).second);forwards=witnesses.first;backwards=witnesses.second;}
  else if(sparse){Symbol witnesses=value_pair(forwards,backwards);sparse_data=value_pair(data,witnesses);}
  if(indexed){Symbol positions=value_pair(np,fp);orbit_data=value_pair(sparse_data,positions);}core_challenge=u(op[SC_CONCLUSION],data);challenge=core_challenge;
  if(encoding){encoding_data=prepare_encoding(data,fields);encoding_challenge=u(op[SC_OPS+AD_CONCLUSION],encoding_data);challenge=and_(core_challenge,encoding_challenge);}
  if(direct&&std::getenv("UM4CT_PROFILE_ROUTING")){
   const char*names[]={"edge","node","face","ring","contract","ends","node-orbits","face-orbits","parent","rank","radius","center","triad","labels","representatives","neighbors","ring-labels","contract-labels"};
   for(unsigned i=0;i<fields.size();++i)direct->tag_input(fields[i],std::string("input.")+names[i]);
   if(sparse){direct->tag_input(forwards,"input.neighbor-darts");direct->tag_input(backwards,"input.dart-positions");}
   if(indexed){direct->tag_input(np,"input.node-positions");direct->tag_input(fp,"input.face-positions");}
   if(encoding)direct->tag_input(encoding_data,"input.encoding");
  }
  theorem_metadata_add_property(&metadata,"experiment.structuralGlobalSchemas",admissions.size()+pending_laws.size());
 }
 Theorem join_facts(const std::vector<Theorem>&facts,size_t lo,size_t hi,Theorem tt){
  if(hi-lo==1)return proof_equation(facts[lo]);
  size_t m=(lo+hi)/2;
  Theorem a=join_facts(facts,lo,m,tt),b=join_facts(facts,m,hi,tt);
  return proof_trans(proof_symm(tt),proof_congruence(boolean.And,a,b));
 }
 Theorem prove(){
  need(!recording,"structural proof already generated");recording=true;
  start=Clock::now();uint64_t initial=record_proof_input_steps();
  if(!deferred_input.empty()){
   Symbol expected=challenge;
   prepare(deferred_input);deferred_input.clear();
   need(challenge==expected,"deferred input has wrong closed consumer challenge");
   theory_roots_end(prepared_roots);prepared_roots=nullptr;pin_prepared();
  }
  input_preparation=record_proof_input_steps()-initial;
  ProofConstructorScope vocabulary;proof_constructors_begin(&vocabulary);
  for(Symbol f:op)if(f)proof_recipes_add_constructor(f);
  if(closed_conclusion)proof_recipes_add_constructor(closed_conclusion);
  if(closed_premise)proof_recipes_add_constructor(closed_premise);
  for(Symbol f:bulk)if(f)proof_recipes_add_constructor(f);
  for(Symbol f:numeric_range)if(f)proof_recipes_add_constructor(f);
  for(Symbol f:ordered)if(f)proof_recipes_add_constructor(f);
  for(auto& row:order_summary)for(Symbol f:row)if(f)proof_recipes_add_constructor(f);
  if(absent)proof_recipes_add_constructor(absent);
  if(numeric_sorted)proof_recipes_add_constructor(numeric_sorted);
  for(Symbol f:sorted_view)if(f)proof_recipes_add_constructor(f);
  for(Symbol f:indexed_view)if(f)proof_recipes_add_constructor(f);
  if(count_same)proof_recipes_add_constructor(count_same);
  for(Symbol f:sorted_summary)if(f)proof_recipes_add_constructor(f);
  for(Symbol f:sp)if(f)proof_recipes_add_constructor(f);
  for(Symbol f:oc)proof_recipes_add_constructor(f);
  for(Symbol f:{succ,norm,cons,len,concat,listnorm})proof_recipes_add_constructor(f);
  for(Symbol f:{natural_keys,index_full_count})if(f)proof_recipes_add_constructor(f);
  if(!lemma_store_active())lemma_store_begin(&metadata,false);
  const bool schema_profile=std::getenv("UM4CT_PROFILE_SCHEMAS")!=nullptr;
  if(schema_profile)proof_profile_begin();
  std::ofstream proved(prefix+".proved-laws.tsv");proved<<"name\tcalls\n";
  for(const auto& law:pending_laws){
   ScratchMark mark=theory_scratch_mark();uint64_t before=record_proof_input_steps();
   if(std::getenv("UM4CT_TRACE_SCHEMAS"))std::cerr<<"Proving schema "<<law.name<<std::endl;
   auto prerequisite=[&](const std::string& name){
    if(name.empty())return Theorem(0);
    auto found=laws.find(name);
    if(found==laws.end())throw std::runtime_error("required structural proof provider is unavailable: "+name+" (for "+law.name+")");
    return found->second;
   };
   struct Request {DefinitionState*s;const PendingLaw*law;Theorem premise,model;const char*provider;} request{s,&law,prerequisite(law.premise),prerequisite(law.model),proof_provider(law.name)};
   auto build=+[](void*data)->Theorem{
    auto*r=static_cast<Request*>(data);
    if(four_color_order_law_available(r->law->name.c_str()))return four_color_order_law(r->s,r->law->name.c_str(),r->law->lhs,r->law->rhs,r->premise);
    if(four_color_model_law_available(r->law->name.c_str()))return four_color_model_law(r->s,r->law->name.c_str(),r->law->lhs,r->law->rhs,r->premise,r->model);
    if(r->law->name=="numeric-sorted-count-at")return four_color_sorted_count_at(r->s,r->law->lhs,r->law->rhs,r->premise,r->model);
    if(r->model)return four_color_query_law(r->s,r->law->name.c_str(),r->law->lhs,r->law->rhs,r->premise,r->model);
    if(four_color_summary_law_premise(r->law->name.c_str()))return four_color_summary_law(r->s,r->law->name.c_str(),r->law->lhs,r->law->rhs,r->premise);
    if(four_color_map_law_premise(r->law->name.c_str()))return four_color_map_law(r->s,r->law->name.c_str(),r->law->lhs,r->law->rhs,r->premise);
    if(four_color_reindex_law_premise(r->law->name.c_str()))return four_color_reindex_law(r->s,r->law->name.c_str(),r->law->lhs,r->law->rhs,r->premise);
    if(r->premise)return four_color_bulk_law(r->s,r->law->name.c_str(),r->law->lhs,r->law->rhs,r->premise);
    return four_color_structural_law(r->s,r->provider,r->law->lhs,r->law->rhs);
   };
   ThmBody expected{law.lhs,law.rhs,X,Y};
   Theorem t=lemma_find(law.key.c_str(),nullptr);
   if(!t)t=lemma_require(law.key.c_str(),expected,build,&request);
   else {
    // Consumers can be prepared on opposite sides of a learned unary law.
    // Transport the shared equation to the exact syntax in this evaluator.
    ThmBody found=*get_thm(t);
    need(found.x==X&&found.y==Y,"structural provider equation");
    if(found.out!=expected.out)t=proof_trans(fol_equal(expected.out,found.out),t);
    if(found.f!=expected.f)t=proof_trans(t,fol_equal(found.f,expected.f));
   }
   ThmBody actual=*get_thm(t);
   need(actual.out==expected.out&&actual.f==expected.f&&actual.x==X&&actual.y==Y,"exact structural provider statement");
   axioms_copy_theorem(t,law.slot);
   proved<<law.name<<'\t'<<record_proof_input_steps()-before<<'\n';
   theory_scratch_reset(mark);
  }
  proved.close();need(bool(proved),"write proved schemas");
  if(schema_profile){
   FILE*out=fopen((prefix+".schema-profile.log").c_str(),"w");need(out!=nullptr,"open schema profile");
   proof_profile_report(out);bool good=!ferror(out);good=fclose(out)==0&&good;need(good,"write schema profile");
  }
  schema_preparation=record_proof_input_steps()-initial-input_preparation;
  if(laws_only){
   Theorem t=laws_proof(0,pending_laws.size());
   t=emit_challenge(t);
   generated=record_proof_input_steps()-initial;Theorem result=theory_retain(t);
   proof_constructors_end(&vocabulary);return result;
  }
  uint64_t boolean_start=record_proof_input_steps();
  for(unsigned isor=0;isor<2;++isor)for(unsigned b=0;b<2;++b){
   Symbol value=b?boolean.True:boolean.False,f=isor?boolean.Or:boolean.And;
   bool stop=isor?b:!b;Symbol atom=X,rhs=stop?value:atom;
   boolean_left[isor][b]=theory_retain(boolean_equation(app(f,value,X),rhs,1,&atom));
  }
  for(unsigned b=0;b<2;++b)negation[b]=theory_retain(bool_evaluate(u(boolean.Not,b?boolean.True:boolean.False)));
  if(direct)direct->start(boolean_left,negation);
  boolean_preparation=record_proof_input_steps()-boolean_start;
  if(fold_benchmark){
   uint64_t before=record_proof_input_steps();
   // Empty-list reads are zero. Exercise both Boolean accumulator outcomes
   // and a counting fold, with no large graph or list construction required.
   Symbol zero_data=pair(boolean.False,number(0));
   Symbol one_data=pair(boolean.False,number(1));
   constant(zero_data);constant(one_data);
   for(unsigned n:{0u,1u,fold_benchmark}){
    need(get_thm(direct->apply(op[SC_BOUND_ALL],number(n),zero_data))->out==(n?boolean.False:boolean.True),"false prefix fold");
    need(get_thm(direct->apply(op[SC_BOUND_ALL],number(n),one_data))->out==boolean.True,"true prefix fold");
    need(get_thm(direct->apply(op[SC_COUNT],number(n),zero_data))->out==number(n),"count prefix fold");
   }
   benchmark_calls+=record_proof_input_steps()-before;
  }
  if(lookup_benchmark){
   uint64_t benchmark_start=record_proof_input_steps();
   need(bool(direct),"lookup benchmark requires direct backend");
   std::ofstream out(prefix+".lookups.tsv");
   out<<"length\ttable\tdata_calls\tpreparation\tview_calls\tlookup_calls\tall_calls\trepeated_calls\n";
   std::vector<unsigned> sizes={0,1};
   for(unsigned n=2;n<=lookup_benchmark;n*=2){if(n>2)sizes.push_back(n-1);sizes.push_back(n);}
   for(unsigned n:sizes)for(unsigned pass=0;pass<2;++pass){
    uint64_t before=record_proof_input_steps();std::vector<Symbol> elements;
    Symbol tag=number(2+pass);
    for(unsigned i=0;i<n;++i){Symbol index=number(i);elements.push_back(pair(tag,index));}
    Symbol table=list(elements);uint64_t data_calls=record_proof_input_steps()-before;
    auto previous=direct->stats();before=record_proof_input_steps();
    for(unsigned i=0;i<n;++i){Theorem t=direct->apply(op[SC_AT],table,number(i));need(get_thm(t)->out==elements[i],"benchmark lookup value");}
    uint64_t all=record_proof_input_steps()-before;auto now=direct->stats();
    before=record_proof_input_steps();
    for(unsigned i=0;i<n;++i)(void)direct->apply(op[SC_AT],table,number(i));
    out<<n<<'\t'<<pass<<'\t'<<data_calls<<'\t'<<now.lookup_preparation-previous.lookup_preparation<<'\t'<<now.table_view_calls-previous.table_view_calls<<'\t'<<now.table_lookup_calls-previous.table_lookup_calls<<'\t'<<all<<'\t'<<record_proof_input_steps()-before<<'\n';
    need(get_thm(direct->apply(op[SC_AT],table,number(n)))->out==boolean.False,"benchmark out of range");
   }
   direct->verify_bulk_recipes();
   direct->verify_count_ranges();
   std::ofstream count_report(prefix+".counts.tsv");
   count_report<<"length\tshuffled\tqueries\tdata_calls\tpreparation\tquery_calls\trepeated_calls\tslots\n";
   for(const auto& row:direct->benchmark_counts(std::min(lookup_benchmark,64u))){
    for(unsigned i=0;i<row.size();++i)count_report<<(i?"\t":"")<<row[i];
    count_report<<'\n';
   }
   count_report.close();need(bool(count_report),"write count benchmark");
   std::ofstream member_report(prefix+".membership.tsv");member_report<<"length\tqueries\tpreparation\tcalls\tmax_calls\trepeated_calls\tcold_calls\tdepth\toff_path\tcold_preparation\n";
   for(const auto&row:direct->benchmark_membership(lookup_benchmark)){for(unsigned i=0;i<row.size();++i)member_report<<(i?"\t":"")<<row[i];member_report<<'\n';}
   member_report.close();need(bool(member_report),"write membership benchmark");
   std::ofstream order_report(prefix+".ordered.tsv"),form_report(prefix+".order-forms.tsv");
   order_report<<"kind\tlength\tscenario\tpreparation\tcalls\trepeated_calls\tresult\tvisits\tcuts\tright_length\n";
   form_report<<"kind\tcase\tless_calls\tmin_extra\tmax_extra\tdistinct_extra\n";
   for(const auto&row:direct->benchmark_ordered(lookup_benchmark)){
    if(!row[1]){form_report<<row[0];for(unsigned i=2;i<=6;++i)form_report<<'\t'<<row[i];form_report<<'\n';}
    else{for(unsigned i=0;i<row.size();++i)order_report<<(i?"\t":"")<<row[i];order_report<<'\n';}
   }
   order_report.close();form_report.close();need(bool(order_report)&&bool(form_report),"write ordered benchmarks");
   out.close();need(bool(out),"write lookup benchmark");
   benchmark_calls=record_proof_input_steps()-benchmark_start;
  }
  Theorem final;
  if(family){
   std::vector<Theorem> facts;std::map<Symbol,Theorem> proven;
   for(size_t i=0;i<cases.size();++i){Symbol v=cases[i];auto found=proven.find(v);if(found!=proven.end()){facts.push_back(found->second);continue;}
    ScratchMark mark=theory_scratch_mark();uint64_t before=record_proof_input_steps();constant(v);constant_calls+=record_proof_input_steps()-before;
    before=record_proof_input_steps();failure.clear();
    if(family->prepare_case){family->prepare_case(this,v);component_calls+=record_proof_input_steps()-before;}
    Symbol condition=u(op[SC_OPS+family->check],v);Theorem check=evaluate(condition);
    if(right(check)!=boolean.True)throw std::runtime_error(std::string(family->name)+" certificate rejected at case "+std::to_string(i)+(failure.empty()?"":": "+failure));
    Theorem result;
    if(family->check==family->conclusion)result=proof_equation_symm(check);
    else{
     Symbol conditional=u(op[SC_OPS+family->conclusion],v);
     Symbol middle=family->intermediate?u(op[SC_OPS+family->intermediate],v):conditional;
     Theorem sound=instance("checker-soundness",v,v);sound=proof_as_application(sound,boolean.Impl,condition,middle);result=logic_close(logic_change_guard(sound,check));
     if(family->intermediate){
      Theorem transport=instance("consumer-transport",v,v);
      transport=proof_as_application(transport,boolean.Impl,middle,conditional);
      Theorem established=proof_symm(proof_equation(result));
      result=logic_close(logic_change_guard(transport,established));
     }
    }
    if(closed_conclusion){
     uint64_t before_closure=record_proof_input_steps();
     Theorem expanded=proof_trans(proof_equation(result),open(op[SC_OPS+family->conclusion],v,v));
     ThmBody implication=*get_thm(theory_node(get_thm(expanded)->f).definition);
     need(implication.f==boolean.Impl,"expanded exclusion consumer implication");
     Theorem guard=evaluate(implication.x);
     need(right(guard)==boolean.True,"exclusion premises not established");
     expanded=proof_as_application(expanded,boolean.Impl,implication.x,implication.y);
     result=logic_close(logic_change_guard(expanded,guard));
     if(family->closed_result){
      Theorem readback=proof_application_instantiate_facts(theory_node(closed_conclusion).definition,v,v,0,nullptr);
      result=proof_trans(result,proof_equation(readback));
     }
     need(get_thm(result)->f==targets[i],"closed exclusion consumer target");
     exclusion_calls+=record_proof_input_steps()-before_closure;
    }
    Theorem fact=theory_retain(result);facts.push_back(fact);proven[v]=fact;
    evaluation_calls+=record_proof_input_steps()-before;theory_scratch_reset(mark);
   }
   if(std::getenv("UM4CT_VERIFY_SOURCE_COLLECTION")){
    need(direct&&!orbit_count_witnesses.empty(),"collection regression needs orbit witnesses");
    direct->clear();direct->collect_temporaries();
    for(const auto&[row,witness]:orbit_count_witnesses){
     need(theory_node(witness).definition,"cached orbit witness was collected");
     auto entries=flatten(row);Symbol value=entries.empty()?boolean.False:entries.front();
     unsigned expected=std::count(entries.begin(),entries.end(),value);
     Theorem count=direct->apply(op[SC_LIST_COUNT],row,value);
     need(get_thm(count)->out==number(expected),"collected orbit witness count");
    }
    std::cerr<<"Retained orbit witnesses checked after collection: "<<orbit_count_witnesses.size()<<'\n';
   }
   Theorem tt=proof_template_instantiate(boolean_left[0][1],boolean.True,Y);
   final=join_facts(facts,0,facts.size(),tt);
   final=theory_retain(final);for(auto[v,t]:proven){(void)v;theory_release(t);}
  }else{
  constant(indexed?orbit_data:sparse?sparse_data:data);constant_calls=record_proof_input_steps()-initial-input_preparation-boolean_preparation-benchmark_calls-schema_preparation;
  Theorem checked;
  Symbol structural_condition=indexed?u(oc[OC_CHECK],orbit_data):u(op[SC_CHECK],data);
  if(indexed){if(direct&&!cardinal_euler)prepare_orbit_counts(orbit_data);checked=evaluate(structural_condition);}
  else if(sparse){
   Symbol condition=u(sp[SS_CHECK],sparse_data);Theorem check=evaluate(condition);
   need(right(check)==boolean.True,"structural certificate rejected (sparse witnesses)");
   Theorem rule=instance("sparse-structure-soundness",sparse_data,sparse_data);
   rule=proof_as_application(rule,boolean.Impl,condition,u(op[SC_CHECK],data));
   checked=proof_equation_symm(logic_close(logic_change_guard(rule,check)));
  }else checked=evaluate(u(op[SC_CHECK],data));
  if(right(checked)!=boolean.True)throw std::runtime_error("structural certificate rejected"+(failure.empty()?"":": "+failure));
  if(source_store){Symbol operation=indexed?oc[OC_CHECK]:op[SC_CHECK],input=indexed?orbit_data:data;
   source_store->add(operation,proof_as_application(proof_equation_symm(checked),operation,input,input),indexed);}
  if(color_queries)structural_truth=theory_retain(proof_equation_symm(checked));
  evaluation_calls=record_proof_input_steps()-initial-input_preparation-constant_calls-boolean_preparation-benchmark_calls-schema_preparation;
  Symbol sound_data=indexed?orbit_data:data;
  Theorem sound=instance("structure-soundness",sound_data,sound_data);
  sound=proof_as_application(sound,boolean.Impl,structural_condition,core_challenge);
  final=logic_close(logic_change_guard(sound,checked));
  if(color_queries)structural_conclusion=theory_retain(proof_equation(final));
  uint64_t encoding_start=record_proof_input_steps();
  if(encoding){
   constant(encoding_data);failure.clear();Theorem check=evaluate(u(op[SC_OPS+AD_CHECK],encoding_data));
   if(right(check)!=boolean.True)throw std::runtime_error("encoding certificate rejected"+(failure.empty()?"":": "+failure));
   Theorem combined=proof_congruence(boolean.And,checked,check);
   Theorem tt=proof_template_instantiate(boolean_left[0][1],boolean.True,Y);combined=proof_trans(combined,tt);
   Symbol rule_data=indexed?value_pair(orbit_data,unpack(encoding_data).second):encoding_data;
   Theorem rule=instance("encoding-soundness",rule_data,rule_data);
   rule=proof_as_application(rule,boolean.Impl,get_thm(combined)->out,encoding_challenge);
   Theorem result=logic_close(logic_change_guard(rule,combined));
   if(color_queries)encoding_truth=theory_retain(proof_equation(result));
   final=proof_trans(proof_symm(tt),proof_congruence(boolean.And,final,result));
  }
  encoding_calls=record_proof_input_steps()-encoding_start;
  }
  Theorem owned_final=family?final:0;
  final=emit_challenge(final);
  generated=record_proof_input_steps()-initial;
  Theorem answer=theory_retain(final);
  if(owned_final)theory_release(owned_final);
  if(direct){direct_stats=direct->stats();if(!color_queries)direct->clear();}
  for(auto&[key,t]:native_components){(void)key;theory_release(t);}native_components.clear();
  for(auto&[key,t]:semantic_facts){(void)key;theory_release(t);}semantic_facts.clear();
  for(auto [v,t]:cache){(void)v;theory_release(t);}cache.clear();
  if(!color_queries){for(auto& row:boolean_left)for(Theorem t:row)theory_release(t);
   for(Theorem t:negation)theory_release(t);}
  proof_constructors_end(&vocabulary);return answer;
 }
 StructureColorInput color_input(){
  need(color_queries&&encoding_data,"prepared semantic coloring input");
  StructureColorInput r;auto payload=unpack(unpack(encoding_data).second);
  r.names=flatten(payload.first);auto code=unpack(unpack(payload.second).second);
  r.graph=u(require_diagram_code_graph(s),code.first);
  r.contract_set=u(op[SC_OPS+AD_CONTRACT_SET],code.second);
  std::vector<Symbol> fields;Symbol tail=data;
  for(unsigned i=0;i<SC_FIELDS;++i){auto p=unpack(tail);fields.push_back(p.first);tail=p.second;}
  auto rows=flatten(fields[SC_NEIGHBORS]);
  for(unsigned a=0;a<rows.size();++a)for(Symbol b:flatten(rows[a]))
   if(a<numbers.at(b))r.edges.emplace_back(a,numbers.at(b));
  for(Symbol e:flatten(fields[SC_CONTRACT_LABELS])){auto ab=unpack(e);r.contracts.emplace_back(numbers.at(ab.first),numbers.at(ab.second));}
  for(Symbol v:flatten(fields[SC_RING_LABELS]))r.ring.push_back(numbers.at(v));
  return r;
 }
 StructurePaletteInput palette_input(){
  need(palette_queries&&encoding_data,"prepared palette input");
  auto colors=color_input();std::vector<unsigned> indices{0};Symbol tail=data;
  for(unsigned i=0;i<SC_RING_LABELS;++i)tail=unpack(tail).second;
  for(Symbol v:flatten(unpack(tail).first)){unsigned n=numbers.at(v);if(n)indices.push_back(n);}
  for(unsigned v=0;v<colors.names.size();++v)
   if(std::find(indices.begin(),indices.end(),v)==indices.end())indices.push_back(v);
  std::vector<Symbol> names;for(unsigned v:indices)names.push_back(colors.names.at(v));
  return {list(names),indices,laws.at("palette-interval-transport"),laws.at("palette-prefix-transport")};
 }
 Theorem color_query(Symbol f,Symbol a,Symbol b){
  need(color_queries&&encoding_truth&&recording,"semantic query after encoding proof");
  ProofConstructorScope vocabulary;proof_constructors_begin(&vocabulary);
  Theorem result=direct->apply(f,a,b);
  proof_constructors_end(&vocabulary);return result;
 }
 Theorem color_edge(unsigned a,unsigned b,Symbol colors){
  need(color_queries&&encoding_truth&&recording,"semantic coloring after encoding proof");
  ScratchMark mark=theory_scratch_mark();
  ProofConstructorScope vocabulary;proof_constructors_begin(&vocabulary);
   for(Symbol f:{edge_query,contract_query,op[SC_CHECK],op[SC_OPS+AD_CONCLUSION],op[SC_OPS+AD_CONTRACT_SET],
       require_diagram_code_graph(s),require_graph_contract_coloring(s),require_graph_apply(s),require_to_four_color(s)})proof_recipes_add_constructor(f);
  if(!color_template){
   color_template=theory_retain(proof_trans(laws.at("encoding-color-transport"),open(color_rule,X,Y)));
  }
  Symbol u=number(a),v=number(b),indices=value_pair(u,v),packed=value_pair(encoding_data,indices);
  Symbol names=unpack(unpack(encoding_data).second).first;
  Theorem query=evaluate(app(edge_query,encoding_data,indices));
  need(right(query)==boolean.True,"semantic edge query rejected");
  Theorem contracted=direct->apply(contract_query,encoding_data,indices);
  Symbol flag=get_thm(contracted)->out;need(flag==boolean.True||flag==boolean.False,"semantic contraction flag");
  Theorem facts[6]={proof_symm(query),contracted,
   direct->apply(op[SC_AT],names,u),direct->apply(op[SC_AT],names,v),
   proof_as_application(encoding_truth,op[SC_OPS+AD_CONCLUSION],encoding_data,encoding_data),
   proof_as_application(structural_truth,op[SC_CHECK],data,data)};
  // Supply native, kernel-checked readbacks. No host equality between a
  // source vertex label and its decoded name discharges the transport.
  facts[0]=proof_as_application(facts[0],edge_query,encoding_data,indices);
  Theorem t=proof_template_instantiate_facts(color_template,packed,colors,6,facts);
  ThmBody h=*get_thm(theory_node(get_thm(t)->f).definition);
  t=proof_as_application(t,boolean.Impl,h.x,h.y);
  Theorem tt=proof_symm(bool_and_idempotent(boolean.True));
  Theorem premise=proof_trans(tt,proof_congruence(boolean.And,tt,proof_refl(boolean.True)));
  t=bool_apply_implication(t,premise);
  h=*get_thm(theory_node(get_thm(proof_equation(t))->f).definition);
  t=proof_as_application(t,boolean.Impl,h.x,h.y);
  Theorem reverse=logic_eq_symmetry(t),truth;
  if(flag==boolean.True)truth=logic_from_truth(h.x,proof_refl(boolean.True));
  else {reverse=logic_eq_congruence(boolean.Not,reverse,reverse);
   truth=logic_from_truth(h.x,proof_symm(negation[0]));}
  Theorem result=logic_eq_rewrite(truth,reverse);
  proof_constructors_end(&vocabulary);return theory_scratch_return(mark,result);
 }
 ~StructureProof(){
  for(const auto&law:pending_laws)theory_release(law.slot);
  for(auto&entry:model_facts)theory_release(entry.second);
  if(prepared_roots)theory_roots_end(prepared_roots);
  if(color_queries&&recording){for(auto& row:boolean_left)for(Theorem t:row)if(t)theory_release(t);
   for(Theorem t:negation)if(t)theory_release(t);}
  if(color_template)theory_release(color_template);
  if(encoding_truth)theory_release(encoding_truth);
  if(structural_truth)theory_release(structural_truth);
  if(structural_conclusion)theory_release(structural_conclusion);
 }
 void report(bool standalone){
  if(closed_conclusion){std::ofstream out(prefix+".exclusions.json");
   out<<"{\"queries\":"<<exclusion_queries<<",\"closure_calls\":"<<exclusion_calls
      <<",\"admission_fingerprint\":"<<schema_fingerprint(admissions)<<"}\n";
   out.close();need(bool(out),"write exclusion assembly costs");}
  if(direct&&!direct->query_profile().empty()){
   std::ofstream out(prefix+".queries.tsv");out<<"query/result\tmisses\tcalls\tmax_calls\n";
   for(const auto&[name,row]:direct->query_profile())out<<name<<'\t'<<row[0]<<'\t'<<row[1]<<'\t'<<row[2]<<'\n';
  }
  if(direct&&!direct->table_view_profile().empty()){
   std::ofstream out(prefix+".table-views.tsv");out<<"symbol\tlength\tcalls\torigin\n";
   for(const auto&row:direct->table_view_profile())out<<row<<'\n';
   out.close();need(bool(out),"write concrete table provenance");
  }
  if(direct&&!direct->lookup_phase_profile().empty()){
   std::ofstream out(prefix+".lookup-phases.tsv");out<<"phase\tlength\tcalls_per_event\tevents\n";
   for(const auto&[key,n]:direct->lookup_phase_profile())out<<key<<'\t'<<n<<'\n';
   out.close();need(bool(out),"write lookup phase profile");
  }
  if(direct&&!direct->routing_profile().empty()){
   std::ofstream out(prefix+".routing.tsv");out<<"operation\tcaller\tconsumer\taccessor_preparation\tmisses\thits\town_calls\tinclusive_calls\tmax_calls\n";
   for(const auto&[name,row]:direct->routing_profile()){out<<name;for(auto value:row)out<<'\t'<<value;out<<'\n';}
   out.close();need(bool(out),"write routing profile");
  }
  if(direct&&!direct->consumer_profile().empty()){
   std::ofstream out(prefix+".consumers.tsv");out<<"consumer\tentries\town_calls\n";
   for(const auto&[name,row]:direct->consumer_profile())out<<name<<'\t'<<row[0]<<'\t'<<row[1]<<'\n';
   out.close();need(bool(out),"write consumer profile");
  }
  if(direct&&!direct->equality_profile().empty()){
   std::ofstream out(prefix+".equality-costs.tsv");out<<"category/result\tmisses\town_calls\tinclusive_calls\n";
   for(const auto&[name,row]:direct->equality_profile())out<<name<<'\t'<<row[0]<<'\t'<<row[1]<<'\t'<<row[2]<<'\n';
  }
  if(direct&&!direct->profile().empty()){
   std::ofstream out(prefix+".native-costs.tsv");out<<"operation\tmisses\town_calls\tinclusive_calls\n";
   for(const auto&[name,row]:direct->profile())out<<name<<'\t'<<row[0]<<'\t'<<row[1]<<'\t'<<row[2]<<'\n';
  }
  double seconds=std::chrono::duration<double>(Clock::now()-start).count();
#ifdef __linux__
  // Process high-water mark, including preparation/export and any priming
  // evaluator. It is not an incremental continuation-memory measurement.
  struct rusage usage{};
  if(getrusage(RUSAGE_SELF,&usage)==0){
   std::ofstream out(prefix+".resources.json");
   out<<"{\"process_peak_rss_kib\":"<<usage.ru_maxrss<<"}\n";
   out.close();need(bool(out),"write resource report");
  }
#endif
  if(orbit_counts&&!orbit_count_witnesses.empty()){
   std::ofstream out(prefix+".orbit-counts.json");
   out<<"{\"cycles\":"<<orbit_count_witnesses.size()<<",\"prepare_calls\":"<<orbit_prepare_calls
      <<",\"queries\":"<<orbit_count_queries<<",\"query_calls\":"<<orbit_count_calls
      <<",\"verified\":"<<orbit_verified<<"}\n";
   out.close();need(bool(out),"write orbit count report");
  }
  if(!component_costs.empty()){
   std::ofstream out(prefix+".components.tsv");
   for(const auto&[name,cost]:component_costs)out<<name<<'\t'<<cost.first<<'\t'<<cost.second<<'\n';
   out.close();need(bool(out),"write component costs");
  }
  std::ofstream profile(prefix+".costs.tsv");for(auto[f,c]:costs){std::string name=operation.count(f)?std::string(opname(operation[f])):(f==len?"length":f==equality_axioms.Eq?"eq":f==conditional.Ite?"ite":f==boolean.And?"and":f==boolean.Or?"or":f==boolean.Not?"not":"symbol-"+std::to_string(f));profile<<name<<'\t'<<counts[f]<<'\t'<<c<<'\n';}
  if(source_mode){std::ofstream out(prefix+".sources.json");out<<"{\"source_checks\":"<<source_checks<<",\"source_reuses\":"<<source_reuses<<",\"structural_calls\":"<<source_calls<<",\"quiz_local_calls\":"<<quiz_local_calls<<",\"consumer_calls\":"<<source_transport_calls<<",\"shared_readback_hits\":"<<shared_readback_hits<<"}\n";}
  if(direct){std::ofstream out(prefix+".direct.json");out<<"{\"preparation\":"<<direct_stats.preparation<<",\"applications\":"<<direct_stats.applications<<",\"compositions\":"<<direct_stats.compositions<<",\"selections\":"<<direct_stats.selections<<",\"hits\":"<<direct_stats.hits<<",\"invariant_uses\":"<<direct_stats.invariant_uses<<",\"external_hits\":"<<direct_stats.external_hits<<",\"programs\":"<<direct_stats.programs<<",\"cache\":"<<direct_stats.cache<<",\"verified_list_recipes\":"<<direct_stats.verified_list_recipes<<",\"lookup_preparation\":"<<direct_stats.lookup_preparation<<",\"table_view_calls\":"<<direct_stats.table_view_calls<<",\"table_lookup_calls\":"<<direct_stats.table_lookup_calls<<",\"table_lookups\":"<<direct_stats.table_lookups<<",\"table_views\":"<<direct_stats.table_views<<",\"sorted_view_preparation\":"<<direct_stats.sorted_view_preparation<<",\"sorted_view_queries\":"<<direct_stats.sorted_view_queries<<",\"sorted_view_builds\":"<<direct_stats.sorted_view_builds<<",\"membership_witnesses\":"<<direct_stats.membership_witnesses<<",\"membership_calls\":"<<direct_stats.membership_calls<<",\"membership_preparation\":"<<direct_stats.membership_preparation<<",\"runtime_unfolds\":0}\n";}
  if(direct){
   std::ofstream out(prefix+".cache-trim.tsv");
   out<<"full_scans\tincremental_scans\tvisited_entries\n"
      <<direct_stats.trim_full_scans<<'\t'<<direct_stats.trim_incremental_scans<<'\t'<<direct_stats.trim_visits<<'\n';
   out.close();need(bool(out),"write cache trim counts");
  }
  size_t conditional_schemas=0;for(const auto& law:pending_laws)if(law.conditional)++conditional_schemas;
  std::ofstream report(prefix+".json");report<<"{\"cases\":"<<(family?cases.size():1)<<",\"scope\":\""<<(query_laws_only?"summary queries: ordinary finitary proofs, including model adapters":summary_laws_only?"summary construction and concatenation: ordinary finitary proofs":map_laws_only?"list-map specializations: ordinary finitary proofs":bulk_laws_only?"bulk specializations and readback: ordinary finitary proofs":laws_only?"finitary library: no experimental admissions":"experimental: remaining fixed generic schemas admitted, no concrete facts admitted")<<"\",\"admissions\":"<<admissions.size()<<",\"schema_count\":"<<admissions.size()+pending_laws.size()<<",\"proved_schemas\":"<<pending_laws.size()<<",\"conditional_schemas\":"<<conditional_schemas<<",\"foundation_schemas\":"<<pending_laws.size()-conditional_schemas<<",\"schema_preparation\":"<<schema_preparation<<",\"input_preparation\":"<<input_preparation<<",\"generated\":"<<generated<<",\"exported\":"<<(standalone?std::to_string(record_proof_steps()):"null")<<",\"constant_calls\":"<<constant_calls<<",\"boolean_preparation\":"<<boolean_preparation<<",\"benchmark_calls\":"<<benchmark_calls<<",\"evaluation_calls\":"<<evaluation_calls<<",\"component_calls\":"<<component_calls<<",\"encoding_calls\":"<<encoding_calls<<",\"cells\":"<<cells<<",\"cache_hits\":"<<hits<<",\"cache_trims\":"<<cache_trims<<",\"cache_released\":"<<cache_released<<",\"slots\":"<<get_thm_used_space()<<",\"seconds\":"<<seconds<<"}\n";report.close();need(bool(report),"write report");
  std::cout<<(family?family->name:"Structural")<<" certificate: generated="<<generated<<" exported="<<(standalone?std::to_string(record_proof_steps()):"shared")<<" seconds="<<seconds<<" cases="<<(family?cases.size():1)<<" fixed schemas="<<admissions.size()<<std::endl;
 }
};
StructureProof* structure_prepare(DefinitionState*s,TheoremMetadata&m,const std::string& input,
 const std::string& prefix,bool balanced,bool encoding,Symbol code,Symbol contracts,
 const std::string& file,const std::string& output,bool direct,bool sparse,bool indexed,bool color_queries,bool palette_queries,StructureAdmission shared){
 auto*p=new StructureProof(s,m,prefix,balanced,encoding,nullptr,sparse,indexed,direct||sparse||indexed,0,color_queries,palette_queries,shared);p->encoding_file=file;p->write_encoding=output;
 p->supplied_code=code;p->supplied_contracts=contracts;if(direct||sparse||indexed)p->enable_direct();p->prepare(input);p->pin_prepared();return p;
}
StructureProof* structure_prepare_graph_schemas(DefinitionState*s,TheoremMetadata&m,const std::string&prefix,StructureAdmission shared){
 auto*p=new StructureProof(s,m,prefix,true,true,nullptr,false,false,true,0,true,true,shared);
 p->enable_direct();p->pin_prepared();return p;
}
void structure_prepare_graph_data(StructureProof*p,const std::string&input,Symbol code,Symbol contracts){
 p->need(!p->recording&&!p->data,"graph input loaded once before proof");
 p->supplied_code=code;p->supplied_contracts=contracts;p->prepare(input);
 theory_roots_end(p->prepared_roots);p->prepared_roots=nullptr;p->pin_prepared();
}
Symbol structure_challenge(const StructureProof*p){return p->challenge;}
Symbol structure_exclusion_challenge(DefinitionState*s,TheoremMetadata&m,const std::string&input){
 StructureProof value(s,m);
 Symbol forwards=0,backwards=0,np=0,fp=0;
 Symbol data=value.tuple(value.read_structure(input,forwards,backwards,np,fp));
 return definition_unary(s,require_configuration_excluded(s),data);
}
Symbol structure_closed_fixture_challenge(DefinitionState*s,TheoremMetadata&m,const std::string&input,
                                         const GroundCheckFamily& family){
 StructureProof value(s,m,&family);
 std::ifstream in(input);
 std::string magic,extra;
 unsigned count;
 value.need(bool(in>>magic>>count)&&magic==family.header&&count==1,"single closed fixture header");
 Symbol data=value.read(in);
 value.need(!(in>>extra)&&in.eof(),"trailing closed fixture input");
 if(family.closed_result)return family.closed_result(s,&value,data);
 ThmBody implication;
 Symbol conclusion=family.require(s,family.conclusion);
 value.need(definition_body(s,conclusion,&implication)&&implication.f==boolean.Impl,
            "closed fixture conclusion definition");
 return definition_unary(s,implication.y,data);
}
size_t structure_schema_count(const StructureProof*p){return p->admissions.size()+p->pending_laws.size();}
size_t structure_admission_count(const StructureProof*p){return p->admissions.size();}
Theorem structure_prove(StructureProof*p){return p->prove();}
StructureColorInput structure_color_input(StructureProof*p){return p->color_input();}
StructureOccurrenceInput structure_occurrence_input(StructureProof*p){
 p->need(p->color_queries&&p->encoding_data,"prepared occurrence input");
 return {p->data,p->encoding_data,p->structural_truth,p->structural_conclusion,p->encoding_truth};
}
Theorem structure_color_edge(StructureProof*p,unsigned a,unsigned b,Symbol colors){return p->color_edge(a,b,colors);}
StructurePaletteInput structure_palette_input(StructureProof*p){return p->palette_input();}
Symbol structure_color_number(StructureProof*p,unsigned n){return p->number(n);}
Theorem structure_color_query(StructureProof*p,Symbol f,Symbol a,Symbol b){return p->color_query(f,a,b);}
void structure_report(StructureProof*p,bool standalone){p->report(standalone);}
void structure_allow_temporary_collection(StructureProof*p){
 theory_require(p&&p->family&&!p->recording,"collection boundary before sequential presentation replay");
 p->collection_boundary=true;
}
StructureSourceStore::~StructureSourceStore(){for(auto [s,t]:facts){(void)s;theory_release(t);}for(auto [k,t]:readbacks){(void)k;theory_release(t);}}
Theorem StructureSourceStore::readback(Symbol f,Symbol a,Symbol b)const{auto i=readbacks.find({f,a,b});return i==readbacks.end()?0:i->second;}
void StructureSourceStore::remember(Theorem t){ThmBody h=*get_thm(t);auto key=std::array<Symbol,3>{h.f,h.x,h.y};if(readbacks.size()<16384&&!readbacks.count(key))readbacks.emplace(key,theory_retain(t));}
Theorem StructureSourceStore::get(Symbol s)const{auto i=facts.find(s);return i==facts.end()?0:i->second;}
void StructureSourceStore::add(Symbol operation,Theorem t,bool indexed){
 ThmBody h=*get_thm(t);
 theory_require(h.out==boolean.True&&h.f==operation&&h.x==h.y,"shared structure fact");
 auto first=[](Symbol v){auto d=theory_node(v).definition;theory_require(d,"source witness definition");ThmBody p=*get_thm(d);theory_require(p.f==boolean.Pair,"source witness pair");return p.x;};
 Symbol source=indexed?first(first(h.x)):h.x;
 if(!facts.count(source))facts.emplace(source,theory_retain(t));
}
void structure_set_source_store(StructureProof*p,StructureSourceStore*store){p->need(!p->recording,"attach source store before proof");p->source_store=std::getenv("UM4CT_NO_SHARED_READBACKS")?nullptr:store;}
void structure_destroy(StructureProof*p){delete p;}
void structure_lookup_benchmark(StructureProof*p,unsigned n){p->need(n>=2&&n<=4096,"lookup benchmark range");p->lookup_benchmark=n;}
void structure_fold_benchmark(StructureProof*p,unsigned n){p->need(n>=2&&n<=16384,"fold benchmark range");p->fold_benchmark=n;}
Theorem ground_check_equation(StructureProof*p,const char*name,Symbol a,Symbol b){
 p->need(p->recording&&p->direct&&p->family&&p->family->semantic_operations,"semantic rule outside native proof");
 ScratchMark mark=theory_scratch_mark();uint64_t before=record_proof_input_steps();
 Theorem result=p->direct->equation(name,a,b);ThmBody h=*get_thm(result);
 p->need(h.out==boolean.True&&p->semantic_ops.count(h.f),"semantic rule did not establish its conclusion");
 auto key=std::make_tuple(h.f,h.x,h.y);auto hit=p->semantic_facts.find(key);
 if(hit==p->semantic_facts.end())hit=p->semantic_facts.emplace(key,theory_retain(result)).first;
 theory_scratch_reset(mark);
 auto&cost=p->component_costs[name];++cost.first;cost.second+=record_proof_input_steps()-before;
 return hit->second;
}
Theorem ground_check_apply(StructureProof*p,Symbol f,Symbol a,Symbol b){p->need(p->recording&&p->direct,"native application outside proof");return p->direct->apply(f,a,b);}
Theorem ground_check_symbolic_law(StructureProof*p,const char*name){
 p->need(p->recording&&p->laws.count(name),"undeclared symbolic schema");
 return p->laws.at(name);
}
Theorem ground_check_publish(StructureProof*p,Theorem t){
 p->need(p->recording&&p->direct,"semantic publication outside native proof");
 ThmBody h=*get_thm(t);
 p->need(h.out==boolean.True&&p->semantic_ops.count(h.f),"invalid native semantic conclusion");
 auto key=std::make_tuple(h.f,h.x,h.y);auto hit=p->semantic_facts.find(key);
 if(hit==p->semantic_facts.end())hit=p->semantic_facts.emplace(key,theory_retain(t)).first;
 return hit->second;
}
Theorem ground_check_native_rule(StructureProof*p,const char*name,Symbol a,Symbol b){p->need(p->recording&&p->direct,"native rule outside proof");try{return p->direct->equation(name,a,b);}catch(const std::exception&e){throw std::runtime_error(std::string(name)+": "+e.what());}}
Theorem ground_check_unconstrained_offset(StructureProof*p,Symbol f,Symbol a,Symbol b){
 p->need(p->recording&&p->direct,"offset recipe outside proof");
 return p->direct->unconstrained_offset(f,a,b);
}
Symbol ground_check_operation(StructureProof*p,unsigned i){p->need(p->family&&i<p->family->count,"semantic operation index");return p->op[SC_OPS+i];}
Symbol ground_check_number(StructureProof*p,unsigned n){return p->number(n);}
unsigned ground_check_natural(StructureProof*p,Symbol v){auto it=p->numbers.find(v);p->need(it!=p->numbers.end(),"expected encoded natural");return it->second;}
Symbol ground_check_make_list(StructureProof*p,const std::vector<Symbol>&v){return p->list(v);}
Symbol ground_check_make_pair(StructureProof*p,Symbol a,Symbol b){Symbol v=p->pair(a,b);p->values.insert(v);return v;}
void ground_check_share_model_inputs(StructureProof*p,const std::vector<Symbol>&inputs){
 if(p->source_store)for(Symbol s:inputs)p->source_store->model_input(s);
}
Theorem ground_check_model_fact(StructureProof*p,ThmBody want){
 auto i=p->model_facts.find({want.out,want.f,want.x,want.y});
 Theorem t=i==p->model_facts.end()?0:i->second;
 if(!t&&p->source_store)t=p->source_store->readback(want.f,want.x,want.y);
 if(!t)return 0;
 ThmBody h=*get_thm(t);
 return h.out==want.out&&h.f==want.f&&h.x==want.x&&h.y==want.y?t:0;
}
void ground_check_remember_model_fact(StructureProof*p,Theorem t){
 ThmBody h=*get_thm(t);auto key=std::array<Symbol,4>{h.out,h.f,h.x,h.y};
 if(p->model_facts.size()<16384&&!p->model_facts.count(key))p->model_facts.emplace(key,theory_retain(t));
 if(p->source_store)p->source_store->remember(t);
}
Theorem ground_check_deferred_value(StructureProof*p,Symbol f,Symbol a,Symbol b){
 p->need(p->family&&p->family->deferred_value&&p->family->deferred_value(p->s,f),"unregistered deferred value");
 Symbol v=term(f,a,b);p->constant(v);p->values.insert(v);
 return theory_node(v).definition;
}
DefinitionState* ground_check_definitions(StructureProof*p){return p->s;}
bool ground_check_semantic_enabled(StructureProof*p){return p->family&&p->family->semantic_bounds;}
void ground_check_note_cost(StructureProof*p,const char*name,uint64_t calls){auto&c=p->component_costs[name];++c.first;c.second+=calls;}
void ground_check_release_semantic(StructureProof*p,const std::vector<Symbol>&v){
 p->need(p->recording&&p->direct,"semantic scope outside proof");std::set<Symbol>ops(v.begin(),v.end());
 p->direct->forget_external(ops);
 for(Symbol f:ops){auto i=p->semantic_facts.lower_bound({f,0,0});
  while(i!=p->semantic_facts.end()&&std::get<0>(i->first)==f){theory_release(i->second);i=p->semantic_facts.erase(i);}
 }
}
Symbol ground_check_pair_item(StructureProof*p,Symbol v,bool second){auto pair=p->unpack(v);return second?pair.second:pair.first;}
std::vector<Symbol> ground_check_list(StructureProof*p,Symbol v){return p->flatten(v);}
void ground_check_derive(StructureProof*p,const char*name,Symbol v){p->derive(name,v);}
void ground_check_trim(StructureProof*p,const unsigned*ops,unsigned count){p->trim(ops,count);}
void ground_check_require_true(StructureProof*p,unsigned i,Symbol v){
 p->need(p->family&&i<p->family->count,"component operation range");
 uint64_t before=record_proof_input_steps();
 Theorem t=p->evaluate(p->u(p->op[SC_OPS+i],v));
 p->need(p->right(t)==boolean.True,"component alignment rejected");
 auto&cost=p->component_costs[std::string("check:")+p->family->opname(i)];++cost.first;cost.second+=record_proof_input_steps()-before;
}
void ground_check_prepare_fold(StructureProof*p,unsigned i,Symbol data,unsigned count,
 const unsigned*keep,unsigned keep_count){
 if(!p->direct)return; // The legacy evaluator remains a comparison backend.
 unsigned row,mode;
 p->need(p->family&&i<p->family->count&&p->family->fold(i,&row,&mode)&&mode==0,
         "incremental check needs a conjunction fold");
 if(Theorem known=p->direct->cached(p->op[SC_OPS+i],p->number(count),data)){
  p->need(get_thm(known)->out==boolean.True,"cached incremental component rejected");return;
 }
 uint64_t before=record_proof_input_steps();
 bool trace=std::getenv("UM4CT_TRACE_COMPONENTS")!=nullptr;
 for(unsigned n=0;;){
  if(trace){auto stats=p->direct->stats();
   std::cerr<<"Incremental "<<p->family->opname(i)<<' '<<n<<'/'<<count
    <<" calls="<<record_proof_input_steps()<<" cache="<<stats.cache
    <<" owned="<<stats.owned_theorems<<" views="<<stats.complete_views
    <<" index-counts="<<stats.index_counts<<" symbols="<<get_last_const()
    <<" reserved="<<theory_reserved_count()<<" slots="<<get_thm_used_space()<<std::endl;
  }
  const auto phase_start=trace?std::clock():0;
  const auto calls_start=trace?record_proof_input_steps():0;
  ScratchMark mark=theory_scratch_mark();
  Theorem fact=p->direct->apply(p->op[SC_OPS+i],p->number(n),data);
  p->need(get_thm(fact)->out==boolean.True,"incremental component rejected");
  const auto applied=trace?std::clock():0;
  theory_scratch_reset(mark);
  const auto reset=trace?std::clock():0;
  p->trim(keep,keep_count);
  if(trace){const auto trimmed=std::clock();
   std::cerr<<"Incremental timing "<<p->family->opname(i)<<' '<<n<<'/'<<count
    <<" calls="<<record_proof_input_steps()-calls_start
    <<" apply_cpu="<<double(applied-phase_start)/CLOCKS_PER_SEC
    <<" scratch_cpu="<<double(reset-applied)/CLOCKS_PER_SEC
    <<" trim_cpu="<<double(trimmed-reset)/CLOCKS_PER_SEC<<std::endl;
  }
  theory_report_slots(p->family->opname(i),n);
  if(n==count)break;
  n+=std::min(32u,count-n);
 }
 auto&cost=p->component_costs[std::string("fold:")+p->family->opname(i)];
 ++cost.first;cost.second+=record_proof_input_steps()-before;
}
StructureProof* structure_prepare_laws(DefinitionState*s,TheoremMetadata&m,const std::string&prefix,unsigned suite){
 auto*p=new StructureProof(s,m,prefix,true,true,nullptr,true,true,true,suite);
 p->challenge=p->laws_target(0,p->pending_laws.size());p->pin_prepared();return p;
}
StructureProof* ground_check_prepare(DefinitionState*s,TheoremMetadata&m,const std::string&input,const std::string&prefix,const GroundCheckFamily*f,bool direct,StructureAdmission shared){
 auto*p=new StructureProof(s,m,prefix,true,false,f,false,false,direct,0,false,false,shared);if(direct)p->enable_direct();p->prepare(input);p->pin_prepared();return p;
}
StructureProof* ground_check_prepare_deferred(DefinitionState*s,TheoremMetadata&m,const std::string&input,const std::string&prefix,const GroundCheckFamily*f,Symbol expected,StructureAdmission shared){
 auto*p=new StructureProof(s,m,prefix,true,false,f,false,false,true,0,false,false,shared);
 p->enable_direct();p->challenge=expected;p->deferred_input=input;p->pin_prepared();return p;
}
GroundQueryScope::GroundQueryScope(StructureProof*p,std::function<Theorem(Symbol,Symbol,Symbol)> q):p(p),previous(std::move(p->query_override)){
 p->query_override=std::move(q);
}
GroundQueryScope::~GroundQueryScope(){p->query_override=std::move(previous);}

#include "prover/core/checkpoint-io.h"
bool StructureSourceStore::checkpoint(FILE*f,bool writing){
 if(!checkpoint_header(f,"sources-1",writing))return false;
 uint64_t n=facts.size(),r=readbacks.size(),m=model_inputs.size();
 if(!CP_VALUE(f,n,writing)||!CP_VALUE(f,r,writing)||!CP_VALUE(f,m,writing)||
    n>get_thm_used_space()||r>16384||m>16384)return false;
 if(writing){
  for(const auto&entry:facts){Symbol s=entry.first;Theorem t=entry.second;if(!CP_VALUE(f,s,true)||!CP_VALUE(f,t,true))return false;}
  for(const auto&entry:readbacks){auto k=entry.first;Theorem t=entry.second;if(!CP_ARRAY(f,k.data(),3,true)||!CP_VALUE(f,t,true))return false;}
  for(Symbol s:model_inputs)if(!CP_VALUE(f,s,true))return false;
 }else{
  if(!facts.empty()||!readbacks.empty()||!model_inputs.empty())return false;
  for(uint64_t i=0;i<n;++i){Symbol s;Theorem t;
   if(!CP_VALUE(f,s,false)||!CP_VALUE(f,t,false)||s>get_last_const()||!t||t>=get_thm_used_space()||!theory_is_reserved(t))return false;
   ThmBody h=*get_thm(t);if(h.out!=boolean.True||h.x!=h.y||facts.count(s))return false;
   facts.emplace(s,t);
  }
  for(uint64_t i=0;i<r;++i){std::array<Symbol,3> k;Theorem t;
   if(!CP_ARRAY(f,k.data(),3,false)||!CP_VALUE(f,t,false)||!t||t>=get_thm_used_space()||!theory_is_reserved(t))return false;
   ThmBody h=*get_thm(t);if(h.f!=k[0]||h.x!=k[1]||h.y!=k[2]||readbacks.count(k))return false;
   readbacks.emplace(k,t);
  }
  for(uint64_t i=0;i<m;++i){Symbol s;if(!CP_VALUE(f,s,false)||s>get_last_const()||!model_inputs.insert(s).second)return false;}
 }return true;
}
