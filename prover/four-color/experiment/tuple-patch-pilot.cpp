/* Pair-tree transport pilot, NOT a graph-invariant or 4CT proof.
 * Raw pair mode has no new admissions. Numbered mode explicitly supplies
 * the same 23 fixed table/arithmetic background rules as StructureProof.
 * Input: UM4CT-TUPLE-PATCH-1, record count; each record is
 * R depth [2^depth source values] index expectedValue, or
 * W depth [source values] count [index value]* [2^depth expected values].
 * P depth [source] length index expected reads a logical prefix (numbered).
 * F depth [source] length [expected values] materializes its canonical list.
 * Payloads may also be X/Y for symbolic regression cases. */
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <chrono>
#include <sys/resource.h>
#include "definitions/four-color/bit-tuple.h"
#include "definitions/four-color/tuple-patch.h"
#include "prover/four-color/tuple-patch.h"
#include "tuple-numbering.h"
extern "C" {
#include "definitions/numerals.h"
#include "prover/core/setup.h"
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
#include "prover/logic/eq.h"
#include "axiom-declarations.h"
#include "snapshot.h"
}
namespace {
void need(bool ok,const char*m){if(!ok)throw std::runtime_error(m);}
unsigned integer(std::istream&in){unsigned long long n;need(bool(in>>n)&&n<=65536,"invalid bounded input integer");return n;}
Symbol value(DefinitionState*s,std::istream&in,TupleNumbering*numbers){
 std::string word;need(bool(in>>word),"missing tuple value");
 if(word=="X")return X;
 if(word=="Y")return Y;
 uint64_t n=0;for(char c:word){need(c>='0'&&c<='9',"invalid tuple numeral");n=10*n+unsigned(c-'0');need(n<=65536,"tuple numeral bound");}
 return numbers?numbers->number(n):definition_numeral_u64(s,n);
}
struct Case {char kind;Symbol f,source,values,want,application,claim,view,semantic,raw_want;unsigned index;Theorem table;};
Symbol tree(DefinitionState*s,std::istream&in,unsigned n,TupleNumbering*numbers){
 std::vector<Symbol> v;for(unsigned i=0;i<n;++i)v.push_back(value(s,in,numbers));
 return fourcolor::bit_tuple(s,v);
}
Symbol claims(DefinitionState*s,const std::vector<Case>&v,size_t lo,size_t hi){
 if(hi-lo==1)return v[lo].claim;
 size_t mid=(lo+hi)/2;Symbol a=claims(s,v,lo,mid),b=claims(s,v,mid,hi);
 return definition_term(s,boolean.And,a,b);
}
Theorem join(Symbol f,const std::vector<Theorem>&v,size_t lo,size_t hi,Theorem tt){
 if(hi-lo==1)return v[lo];
 ThmBody h=*get_thm(theory_node(f).definition);size_t mid=(lo+hi)/2;
 Theorem a=join(h.x,v,lo,mid,tt),b=join(h.y,v,mid,hi,tt),t=theory_scratch_reserve(1);
 need(rule_substitute2(theory_node(f).definition,a,b,tt,t),"join native claims");return t;
}
}
int main(int argc,char**argv){try{
 need(argc>=3,"Usage: tuple-patch-pilot INPUT PREFIX [--cold] [--numbered|--successor-values|--numeric-writes]");
 bool cold=false,numbered=false,successors=false,numeric_writes=false,eager_views=false;
 for(int i=3;i<argc;++i){std::string option=argv[i];
  if(option=="--cold")cold=true;
  else if(option=="--numbered")numbered=successors=true;
  else if(option=="--successor-values")successors=true;
  else if(option=="--numeric-writes")numeric_writes=numbered=successors=true;
  else if(option=="--eager-patch-views")eager_views=true;
  else need(false,"unknown option");
 }
 std::ifstream in(argv[1]);need(bool(in),"cannot open tuple input");std::string magic;in>>magic;
 need(magic=="UM4CT-TUPLE-PATCH-1","wrong tuple input header");
 unsigned count=integer(in);need(count&&count<=8192,"tuple record count");
 need(init(),"kernel init");axioms_init();TheoremMetadata metadata{};
 size_t n;const AxiomIdentifier*ids=axiom_identifiers(&n);
 for(size_t i=0;i<n;++i)if(!ids[i].theorem)need(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation metadata");
 prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
 proof_recipes_begin_standard(8192,false);
 // Only the numbered experiment supplies the same fixed mathematical rules
 // as StructureProof. No input record/index is available to this callback.
 std::unique_ptr<TupleNumbering> numbers;
 if(successors)numbers=std::make_unique<TupleNumbering>(s,[&](const char*,Symbol a,Symbol b){
  Theorem t=theory_reserve(1);need(_set_thm(a,b,X,Y,t),"fixed table background");return t;
 },numeric_writes);
 if(eager_views){need(numbers!=nullptr,"eager view control requires numeric mode");numbers->eager_patch_views();}
 TheoryBudget budget;
 // Count challenge definitions separately, including all intermediate data.
 // They are in the dump, not free unreported work in the proof certificate.
 FILE*preparation=tmpfile();need(preparation&&record_proof_begin_raw(preparation),"count declaration work");
 theory_budget_begin(&budget,"tuple declarations",X,Y,6000000,0);
 uint64_t program_declarations=0;
 std::vector<Case> cases;
 for(unsigned j=0;j<count;++j){
  Case c{};in>>c.kind;unsigned depth=integer(in);need(depth<=12,"tuple depth limit");
  c.source=tree(s,in,1u<<depth,numbers.get());
  if(c.kind=='R'||c.kind=='P'){
   unsigned length=c.kind=='P'?integer(in):1u<<depth;
   need(length<=(1u<<depth),"tuple view length");need(c.kind!='P'||numbered,"prefix reads require --numbered");
   unsigned index=integer(in);need(c.kind=='P'||index<(1u<<depth),"tuple read index");c.f=X;c.index=index;
   uint64_t start=record_proof_input_steps();
   if(numbered){c.view=numbers->view(depth,length);c.f=numbers->at();c.values=numbers->number(index);}
   else {for(unsigned bit=depth;bit--;)c.f=definition_unary(s,(index>>bit)&1?boolean.P1:boolean.P0,c.f);c.values=c.source;}
   program_declarations+=record_proof_input_steps()-start;
   c.want=value(s,in,numbers.get());
  }else if(c.kind=='F'){
   need(numbered,"final views require --numbered");unsigned length=integer(in);
   need(length<=(1u<<depth),"final view length");
   c.f=numbers->view(depth,length);c.values=c.source;
   std::vector<Symbol> expected;
   for(unsigned i=0;i<length;++i)expected.push_back(value(s,in,numbers.get()));
   c.want=numbers->list(expected);
  }else{
   need(c.kind=='W',"tuple record kind");unsigned k=integer(in);
   need(k<=(1u<<depth),"too many writes");std::vector<unsigned> positions;std::vector<Symbol> values;
   for(unsigned i=0;i<k;++i){positions.push_back(integer(in));values.push_back(value(s,in,numbers.get()));}
   uint64_t start=record_proof_input_steps();c.f=fourcolor::tuple_patch(s,depth,positions);
   program_declarations+=record_proof_input_steps()-start;
   c.values=fourcolor::tuple_patch_values(s,depth,positions,values);
   c.want=tree(s,in,1u<<depth,numbers.get());
   if(numeric_writes){
    c.semantic=numbers->patch_program(depth,positions);c.raw_want=c.want;
    Symbol view=numbers->patch_view(c.semantic);
    c.want=definition_fresh(s,view,c.raw_want,c.raw_want);
    c.table=theory_node(c.want).definition;
   }
  }
  // Keep the operation unevaluated in the challenge, even when the ordinary
  // term constructor could reduce a one-level projection immediately.
  Symbol source=c.view?definition_unary(s,c.view,c.source):c.source;
  if(c.view){
   // Retain the exact folded table application, including a possible constant
   // application. Its native definition avoids silently switching aliases.
   ThmBody h=*get_thm(theory_node(source).definition);
   if(h.f!=c.view||h.x!=c.source||h.y!=c.source)source=definition_fresh(s,c.view,c.source,c.source);
   c.table=theory_node(source).definition;
  }
  c.application=definition_fresh(s,c.semantic?c.semantic:c.f,source,c.values);
  c.claim=definition_term(s,equality_axioms.Eq,c.want,c.application);cases.push_back(c);
 }
 std::string extra;need(!(in>>extra),"trailing tuple data");Symbol challenge=claims(s,cases,0,cases.size());
 theory_budget_end(&budget);
 need(record_proof_end(),"finish declaration count");uint64_t declarations=record_proof_input_steps();need(!fclose(preparation),"close declaration counter");
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",challenge);
 std::string prefix=argv[2];FILE*dump=fopen((prefix+".umd").c_str(),"wb");need(dump,"open tuple dump");
 bool ok=dump_theorem_snapshot_metadata(dump,&metadata);int closed=fclose(dump);need(ok&&!closed,"write tuple dump");
 FILE*proof=fopen((prefix+".ump").c_str(),"wb");need(proof&&record_proof_begin(proof),"begin tuple proof");
 need(declarations<6000000,"tuple declaration budget exhausted");
 theory_budget_begin(&budget,"tuple transport pilot",X,Y,6000000-declarations,0);
 auto started=std::chrono::steady_clock::now();
 if(numbered)numbers->start();
 uint64_t reads=0,writes=0,views=0,closure=0;size_t peak=0;
 fourcolor::TuplePatchProof evaluator;std::vector<Theorem> facts;
 for(const Case&c:cases){
  ScratchMark mark=theory_scratch_mark();uint64_t start=record_proof_input_steps();
  uint64_t prep=numbers?numbers->preparation:0;
  uint64_t patch_prep=numbers?numbers->patch_preparation:0;
  Theorem t=c.kind=='F'?numbers->materialize(c.f,c.source,evaluator):
            c.view?numbers->read(c.table,c.index,evaluator):evaluator.apply(c.f,c.source,c.values);
  if(c.semantic){
   need(get_thm(t)->out==c.raw_want,"tuple certificate rejected (raw patch value)");
   t=numbers->write(c.semantic,t,c.table,evaluator);
  }
  need(get_thm(t)->out==c.want,"tuple certificate rejected (expected value)");
  (c.kind=='F'?views:c.kind=='W'?writes:reads)+=record_proof_input_steps()-start-(numbers?numbers->preparation-prep+numbers->patch_preparation-patch_prep:0);peak=std::max(peak,evaluator.retained());
  start=record_proof_input_steps();Theorem exact=theory_scratch_reserve(3);
  ThmBody actual=*get_thm(t),decl=*get_thm(theory_node(c.application).definition);
  if(actual.f!=decl.f||actual.x!=decl.x||actual.y!=decl.y){
   std::cerr<<"native claim mismatch: actual "<<actual.out<<'='<<actual.f<<' '<<actual.x<<' '<<actual.y
            <<" declared "<<decl.out<<'='<<decl.f<<' '<<decl.x<<' '<<decl.y<<'\n';
   need(false,"tuple native endpoint");
  }
  unique_out(t,theory_node(c.application).definition,exact,exact+1);
  Theorem eq=proof_equation(eq_introduce(exact));
  need(get_thm(eq)->f==c.claim,"tuple claim endpoint");facts.push_back(theory_retain(eq));
  closure+=record_proof_input_steps()-start;theory_scratch_reset(mark);if(cold)evaluator.clear();
 }
 uint64_t start=record_proof_input_steps();
 Theorem tt=proof_instantiate(boolean.identity,boolean.True,Y);
 tt=proof_as_application(proof_equation(tt),boolean.And,boolean.True,boolean.True);
 Theorem final=join(challenge,facts,0,facts.size(),tt);
 axioms_copy_theorem(final,theory_scratch_reserve(1));
 closure+=record_proof_input_steps()-start;
 theory_budget_end(&budget);
 need(record_proof_end(),"finish tuple proof");need(!fclose(proof),"close tuple proof");
 double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();
 struct rusage usage{};need(!getrusage(RUSAGE_SELF,&usage),"process resource report");
 std::ofstream report(prefix+".json");report<<"{\"records\":"<<cases.size()<<",\"declaration_calls\":"<<declarations
  <<",\"program_declaration_calls\":"<<program_declarations
  <<",\"reads\":"<<reads<<",\"updates\":"<<writes<<",\"final_views\":"<<views<<",\"claim_closure\":"<<closure
  <<",\"fixed_background_rules\":"<<(numbers?numbers->assumptions:0)
  <<",\"numbering_initialization\":"<<(numbers?numbers->initialization:0)
  <<",\"accessor_preparation\":"<<(numbers?numbers->preparation:0)
  <<",\"accessor_count\":"<<(numbers?numbers->accessor_count():0)
  <<",\"patch_preparation\":"<<(numbers?numbers->patch_preparation:0)
  <<",\"patch_schema_count\":"<<(numbers?numbers->patch_count():0)
  <<",\"export_finalization\":"<<record_proof_input_steps()-reads-writes-views-closure-(numbers?numbers->initialization+numbers->preparation+numbers->patch_preparation:0)
  <<",\"generated\":"<<record_proof_input_steps()<<",\"exported\":"<<record_proof_steps()<<",\"peak_cached_facts\":"<<peak
  <<",\"proof_seconds\":"<<seconds<<",\"process_peak_rss_kib\":"<<usage.ru_maxrss
  <<",\"theorem_space\":"<<get_thm_used_space()<<"}\n";
 report.close();need(bool(report),"write tuple report");
 for(Theorem t:facts)theory_release(t);
 return 0;
}catch(const std::exception&e){std::cerr<<"tuple-patch-pilot: "<<e.what()<<'\n';return 1;}}
