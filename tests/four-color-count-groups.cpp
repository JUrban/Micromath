#include "prover/four-color/experiment/scalar-count.h"
#include <chrono>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
#include <sys/resource.h>
extern "C" {
#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/core/library.h"
#include "prover/core/definition-state.h"
#include "prover/core/lemma-store.h"
#include "prover/four-color/structural-laws.h"
#include "prover/logic/bool.h"
#include "axiom-declarations.h"
#include "theorem-dump.h"
#include "snapshot.h"
}
int main(int argc,char**argv){
 if(argc!=3){std::cerr<<"Usage: count-groups INPUT PREFIX\n";return 2;}
 theory_require(init(),"kernel initialization");axioms_init();proof_recipes_begin_standard(2048,false);
 TheoremMetadata metadata{};size_t identifiers;const AxiomIdentifier*ids=axiom_identifiers(&identifiers);
 for(size_t i=0;i<identifiers;++i)if(!ids[i].theorem)theory_require(theorem_metadata_add_symbol_id(&metadata,ids[i].key,ids[i].value),"foundation symbols");
 prover_library_attach(&metadata);DefinitionState*s=prover_definitions_begin(&metadata);
 fourcolor::CubeFacts cubes;
 std::ifstream input(argv[1]);std::string header;unsigned n,m,g;
 input>>header>>n>>m>>g;theory_require(input&&header=="MM4CT-COUNT-GROUPS-1"&&n&&n<=1024&&m<=16384&&g&&g<=1024,"count group header");
 std::map<int,Symbol> atoms;auto atom=[&](int i){auto it=atoms.find(i);if(it!=atoms.end())return it->second;
  theory_require(i>0&&i<=4096,"group variable range");Symbol v=X;for(unsigned j=unsigned(i);j>1;j>>=1)v=unary((j&1)?boolean.P1:boolean.P0,v);
  v=unary(boolean.P1,v);atoms[i]=v;return v;};
 std::vector<Symbol> roots;
 for(unsigned i=0;i<n;++i){unsigned size;input>>size;theory_require(input&&size&&size<=256,"count cube size");std::vector<Symbol> leaves;
  for(unsigned j=0;j<size;++j){int lit;input>>lit;theory_require(input&&lit&&lit>=-4096&&lit<=4096,"count literal");Symbol v=atom(lit<0?-lit:lit);leaves.push_back(lit<0?unary(boolean.Not,v):v);}
  roots.push_back(cubes.cube(leaves));}
 std::vector<std::tuple<unsigned,unsigned,Symbol>> pairs;
 for(unsigned i=0;i<m;++i){unsigned a,b,v;input>>a>>b>>v;theory_require(input&&a<n&&b<n&&v&&v<=4096,"count conflict");pairs.emplace_back(a,b,atom(int(v)));}
 std::vector<std::vector<unsigned>> groups;std::vector<unsigned> uses(n);
 for(unsigned i=0;i<g;++i){unsigned size;input>>size;theory_require(input&&size&&size<=n,"count group size");std::vector<unsigned> entries;
  for(unsigned j=0;j<size;++j){unsigned index;input>>index;theory_require(input&&index<n,"count group index");++uses[index];entries.push_back(index);}
  groups.push_back(entries);}
 // Early input diagnostic only; the original sum is also linked to the
 // grouped sum by an actual kernel monoid equality below.
 for(unsigned use:uses)theory_require(use==1,"count group occurrence partition");
 input>>std::ws;theory_require(input.eof(),"trailing count input");
 auto combine=[](auto&&rec,fourcolor::ScalarCounts&count,const std::vector<int>&v,size_t lo,size_t hi)->int{
  if(hi-lo==1)return v[lo];
  size_t mid=lo+(hi-lo)/2;int l=rec(rec,count,v,lo,mid),r=rec(rec,count,v,mid,hi);return count.join(l,r);
 };
 auto input_order=[&](fourcolor::ScalarCounts&count,std::vector<int>&bits){
  for(Symbol root:roots)bits.push_back(count.bit(root));
  return combine(combine,count,bits,0,bits.size());
 };
 auto syntax=fourcolor::declare_scalar_count_laws(s,[](Symbol,Symbol,Symbol,Symbol,const char*){return Theorem(0);});
 fourcolor::ScalarCounts preview(syntax,cubes);std::vector<int> preview_bits;
 int preview_root=input_order(preview,preview_bits);
 Symbol challenge=preview.upper(preview.sum(preview_root),preview.number(g));
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",challenge);
 std::string prefix=argv[2];FILE*f=fopen((prefix+".umd").c_str(),"wb");theory_require(f,"count dump");bool ok=dump_theorem_snapshot_metadata(f,&metadata);int closed=fclose(f);theory_require(ok&&!closed,"save count dump");
 f=fopen((prefix+".ump").c_str(),"wb");theory_require(f&&record_proof_begin(f),"count proof");
 auto start=std::chrono::steady_clock::now();proof_cache_begin(8192);proof_cache_identities(8192);
 lemma_store_begin(&metadata,false);
 auto laws=fourcolor::declare_scalar_count_laws(s,[&](Symbol out,Symbol f,Symbol x,Symbol y,const char *name){
  ScratchMark mark=theory_scratch_mark();
  theory_require(four_color_structural_law_available(name),"ordinary scalar count theorem");
  Theorem equation=four_color_structural_law(s,name,out,term(f,x,y));
  Theorem rule=theory_retain(proof_as_application(equation,f,x,y));
  theory_scratch_reset(mark);return rule;
 });
 fourcolor::ScalarCounts count(laws,cubes);std::vector<int> bits;
 int original=input_order(count,bits);std::vector<int> group_roots;
 for(const auto& group:groups){
  std::vector<int> entries;for(unsigned i:group)entries.push_back(bits.at(i));
  group_roots.push_back(combine(combine,count,entries,0,entries.size()));
 }
 int total=combine(combine,count,group_roots,0,group_roots.size());
 cubes.prepare();count.prepare();
 uint64_t prep=record_proof_input_steps();
 for(auto[a,b,v]:pairs)cubes.disjoint(roots[a],roots[b],v);
 uint64_t conflicts=record_proof_input_steps();std::vector<Theorem> upper;
 for(int group:group_roots)upper.push_back(count.group(group));
 uint64_t normalize=record_proof_input_steps();
 auto bound=[&](auto&&rec,size_t lo,size_t hi)->Theorem{if(hi-lo==1)return upper[lo];size_t mid=lo+(hi-lo)/2;
  Theorem l=rec(rec,lo,mid),r=rec(rec,mid,hi);return count.add(l,r,unsigned(mid-lo),unsigned(hi-mid));};
 Theorem grouped=bound(bound,0,g);uint64_t joined=record_proof_input_steps();
 Theorem permutation=count.rearrange(total,original);
 Theorem final=proof_equation(proof_rewrite_arguments(grouped,permutation,proof_refl(count.number(g))));ThmBody h=*get_thm(final);
 theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"count group endpoint");
 double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 theory_require(record_proof_end(),"finish count proof");long bytes=ftell(f);theory_require(!fclose(f),"close count proof");
 struct rusage usage{};theory_require(!getrusage(RUSAGE_SELF,&usage),"count resource measurement");
 std::cout<<"{\"cubes\":"<<n<<",\"pairs\":"<<m<<",\"groups\":"<<g<<",\"fixed_assumptions\":0,\"preparation\":"<<prep<<",\"conflict_calls\":"<<conflicts-prep<<",\"group_normalization\":"<<normalize-conflicts<<",\"assembly\":"<<joined-normalize<<",\"permutation\":"<<record_proof_input_steps()-joined<<",\"generated\":"<<record_proof_input_steps()<<",\"exported\":"<<record_proof_steps()<<",\"bytes\":"<<bytes<<",\"seconds\":"<<seconds<<",\"slots\":"<<get_thm_used_space()<<",\"peak_rss_kib\":"<<usage.ru_maxrss<<"}\n";
}
