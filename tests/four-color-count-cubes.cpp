#include "prover/four-color/cube-facts.h"
#include <chrono>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
extern "C" {
#include "prover/core/setup.h"
#include "prover/core/recipes.h"
#include "prover/core/record.h"
#include "prover/core/cache.h"
#include "prover/logic/bool.h"
#include "theorem-dump.h"
#include "snapshot.h"
}
int main(int argc,char**argv){
 if(argc!=3){std::cerr<<"Usage: count-cubes INPUT PREFIX\n";return 2;}
 std::ifstream input(argv[1]);std::string header;unsigned n,m;
 input>>header>>n>>m;theory_require(input&&header=="MM4CT-COUNT-CUBES-1"&&n<=1024&&m&&m<=16384,"count cube input header");
 theory_require(init(),"kernel initialization");axioms_init_bool();proof_recipes_begin_standard(2048,false);
 std::map<int,Symbol> atoms;auto atom=[&](int i){auto it=atoms.find(i);if(it!=atoms.end())return it->second;
  theory_require(i>0&&i<=4096,"cube variable range");Symbol v=X;for(unsigned j=unsigned(i);j>1;j>>=1)v=unary((j&1)?boolean.P1:boolean.P0,v);
  v=unary(boolean.P1,v);atoms[i]=v;return v;};
 fourcolor::CubeFacts compiler;std::vector<Symbol> cubes;
 for(unsigned i=0;i<n;++i){unsigned size;input>>size;theory_require(input&&size&&size<=256,"cube size");std::vector<Symbol> leaves;
  for(unsigned j=0;j<size;++j){int lit;input>>lit;theory_require(input&&lit&&lit>=-4096&&lit<=4096,"cube literal");Symbol v=atom(lit<0?-lit:lit);leaves.push_back(lit<0?unary(boolean.Not,v):v);}
  cubes.push_back(compiler.cube(leaves));}
 std::vector<std::tuple<unsigned,unsigned,Symbol>> pairs;std::vector<Symbol> goals;
 for(unsigned i=0;i<m;++i){unsigned a,b,v;input>>a>>b>>v;theory_require(input&&a<n&&b<n&&v&&v<=4096,"cube pair");
  pairs.emplace_back(a,b,atom(int(v)));goals.push_back(unary(boolean.Not,term(boolean.And,cubes[a],cubes[b])));}
 input>>std::ws;theory_require(input.eof(),"trailing cube input");
 auto conjunction=[&](auto&&rec,size_t lo,size_t hi)->Symbol{if(hi-lo==1)return goals[lo];size_t mid=lo+(hi-lo)/2;Symbol l=rec(rec,lo,mid),r=rec(rec,mid,hi);return term(boolean.And,l,r);};
 Symbol challenge=conjunction(conjunction,0,m);TheoremMetadata metadata{};
 theorem_metadata_set_role(&metadata,"true",boolean.True);theorem_metadata_set_role(&metadata,"false",boolean.False);theorem_metadata_set_role(&metadata,"challenge",challenge);
 std::string prefix=argv[2];FILE*f=fopen((prefix+".umd").c_str(),"wb");theory_require(f,"cube dump");bool ok=dump_theorem_snapshot_metadata(f,&metadata);int closed=fclose(f);theory_require(ok&&!closed,"save cube dump");
 f=fopen((prefix+".ump").c_str(),"wb");theory_require(f&&record_proof_begin(f),"cube proof");
 auto start=std::chrono::steady_clock::now();proof_cache_begin(8192);proof_cache_identities(8192);compiler.prepare();
 uint64_t prep=record_proof_input_steps();std::vector<Theorem> results;
 Theorem nt=bool_evaluate(unary(boolean.Not,boolean.False));
 for(auto[a,b,v]:pairs){Theorem conflict=compiler.disjoint(cubes[a],cubes[b],v);Theorem eq=proof_equation(conflict);
  results.push_back(proof_rewrite_arguments(proof_as_application(proof_symm(nt),boolean.Not,boolean.False,boolean.False),eq,eq));}
 uint64_t conflicts=record_proof_input_steps()-prep;
 Theorem tt=proof_as_application(proof_symm(bool_and_idempotent(boolean.True)),boolean.And,boolean.True,boolean.True);
 auto combine=[&](auto&&rec,size_t lo,size_t hi)->Theorem{if(hi-lo==1)return proof_equation(results[lo]);size_t mid=lo+(hi-lo)/2;
  Theorem l=rec(rec,lo,mid),r=rec(rec,mid,hi);return proof_equation(proof_rewrite_arguments(tt,l,r));};
 Theorem final=combine(combine,0,m);ThmBody h=*get_thm(final);theory_require(h.out==boolean.True&&h.f==challenge&&h.x==X&&h.y==Y,"cube challenge endpoint");
 double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 theory_require(record_proof_end(),"finish cube proof");long bytes=ftell(f);theory_require(!fclose(f),"close cube proof");
 std::cout<<"{\"cubes\":"<<n<<",\"pairs\":"<<m<<",\"preparation\":"<<prep<<",\"conflict_calls\":"<<conflicts<<",\"memberships\":"<<compiler.memberships()<<",\"distinct_conflicts\":"<<compiler.conflicts()<<",\"generated\":"<<record_proof_input_steps()<<",\"exported\":"<<record_proof_steps()<<",\"bytes\":"<<bytes<<",\"seconds\":"<<seconds<<"}\n";
}
