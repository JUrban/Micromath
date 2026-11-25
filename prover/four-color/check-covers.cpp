#include "covers.h"
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <set>
#include <functional>
extern "C" {
#include "prover/core/state.h"
#include "prover/core/definition-state.h"
#include "prover/core/lemma-store.h"
#include "prover/core/setup.h"
#include "prover/core/cache.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
}
using namespace fourcolor;
static Symbol conjunction(CoverDefinitions&d,const std::vector<unsigned>&ids,size_t lo,size_t hi){
  if(hi-lo==1)return d.covers[ids[lo]].closed;
  size_t mid=(lo+hi)/2;
  Symbol a=conjunction(d,ids,lo,mid),b=conjunction(d,ids,mid,hi);return d.term(d.And,a,b);
}
static Theorem join(CoverProofs&p,const std::vector<unsigned>&ids,size_t lo,size_t hi){
  if(hi-lo==1)return p.prove(ids[lo]);
  size_t mid=(lo+hi)/2;
  Theorem a=join(p,ids,lo,mid),b=join(p,ids,mid,hi),both=proof_congruence(boolean.And,a,b);
  Theorem unit=proof_equation(proof_instantiate(boolean.identity,boolean.True,Y));return proof_trans(unit,both);
}
/* Independent test enumeration: all perfect matchings, followed by an
 * interleaving-chord test. The definition factory uses Catalan interval splits. */
static void check_matching_universe(const CoverSpace&space){
  using Chords=std::vector<std::pair<unsigned,unsigned>>;std::set<Chords> expected,actual;Chords current;
  std::function<void(unsigned)> visit=[&](unsigned used){
    unsigned a=0;while(a<space.ports&&(used>>a&1))++a;
    if(a==space.ports){
      for(auto [i,j]:current)for(auto [k,l]:current)if(i<k&&k<j&&j<l)return;
      Chords sorted=current;std::sort(sorted.begin(),sorted.end());expected.insert(sorted);return;
    }
    for(unsigned b=a+1;b<space.ports;++b)if(!(used>>b&1)){
      current.emplace_back(a,b);visit(used|(1u<<a)|(1u<<b));current.pop_back();
    }
  };visit(0);
  for(auto row:space.rows){std::sort(row.chords.begin(),row.chords.end());actual.insert(row.chords);}
  theory_require(actual==expected&&actual.size()==space.rows.size(),"complete distinct noncrossing matching universe");
}
int main(int argc,char**argv){
  if(argc!=4){fprintf(stderr,"Usage: check-covers PAIRS|bad AXIOMS.umd PREFIX\n");return 2;}
  bool bad=std::string(argv[1])=="bad";unsigned max=bad?2:std::stoul(argv[1]);theory_require(max>=1&&max<=7,"cover test pairs 1..7");
  TheoremMetadata metadata{};FILE* input=fopen(argv[2],"rb");theory_require(input&&prover_state_load(input,&metadata,AXIOMS_FINITARY)&&!fclose(input),"cover base");
  DefinitionState*s=prover_definitions_begin(&metadata);CoverDefinitions d(s);std::vector<unsigned> ids;
  static const size_t catalan[]={1,1,2,5,14,42,132,429};
  for(unsigned k=1;k<=max;++k){auto& space=d.space(k);theory_require(space.rows.size()==catalan[k],"Catalan recurrence size");check_matching_universe(space);
    for(unsigned trial=0;trial<8;++trial){std::vector<unsigned> masks;
      if(bad&&k==2)masks={3};
      else if(!trial){for(unsigned j=1;j<2*k;j+=2)masks.push_back(1u|(1u<<j));}
      else if(trial==1)masks={0};
      else if(trial==2)masks={(1u<<(2*k))-1};
      else for(unsigned i=0;i<space.rows.size();++i){auto chord=space.rows[i].chords[(i+trial)%k];unsigned m=(1u<<chord.first)|(1u<<chord.second);if(trial&1)m^=(1u<<(2*k))-1;masks.push_back(m);}
      unsigned id=d.request(k,masks);ids.push_back(id);Symbol last=get_last_const();
      std::reverse(masks.begin(),masks.end());masks.push_back(masks.front());
      theory_require(d.request(k,masks)==id&&get_last_const()==last,"cover ordering/duplicate requests share definition");
    }
  }
  Symbol challenge=conjunction(d,ids,0,ids.size());theorem_metadata_set_role(&metadata,"challenge",challenge);
  std::string prefix=argv[3];FILE* dump=fopen((prefix+".umd").c_str(),"wb");theory_require(dump&&dump_theorem_snapshot_metadata(dump,&metadata)&&!fclose(dump),"cover dump");
  FILE* proof=fopen((prefix+".ump").c_str(),"wb");theory_require(proof&&record_proof_begin(proof),"cover proof stream");
  auto start=std::chrono::steady_clock::now();lemma_store_begin(&metadata,false);proof_cache_begin(4096);proof_cache_identities(32768);proof_recipes_begin_standard(256,true);axioms_prove_metadata();
  uint64_t setup=record_proof_input_steps();
  {
    CoverProofs p(d);std::vector<Theorem> facts;
    for(unsigned id:ids){ScratchMark mark=theory_scratch_mark();facts.push_back(p.prove(id));theory_scratch_reset(mark);}
    uint64_t laws=record_proof_input_steps()-setup,before=record_proof_input_steps();
    for(size_t i=0;i<ids.size();++i)theory_require(p.prove(ids[i])==facts[i],"borrowed cover theorem survives scratch reset");
    uint64_t repeat=record_proof_input_steps()-before;
    Theorem final=join(p,ids,0,ids.size());theory_require(get_thm(final)->out==boolean.True&&get_thm(final)->f==challenge,"cover test conclusion");
    Theorem dest=theory_scratch_reserve(1);axioms_copy_theorem(final,dest);theory_require(record_proof_end()&&!fclose(proof),"cover export");
    printf("pairs=%u covers=%zu preparation=%llu law_calls=%llu repeated_calls=%llu union_nodes=%zu union_requests=%llu union_hits=%llu expansions=%zu generated=%llu exported=%llu slots=%llu seconds=%.6f\n",max,d.covers.size(),(unsigned long long)setup,(unsigned long long)laws,(unsigned long long)repeat,p.unions.size(),(unsigned long long)p.union_requests,(unsigned long long)p.union_hits,p.expanded.size(),(unsigned long long)record_proof_input_steps(),(unsigned long long)record_proof_steps(),(unsigned long long)get_thm_used_space(),std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());
  }
  proof_recipes_end();proof_cache_end();lemma_store_end();definitions_end(s);free_theorem_metadata(&metadata);
}
