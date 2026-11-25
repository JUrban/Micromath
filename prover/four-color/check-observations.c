/* Native observer-schema regression/benchmark, without extra axioms. */
#include "observations.h"
#include "definitions/lists.h"
#include "prover/core/state.h"
#include "prover/core/definition-state.h"
#include "prover/core/lemma-store.h"
#include "prover/core/setup.h"
#include "prover/core/cache.h"
#include "prover/core/record.h"
#include "prover/core/recipes.h"
#include "prover/logic/fol.h"
#include <stdlib.h>
#include <inttypes.h>
#include <time.h>
typedef struct {unsigned id,color;Symbol atom;Theorem fact,borrowed;} Entry;
static Theorem and_tt;
static Symbol tree(DefinitionState *s,Entry *v,size_t n) {
  if(n==1)return v->atom;
  Symbol a=tree(s,v,n/2),b=tree(s,v+n/2,n-n/2);
  return definition_term(s,boolean.And,a,b);
}
static Theorem join(Entry *v,size_t n) {
  if(n==1)return v->fact;
  Theorem a=join(v,n/2),b=join(v+n/2,n-n/2);
  Theorem def=theory_lookup_definition(boolean.And,get_thm(a)->f,get_thm(b)->f);
  Theorem result=theory_scratch_reserve(1);
  theory_require(def&&rule_substitute2(def,a,b,and_tt,result),"join scan facts");
  return result;
}
int main(int argc,char **argv) {
  if(argc!=4){fprintf(stderr,"Usage: %s WIDTH AXIOMS.umd PREFIX\n",argv[0]);return 2;}
  char *end;unsigned width=strtoul(argv[1],&end,10);theory_require(!*end&&width<=14,"observer test width 0..14");
  FILE *in=fopen(argv[2],"rb");TheoremMetadata metadata={0};
  theory_require(in&&prover_state_load(in,&metadata,AXIOMS_FINITARY)&&!fclose(in),"observer base");
  DefinitionState *s=prover_definitions_begin(&metadata);FourColorScans *defs=four_color_scans_begin(s,width);
  Symbol weights[6]={boolean.False,boolean.True};
  for(unsigned i=2;i<6;++i)weights[i]=definition_term(s,equality_axioms.Eq,
    four_color_scan_color(defs,i-2),four_color_scan_color(defs,(i-1)%4));
  size_t count=6*(width+1)*4,entries=6*count;
  FourColorObservation *states=calloc(count,sizeof(*states)),*second=calloc(count,sizeof(*second));
  unsigned *next=calloc(count*3,sizeof(*next));Entry *v=calloc(entries,sizeof(*v));
  theory_require(states&&second&&next&&v,"observer test storage");
  for(unsigned trial=0;trial<6;++trial)for(unsigned n=0;n<=width;++n)for(unsigned c=0;c<4;++c){
    unsigned id=(trial*(width+1)+n)*4+c;
    if(!n)states[id]=four_color_observation_terminal(s,defs,c==0);
    else{FourColorObservation children[3];
      for(unsigned e=0;e<3;++e){unsigned j=(trial*(width+1)+n-1)*4+(c^(e+1));next[id*3+e]=j;children[e]=states[j];}
      states[id]=four_color_observation_step(s,defs,weights[(trial+n+c)%6],children);
    }
  }
  Symbol last=get_last_const();
  for(unsigned trial=0;trial<6;++trial)for(unsigned n=0;n<=width;++n)for(unsigned c=0;c<4;++c){
    unsigned id=(trial*(width+1)+n)*4+c;
    if(!n)second[id]=four_color_observation_terminal(s,defs,c==0);
    else{FourColorObservation children[3];for(unsigned e=0;e<3;++e)children[e]=second[next[id*3+e]];
      second[id]=four_color_observation_step(s,defs,weights[(trial+n+c)%6],children);}
    theory_require(second[id].symbol==states[id].symbol,"identical observer shares node");
  }
  theory_require(get_last_const()==last,"independent graph creates no duplicate nodes");
  Symbol diagonal[4];for(unsigned c=0;c<4;++c)diagonal[c]=definition_term(s,four_color_scan_cons(defs,c),X,X);
  for(unsigned i=0;i<count;++i)for(unsigned m=0;m<6;++m){
    FourColorObservation st=states[i];Symbol value=boolean.False,arg=m==5?require_to_list(s):(m?diagonal[m-1]:boolean.False);
    if(m==5)value=st.symbol;
    else if(!m&&st.terminal&&st.accept)value=Y;
    else if(m&&m<4&&!st.terminal)value=definition_term(s,boolean.And,st.weight,states[next[i*3+m-1]].symbol);
    Symbol app=definition_term(s,st.symbol,arg,Y);
    v[6*i+m]=(Entry){i,m,definition_term(s,equality_axioms.Eq,value,app),0,0};
  }
  Symbol challenge=tree(s,v,entries);theorem_metadata_set_role(&metadata,"challenge",challenge);
  char path[1024];snprintf(path,sizeof(path),"%s.umd",argv[3]);FILE *dump=fopen(path,"wb");
  theory_require(dump&&dump_theorem_snapshot_metadata(dump,&metadata)&&!fclose(dump),"observer challenge dump");
  snprintf(path,sizeof(path),"%s.ump",argv[3]);FILE *proof=fopen(path,"wb");
  theory_require(proof&&record_proof_begin(proof),"observer recording");
  clock_t start=clock();lemma_store_begin(&metadata,false);proof_cache_begin(4096);proof_cache_identities(32768);proof_recipes_begin_standard(256,true);
  axioms_prove_metadata();for(unsigned i=0;i<6;++i)fol_prove_constant(weights[i]);
  FourColorScanProofs *scans=four_color_scan_proofs_begin(s,defs);
  FourColorObservationProofs *p=four_color_observation_proofs_begin(defs,scans);
  uint64_t prep=record_proof_input_steps(),laws=0;
  for(size_t i=0;i<entries;++i){ScratchMark m=theory_scratch_mark();uint64_t before=record_proof_input_steps();
    Theorem law=four_color_observation_law(p,states[v[i].id],v[i].color);v[i].borrowed=law;
    laws+=record_proof_input_steps()-before;
    Theorem t=proof_equation(eq_introduce(proof_equation(law)));
    t=proof_trans(t,fol_equal(get_thm(t)->f,v[i].atom));v[i].fact=theory_retain(t);theory_scratch_reset(m);
  }
  uint64_t schemas=record_proof_input_steps()-prep,before=record_proof_input_steps();
  for(size_t i=0;i<entries;++i){
    Theorem t=four_color_observation_law(p,states[v[i].id],v[i].color);
    theory_require(t==v[i].borrowed,"borrowed observer survives scratch reset");
    t=four_color_observation_law(p,second[v[i].id],v[i].color);
    theory_require(t==v[i].borrowed,"observer proof reused across graphs");
  }
  uint64_t repeated=record_proof_input_steps()-before;
  and_tt=proof_app(boolean.And,boolean.True,boolean.True);
  and_tt=proof_as_application(proof_symm(bool_evaluate(get_thm(and_tt)->out)),boolean.And,boolean.True,boolean.True);
  Theorem final=join(v,entries);final=proof_trans(final,fol_equal(get_thm(final)->f,challenge));
  Theorem dest=theory_scratch_reserve(1);axioms_copy_theorem(final,dest);
  theory_require(record_proof_end()&&!fclose(proof),"observer certificate");
  printf("states=%zu schemas=%zu preparation=%"PRIu64" law_calls=%"PRIu64" validation_calls=%"PRIu64" repeated_calls=%"PRIu64" generated=%"PRIu64" exported=%"PRIu64" slots=%"PRIu64" seconds=%.6f\n",count,entries,prep,laws,schemas-laws,repeated,record_proof_input_steps(),record_proof_steps(),get_thm_used_space(),(double)(clock()-start)/CLOCKS_PER_SEC);
  four_color_observation_proofs_end(p);four_color_scan_proofs_end(scans);
  for(size_t i=0;i<entries;++i)theory_release(v[i].fact);
  free(v);free(next);free(states);free(second);four_color_scans_end(defs);proof_recipes_end();proof_cache_end();
  lemma_store_end();definitions_end(s);free_theorem_metadata(&metadata);return 0;
}
