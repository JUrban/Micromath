/* Compatibility-schema regression/benchmark, without extra axioms. */
#include "compatibility.h"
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
  char *end;unsigned width=strtoul(argv[1],&end,10);theory_require(!*end&&width<=2,"test exhaustive mask length 0..2");
  FILE *in=fopen(argv[2],"rb");TheoremMetadata metadata={0};
  theory_require(in&&prover_state_load(in,&metadata,AXIOMS_FINITARY)&&!fclose(in),"scan base");
  DefinitionState *s=prover_definitions_begin(&metadata);FourColorScans *defs=four_color_scans_begin(s,width);
  FourColorCompatibilities *compat=four_color_compatibilities_begin(s,defs);
  unsigned mask[64];
  for(unsigned n=0;n<=width;++n)for(unsigned word=0;word<(1u<<(4*n));++word){
    for(unsigned i=0;i<n;++i)mask[i]=(word>>(4*i))&15;
    for(unsigned color=0;color<4;++color)four_color_compatibility(compat,mask,n,color);
  }
  /* Longer shared suffixes, including repeated masks, a forced rejection,
   * and unconstrained/interleaved/one-color masks. No large enumeration. */
  if(width)for(unsigned trial=0;trial<32;++trial){
    for(unsigned i=0;i<14;++i)mask[i]=trial<16?trial:((trial*7+i*11)^i)&15;
    for(unsigned color=0;color<4;++color)four_color_compatibility(compat,mask,14,color);
  }
  Symbol norm=require_to_list(s);
  size_t count=four_color_compatibility_size(compat),entries=6*count;
  Entry *v=calloc(entries,sizeof(*v));theory_require(v!=NULL,"schema entries");
  for(unsigned i=0;i<count;++i)for(unsigned c=0;c<6;++c){
    FourColorCompatibility state=four_color_compatibility_view(compat,i);
    size_t n=four_color_compatibility_masks(compat,i,mask,64);
    Symbol arg=c==5?norm:(c?four_color_scan_cons(defs,c-1):boolean.False);
    unsigned next=i&&c&&c<=3&&n&&(mask[0]&(1u<<state.color))?
      four_color_compatibility(compat,mask+1,n-1,state.color^c):0;
    Symbol value=c==5?state.symbol:(c?four_color_compatibility_view(compat,next).symbol:
      (i&&n==0&&state.color==0?boolean.True:boolean.False));
    Symbol app=definition_unary(s,state.symbol,arg);
    v[6*i+c]=(Entry){i,c,definition_term(s,equality_axioms.Eq,value,app),0,0};
  }
  theory_require(four_color_compatibility_size(compat)==count,"closed compatibility test state set");
  Symbol last=get_last_const();
  for(unsigned i=1;i<count;++i){FourColorCompatibility st=four_color_compatibility_view(compat,i);
    size_t n=four_color_compatibility_masks(compat,i,mask,64);
    theory_require(four_color_compatibility(compat,mask,n,st.color)==i,"reuse parameter state");}
  theory_require(get_last_const()==last,"repeated family requests define no nodes");
  /* Independent graph/family arena, same mathematical parameters: definitions
   * and subsequently their checked laws must share exact kernel nodes. */
  FourColorCompatibilities *second=four_color_compatibilities_begin(s,defs);
  unsigned *other=calloc(count,sizeof(*other));theory_require(other!=NULL,"second arena index");
  for(unsigned i=1;i<count;++i){FourColorCompatibility st=four_color_compatibility_view(compat,i);
    size_t n=four_color_compatibility_masks(compat,i,mask,64);
    other[i]=four_color_compatibility(second,mask,n,st.color);
    theory_require(four_color_compatibility_view(second,other[i]).symbol==st.symbol,"shared state node across arenas");}
  theory_require(get_last_const()==last,"second arena defines no duplicate nodes");
  Symbol challenge=tree(s,v,entries);theorem_metadata_set_role(&metadata,"challenge",challenge);
  char path[1024];snprintf(path,sizeof(path),"%s.umd",argv[3]);FILE *dump=fopen(path,"wb");
  theory_require(dump&&dump_theorem_snapshot_metadata(dump,&metadata)&&!fclose(dump),"scan challenge dump");
  snprintf(path,sizeof(path),"%s.ump",argv[3]);FILE *proof=fopen(path,"wb");
  theory_require(proof&&record_proof_begin(proof),"scan recording");
  clock_t start=clock();lemma_store_begin(&metadata,false);proof_cache_begin(4096);proof_cache_identities(32768);proof_recipes_begin_standard(256,true);
  axioms_prove_metadata();FourColorScanProofs *p=four_color_scan_proofs_begin(s,defs);
  uint64_t prep=record_proof_input_steps(),laws=0;
  for(size_t i=0;i<entries;++i){ScratchMark m=theory_scratch_mark();
    uint64_t before=record_proof_input_steps();
    Theorem law=v[i].color==5?four_color_compatibility_normalized(p,compat,v[i].id):(v[i].color?four_color_compatibility_cons(p,compat,v[i].id,v[i].color-1):four_color_compatibility_empty(p,compat,v[i].id));
    v[i].borrowed=law;
    laws+=record_proof_input_steps()-before;
    Theorem t=proof_equation(eq_introduce(proof_equation(law)));
    t=proof_trans(t,fol_equal(get_thm(t)->f,v[i].atom));v[i].fact=theory_retain(t);theory_scratch_reset(m);
  }
  uint64_t schemas=record_proof_input_steps()-prep;
  uint64_t before=record_proof_input_steps();
  for(size_t i=0;i<entries;++i) {
    Theorem t=v[i].color==5?four_color_compatibility_normalized(p,compat,v[i].id):(v[i].color?four_color_compatibility_cons(p,compat,v[i].id,v[i].color-1):four_color_compatibility_empty(p,compat,v[i].id));
    theory_require(t==v[i].borrowed,"borrowed schema survives scratch reset");
    t=v[i].color==5?four_color_compatibility_normalized(p,second,other[v[i].id]):
      (v[i].color?four_color_compatibility_cons(p,second,other[v[i].id],v[i].color-1):
       four_color_compatibility_empty(p,second,other[v[i].id]));
    theory_require(t==v[i].borrowed,"proof reuse across independent arenas");
  }
  uint64_t repeated=record_proof_input_steps()-before;
  and_tt=proof_app(boolean.And,boolean.True,boolean.True);
  and_tt=proof_as_application(proof_symm(bool_evaluate(get_thm(and_tt)->out)),boolean.And,boolean.True,boolean.True);
  Theorem final=join(v,entries);final=proof_trans(final,fol_equal(get_thm(final)->f,challenge));
  Theorem dest=theory_scratch_reserve(1);axioms_copy_theorem(final,dest);
  theory_require(record_proof_end()&&!fclose(proof),"scan certificate");
  FourColorScanStats stats=four_color_scan_stats(p);
  printf("states=%zu schemas=%zu preparation=%"PRIu64" law_calls=%"PRIu64" validation_calls=%"PRIu64" repeated_calls=%"PRIu64" generated=%"PRIu64" exported=%"PRIu64" cache_hits=%"PRIu64" cache_requests=%"PRIu64" slots=%"PRIu64" seconds=%.6f\n",count,entries,prep,laws,schemas-laws,repeated,record_proof_input_steps(),record_proof_steps(),stats.hits,stats.requests,get_thm_used_space(),(double)(clock()-start)/CLOCKS_PER_SEC);
  four_color_scan_proofs_end(p);for(size_t i=0;i<entries;++i)theory_release(v[i].fact);free(v);
  free(other);four_color_compatibilities_end(second);four_color_compatibilities_end(compat);four_color_scans_end(defs);proof_recipes_end();proof_cache_end();
  lemma_store_end();definitions_end(s);free_theorem_metadata(&metadata);return 0;
}
