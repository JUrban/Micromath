/* Isolated experiment: generated flip laws from TWO explicit generic
 * recursion interfaces. Not an ordinary-theory proof of those interfaces. */
#include "prover/four-color/flips.h"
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
typedef struct {unsigned id,color;Symbol atom;Theorem fact;} Entry;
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
  char *end;unsigned width=strtoul(argv[1],&end,10);theory_require(!*end&&width<=8,"test mask bits 0..8");
  FILE *in=fopen(argv[2],"rb");TheoremMetadata metadata={0};
  theory_require(in&&prover_state_load(in,&metadata,AXIOMS_FINITARY)&&!fclose(in),"scan base");
  DefinitionState *s=prover_definitions_begin(&metadata);FourColorScans *defs=four_color_scans_begin(s,width);
  FourColorFlips *flips=four_color_flips_begin(s,defs);
  for(unsigned a=1;a<4;++a)for(unsigned b=1;b<4;++b)if(a!=b)
    for(unsigned c=1;c<4;++c)if(c!=a&&c!=b)for(unsigned d=1;d<=3;++d)
      for(unsigned m=0;m<(1u<<width);++m)four_color_flip(flips,d,(a<<2)|(b<<4)|(c<<6),m);
  /* Exercise fourteen-port masks without enumerating all 2^14 programs. */
  const unsigned large[]={0x2000,0x1555,0x2aaa,0x3fff};
  if(width)for(unsigned j=0;j<4;++j)four_color_flip(flips,2,108,large[j]);
  Symbol lhs[3],rhs[3];four_color_flip_interfaces(flips,lhs,rhs);Theorem interfaces[3]={0};
  for(unsigned j=1;j<3;++j){interfaces[j]=theory_reserve(1);
    theory_require(_set_thm(lhs[j],rhs[j],X,Y,interfaces[j]),"EXPERIMENTAL generic recursion interface");}
  size_t count=four_color_flip_size(flips),entries=5*count;
  Entry *v=calloc(entries,sizeof(*v));theory_require(v!=NULL,"schema entries");
  for(unsigned i=0;i<count;++i)for(unsigned c=0;c<5;++c){
    FourColorFlip st=four_color_flip_view(flips,i);
    Symbol arg=c?four_color_scan_cons(defs,c-1):boolean.False,value=boolean.False;
    if(c){unsigned e=c==4?0:c;bool active=e&&e!=st.direction;
      unsigned next=four_color_flip(flips,st.direction,st.palette,active?st.mask>>1:st.mask);
      if(active&&(st.mask&1))e^=st.direction;
      unsigned mapped=(st.palette>>(2*e))&3,packed=mapped?mapped-1:3;
      Symbol cons=four_color_scan_cons(defs,packed);
      value=st.symbol==X?arg:definition_unary(s,cons,four_color_flip_view(flips,next).symbol);
    }
    Symbol app=definition_unary(s,st.symbol,arg);
    v[5*i+c]=(Entry){i,c,definition_term(s,equality_axioms.Eq,value,app),0};
  }
  theory_require(four_color_flip_size(flips)==count,"closed test state set");
  Symbol challenge=tree(s,v,entries);theorem_metadata_set_role(&metadata,"challenge",challenge);
  char path[1024];snprintf(path,sizeof(path),"%s.umd",argv[3]);FILE *dump=fopen(path,"wb");
  theory_require(dump&&dump_theorem_snapshot_metadata(dump,&metadata)&&!fclose(dump),"scan challenge dump");
  snprintf(path,sizeof(path),"%s.ump",argv[3]);FILE *proof=fopen(path,"wb");
  theory_require(proof&&record_proof_begin(proof),"scan recording");
  clock_t start=clock();lemma_store_begin(&metadata,false);proof_cache_begin(4096);proof_cache_identities(32768);proof_recipes_begin_standard(256,true);
  axioms_prove_metadata();FourColorScanProofs *colors=four_color_scan_proofs_begin(s,defs);
  FourColorFlipProofs *p=four_color_flip_proofs_begin(s,flips,defs,colors,interfaces);
  uint64_t prep=record_proof_input_steps(),laws=0;
  for(size_t i=0;i<entries;++i){ScratchMark m=theory_scratch_mark();
    uint64_t before=record_proof_input_steps();
    Theorem law=v[i].color?four_color_flip_cons(p,v[i].id,v[i].color-1):four_color_flip_empty(p,v[i].id);
    laws+=record_proof_input_steps()-before;
    Theorem t=proof_equation(eq_introduce(proof_equation(law)));
    t=proof_trans(t,fol_equal(get_thm(t)->f,v[i].atom));v[i].fact=theory_retain(t);theory_scratch_reset(m);
  }
  uint64_t schemas=record_proof_input_steps()-prep;
  uint64_t before=record_proof_input_steps();
  for(size_t i=0;i<entries;++i) {
    Theorem t=v[i].color?four_color_flip_cons(p,v[i].id,v[i].color-1):four_color_flip_empty(p,v[i].id);
    (void)t;
  }
  uint64_t repeated=record_proof_input_steps()-before;
  and_tt=proof_app(boolean.And,boolean.True,boolean.True);
  and_tt=proof_as_application(proof_symm(bool_evaluate(get_thm(and_tt)->out)),boolean.And,boolean.True,boolean.True);
  Theorem final=join(v,entries);final=proof_trans(final,fol_equal(get_thm(final)->f,challenge));
  Theorem dest=theory_scratch_reserve(1);axioms_copy_theorem(final,dest);
  theory_require(record_proof_end()&&!fclose(proof),"scan certificate");

  printf("states=%zu schemas=%zu preparation=%"PRIu64" law_calls=%"PRIu64" validation_calls=%"PRIu64" repeated_calls=%"PRIu64" generated=%"PRIu64" exported=%"PRIu64" slots=%"PRIu64" seconds=%.6f\n",count,entries,prep,laws,schemas-laws,repeated,record_proof_input_steps(),record_proof_steps(),get_thm_used_space(),(double)(clock()-start)/CLOCKS_PER_SEC);
  four_color_flip_proofs_end(p);four_color_scan_proofs_end(colors);four_color_flips_end(flips);for(size_t i=0;i<entries;++i)theory_release(v[i].fact);free(v);
  four_color_scans_end(defs);proof_recipes_end();proof_cache_end();
  lemma_store_end();definitions_end(s);free_theorem_metadata(&metadata);return 0;
}
