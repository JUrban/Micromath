#include "primo.h"
#include "congruence.h"
#include "proving-conflicts.h"
#include "cli-file.h"
#include "setup.h"
#include "axiom-declarations.h"
#include "definitions.h"
#include "proving-ite-rewrite.h"
#include "proof-cache.h"
#include "proof-recipes.h"
#include "record-proof.h"
#include "theorem-dump.h"
#include <ctype.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Untrusted generator. Hypotheses remain explicit Boolean guards; every
 * theorem after the snapshot is derived by recorded kernel operations. */
static Primo input;
static TheoremMetadata metadata;
static Symbol *decls,*values,*named_goals;
static uint64_t join_cost;
static bool meet_mode=true;
static Symbol balanced(Symbol op,const Symbol *items,size_t n,Symbol empty) {
  if(!n) return empty;
  if(n==1) return items[0];
  size_t left=(n+1)/2;
  Symbol a=balanced(op,items,left,empty),b=balanced(op,items+left,n-left,empty);
  return term(op,a,b);
}
static bool name_used(const char *name) {
  for(size_t i=0;i<metadata.name_count;++i) if(!strcmp(metadata.names[i].name,name)) return true;
  return false;
}
static Symbol named_definition(Symbol f,Symbol a,Symbol b,const char *name,unsigned arity,unsigned bind,bool source) {
  Theorem t=theory_reserve(1); Symbol s=new_node_def(f,a,b,t);
  theory_require(s!=0,"named proof goal definition"); theory_import_node(s,NULL,t);
  char *label=primo_alloc(strlen(name)*2+80,1);
  bool valid=isalpha((unsigned char)*name) || *name=='_';
  for(const char *p=name;*p;++p) valid &= isalnum((unsigned char)*p) || *p=='_';
  if((*name=='s' || *name=='b') && name[1] && strspn(name+1,"0123456789")==strlen(name+1)) valid=false;
  if((*name=='X' || *name=='Y') && strspn(name+1,"01")==strlen(name+1)) valid=false;
  if(source && (!strcmp(name,"challenge") || (!strncmp(name,"conflict",8) && name[8] && strspn(name+8,"0123456789")==strlen(name+8)))) valid=false;
  if(valid && !name_used(name)) strcpy(label,name);
  else {
    strcpy(label,"smt_");
    for(size_t i=0;i<strlen(name);++i) sprintf(label+4+2*i,"%02x",(unsigned char)name[i]);
    size_t end=strlen(label),suffix=0;
    while(name_used(label)) sprintf(label+end,"_%zu",++suffix);
  }
  theory_require(theorem_metadata_add_name(&metadata,s,label) && theorem_metadata_add_syntax(&metadata,s,arity,bind),"goal metadata");
  free(label); return s;
}
static void selectors(Symbol root,const size_t *ids,size_t n,bool function) {
  if(!n) return;
  if(n==1) {
    size_t d=ids[0];
    decls[d]=function ? named_definition(context.Let,X,root,input.decls[d].name,2,2,true)
                     : named_definition(X,root,root,input.decls[d].name,1,0,true);
    return;
  }
  size_t left=(n+1)/2;
  Symbol a=unary(boolean.P0,root); selectors(a,ids,left,function);
  Symbol b=unary(boolean.P1,root); selectors(b,ids+left,n-left,function);
}
static Symbol statement(void) {
  decls=primo_alloc(input.decl_count,sizeof(*decls));
  size_t *ids=primo_alloc(input.decl_count,sizeof(*ids));
  for(unsigned functions=0;functions<2;++functions) {
    size_t n=0; for(size_t i=0;i<input.decl_count;++i) if((input.decls[i].arity!=0)==functions) ids[n++]=i;
    selectors(functions ? Y : X,ids,n,functions);
  }
  free(ids); values=primo_alloc(input.term_count,sizeof(*values));
  for(size_t i=0;i<input.term_count;++i) {
    PrimoTerm t=input.terms[i]; size_t n=input.decls[t.function].arity;
    if(!n) { values[i]=decls[t.function]; continue; }
    Symbol *args=primo_alloc(n,sizeof(*args)); for(size_t j=0;j<n;++j) args[j]=values[t.args[j]];
    Symbol tuple=balanced(boolean.Pair,args,n,boolean.False); free(args);
    values[i]=term(decls[t.function],tuple,Y);
  }
  size_t n=input.conflict_count;
  named_goals=primo_alloc(n,sizeof(*named_goals));
  smt_conflicts_begin(&input,decls,values,meet_mode);
  for(size_t i=0;i<n;++i) {
    named_goals[i]=smt_conflict_clause(i); char name[64]; snprintf(name,sizeof(name),"conflict%zu",i+1);
    theory_require(theorem_metadata_add_name(&metadata,named_goals[i],name) &&
      theorem_metadata_add_syntax(&metadata,named_goals[i],2,2),"conflict metadata");
  }
  Symbol goal=balanced(boolean.And,named_goals,n,boolean.True);
  return named_definition(X,goal,goal,"challenge",2,2,false);
}
static Theorem join(const Theorem *proofs,size_t n) {
  if(!n) return proof_refl(boolean.True);
  if(n==1) return proofs[0];
  size_t left=(n+1)/2; Theorem a=join(proofs,left),b=join(proofs+left,n-left);
  Theorem both=proof_congruence(boolean.And,a,b);
  Theorem truth=proof_equation(proof_instantiate(boolean.identity,boolean.True,Y));
  return proof_trans(truth,both);
}
int main(int argc,char **argv) {
  if(argc==2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))) {
    puts("Usage: smt/prove-conflicts AXIOMS.umd INPUT.primo CONFLICTS.umd PROOF.ump [--eq | --eq-meet | --ite | --ite-meet] [--raw] [--no-recipes] (default: --eq-meet)"); return 0;
  }
  if(argc<5) {
    fputs("Usage: smt/prove-conflicts AXIOMS.umd INPUT.primo CONFLICTS.umd PROOF.ump [--eq | --eq-meet | --ite | --ite-meet] [--raw] [--no-recipes] (default: --eq-meet)\n",stderr);return 1;
  }
  bool ite_mode=false,raw=false,recipes=true;
  for(int i=5;i<argc;++i) {
    if(!strcmp(argv[i],"--ite")) { ite_mode=true; meet_mode=false; }
    else if(!strcmp(argv[i],"--eq")) { ite_mode=false; meet_mode=false; }
    else if(!strcmp(argv[i],"--eq-meet")) { ite_mode=false; meet_mode=true; }
    else if(!strcmp(argv[i],"--ite-meet")) { ite_mode=true; meet_mode=true; }
    else if(!strcmp(argv[i],"--raw")) raw=true;
    else if(!strcmp(argv[i],"--no-recipes")) recipes=false;
    else { fprintf(stderr,"Unknown option: %s\n",argv[i]); return 1; }
  }
  if(!strcmp(argv[3],"-") || !strcmp(argv[4],"-")) {
    fputs("Outputs must be file paths\n",stderr); return 1;
  }
  for(int i=3;i<=4;++i) for(int j=1;j<i;++j) {
    if(strcmp(argv[j],"-") && primo_same_file(argv[i],argv[j])) {
      fputs("Input and output paths must be distinct\n",stderr); return 1;
    }
  }
  input=primo_load(argv[2],true);
  Congruence *cc=cc_new(&input);
  for(size_t i=0;i<input.conflict_count;++i) {
    if(!cc_check(cc,input.conflicts+i,false).contradiction) {
      fprintf(stderr,"%s:%zu: conflict %zu is consistent under congruence closure\n",input.path,input.conflicts[i].line,i+1);
      cc_free(cc); primo_free(&input); return 1;
    }
  }
  theory_require(init(),"initialize expected equality foundation"); axioms_declare_fragment(AXIOMS_EQUALITY);
  Theorem prefix=axioms_theorem_limit(); ThmBody *expected=primo_alloc(prefix,sizeof(*expected));
  for(Theorem t=0;t<prefix;++t) expected[t]=*get_thm(t);
  FILE *in=cli_fopen(argv[1],"rb"); if(!in) return 1;
  theory_require(load_theorem_snapshot(in,&metadata) && fgetc(in)==EOF && !ferror(in) && !fclose(in),"load foundation");
  theory_require(get_thm_used_space()>=prefix && !name_used("challenge"),"foundation without a challenge");
  for(Theorem t=0;t<prefix;++t) theory_require(!memcmp(expected+t,get_thm(t),sizeof(*expected)),"matching equality foundation");
  free(expected);
  Theorem limit=get_thm_used_space(); Symbol last=get_last_const();
  Theorem *definitions=primo_alloc(last+1,sizeof(*definitions));
  for(Theorem t=1;t<limit;++t) { ThmBody d=*get_thm(t); if(d.out<=last && definition_candidate(d) && !definitions[d.out]) definitions[d.out]=t; }
  theory_import_begin(limit);
  for(Symbol s=2;s<=last;++s) theory_import_node(s,NULL,definitions[s]);
  free(definitions);
  Symbol challenge=statement();
  FILE *snapshot=cli_fopen(argv[3],"wb"); if(!snapshot) return 1;
  theory_require(dump_theorem_snapshot_metadata(snapshot,&metadata) && !fclose(snapshot),"write conflict challenge");
  FILE *out=cli_fopen(argv[4],"wb"); if(!out) return 1;
  theory_require(raw ? record_proof_begin_raw(out) : record_proof_begin(out),"record conflict proofs");
  for(size_t i=0;i<metadata.name_count;++i) record_proof_preserve_symbol(metadata.names[i].symbol);
  clock_t started=clock(); axioms_prove_equality_metadata(); uint64_t preparation=record_proof_input_steps();
  size_t functions=0;
  for(size_t i=0;i<input.decl_count;++i) functions+=input.decls[i].arity!=0;
  primo_require(functions<=SIZE_MAX-256,"function recipe capacity");
  proof_cache_begin(4096); if(recipes) proof_recipes_begin_standard(256+functions,true);
  conditional_equations_use_ite(ite_mode);
  Theorem *proofs=primo_alloc(input.conflict_count,sizeof(*proofs));
  uint64_t first_cost=0; double closure_time=0;
  for(size_t i=0;i<input.conflict_count;++i) {
    clock_t cstart=clock(); CCResult r=cc_check(cc,input.conflicts+i,true); closure_time+=(double)(clock()-cstart)/CLOCKS_PER_SEC;
    if(!r.contradiction) { fprintf(stderr,"Conflict %zu is not contradictory\n",i+1); return 1; }
    uint64_t before=record_proof_input_steps(); proofs[i]=smt_prove_conflict(i,&r);
    if(!i) first_cost=record_proof_input_steps()-before;
  }
  uint64_t before=record_proof_input_steps();
  Theorem result=proof_trans(join(proofs,input.conflict_count),proof_symm(proof_equation(theory_node(challenge).definition)));
  Theorem final=theory_scratch_reserve(4);
  theory_require(rule_proj1(X,Y,final) && rule_proj2(X,Y,final+1) && rule_refl(boolean.True,final+2) &&
    rule_substitute1(result,final,final+1,final+2,final+3),"final conflict challenge fact");
  join_cost=record_proof_input_steps()-before;
  theory_require(record_proof_end() && !fclose(out),"finish conflict certificate");
  fprintf(stderr,"backend %s; conflicts %zu; kernel %" PRIu64 "; exported %" PRIu64 "; setup %" PRIu64 "; first %" PRIu64 "; closure_seconds %.6f; total_seconds %.6f\n",
    ite_mode ? (meet_mode ? "ite-meet" : "ite") : meet_mode ? "eq-meet" : "eq",input.conflict_count,record_proof_input_steps(),record_proof_steps(),preparation,first_cost,closure_time,(double)(clock()-started)/CLOCKS_PER_SEC);
  const uint64_t *costs=smt_conflict_costs();
  const char *labels[]={"assumptions","symmetry","transitivity","pairs","functions","function_lemmas","closure","join"};
  for(unsigned i=0;i<8;++i) fprintf(stderr,"%s %" PRIu64 "%c",labels[i],i==7 ? join_cost : costs[i],i==7 ? '\n' : ';');
  if(recipes) proof_recipes_end();
  proof_cache_end();
  cc_free(cc); primo_free(&input); free_theorem_metadata(&metadata);
  smt_conflicts_end(); free(decls);free(values);free(named_goals);free(proofs);
  return 0;
}
