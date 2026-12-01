#include <string.h>
#include <stdlib.h>
#include "prover/core/lemma-store.h"
#include "prover/core/theory.h"
#include "prover/core/profile.h"
#include "prover/core/checkpoint-io.h"

static TheoremMetadata *state;
static bool saving;
typedef struct Required Required;
struct Required { char *key; Theorem theorem; Required *next; };
static Required **required;
static size_t required_count, required_capacity;
static size_t required_slot(const char *key, size_t capacity) {
  uint64_t hash=UINT64_C(14695981039346656037);
  for (const unsigned char *p=(const unsigned char *)key;*p;++p)
    hash=(hash^*p)*UINT64_C(1099511628211);
  return hash&(capacity-1);
}
static void grow_required(void) {
  if (required_count<required_capacity/2) return;
  size_t capacity=required_capacity ? required_capacity*2 : 32;
  theory_require(capacity>required_capacity && capacity<=SIZE_MAX/sizeof(*required),"named lemma capacity");
  Required **next=calloc(capacity,sizeof(*next));
  theory_require(next!=NULL,"named lemma index allocation");
  for (size_t i=0;i<required_capacity;++i) while (required[i]) {
    Required *r=required[i]; required[i]=r->next;
    size_t slot=required_slot(r->key,capacity);
    r->next=next[slot]; next[slot]=r;
  }
  free(required); required=next; required_capacity=capacity;
}
void lemma_store_begin(TheoremMetadata *metadata, bool save) {
  theory_require(!state || state==metadata,"one lemma store per prover state");
  theory_require(metadata && theorem_metadata_index(metadata),"lemma metadata index");
  state=metadata; saving=save;
}
void lemma_store_end(void) {
  for (size_t i=0;i<required_capacity;++i) while (required[i]) {
    Required *r=required[i]; required[i]=r->next;
    theory_release(r->theorem);
    free(r->key); free(r);
  }
  free(required); required=NULL; required_count=required_capacity=0;
  state=NULL; saving=false;
}
bool lemma_store_active(void) { return state!=NULL; }
/* Definition getters also need names learned after the original prefix.
 * Append to the existing metadata object: pending DefinitionStates borrow it
 * and their existing key strings must remain alive. */
static bool checkpoint_names(FILE*f,bool writing) {
  size_t counts[]={state->symbol_id_count,state->name_count,state->syntax_count};
  if(!CP_ARRAY(f,counts,3,writing))return false;
  for(unsigned kind=0;kind<3;++kind){
    if(counts[kind]>get_last_const()+1)return false;
    for(size_t i=0;i<counts[kind];++i){
      if(kind==2){
        SymbolSyntax syntax={0};if(writing)syntax=state->syntax[i];
        if(!CP_VALUE(f,syntax,writing)||syntax.symbol>get_last_const())return false;
        if(!writing){SymbolSyntax old;
          if(theorem_metadata_syntax(state,syntax.symbol,&old)){
            if(old.arity!=syntax.arity||old.bind_mask!=syntax.bind_mask)return false;
          }else if(!theorem_metadata_add_syntax(state,syntax.symbol,syntax.arity,syntax.bind_mask))return false;
        }
        continue;
      }
      Symbol symbol=0;const char*text=NULL;size_t length=0;
      if(writing){
        symbol=kind==0?state->symbol_ids[i].value:state->names[i].symbol;
        text=kind==0?state->symbol_ids[i].key:state->names[i].name;length=strlen(text);
      }
      if(!CP_VALUE(f,symbol,writing)||!CP_VALUE(f,length,writing)||symbol>get_last_const()||!length||length>65536)return false;
      if(writing){if(!checkpoint_bytes(f,(void*)text,1,length,true))return false;}
      else{
        char *key=malloc(length+1);if(!key)return false;
        if(!checkpoint_bytes(f,key,1,length,false)||memchr(key,0,length)){free(key);return false;}
        key[length]=0;bool ok;
        if(kind==0){Symbol old;ok=theorem_metadata_symbol_id(state,key,&old)?old==symbol:theorem_metadata_add_symbol_id(state,key,symbol);}
        else{const char*old=theorem_metadata_name(state,symbol);ok=old?!strcmp(old,key):theorem_metadata_add_name(state,symbol,key);}
        free(key);if(!ok)return false;
      }
    }
  }
  return true;
}
bool lemma_store_checkpoint_write(FILE *f) {
  if(!state||!checkpoint_header(f,"lemmas-2",true)||!checkpoint_names(f,true)||!CP_VALUE(f,required_count,true))return false;
  for(size_t i=0;i<required_capacity;++i)for(Required*r=required[i];r;r=r->next){
    size_t n=strlen(r->key);
    if(!r->theorem||!CP_VALUE(f,n,true)||!checkpoint_bytes(f,r->key,1,n,true)||!CP_VALUE(f,r->theorem,true))return false;
  }
  return true;
}
bool lemma_store_checkpoint_read(FILE *f) {
  size_t count;
  if(!state||required_count||!checkpoint_header(f,"lemmas-2",false)||!checkpoint_names(f,false)||!CP_VALUE(f,count,false))return false;
  Theorem used=get_thm_used_space();
  if(count>used)return false;
  for(size_t i=0;i<count;++i){
    size_t n;Theorem t;
    if(!CP_VALUE(f,n,false)||!n||n>65536)return false;
    char *key=malloc(n+1);if(!key)return false;
    if(!checkpoint_bytes(f,key,1,n,false)||memchr(key,0,n)||!CP_VALUE(f,t,false)||!t||t>=used||!theory_is_reserved(t)){free(key);return false;}
    key[n]=0;grow_required();size_t slot=required_slot(key,required_capacity);
    for(Required*r=required[slot];r;r=r->next)if(!strcmp(r->key,key)){free(key);return false;}
    Required*r=malloc(sizeof(*r));if(!r){free(key);return false;}
    *r=(Required){key,t,required[slot]};required[slot]=r;++required_count;
  }
  return true;
}
Theorem lemma_store_lookup(const char *key, const ThmBody *expected) {
  Theorem t;
  if (!state || !theorem_metadata_theorem_id(state,key,&t)) return 0;
  theory_require(t && t<get_thm_limit() && theory_is_reserved(t),"loaded lemma slot");
  ThmBody h=*get_thm(t);
  /* A populated slot is inside used space. Check the boundary directly for
   * the zero theorem, which shares its representation with reserved gaps. */
  if(!h.out&&!h.f&&!h.x&&!h.y)theory_require(t<get_thm_used_space(),"loaded lemma slot");
  if (expected && memcmp(&h,expected,sizeof(h))) {
    fprintf(stderr,"Lemma lookup: %s: statement mismatch\n",key);
    theory_require(false,"loaded lemma statement");
  }
  return t;
}
Theorem lemma_find(const char *key, const ThmBody *expected) {
  Required *found=required_capacity ? required[required_slot(key,required_capacity)] : NULL;
  for (Required *r=found;r;r=r->next) if (!strcmp(r->key,key) && r->theorem) {
    theory_require(!expected || !memcmp(get_thm(r->theorem),expected,sizeof(*expected)),"named lemma statement");
    proof_profile_lemma_hit(key,0);
    return r->theorem;
  }
  Theorem t=lemma_store_lookup(key,expected);
  if(t)proof_profile_lemma_hit(key,1);
  return t;
}
void lemma_store_publish(const char *key, Theorem t) {
  if (!state || !saving) return;
  ThmBody h=*get_thm(t);
  if (lemma_store_lookup(key,&h)) return;
  theory_require(theorem_metadata_add_theorem_id(state,key,theory_retain(t)),"save lemma identifier");
}

Theorem lemma_require(const char *key, ThmBody expected,
                      Theorem (*build)(void *), void *data) {
  theory_require(state && key && *key && build,"named lemma scope and recipe");
  Required *found=required_capacity ? required[required_slot(key,required_capacity)] : NULL;
  for (Required *r=found;r;r=r->next) if (!strcmp(r->key,key)) {
    theory_require(r->theorem!=0,"recursive named lemma");
    if(memcmp(get_thm(r->theorem),&expected,sizeof(expected))){
      theory_diagnose_theorem(key,r->theorem);
      fprintf(stderr,"Expected named lemma: %llu = %llu(%llu,%llu)\n",
        (unsigned long long)expected.out,(unsigned long long)expected.f,
        (unsigned long long)expected.x,(unsigned long long)expected.y);
    }
    theory_require(!memcmp(get_thm(r->theorem),&expected,sizeof(expected)),"named lemma statement");
    proof_profile_lemma_hit(key,0);
    lemma_store_publish(key,r->theorem);
    return r->theorem;
  }
  grow_required();
  Required *r=calloc(1,sizeof(*r));
  theory_require(r!=NULL,"named lemma allocation");
  r->key=malloc(strlen(key)+1); theory_require(r->key!=NULL,"named lemma key");
  size_t slot=required_slot(key,required_capacity);
  strcpy(r->key,key); r->next=required[slot]; required[slot]=r; ++required_count;
  Theorem t=lemma_store_lookup(key,&expected);
  if (!t) {
    ScratchMark mark=theory_scratch_mark();
    proof_profile_lemma_begin(key,expected.f);
    t=build(data);
    if (t && memcmp(get_thm(t),&expected,sizeof(expected))) {
      theory_diagnose_theorem(key,t);
      theory_diagnose_terms("derived lemma expected/actual body",expected.f,get_thm(t)->f);
    }
    theory_require(t && !memcmp(get_thm(t),&expected,sizeof(expected)),"derived lemma statement");
    theory_retain(t);
    theory_scratch_reset(mark);
    proof_profile_lemma_end();
  } else { proof_profile_lemma_hit(key,1);theory_retain(t); }
  r->theorem=t;
  lemma_store_publish(key,t);
  return t;
}
