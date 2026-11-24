#include <string.h>
#include <stdlib.h>
#include "prover/core/lemma-store.h"
#include "prover/core/theory.h"
#include "prover/core/profile.h"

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
Theorem lemma_store_lookup(const char *key, const ThmBody *expected) {
  Theorem t;
  if (!state || !theorem_metadata_theorem_id(state,key,&t)) return 0;
  theory_require(t && t<get_thm_used_space() && theory_is_reserved(t),"loaded lemma slot");
  ThmBody h=*get_thm(t);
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
