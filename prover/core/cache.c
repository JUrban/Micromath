#include <stdlib.h>
#include <string.h>
#include "prover/core/cache.h"

typedef struct {
  ProofCacheKey key;
  uint64_t epoch;
  bool valid;
  Theorem theorem;
  Symbol symbols[3];
  TheoryRoots *roots;
} Entry;
static Entry *entries;
static size_t capacity;
static ScratchMark frame;
static Theorem copy_x, copy_y, copy_out, identity_x, identity_y;
static ProofCacheStats stats;
/* Immutable for the complete cache scope: callers may borrow a reflexivity
 * theorem across ordinary cache clears. Bounded and never evicted. */
typedef struct { Symbol symbol; Theorem theorem; } Identity;
static Identity *identities;
static size_t identity_count, identity_limit, identity_capacity;

static uint64_t mix(uint64_t x) {
  x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
  x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
  return x^(x>>31);
}
static size_t bucket(ProofCacheKey k) {
  return (size_t)mix(mix(mix(mix(k.operation)^k.a)^k.b)^k.c)%capacity;
}
static bool same(ProofCacheKey a, ProofCacheKey b) {
  return a.operation==b.operation && a.a==b.a && a.b==b.b && a.c==b.c;
}
/* Copies use real kernel rules, and therefore appear in raw recordings.
 * The dedicated temporary slots cannot overlap either source or result. */
static void copy(Theorem source, Theorem destination) {
  ThmBody h=*get_thm(source);
  Theorem u=proof_cache_identity(h.x), v=0, x=0;
  if (!u) { theory_require(rule_refl(h.x,copy_x),"cache identity x"); u=copy_x; }
  v=h.y==h.x ? u : proof_cache_identity(h.y);
  if (!v) { theory_require(rule_refl(h.y,copy_y),"cache identity y"); v=copy_y; }
  x=h.out==h.x ? u : h.out==h.y ? v : proof_cache_identity(h.out);
  if (!x) { theory_require(rule_refl(h.out,copy_out),"cache identity output"); x=copy_out; }
  theory_require(rule_substitute1(source,u,v,x,destination),"proof cache copy");
}
void proof_cache_begin(size_t count) {
  theory_require(!entries && count && count<=SIZE_MAX/sizeof(*entries) && count<=SIZE_MAX-5,
                 "proof cache capacity or nested scope");
  entries=calloc(count,sizeof(*entries));
  theory_require(entries!=NULL,"proof cache allocation");
  capacity=count; stats=(ProofCacheStats){.capacity=count}; frame=theory_scratch_mark();
  copy_x=theory_scratch_reserve(5); copy_y=copy_x+1; copy_out=copy_x+2;
  identity_x=copy_x+3; identity_y=copy_x+4;
  theory_require(rule_refl(X,identity_x) && rule_refl(Y,identity_y),"cache projection identities");
}
void proof_cache_clear(void) {
  theory_require(entries!=NULL,"proof cache scope");
  for (size_t i=0;i<capacity;++i) if (entries[i].valid) {
    theory_roots_end(entries[i].roots);
    theory_release(entries[i].theorem);
    entries[i]=(Entry){0};
  }
  stats.occupied=0;
}
void proof_cache_invalidate(unsigned operation) {
  theory_require(entries!=NULL,"proof cache scope");
  for (size_t i=0;i<capacity;++i) if (entries[i].valid && entries[i].key.operation==operation) {
    theory_roots_end(entries[i].roots);
    theory_release(entries[i].theorem);
    entries[i]=(Entry){0}; --stats.occupied;
  }
}
void proof_cache_end(void) {
  proof_cache_clear();
  for (size_t i=0;i<identity_capacity;++i) if (identities[i].theorem)
    theory_cache_release(identities[i].theorem);
  free(identities); identities=NULL; identity_count=identity_limit=identity_capacity=0;
  free(entries); entries=NULL; capacity=0;
  theory_scratch_reset(frame);
}
ProofCacheStats proof_cache_stats(void) { return stats; }
bool proof_cache_active(void) { return entries!=NULL; }
void proof_cache_identities(size_t count) {
  theory_require(entries && !identities && count && count<=SIZE_MAX/2,"identity cache scope/capacity");
  size_t capacity=2;
  while (capacity<count*2) {
    theory_require(capacity<=SIZE_MAX/2,"identity table capacity"); capacity*=2;
  }
  theory_require(capacity<=SIZE_MAX/sizeof(*identities),"identity table allocation size");
  identities=calloc(capacity,sizeof(*identities));
  theory_require(identities!=NULL,"identity cache allocation");
  identity_limit=count; identity_capacity=capacity;
}
Theorem proof_cache_identity(Symbol s) {
  if (!entries) return 0;
  if (s==X) return identity_x;
  if (s==Y) return identity_y;
  if (!identities) return 0;
  size_t slot=mix(s)&(identity_capacity-1);
  while (identities[slot].theorem) {
    if (identities[slot].symbol==s) return identities[slot].theorem;
    slot=(slot+1)&(identity_capacity-1);
  }
  if (identity_count==identity_limit) return 0;
  Theorem t=theory_cache_reserve();
  theory_require(rule_refl(s,t),"cached identity");
  identities[slot].symbol=s; identities[slot].theorem=t; ++identity_count;
  return t;
}
Theorem proof_cache_get(ProofCacheKey key) {
  if (!entries) return 0;
  ++stats.requests;
  size_t slot=bucket(key);
  Entry e=entries[slot];
  if (!e.valid || e.epoch!=theory_metadata_epoch() || !same(e.key,key)) return 0;
  ++stats.hits;
  Theorem result=theory_scratch_reserve(1);
  copy(e.theorem,result);
  return result;
}
void proof_cache_put(ProofCacheKey key, Theorem result, uint64_t started) {
  /* Nested requests estimate work avoided on the next hit. Skip cheap leaf
   * results, where storing and copying a theorem would cost more than reuse.
   * Nontrivial meet extraction paths already perform several algebraic
   * steps even without nested cache requests, so store them directly. */
  if (!entries || (stats.requests-started<4 && key.operation!=PROOF_CACHE_EXTRACT_MEET && key.operation!=PROOF_CACHE_BOOLEAN_SCHEMA)) return;
  size_t slot=bucket(key);
  Entry *e=&entries[slot];
  if (!e->valid) {
    e->theorem=theory_retain(theory_reserve(1));
    e->roots=theory_roots(e->symbols,3);
    ++stats.occupied;
  }
  copy(result,e->theorem);
  e->key=key; e->epoch=theory_metadata_epoch(); e->valid=true;
  e->symbols[0]=key.a; e->symbols[1]=key.b; e->symbols[2]=key.c;
  ++stats.stores;
}

typedef struct { ThmBody body; Theorem theorem; } Shared;
static Shared *shared;
static size_t shared_capacity,shared_count;
static bool sharing;

static size_t shared_bucket(ThmBody h,size_t capacity) {
  uint64_t v=h.out*UINT64_C(0x9e3779b97f4a7c15)^h.f;
  v=(v^h.x)*UINT64_C(0x9e3779b97f4a7c15);
  return (size_t)mix(v^h.y)&(capacity-1);
}
static size_t shared_find(ThmBody h) {
  size_t i=shared_bucket(h,shared_capacity);
  while (shared[i].theorem && memcmp(&shared[i].body,&h,sizeof(h)))
    i=(i+1)&(shared_capacity-1);
  return i;
}
void proof_share_begin(void) {
  theory_require(!sharing,"nested theorem sharing scope");
  sharing=true;
}
bool proof_share_active(void) { return sharing; }
Theorem proof_share_get(ThmBody h) {
  return sharing && shared_count ? shared[shared_find(h)].theorem : 0;
}
void proof_share_save(Theorem result) {
  if (!sharing || theory_is_reserved(result)) return;
  ThmBody h=*get_thm(result);
  if (proof_share_get(h)) return;
  theory_require(theory_cache_adopt(result),"shared scratch result");
  if (shared_count>=shared_capacity/2) {
    size_t next=shared_capacity ? shared_capacity*2 : 64;
    theory_require(next>shared_capacity && next<=SIZE_MAX/sizeof(*shared),"shared theorem capacity");
    Shared *old=shared; size_t old_capacity=shared_capacity;
    shared=calloc(next,sizeof(*shared));
    theory_require(shared!=NULL,"shared theorem allocation");
    shared_capacity=next;
    for (size_t i=0;i<old_capacity;++i) if (old[i].theorem)
      shared[shared_find(old[i].body)]=old[i];
    free(old);
  }
  shared[shared_find(h)]=(Shared){h,result}; ++shared_count;
}
void proof_share_end(void) {
  theory_require(sharing,"theorem sharing scope end");
  for (size_t i=0;i<shared_capacity;++i) if (shared[i].theorem)
    theory_cache_release(shared[i].theorem);
  free(shared); shared=NULL; shared_capacity=shared_count=0; sharing=false;
}
