#include <stdlib.h>
#include "proof-cache.h"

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
void proof_cache_end(void) {
  proof_cache_clear();
  free(entries); entries=NULL; capacity=0;
  theory_scratch_reset(frame);
}
ProofCacheStats proof_cache_stats(void) { return stats; }
Theorem proof_cache_identity(Symbol s) {
  return !entries ? 0 : s==X ? identity_x : s==Y ? identity_y : 0;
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
  if (!entries || (stats.requests-started<4 && key.operation!=PROOF_CACHE_EXTRACT_MEET)) return;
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
