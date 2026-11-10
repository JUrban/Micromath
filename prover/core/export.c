#include <stdlib.h>
#include <string.h>
#include "prover/core/export.h"
#include "prover/core/theory.h"

/* Hash-cons proven equations, not theorem slots: the prover may overwrite
 * scratch immediately. Each fact remembers its first derivation. Sources
 * precede their result, so dependency slicing needs no recursive traversal.
 * None of this code is linked into the checker. */
typedef struct {
  ThmBody body;
  size_t sources[4], uses;
  Theorem slot;
  unsigned char op, category;
  bool needed;
} Fact;
typedef struct {
  size_t definition;
  Symbol mapped;
  bool needed;
} Declaration;

#define NONE SIZE_MAX
static Fact *facts;
static size_t fact_count, fact_capacity, *table, table_capacity;
static Declaration *declarations;
static size_t declaration_count, declaration_capacity, last;
static Symbol first_symbol, protected_symbol;
static Theorem next_slot, *free_slots;
static size_t free_count, free_capacity;
static uint64_t emitted;
static bool profile_enabled;
static unsigned profile_category;
static struct {uint64_t executed,unique,kept,duplicates[8];} profile_counts[16];
unsigned proof_export_profile_scope(unsigned tag){
 unsigned old=profile_category;if(profile_enabled && tag<16)profile_category=tag;return old;
}

static void require(bool ok, const char *what) {
  if (!ok) { fprintf(stderr,"Proof export: %s\n",what); exit(EXIT_FAILURE); }
}
static void *resize(void *old, size_t count, size_t size) {
  require(count <= SIZE_MAX / size,"allocation overflow");
  void *p=realloc(old,count*size);
  require(p != NULL,"out of memory");
  return p;
}
static size_t grow(size_t n) {
  require(n <= SIZE_MAX/2,"capacity overflow");
  return n ? 2*n : 1024;
}
static uint64_t mix(uint64_t x) {
  x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
  x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
  return x^(x>>31);
}
static size_t hash(ThmBody h) {
  /* Ordered mixing: xor of independent field hashes degenerates for common
   * chains such as (n+1)=n(X,Y), whose first two fields would cancel. */
  uint64_t value=mix(h.out);
  value=mix(value^h.f);
  value=mix(value^h.x);
  return (size_t)mix(value^h.y);
}
static void rehash(void) {
  size_t capacity=grow(table_capacity);
  size_t *next=resize(NULL,capacity,sizeof(*next));
  memset(next,0,capacity*sizeof(*next));
  for (size_t i=0;i<fact_count;++i) {
    size_t p=hash(facts[i].body)&(capacity-1);
    while (next[p]) p=(p+1)&(capacity-1);
    next[p]=i+1;
  }
  free(table); table=next; table_capacity=capacity;
}
static size_t find(ThmBody body, bool create) {
  if (!table_capacity || fact_count >= table_capacity/2) rehash();
  size_t p=hash(body)&(table_capacity-1);
  while (table[p]) {
    size_t id=table[p]-1;
    if (!memcmp(&facts[id].body,&body,sizeof(body))) return id;
    p=(p+1)&(table_capacity-1);
  }
  require(create,"source theorem was not recorded");
  if (fact_count==fact_capacity) {
    fact_capacity=grow(fact_capacity);
    facts=resize(facts,fact_capacity,sizeof(*facts));
  }
  size_t id=fact_count++;
  facts[id]=(Fact){.body=body};
  table[p]=id+1;
  return id;
}

void proof_export_free(void) {
  free(facts); free(table); free(declarations); free(free_slots);
  facts=NULL; table=NULL; declarations=NULL; free_slots=NULL;
  fact_count=fact_capacity=table_capacity=declaration_count=declaration_capacity=0;
  free_count=free_capacity=0; first_symbol=protected_symbol=0; last=NONE;
}
void proof_export_begin(void) {
  proof_export_free(); emitted=0;
  profile_enabled=getenv("MICROMATH_EXPORT_PROFILE")!=NULL;profile_category=0;
  memset(profile_counts,0,sizeof(profile_counts));
  Theorem used=theory_import_input_limit(get_thm_used_space());
  require(used < UINT64_MAX,"initial theorem limit");
  /* Keep the original input prefix untouched by exported temporaries.
   * Import aliases may be omitted: their bodies already occur in the input. */
  next_slot=used+1;
  for (Theorem t=0;t<used;++t) {
    ThmBody h=*get_thm(t);
    Symbol symbols[]={h.out,h.f,h.x,h.y};
    for (unsigned i=0;i<4;++i)
      if (symbols[i]>protected_symbol) protected_symbol=symbols[i];
    size_t before=fact_count, id=find(h,true);
    if (id==before) facts[id].slot=t; /* op=0 denotes a trusted input. */
  }
  /* A dummy source is valid even outside the input prefix. Derive it when
   * needed rather than guessing an empty slot (an import alias may occupy it). */
  size_t before=fact_count, dummy=find((ThmBody){0},true);
  if (dummy==before) facts[dummy].op=PROOF_PROJ1;
}
size_t proof_export_source(Theorem t) { return find(*get_thm(t),false); }
void proof_export_preserve(Symbol s) { if (s>protected_symbol) protected_symbol=s; }

void proof_export_record(unsigned op, const uint64_t *a, const size_t *sources) {
  if(profile_enabled && op!=PROOF_OPAQUE)++profile_counts[profile_category].executed;
  if (op==PROOF_OPAQUE || op==PROOF_DEFINE) {
    if (!declaration_count) first_symbol=a[0];
    require(a[0]>=first_symbol && a[0]-first_symbol==declaration_count,"nonsequential symbol allocation");
    if (declaration_count==declaration_capacity) {
      declaration_capacity=grow(declaration_capacity);
      declarations=resize(declarations,declaration_capacity,sizeof(*declarations));
    }
    declarations[declaration_count++]=(Declaration){.definition=NONE};
    if (op==PROOF_OPAQUE) return;
  }
  size_t count=op==PROOF_REFL ? 2 : op==PROOF_PROJ1 || op==PROOF_PROJ2 ? 3 : 5;
  size_t before=fact_count, id=find(*get_thm(a[count-1]),true);
  if (id==before) {
    facts[id].op=op;facts[id].category=profile_category;
    if(profile_enabled)++profile_counts[profile_category].unique;
    if (op==PROOF_SUB1 || op==PROOF_SUB2)
      memcpy(facts[id].sources,sources,sizeof(facts[id].sources));
    if (op==PROOF_DEFINE) declarations[declaration_count-1].definition=id;
  }
  if(profile_enabled && id!=before && op<8)++profile_counts[profile_category].duplicates[op];
  last=id;
}

static void need_symbol(Symbol s) {
  if (declaration_count && s>=first_symbol && s-first_symbol<declaration_count)
    declarations[s-first_symbol].needed=true;
}
static Symbol symbol(Symbol s) {
  if (declaration_count && s>=first_symbol && s-first_symbol<declaration_count) {
    Symbol mapped=declarations[s-first_symbol].mapped;
    require(mapped!=0,"missing symbol dependency");
    return mapped;
  }
  return s;
}
static Theorem slot(void) {
  if (free_count) return free_slots[--free_count];
  require(next_slot < UINT64_MAX,"exported theorem limit");
  return next_slot++;
}
static void consume(size_t id) {
  Fact *f=&facts[id];
  require(f->uses>0,"reference count underflow");
  if (--f->uses || !f->op) return;
  if (free_count==free_capacity) {
    free_capacity=grow(free_capacity);
    free_slots=resize(free_slots,free_capacity,sizeof(*free_slots));
  }
  free_slots[free_count++]=f->slot;
}
static bool write_step(FILE *out, unsigned op, const uint64_t *a, size_t n) {
  if (!proof_stream_write(out,op,a,n)) return false;
  ++emitted;
  return true;
}

bool proof_export_write(FILE *out) {
  if (last==NONE) return false;
  ++facts[last].uses; /* Keep the last established fact alive to the end. */
  for (size_t i=fact_count;i-->0;) {
    Fact *f=&facts[i];
    if (!f->uses) continue;
    f->needed=true;
    need_symbol(f->body.out); need_symbol(f->body.f); need_symbol(f->body.x); need_symbol(f->body.y);
    if (f->op==PROOF_SUB1 || f->op==PROOF_SUB2)
      for (unsigned j=0;j<4;++j) {
        require(f->sources[j]<i,"cyclic proof dependency");
        require(facts[f->sources[j]].uses<SIZE_MAX,"reference count overflow");
        ++facts[f->sources[j]].uses;
      }
  }
  if(profile_enabled){
    for(size_t i=0;i<fact_count;++i)if(facts[i].op&&facts[i].needed)++profile_counts[facts[i].category].kept;
    for(unsigned tag=0;tag<16;++tag)if(profile_counts[tag].executed){
      uint64_t e=profile_counts[tag].executed,u=profile_counts[tag].unique,k=profile_counts[tag].kept;
      fprintf(stderr,"Export facts tag=%u executed=%llu unique=%llu kept=%llu duplicates=%llu unused_unique=%llu dup_refl=%llu dup_sub=%llu dup_projection=%llu\n",tag,
        (unsigned long long)e,(unsigned long long)u,(unsigned long long)k,
        (unsigned long long)(e-u),(unsigned long long)(u-k),
        (unsigned long long)profile_counts[tag].duplicates[PROOF_REFL],
        (unsigned long long)(profile_counts[tag].duplicates[PROOF_SUB1]+profile_counts[tag].duplicates[PROOF_SUB2]),
        (unsigned long long)(profile_counts[tag].duplicates[PROOF_PROJ1]+profile_counts[tag].duplicates[PROOF_PROJ2]));
    }
  }
  /* Names/IDs in the trusted input stay fixed, including any future symbols
   * it mentions. Unused later allocations can disappear; needed symbols
   * whose definitions are unused become opaque. Other future IDs stay fixed. */
  size_t kept=0;
  for (size_t i=0;i<declaration_count;++i) {
    Declaration *d=&declarations[i];
    if (d->needed || first_symbol+i<=protected_symbol) {
      require(kept<=UINT64_MAX-first_symbol,"exported symbol limit");
      d->mapped=first_symbol+kept++;
    }
  }
  size_t last_written=NONE;
  /* Interleave declarations with their original derivations. Loading all
   * definitions up front needlessly keeps every future term live at once.
   * Rules may mention future symbols; DEFINE itself still needs all earlier
   * declarations, including opaque ones, allocated in order. */
  size_t declared=0;
  for (size_t i=0;i<fact_count;++i) {
    Fact *f=&facts[i];
    if (!f->needed || !f->op) continue;
    if (f->op==PROOF_DEFINE) {
      size_t through=(size_t)(f->body.out-first_symbol);
      while (declared<=through) {
        Declaration *d=&declarations[declared++];
        if (!d->mapped) continue;
        if (d->definition!=NONE && facts[d->definition].needed) {
          require(d->definition==i,"definition declaration order");
          f->slot=slot();
          uint64_t a[]={d->mapped,symbol(f->body.f),symbol(f->body.x),symbol(f->body.y),f->slot};
          if (!write_step(out,PROOF_DEFINE,a,5)) return false;
          last_written=i;
        } else if (!write_step(out,PROOF_OPAQUE,&d->mapped,1)) return false;
      }
      continue;
    }
    f->slot=slot();
    uint64_t a[5]; size_t n;
    if (f->op==PROOF_REFL) { a[0]=symbol(f->body.out); a[1]=f->slot; n=2; }
    else if (f->op==PROOF_PROJ1 || f->op==PROOF_PROJ2) {
      a[0]=symbol(f->body.x); a[1]=symbol(f->body.y); a[2]=f->slot; n=3;
    } else {
      for (unsigned j=0;j<4;++j) a[j]=facts[f->sources[j]].slot;
      a[4]=f->slot; n=5;
    }
    if (!write_step(out,f->op,a,n)) return false;
    last_written=i;
    if (f->op==PROOF_SUB1 || f->op==PROOF_SUB2)
      for (unsigned j=0;j<4;++j) consume(f->sources[j]);
  }
  while (declared<declaration_count) {
    Declaration *d=&declarations[declared++];
    if (d->mapped && !write_step(out,PROOF_OPAQUE,&d->mapped,1)) return false;
  }
  /* A final fact reused from the snapshot still needs an actual proof step.
   * Reproduce it with ordinary kernel rules, never a verdict/select opcode. */
  if (last_written!=last) {
    Fact *f=&facts[last];
    Theorem u=slot(), v=slot(), x=slot(), dest=slot();
    uint64_t a[]={symbol(f->body.x),u}, b[]={symbol(f->body.y),v}, c[]={symbol(f->body.out),x};
    uint64_t copy[]={f->slot,u,v,x,dest};
    if (!write_step(out,PROOF_REFL,a,2) || !write_step(out,PROOF_REFL,b,2) ||
        !write_step(out,PROOF_REFL,c,2) || !write_step(out,PROOF_SUB1,copy,5)) return false;
  }
  return true;
}
uint64_t proof_export_steps(void) { return emitted; }
