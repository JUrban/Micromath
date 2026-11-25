#include <stdlib.h>
#include "prover/core/checkpoint-io.h"
#include <string.h>
#include <errno.h>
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

/* A streaming middle ground: memory is bounded by one window, not by the
 * complete proof DAG. We know nothing about future reads or prover caches,
 * so ALL current destination versions are roots at an intermediate flush.
 * Dependencies are captured before overwriting a destination, including
 * in-place substitutions. The slicer keeps original source slots; the optional
 * aliasing writer below remaps them after slicing. Unused DEFINEs become
 * OPAQUE allocations, preserving every symbol ID. */
typedef struct {
  uint64_t args[5];
  size_t sources[4];
  unsigned char op, count;
  bool needed;
} WindowStep;
/* Optional bounded fact sharing after window slicing. Source theorem slots
 * name mutable versions; emitted representatives are reference-counted by
 * source aliases, dictionary entries and the logical final result. Eviction
 * removes only a dictionary reference, never a live source alias. */
typedef struct { ThmBody body; uint64_t slot_plus_one, epoch; } WindowFact;
static struct {
  WindowFact *facts;
  ThmBody *bodies;
  uint64_t *map, *refs, *free_slots;
  size_t limit, map_capacity, ref_capacity, free_capacity, free_count;
  uint64_t next, last, written, dummy, epoch;
  ThmBody last_body;
  uint64_t requests, hits, cross_hits, evictions;
} aliases;
static struct {
  FILE *out;
  WindowStep *steps;
  size_t *slots, capacity, table_capacity, count, last;
  uint64_t emitted;
} window;

static void alias_grow(uint64_t **p,size_t *capacity,uint64_t index) {
  require(index<SIZE_MAX,"window slot index");
  if(index<*capacity)return;
  size_t n=*capacity;
  while(index>=n)n=grow(n);
  *p=resize(*p,n,sizeof(**p));
  memset(*p+*capacity,0,(n-*capacity)*sizeof(**p));*capacity=n;
}
static void alias_hold(uint64_t slot) {
  require(slot<aliases.ref_capacity&&aliases.refs[slot]<UINT64_MAX,"window alias reference");
  ++aliases.refs[slot];
}
static void alias_drop(uint64_t slot) {
  require(slot<aliases.ref_capacity&&aliases.refs[slot],"window alias release");
  if(--aliases.refs[slot])return;
  if(aliases.free_count==aliases.free_capacity){
    aliases.free_capacity=grow(aliases.free_capacity);
    aliases.free_slots=resize(aliases.free_slots,aliases.free_capacity,sizeof(*aliases.free_slots));
  }
  aliases.free_slots[aliases.free_count++]=slot;
}
static uint64_t alias_slot(void) {
  if(aliases.free_count)return aliases.free_slots[--aliases.free_count];
  require(aliases.next<UINT64_MAX-1,"window output slot limit");
  uint64_t slot=aliases.next++;alias_grow(&aliases.refs,&aliases.ref_capacity,slot);return slot;
}
static bool alias_write(unsigned op,const uint64_t *args,size_t n) {
  if(!proof_stream_write(window.out,op,args,n))return false;
  ++window.emitted;if(op!=PROOF_OPAQUE)aliases.written=args[n-1]+1;return true;
}
static void alias_assign(uint64_t source,uint64_t dest) {
  alias_grow(&aliases.map,&aliases.map_capacity,source);
  alias_hold(dest);uint64_t old=aliases.map[source];aliases.map[source]=dest+1;
  if(old)alias_drop(old-1);
}
static void alias_remember(ThmBody body,uint64_t slot) {
  WindowFact *f=&aliases.facts[hash(body)%aliases.limit];
  alias_hold(slot);
  if(f->slot_plus_one){++aliases.evictions;alias_drop(f->slot_plus_one-1);}
  *f=(WindowFact){body,slot+1,aliases.epoch};
}
static bool alias_emit(WindowStep *s,ThmBody body,bool final) {
  if(s->op==PROOF_OPAQUE)return alias_write(s->op,s->args,s->count);
  uint64_t args[5];memcpy(args,s->args,sizeof(args));
  /* Read every source before changing the destination mapping. An untouched
   * source beyond the snapshot is the kernel's zero body; derive it once. */
  if(s->op==PROOF_SUB1||s->op==PROOF_SUB2)for(unsigned j=0;j<4;++j){
    uint64_t src=args[j];alias_grow(&aliases.map,&aliases.map_capacity,src);
    if(!aliases.map[src]){
      if(!aliases.dummy){uint64_t slot=alias_slot(),a[]={0,0,slot};
        if(!alias_write(PROOF_PROJ1,a,3))return false;
        aliases.dummy=slot+1;alias_hold(slot);}
      alias_assign(src,aliases.dummy-1);
    }
    args[j]=aliases.map[src]-1;
  }
  WindowFact *f=&aliases.facts[hash(body)%aliases.limit];
  bool hit=f->slot_plus_one&&f->body.out==body.out&&f->body.f==body.f&&
           f->body.x==body.x&&f->body.y==body.y;
  ++aliases.requests;uint64_t dest;
  /* Definitions still allocate their original symbols. The final theorem is
   * emitted even on a hit, so END has the same meaning as the source proof. */
  if(hit&&s->op!=PROOF_DEFINE&&!final){
    ++aliases.hits;if(f->epoch!=aliases.epoch)++aliases.cross_hits;
    f->epoch=aliases.epoch;dest=f->slot_plus_one-1;
  }else{
    dest=alias_slot();args[s->count-1]=dest;
    if(!alias_write(s->op,args,s->count))return false;
  }
  alias_assign(s->args[s->count-1],dest);
  alias_hold(dest);if(aliases.last)alias_drop(aliases.last-1);
  aliases.last=dest+1;aliases.last_body=body;
  if(!hit||s->op==PROOF_DEFINE||final)alias_remember(body,dest);
  return true;
}
static bool alias_finish(void) {
  /* A final window containing only allocations may follow a duplicate fact
   * skipped in an earlier window. Reproduce that fact with ordinary rules. */
  if(!aliases.last||aliases.last==aliases.written)return true;
  ThmBody h=aliases.last_body;
  uint64_t u=alias_slot(),v=alias_slot(),x=alias_slot(),dest=alias_slot();
  uint64_t a[]={h.x,u},b[]={h.y,v},c[]={h.out,x};
  uint64_t copy[]={aliases.last-1,u,v,x,dest};
  return alias_write(PROOF_REFL,a,2)&&alias_write(PROOF_REFL,b,2)&&
         alias_write(PROOF_REFL,c,2)&&alias_write(PROOF_SUB1,copy,5);
}
static void alias_free(void) {
  free(aliases.facts);free(aliases.bodies);free(aliases.map);free(aliases.refs);free(aliases.free_slots);
  memset(&aliases,0,sizeof(aliases));
}

static size_t window_slot(uint64_t slot) {
  size_t p=(size_t)mix(slot)&(window.table_capacity-1);
  while(window.slots[p]) {
    WindowStep *s=&window.steps[window.slots[p]-1];
    if(s->args[s->count-1]==slot) break;
    p=(p+1)&(window.table_capacity-1);
  }
  return p;
}
static bool window_flush(bool final) {
  if(!window.count) return true;
  if(!final) {
    for(size_t p=0;p<window.table_capacity;++p)
      if(window.slots[p]) window.steps[window.slots[p]-1].needed=true;
  } else if(window.last!=NONE) window.steps[window.last].needed=true;
  for(size_t i=window.count;i-->0;) {
    WindowStep *s=&window.steps[i];
    if(s->needed && (s->op==PROOF_SUB1 || s->op==PROOF_SUB2))
      for(unsigned j=0;j<4;++j) if(s->sources[j]!=NONE) {
        require(s->sources[j]<i,"window dependency order");
        window.steps[s->sources[j]].needed=true;
      }
  }
  for(size_t i=0;i<window.count;++i) {
    WindowStep *s=&window.steps[i];
    unsigned op=s->op;size_t n=s->count;
    if(!s->needed) {
      if(op==PROOF_DEFINE) {op=PROOF_OPAQUE;n=1;}
      else if(op!=PROOF_OPAQUE) continue;
    }
    if(aliases.limit){
      WindowStep emitted_step=*s;emitted_step.op=op;emitted_step.count=n;
      if(!alias_emit(&emitted_step,aliases.bodies[i],final&&i==window.last))return false;
    }else{
      if(!proof_stream_write(window.out,op,s->args,n)) return false;
      ++window.emitted;
    }
  }
  window.count=0;window.last=NONE;
  memset(window.slots,0,window.table_capacity*sizeof(*window.slots));
  ++aliases.epoch;
  return true;
}
static bool window_begin(FILE *out,size_t capacity,bool initialize_aliases) {
  if(window.out || !out || !capacity || capacity>SIZE_MAX/sizeof(WindowStep)/4) return false;
  size_t limit=0;const char *setting=getenv("MICROMATH_PROOF_WINDOW_FACTS");
  if(setting){char *end;errno=0;unsigned long long v=strtoull(setting,&end,10);
    if(errno||!*setting||*end||*setting=='-'||v>SIZE_MAX/sizeof(WindowFact))return false;
    limit=(size_t)v;}
  size_t n=1;
  while(n<capacity*2) {if(n>SIZE_MAX/2)return false;n*=2;}
  if(n>SIZE_MAX/sizeof(size_t))return false;
  window.steps=calloc(capacity,sizeof(*window.steps));
  window.slots=calloc(n,sizeof(*window.slots));
  if(!window.steps || !window.slots) {
    free(window.steps);free(window.slots);memset(&window,0,sizeof(window));return false;
  }
  window.out=out;window.capacity=capacity;window.table_capacity=n;
  window.count=0;window.last=NONE;window.emitted=0;
  aliases.limit=limit;
  if(limit&&initialize_aliases){
    aliases.facts=calloc(limit,sizeof(*aliases.facts));
    aliases.bodies=calloc(capacity,sizeof(*aliases.bodies));
    require(aliases.facts&&aliases.bodies,"window dictionary allocation");
    uint64_t used=theory_import_input_limit(get_thm_used_space());
    require(used<UINT64_MAX-1,"window initial theorem limit");aliases.next=used+1;
    alias_grow(&aliases.refs,&aliases.ref_capacity,used);
    alias_grow(&aliases.map,&aliases.map_capacity,used);
    for(uint64_t t=0;t<used;++t){aliases.map[t]=t+1;aliases.refs[t]=1;
      alias_remember(*get_thm(t),t);}
  }
  return true;
}
bool proof_window_begin(FILE *out,size_t capacity){return window_begin(out,capacity,true);}
bool proof_window_record(unsigned op,const uint64_t *args,size_t count) {
  if(!window.out || !count || count>5 || op<PROOF_OPAQUE || op>PROOF_SUB2) return false;
  size_t expected=op==PROOF_OPAQUE?1:op==PROOF_REFL?2:
                  (op==PROOF_PROJ1||op==PROOF_PROJ2)?3:5;
  if(count!=expected)return false;
  // Delay the flush until the NEXT operation. END can then prune the last
  // window to its actual final theorem even when its size equals capacity.
  if(window.count==window.capacity && !window_flush(false))return false;
  size_t i=window.count++;WindowStep *s=&window.steps[i];
  *s=(WindowStep){.op=op,.count=count};memcpy(s->args,args,count*sizeof(*args));
  if(aliases.limit&&op!=PROOF_OPAQUE)aliases.bodies[i]=*get_thm(args[count-1]);
  if(op==PROOF_SUB1 || op==PROOF_SUB2)
    for(unsigned j=0;j<4;++j){size_t v=window.slots[window_slot(args[j])];s->sources[j]=v?v-1:NONE;}
  if(op!=PROOF_OPAQUE){window.slots[window_slot(args[count-1])]=i+1;window.last=i;}
  return true;
}
bool proof_window_end(void) {
  if(!window.out)return false;
  bool ok=window_flush(true);
  if(ok&&aliases.limit)ok=alias_finish();
  if(aliases.limit&&getenv("MICROMATH_EXPORT_PROFILE"))
    fprintf(stderr,"Window facts: capacity=%zu requests=%llu hits=%llu cross_window_hits=%llu evictions=%llu output_slots=%llu mapping_bytes=%zu\n",
      aliases.limit,(unsigned long long)aliases.requests,(unsigned long long)aliases.hits,
      (unsigned long long)aliases.cross_hits,(unsigned long long)aliases.evictions,
      (unsigned long long)aliases.next,(aliases.map_capacity+aliases.ref_capacity+aliases.free_capacity)*sizeof(uint64_t));
  alias_free();
  free(window.steps);free(window.slots);window.steps=NULL;window.slots=NULL;window.out=NULL;
  return ok;
}
uint64_t proof_window_steps(void){return window.emitted;}

static bool window_checkpoint(FILE *f,FILE *out,bool write) {
  if(write&&(!window.out||!window_flush(false)))return false;
  if(!checkpoint_header(f,"window-1",write))return false;
  size_t capacity=window.capacity,limit=aliases.limit;
  if(!CP_VALUE(f,capacity,write)||!CP_VALUE(f,limit,write))return false;
  if(!write){
    // The snapshot already supplies the slot map. Avoid constructing and then
    // discarding a second map across millions of loaded kernel slots.
    if(window.out||!window_begin(out,capacity,false)||aliases.limit!=limit)return false;
    alias_free();aliases.limit=limit;
  }
  if(!CP_VALUE(f,window.emitted,write))return false;
  if(!limit)return true;
#define CP_SCALAR(v) if(!CP_VALUE(f,aliases.v,write))return false
  CP_SCALAR(map_capacity);CP_SCALAR(ref_capacity);CP_SCALAR(free_capacity);CP_SCALAR(free_count);
  CP_SCALAR(next);CP_SCALAR(last);CP_SCALAR(written);CP_SCALAR(dummy);CP_SCALAR(epoch);CP_SCALAR(last_body);
  CP_SCALAR(requests);CP_SCALAR(hits);CP_SCALAR(cross_hits);CP_SCALAR(evictions);
#undef CP_SCALAR
  if(aliases.free_count>aliases.free_capacity||aliases.next>aliases.ref_capacity||
     aliases.map_capacity>SIZE_MAX/sizeof(uint64_t)||aliases.ref_capacity>SIZE_MAX/sizeof(uint64_t)||
     aliases.free_capacity>SIZE_MAX/sizeof(uint64_t)||limit>SIZE_MAX/sizeof(WindowFact))return false;
  if(!write){
    aliases.facts=calloc(limit,sizeof(*aliases.facts));aliases.bodies=calloc(capacity,sizeof(*aliases.bodies));
    aliases.map=calloc(aliases.map_capacity?aliases.map_capacity:1,sizeof(*aliases.map));
    aliases.refs=calloc(aliases.ref_capacity?aliases.ref_capacity:1,sizeof(*aliases.refs));
    aliases.free_slots=calloc(aliases.free_capacity?aliases.free_capacity:1,sizeof(*aliases.free_slots));
    if(!aliases.facts||!aliases.bodies||!aliases.map||!aliases.refs||!aliases.free_slots)return false;
  }
  if(!CP_ARRAY(f,aliases.facts,limit,write)||!CP_ARRAY(f,aliases.map,aliases.map_capacity,write)||
     !CP_ARRAY(f,aliases.refs,aliases.ref_capacity,write)||!CP_ARRAY(f,aliases.free_slots,aliases.free_count,write))return false;
  if(!write){
    if(aliases.last>aliases.next||aliases.written>aliases.next||aliases.dummy>aliases.next)return false;
    for(size_t i=0;i<limit;++i)if(aliases.facts[i].slot_plus_one>aliases.next)return false;
    for(size_t i=0;i<aliases.map_capacity;++i)if(aliases.map[i]>aliases.next)return false;
    for(size_t i=0;i<aliases.free_count;++i)if(aliases.free_slots[i]>=aliases.next)return false;
  }
  return true;
}
bool proof_window_checkpoint_write(FILE *f){return window_checkpoint(f,NULL,true);}
bool proof_window_checkpoint_read(FILE *f,FILE *out){return window_checkpoint(f,out,false);}
