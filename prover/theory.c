#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "theory.h"

static TheoryNode *nodes;
static size_t capacity, symbol_count = 2;
static uint64_t metadata_epoch;
enum { SLOT_FREE, SLOT_RESERVED, SLOT_SCRATCH };
static unsigned char *slots;
static size_t slot_capacity, reserved_count, scratch_live, scratch_peak;
/* Free ranges have boundary lengths and intrusive links at their first slot.
 * Exact bins cover sizes 1..31; larger bins cover powers-of-two ranges.
 * Two fixed-size bitmaps select a bin without scanning slots or a tree.
 * In a live scratch slot, length instead records its owning scratch frame. */
typedef struct { size_t length, previous, next; } FreeRun;
static FreeRun *free_runs;
enum { SMALL_BIN_BITS=5, SMALL_BINS=(1<<SMALL_BIN_BITS)-1, FREE_BINS=SMALL_BINS+64-SMALL_BIN_BITS };
static size_t free_heads[FREE_BINS];
static uint64_t free_bins[2];
_Static_assert(sizeof(size_t)<=sizeof(uint64_t), "theorem slot index width");

typedef struct { Symbol f, x, y, out; } DefinitionEntry;
static DefinitionEntry *definitions;
static size_t definition_capacity, definition_count;

static uint64_t mix(uint64_t x) {
  x ^= x >> 30; x *= UINT64_C(0xbf58476d1ce4e5b9);
  x ^= x >> 27; x *= UINT64_C(0x94d049bb133111eb);
  return x ^ (x >> 31);
}

static size_t definition_bucket(Symbol f, Symbol x, Symbol y, size_t size) {
  return (size_t)mix(f ^ mix(x + UINT64_C(0x9e3779b97f4a7c15)) ^
                    mix(y + UINT64_C(0xd1b54a32d192ed03))) & (size - 1);
}

static void grow_definitions(void) {
  size_t next = definition_capacity ? definition_capacity * 2 : 128;
  theory_require(next > definition_capacity && next <= SIZE_MAX / sizeof(DefinitionEntry), "definition index capacity");
  DefinitionEntry *table = calloc(next, sizeof(*table));
  theory_require(table != NULL, "definition index allocation");
  for (size_t i = 0; i < definition_capacity; ++i) {
    DefinitionEntry entry = definitions[i];
    if (!entry.out) continue;
    size_t slot = definition_bucket(entry.f, entry.x, entry.y, next);
    while (table[slot].out) slot = (slot + 1) & (next - 1);
    table[slot] = entry;
  }
  free(definitions);
  definitions = table;
  definition_capacity = next;
}

typedef struct { Theorem first; size_t count; } ScratchBlock;
static ScratchBlock *scratch_blocks;
static size_t scratch_depth, scratch_capacity;

void theory_require(bool ok, const char *operation) {
  if (!ok) {
    fprintf(stderr, "Logic failure: %s\n", operation);
    exit(EXIT_FAILURE);
  }
}

/* Both kinds of allocation use the same pool. No slot boundary is fixed:
 * reserved theorems and currently live scratch are protected, and every
 * other slot can be reused. Index zero remains the invalid theorem handle. */
static unsigned free_bin(size_t count) {
  if (count<=SMALL_BINS) return (unsigned)count-1;
  unsigned logarithm=63-(unsigned)__builtin_clzll(count);
  return SMALL_BINS+logarithm-SMALL_BIN_BITS;
}

static void unlink_free(size_t first) {
  FreeRun h=free_runs[first];
  unsigned bin=free_bin(h.length);
  if (h.previous) free_runs[h.previous].next=h.next;
  else free_heads[bin]=h.next;
  if (h.next) free_runs[h.next].previous=h.previous;
  if (!free_heads[bin]) free_bins[bin/64]&=~(UINT64_C(1)<<(bin%64));
}

static void link_free(size_t first,size_t count) {
  unsigned bin=free_bin(count);
  size_t next=free_heads[bin];
  free_runs[first]=(FreeRun){.length=count,.next=next};
  free_runs[first+count-1].length=count;
  if (next) free_runs[next].previous=first;
  free_heads[bin]=first;
  free_bins[bin/64]|=UINT64_C(1)<<(bin%64);
}

/* Coalesce only the two neighbours. Interior free slots need no metadata. */
static void release_slots(size_t first,size_t count) {
  size_t end=first+count;
  memset(slots+first,SLOT_FREE,count);
  if (first>1 && slots[first-1]==SLOT_FREE) {
    size_t left=free_runs[first-1].length;
    first-=left;
    unlink_free(first);
  }
  if (end<slot_capacity && slots[end]==SLOT_FREE) {
    size_t right=free_runs[end].length;
    unlink_free(end);
    end+=right;
  }
  link_free(first,end-first);
}

static void grow_slots(void) {
  size_t old=slot_capacity, next=old ? old*2 : 64;
  theory_require(next>old && next<=SIZE_MAX/sizeof(*free_runs), "theorem slot capacity");
  unsigned char *p=realloc(slots,next);
  theory_require(p!=NULL,"theorem slot allocation");
  slots=p;
  FreeRun *runs=realloc(free_runs,next*sizeof(*runs));
  theory_require(runs!=NULL,"free-list allocation");
  free_runs=runs;
  slot_capacity=next;
  slots[0]=SLOT_RESERVED; /* Invalid handle, never allocatable. */
  release_slots(old ? old : 1,next-(old ? old : 1));
}

static size_t find_free(size_t count) {
  unsigned bin=free_bin(count);
  size_t first=free_heads[bin];
  if (first && free_runs[first].length>=count) return first;
  /* A large bin can contain shorter ranges. Skip that bin rather than
   * searching its list; the next bin is guaranteed to fit. Allocation is
   * bounded good-fit, not lowest-address first-fit. Small bins are exact. */
  ++bin;
  unsigned word=bin/64;
  uint64_t available=free_bins[word] & (UINT64_MAX<<(bin%64));
  if (!available && !word) { word=1; available=free_bins[1]; }
  if (!available) return 0;
  return free_heads[64*word+(unsigned)__builtin_ctzll(available)];
}

static Theorem allocate_slots(size_t count, unsigned char kind) {
  theory_require(count!=0,"theorem slot count");
  size_t first;
  while (!(first=find_free(count))) grow_slots();
  size_t length=free_runs[first].length;
  unlink_free(first);
  memset(slots+first,kind,count);
  if (length>count) link_free(first+count,length-count);
  if (kind==SLOT_SCRATCH)
    for (size_t i=first;i<first+count;++i) free_runs[i].length=scratch_depth;
  return first;
}

Theorem theory_reserve(size_t count) {
  Theorem result = allocate_slots(count, SLOT_RESERVED);
  reserved_count += count;
  return result;
}

bool theory_is_reserved(Theorem t) {
  return t != 0 && t < slot_capacity && slots[t] == SLOT_RESERVED;
}

size_t theory_reserved_count(void) { return reserved_count; }
ScratchMark theory_scratch_mark(void) { return scratch_depth; }
size_t theory_scratch_peak(void) { return scratch_peak; }

Theorem theory_scratch_reserve(size_t count) {
  if (scratch_depth == scratch_capacity) {
    size_t next = scratch_capacity ? scratch_capacity * 2 : 32;
    theory_require(next > scratch_capacity && next <= SIZE_MAX / sizeof(ScratchBlock),
                   "scratch block capacity");
    ScratchBlock *p = realloc(scratch_blocks, next * sizeof(ScratchBlock));
    theory_require(p != NULL, "scratch block allocation");
    scratch_blocks = p;
    scratch_capacity = next;
  }
  Theorem result = allocate_slots(count, SLOT_SCRATCH);
  scratch_blocks[scratch_depth++] = (ScratchBlock){ result, count };
  scratch_live += count;
  if (scratch_live > scratch_peak) scratch_peak = scratch_live;
  return result;
}

static void release_scratch(ScratchMark mark, Theorem keep) {
  theory_require(mark <= scratch_depth, "scratch reset");
  while (scratch_depth > mark) {
    ScratchBlock block = scratch_blocks[--scratch_depth];
    size_t end=block.first+block.count, t=block.first;
    while (t<end) {
      if (slots[t]!=SLOT_SCRATCH || t==keep) { ++t; continue; }
      size_t first=t++;
      while (t<end && slots[t]==SLOT_SCRATCH && t!=keep) ++t;
      release_slots(first,t-first);
      scratch_live-=t-first;
    }
  }
}

void theory_scratch_reset(ScratchMark mark) { release_scratch(mark, 0); }

Theorem theory_scratch_return(ScratchMark mark, Theorem result) {
  theory_require(mark <= scratch_depth && result != 0 &&
                 result < slot_capacity && slots[result] != SLOT_FREE, "scratch return");
  bool local=slots[result]==SLOT_SCRATCH && free_runs[result].length>=mark;
  release_scratch(mark, result);
  /* At least one block was removed if the result was local, so there is
   * already capacity for the one surviving slot. No theorem is copied. */
  if (local) {
    free_runs[result].length=scratch_depth;
    scratch_blocks[scratch_depth++] = (ScratchBlock){ result, 1 };
  }
  return result;
}

void theory_scratch_return_many(ScratchMark mark, size_t count, const Theorem *results) {
  theory_require(mark<=scratch_depth && (results || !count),"scratch multiple return");
  if (!count) { theory_scratch_reset(mark); return; }
  if (count==1) { theory_scratch_return(mark,results[0]); return; }
  theory_require(count<=SIZE_MAX/sizeof(Theorem),"scratch multiple result count");
  Theorem *local=malloc(count*sizeof(*local));
  theory_require(local!=NULL,"scratch multiple result allocation");
  size_t n=0;
  for (size_t j=0;j<count;++j) {
    Theorem t=results[j];
    theory_require(t && t<slot_capacity && slots[t]!=SLOT_FREE,"scratch multiple result");
    bool found=false;
    for (size_t k=0;k<n;++k) found|=local[k]==t;
    if (found || slots[t]!=SLOT_SCRATCH) continue;
    if (free_runs[t].length>=mark) local[n++]=t;
  }
  theory_require(n<=SIZE_MAX-mark && mark+n<=SIZE_MAX/sizeof(*scratch_blocks),"scratch return capacity");
  if (mark+n>scratch_capacity) {
    ScratchBlock *p=realloc(scratch_blocks,(mark+n)*sizeof(*p));
    theory_require(p!=NULL,"scratch return allocation");
    scratch_blocks=p; scratch_capacity=mark+n;
  }
  /* Temporarily protect just these slots from reset. They remain scratch:
   * no reservation counter changes and no kernel instructions are needed. */
  for (size_t j=0;j<n;++j) slots[local[j]]=SLOT_RESERVED;
  theory_scratch_reset(mark);
  for (size_t j=0;j<n;++j) {
    slots[local[j]]=SLOT_SCRATCH;
    free_runs[local[j]].length=scratch_depth;
    scratch_blocks[scratch_depth++]=(ScratchBlock){local[j],1};
  }
  free(local);
}

Theorem theory_keep(Theorem result) {
  theory_require(result != 0 && result < slot_capacity && slots[result] != SLOT_FREE,
                 "reserve proof result");
  if (slots[result] == SLOT_SCRATCH) {
    slots[result] = SLOT_RESERVED;
    --scratch_live;
    ++reserved_count;
  }
  return result;
}

static void record_node(Symbol s, const char *name, Theorem definition) {
  theory_require(s == symbol_count, "all new nodes must use the theory API");
  if (s >= capacity) {
    size_t next = capacity ? capacity * 2 : 64;
    theory_require(next > capacity && next <= SIZE_MAX / sizeof(TheoryNode), "node capacity");
    TheoryNode *p = realloc(nodes, next * sizeof(TheoryNode));
    theory_require(p != NULL, "node allocation");
    memset(p + capacity, 0, (next - capacity) * sizeof(TheoryNode));
    nodes = p;
    capacity = next;
  }
  nodes[s] = (TheoryNode){ .name = name, .definition = definition };
  ++symbol_count;
}

void theory_import_begin(Theorem theorem_limit) {
  theory_require(symbol_count == 2 && slot_capacity == 0 && scratch_depth == 0 &&
                 theorem_limit > 1 && theorem_limit - 1 <= SIZE_MAX,
                 "declaration import requires an unused theory");
  theory_require(theory_reserve((size_t)(theorem_limit - 1)) == 1, "declaration theorem prefix");
}

void theory_import_node(Symbol symbol, const char *name, Theorem definition) {
  theory_require(symbol == symbol_count && reserved_count != 0, "sequential declaration import");
  if (definition) {
    theory_require(theory_is_reserved(definition), "imported definition is reserved");
    ThmBody h = *get_thm(definition);
    theory_require(h.out == symbol && h.f < symbol && h.x < symbol && h.y < symbol,
                   "imported definition must match the kernel and use earlier symbols");
    if (!definition_capacity || definition_count >= definition_capacity / 2) grow_definitions();
    size_t slot = definition_bucket(h.f, h.x, h.y, definition_capacity);
    while (definitions[slot].out) {
      DefinitionEntry entry = definitions[slot];
      /* External builders may give equal bodies distinct named symbols
       * (e.g. repeated SAT clauses). Keep each node's actual definition;
       * ordinary interning continues to choose the first representative. */
      if (entry.f == h.f && entry.x == h.x && entry.y == h.y) break;
      slot = (slot + 1) & (definition_capacity - 1);
    }
    if (!definitions[slot].out) {
      definitions[slot] = (DefinitionEntry){ h.f, h.x, h.y, symbol };
      ++definition_count;
    }
  }
  record_node(symbol, name, definition);
}

size_t theory_symbol_count(void) { return symbol_count; }

Symbol theory_opaque(const char *name) {
  Symbol s = new_node_opaque();
  theory_require(s != 0, "opaque node");
  record_node(s, name, 0);
  return s;
}

static bool body_is(Theorem t, Symbol out, Symbol f, Symbol x, Symbol y) {
  ThmBody b = *get_thm(t);
  return b.out == out && b.f == f && b.x == x && b.y == y;
}

void theory_constant(Symbol s, Theorem laws) {
  theory_require(s >= 2 && s < symbol_count &&
                theory_is_reserved(laws) && theory_is_reserved(laws + 1) &&
                body_is(laws, s, s, X, X) &&
                body_is(laws + 1, s, s, Y, Y), "constant registration");
  nodes[s].constant = laws;
  theory_require(++metadata_epoch != 0,"metadata epoch overflow");
}

void theory_unary(Symbol s, Theorem law) {
  theory_require(s >= 2 && s < symbol_count && theory_is_reserved(law) &&
                body_is(law, s, s, X, X),
                "unary registration");
  nodes[s].unary = law;
  theory_require(++metadata_epoch != 0,"metadata epoch overflow");
}
uint64_t theory_metadata_epoch(void) { return metadata_epoch; }

TheoryNode theory_node(Symbol s) {
  theory_require(s < symbol_count, "symbol lookup");
  if (s < 2) return (TheoryNode){ .name = s == X ? "X" : "Y" };
  return nodes[s];
}

Theorem theory_define(Symbol f, Symbol x, Symbol y) {
  theory_require(f < symbol_count && x < symbol_count && y < symbol_count,
                 "definition symbols");
  /* Only kernel identities are simplified here. Axiom-based rewriting
   * belongs to proving-bool.c. */
  if (f == X || f == Y || (x == X && y == Y)) {
    Theorem t = theory_scratch_reserve(1);
    bool ok = f == X ? rule_proj1(x, y, t)
            : f == Y ? rule_proj2(x, y, t) : rule_refl(f, t);
    theory_require(ok, "definition identity");
    return t;
  }
  if (!definition_capacity || definition_count >= definition_capacity / 2) grow_definitions();
  size_t slot = definition_bucket(f, x, y, definition_capacity);
  while (definitions[slot].out) {
    DefinitionEntry entry = definitions[slot];
    if (entry.f == f && entry.x == x && entry.y == y) return nodes[entry.out].definition;
    slot = (slot + 1) & (definition_capacity - 1);
  }
  Theorem t = theory_reserve(1);
  Symbol s = new_node_def(f, x, y, t);
  theory_require(s != 0, "definition");
  record_node(s, NULL, t);
  definitions[slot] = (DefinitionEntry){ f, x, y, s };
  ++definition_count;
  return t;
}
