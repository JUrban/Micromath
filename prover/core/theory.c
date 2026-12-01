#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include "prover/core/theory.h"
#include "prover/core/profile.h"
#include "prover/core/checkpoint-io.h"

/* Pack old pages with few surviving metadata records. The bitmap preserves
 * symbol order, so collection and definition interning can still scan in ID
 * order. Dense pages keep direct indexing. */
enum { NODE_PAGE_BITS=7, NODE_PAGE_SIZE=1<<NODE_PAGE_BITS, NODE_PACK_BELOW=NODE_PAGE_SIZE/4 };
typedef struct {
  size_t count; /* NODE_PAGE_SIZE for dense pages. */
  uint64_t occupied[NODE_PAGE_SIZE/64];
  TheoryNode records[];
} NodePage;
static NodePage **nodes;
static size_t capacity, symbol_count = 2;

static NodePage *new_node_page(size_t count) {
  NodePage *page=calloc(1,sizeof(*page)+count*sizeof(*page->records));
  theory_require(page!=NULL,"node page allocation");
  page->count=count;
  return page;
}

static TheoryNode *node_page_at(NodePage *page,size_t offset) {
  if (page->count==NODE_PAGE_SIZE) return &page->records[offset];
  size_t word=offset/64;
  uint64_t bit=UINT64_C(1)<<(offset%64), occupied=page->occupied[word];
  if (!(occupied&bit)) return NULL;
  size_t index=__builtin_popcountll(occupied&(bit-1));
  if (word) index+=__builtin_popcountll(page->occupied[0]);
  return &page->records[index];
}

static TheoryNode *node_at(Symbol s) {
  size_t index=s>>NODE_PAGE_BITS;
  NodePage *page=index<capacity ? nodes[index] : NULL;
  return page ? node_page_at(page,s&(NODE_PAGE_SIZE-1)) : NULL;
}

static TheoryNode *node_create(Symbol s) {
  size_t page=s>>NODE_PAGE_BITS;
  if (page>=capacity) {
    size_t next=capacity?capacity*2:16;
    theory_require(next>capacity && next<=SIZE_MAX/sizeof(*nodes),"node page capacity");
    nodes=realloc(nodes,next*sizeof(*nodes));
    theory_require(nodes!=NULL,"node page index allocation");
    memset(nodes+capacity,0,(next-capacity)*sizeof(*nodes));capacity=next;
  }
  size_t offset=s&(NODE_PAGE_SIZE-1);
  NodePage *old=nodes[page];
  if (old) {
    TheoryNode *record=node_page_at(old,offset);
    if (record) return record;
  }
  NodePage *dense=new_node_page(NODE_PAGE_SIZE);
  if (old) {
    for (size_t i=0;i<NODE_PAGE_SIZE;++i) {
      TheoryNode *record=node_page_at(old,i);
      if (record) dense->records[i]=*record;
    }
    free(old);
  }
  nodes[page]=dense;
  return &dense->records[offset];
}

static bool node_has_metadata(const TheoryNode *n) {
  return n->definition || n->name || n->constant || n->unary;
}

static void pack_node_page(size_t index,size_t live) {
  NodePage *old=nodes[index], *packed=live ? new_node_page(live) : NULL;
  if (packed) {
    size_t count=0;
    for (size_t offset=0;offset<NODE_PAGE_SIZE;++offset) {
      TheoryNode *n=node_page_at(old,offset);
      if (!n || !node_has_metadata(n)) continue;
      packed->occupied[offset/64]|=UINT64_C(1)<<(offset%64);
      packed->records[count++]=*n;
    }
    theory_require(count==live,"packed node count");
  }
  free(old);
  nodes[index]=packed;
}
static uint64_t metadata_epoch;
enum { SLOT_FREE, SLOT_RESERVED, SLOT_SCRATCH, SLOT_CACHE, SLOT_KEPT_CACHE, SLOT_IMPORTED };
static unsigned char *slots;
static size_t *references;
static Symbol *definition_owner;
static bool recording;
static Theorem imported_zero;
static unsigned imported_zero_width;
static size_t collected_at;
struct TheoryRoots { const Symbol *symbols; size_t count; struct TheoryRoots *next; };
static TheoryRoots *roots;
static size_t slot_capacity, reserved_count, scratch_live, scratch_peak;
static size_t live_peak, interval_peak, interval_scratch_peak, slot_extent, node_definitions;
static void sample_slots(void) {
  size_t live=reserved_count+scratch_live;
  if (live>live_peak) live_peak=live;
  if (live>interval_peak) interval_peak=live;
  if (scratch_live>interval_scratch_peak) interval_scratch_peak=scratch_live;
}
void theory_report_slots(const char *phase,uint64_t index) {
  static int enabled=-1;
  if (enabled<0) { const char *s=getenv("MICROMATH_SLOT_STATS"); enabled=s && !strcmp(s,"1"); }
  if (!enabled) return;
  fprintf(stderr,"SLOTS {\"phase\":\"%s\",\"index\":%llu,\"reserved\":%zu,\"scratch\":%zu,"
          "\"definitions\":%zu,\"peak_live\":%zu,\"peak_scratch\":%zu,\"interval_peak\":%zu,"
          "\"interval_scratch_peak\":%zu,\"extent\":%zu,\"symbols\":%zu,\"kernel_capacity\":%llu}\n",
          phase,(unsigned long long)index,reserved_count,scratch_live,node_definitions,
          live_peak,scratch_peak,interval_peak,interval_scratch_peak,slot_extent,symbol_count,
          (unsigned long long)get_thm_limit());
  interval_peak=reserved_count+scratch_live;
  interval_scratch_peak=scratch_live;
}
/* Free ranges have boundary lengths and intrusive links at their first slot.
 * Exact bins cover sizes 1..31; larger bins cover powers-of-two ranges.
 * Two fixed-size bitmaps select a bin without scanning slots or a tree.
 * In a live scratch slot, length instead records its owning scratch frame. */
/* Lengths also encode live scratch-frame ownership. Only free-run heads need
 * list links; see sat/Memory-layout.md for the lifetime invariants. */
enum { FREE_LINK_BITS = 7, FREE_LINK_SIZE = 1 << FREE_LINK_BITS };
typedef struct {
  size_t previous, next;
} FreeLinks;
typedef struct {
  size_t used;
  FreeLinks links[FREE_LINK_SIZE];
} FreeLinkPage;
static size_t *slot_aux;
static FreeLinkPage **free_link_pages;
static FreeLinkPage *free_link_spare; /* One empty page avoids allocator churn. */
static size_t free_link_page_capacity, free_link_page_live, free_link_page_peak;

static bool grow_free_link_index(size_t slots_needed) {
  size_t pages = (slots_needed - 1) / FREE_LINK_SIZE + 1;
  if (pages <= free_link_page_capacity) return true;
  FreeLinkPage **index = realloc(free_link_pages, pages * sizeof(*index));
  if (!index) return false;
  memset(index + free_link_page_capacity, 0,
         (pages - free_link_page_capacity) * sizeof(*index));
  free_link_pages = index;
  free_link_page_capacity = pages;
  return true;
}

static void reset_free_link_pages(void) {
  for (size_t i = 0; i < free_link_page_capacity; ++i) free(free_link_pages[i]);
  free(free_link_pages);
  free(free_link_spare);
  free_link_pages = NULL;
  free_link_spare = NULL;
  free_link_page_capacity = free_link_page_live = free_link_page_peak = 0;
}

static FreeLinks *free_link(size_t first) {
  FreeLinkPage *page = free_link_pages[first >> FREE_LINK_BITS];
  theory_require(page != NULL, "free-run link page exists");
  return &page->links[first & (FREE_LINK_SIZE - 1)];
}

static FreeLinks *new_free_link(size_t first) {
  size_t index = first >> FREE_LINK_BITS;
  FreeLinkPage *page = free_link_pages[index];
  if (!page) {
    page = free_link_spare;
    free_link_spare = NULL;
    if (!page)
      page = calloc(1, sizeof(*page));
    theory_require(page != NULL, "free-run link page allocation");
    free_link_pages[index] = page;
    if (++free_link_page_live > free_link_page_peak)
      free_link_page_peak = free_link_page_live;
  }
  ++page->used;
  return &page->links[first & (FREE_LINK_SIZE - 1)];
}

static void drop_free_link(size_t first) {
  size_t index = first >> FREE_LINK_BITS;
  FreeLinkPage *page = free_link_pages[index];
  theory_require(page && page->used, "free-run link page ownership");
  if (!--page->used) {
    free(free_link_spare);
    free_link_spare = page;
    free_link_pages[index] = NULL;
    --free_link_page_live;
  }
}
enum { SMALL_BIN_BITS=5, SMALL_BINS=(1<<SMALL_BIN_BITS)-1, FREE_BINS=SMALL_BINS+64-SMALL_BIN_BITS };
static size_t free_heads[FREE_BINS];
static uint64_t free_bins[2];
_Static_assert(sizeof(size_t)<=sizeof(uint64_t), "theorem slot index width");

/* The immutable kernel definition already stores the entire key and result.
 * Index its stable theorem handle, not a second copy of all four symbols.
 * Collection rebuilds the table after releasing dead definition slots. */
static Theorem *definitions;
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
  theory_require(next > definition_capacity && next <= SIZE_MAX / sizeof(*definitions), "definition index capacity");
  Theorem *table = calloc(next, sizeof(*table));
  theory_require(table != NULL, "definition index allocation");
  for (size_t i = 0; i < definition_capacity; ++i) {
    Theorem entry = definitions[i];
    if (!entry) continue;
    ThmBody h=*get_thm(entry);
    size_t slot = definition_bucket(h.f, h.x, h.y, next);
    while (table[slot]) slot = (slot + 1) & (next - 1);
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
  FreeLinks h = *free_link(first);
  unsigned bin = free_bin(slot_aux[first]);
  if (h.previous)
    free_link(h.previous)->next = h.next;
  else free_heads[bin]=h.next;
  if (h.next)
    free_link(h.next)->previous = h.previous;
  if (!free_heads[bin]) free_bins[bin/64]&=~(UINT64_C(1)<<(bin%64));
  drop_free_link(first);
}

static void link_free(size_t first,size_t count) {
  unsigned bin=free_bin(count);
  size_t next=free_heads[bin];
  *new_free_link(first) = (FreeLinks){.next = next};
  slot_aux[first] = count;
  slot_aux[first + count - 1] = count;
  if (next)
    free_link(next)->previous = first;
  free_heads[bin]=first;
  free_bins[bin/64]|=UINT64_C(1)<<(bin%64);
}

/* Coalesce only the two neighbours. Interior free slots need no metadata. */
static void release_slots(size_t first,size_t count) {
  size_t end=first+count;
  memset(slots+first,SLOT_FREE,count);
  if (first>1 && slots[first-1]==SLOT_FREE) {
    size_t left = slot_aux[first - 1];
    first-=left;
    unlink_free(first);
  }
  if (end<slot_capacity && slots[end]==SLOT_FREE) {
    size_t right = slot_aux[end];
    unlink_free(end);
    end+=right;
  }
  link_free(first,end-first);
}

static void grow_slots(void) {
  size_t old=slot_capacity, next=old ? old*2 : 64;
  theory_require(next > old && next <= SIZE_MAX / sizeof(*slot_aux), "theorem slot capacity");
  unsigned char *p=realloc(slots,next);
  theory_require(p!=NULL,"theorem slot allocation");
  slots=p;
  size_t *aux = realloc(slot_aux, next * sizeof(*aux));
  theory_require(aux != NULL, "slot length allocation");
  slot_aux = aux;
  theory_require(grow_free_link_index(next), "free-run page index allocation");
  size_t *refs=realloc(references,next*sizeof(*refs));
  Symbol *owners=realloc(definition_owner,next*sizeof(*owners));
  theory_require(refs && owners,"slot ownership allocation");
  references=refs; definition_owner=owners;
  memset(references+old,0,(next-old)*sizeof(*references));
  memset(definition_owner+old,0,(next-old)*sizeof(*definition_owner));
  slot_capacity=next;
  slots[0]=SLOT_RESERVED; /* Invalid handle, never allocatable. */
  release_slots(old ? old : 1,next-(old ? old : 1));
}

static size_t find_free(size_t count) {
  unsigned bin=free_bin(count);
  size_t first=free_heads[bin];
  if (first && slot_aux[first] >= count)
    return first;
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
  size_t length = slot_aux[first];
  unlink_free(first);
  memset(slots+first,kind,count);
  if (length>count) link_free(first+count,length-count);
  if (kind==SLOT_SCRATCH)
    for (size_t i = first; i < first + count; ++i)
      slot_aux[i] = scratch_depth;
  if (first+count>slot_extent) slot_extent=first+count;
  return first;
}

Theorem theory_reserve(size_t count) {
  Theorem result = allocate_slots(count, SLOT_RESERVED);
  reserved_count += count;
  sample_slots();
  return result;
}

bool theory_is_reserved(Theorem t) {
  return t != 0 && t < slot_capacity && slots[t]!=SLOT_FREE && slots[t]!=SLOT_SCRATCH;
}

size_t theory_reserved_count(void) { return reserved_count; }
size_t theory_slot_capacity(void) { return slot_capacity; }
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
  sample_slots();
  return result;
}

static void release_scratch(ScratchMark mark, Theorem keep) {
  theory_require(mark <= scratch_depth, "scratch reset");
  while (scratch_depth > mark) {
    ScratchBlock block = scratch_blocks[--scratch_depth];
    size_t end=block.first+block.count, t=block.first;
    while (t<end) {
      if (slots[t] != SLOT_SCRATCH || slot_aux[t] != scratch_depth || t == keep) {
        ++t;
        continue;
      }
      size_t first=t++;
      while (t < end && slots[t] == SLOT_SCRATCH && slot_aux[t] == scratch_depth && t != keep)
        ++t;
      release_slots(first,t-first);
      scratch_live-=t-first;
    }
  }
}

void theory_scratch_reset(ScratchMark mark) { release_scratch(mark, 0); }

Theorem theory_scratch_return(ScratchMark mark, Theorem result) {
  theory_require(mark <= scratch_depth && result != 0 &&
                 result < slot_capacity && slots[result] != SLOT_FREE, "scratch return");
  bool local = slots[result] == SLOT_SCRATCH && slot_aux[result] >= mark;
  release_scratch(mark, result);
  /* At least one block was removed if the result was local, so there is
   * already capacity for the one surviving slot. No theorem is copied. */
  if (local) {
    slot_aux[result] = scratch_depth;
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
    if (slot_aux[t] >= mark)
      local[n++] = t;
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
    slot_aux[local[j]] = scratch_depth;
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
  if (slots[result]==SLOT_CACHE) slots[result]=SLOT_KEPT_CACHE;
  return result;
}

Theorem theory_cache_reserve(void) {
  Theorem t=theory_reserve(1); slots[t]=SLOT_CACHE; return t;
}
bool theory_cache_adopt(Theorem t) {
  theory_require(t && t<slot_capacity && slots[t]!=SLOT_FREE,"cache adoption");
  if (slots[t]!=SLOT_SCRATCH) return false;
  slots[t]=SLOT_CACHE; --scratch_live; ++reserved_count;
  return true;
}
void theory_cache_release(Theorem t) {
  theory_require(theory_is_reserved(t) && (slots[t]==SLOT_CACHE || slots[t]==SLOT_KEPT_CACHE),
    "cache theorem lifetime");
  if (slots[t]==SLOT_KEPT_CACHE || references[t]) slots[t]=SLOT_RESERVED;
  else { --reserved_count; release_slots(t,1); }
}

Theorem theory_retain(Theorem result) {
  theory_require(result && result<slot_capacity && slots[result]!=SLOT_FREE,"retain proof result");
  if (slots[result]==SLOT_SCRATCH) theory_keep(result);
  theory_require(references[result]!=SIZE_MAX,"theorem ownership overflow");
  ++references[result];
  return result;
}
void theory_release(Theorem result) {
  if (!result) return;
  theory_require(theory_is_reserved(result) && references[result],"release owned theorem");
  if (--references[result] || slots[result]==SLOT_IMPORTED || definition_owner[result] ||
      slots[result]==SLOT_CACHE || slots[result]==SLOT_KEPT_CACHE) return;
  --reserved_count;
  release_slots(result,1);
}

TheoryRoots *theory_roots(const Symbol *symbols,size_t count) {
  theory_require(symbols || !count,"definition root array");
  TheoryRoots *r=malloc(sizeof(*r));
  theory_require(r!=NULL,"definition roots allocation");
  *r=(TheoryRoots){symbols,count,roots}; roots=r;
  return r;
}
void theory_roots_end(TheoryRoots *r) {
  TheoryRoots **p=&roots;
  while (*p && *p!=r) p=&(*p)->next;
  theory_require(*p!=NULL,"definition roots lifetime");
  *p=r->next; free(r);
}

static void collect_definitions(bool force,bool arities) {
  /* Batch linear scans: allow a small fixed nursery plus a fraction of the
   * retained vocabulary, rather than rescanning the graph for every hint. */
  if (!force && symbol_count-collected_at<1024+node_definitions/4) return;
  collected_at=symbol_count;
  unsigned char *marked=calloc(symbol_count,1);
  theory_require(marked!=NULL,"definition marking allocation");
  unsigned char *metadata_owners=NULL;
  bool arities_removed=false;
  if (arities) {
    metadata_owners=calloc(slot_extent,1);
    theory_require(metadata_owners!=NULL,"arity ownership marking allocation");
    for (size_t s=2;s<symbol_count;++s) {
      TheoryNode *n=node_at(s);
      if (!n || !n->definition) continue;
      if (n->constant) { ++metadata_owners[n->constant]; ++metadata_owners[n->constant+1]; }
      if (n->unary) ++metadata_owners[n->unary];
    }
  }
  for (size_t t=1;t<slot_extent;++t) {
    if (slots[t]==SLOT_FREE) continue;
    if (metadata_owners && metadata_owners[t] && slots[t]==SLOT_RESERVED &&
        references[t]==metadata_owners[t]) continue;
    /* Definitions are edges, not roots. Explicit holders and the imported
     * snapshot protect definitions even without another theorem using them. */
    if (definition_owner[t] && slots[t]!=SLOT_IMPORTED && !references[t]) continue;
    const ThmBody *h=get_thm(t);
    Symbol ss[]={h->out,h->f,h->x,h->y};
    for (unsigned j=0;j<4;++j) if (ss[j]<symbol_count) marked[ss[j]]=1;
  }
  for (TheoryRoots *r=roots;r;r=r->next)
    for (size_t i=0;i<r->count;++i) {
      if(r->symbols[i]>=symbol_count)
        fprintf(stderr,"Invalid live root: item %zu/%zu symbol %llu, symbol limit %zu\n",i,r->count,(unsigned long long)r->symbols[i],symbol_count);
      theory_require(r->symbols[i]<symbol_count,"live definition root");
      marked[r->symbols[i]]=1;
    }
  /* Definitions only refer backwards: one reverse scan closes all roots. */
  size_t page_count=((symbol_count-1)>>NODE_PAGE_BITS)+1;
  if (page_count>capacity) page_count=capacity;
  for (size_t page=page_count;page--;) if (nodes[page]) {
    size_t begin=page<<NODE_PAGE_BITS,end=begin+NODE_PAGE_SIZE;
    if (end>symbol_count) end=symbol_count;
    for (size_t s=end;s-->begin;) if (marked[s]) {
      TheoryNode *n=node_page_at(nodes[page],s-begin);
      if (!n || !n->definition) continue;
      ThmBody h=*get_thm(n->definition);
      marked[h.f]=marked[h.x]=marked[h.y]=1;
    }
  }
  for (size_t page=0;page<page_count;++page) if (nodes[page]) {
    size_t begin=page<<NODE_PAGE_BITS,end=begin+NODE_PAGE_SIZE;
    if (end>symbol_count) end=symbol_count;
    size_t live=0;
    for (size_t s=begin;s<end;++s) {
      TheoryNode *node=node_page_at(nodes[page],s-begin);
      if (!node) continue;
      if (!marked[s] && node->definition) {
        if (arities) {
          Theorem constant=node->constant,unary=node->unary;
          node->constant=node->unary=0;
          if (unary) theory_release(unary);
          if (constant) { theory_release(constant); theory_release(constant+1); }
          arities_removed|=constant || unary;
        }
        Theorem t=node->definition;
        theory_require(!references[t] && slots[t]!=SLOT_IMPORTED,"unrooted definition ownership");
        node->definition=0; definition_owner[t]=0;
        --node_definitions; --reserved_count; release_slots(t,1);
      }
      live+=node_has_metadata(node);
    }
    if (!live || (live<NODE_PACK_BELOW && live<nodes[page]->count && end<symbol_count))
      pack_node_page(page,live);
  }
  free(marked);
  free(metadata_owners);
  if (arities_removed) theory_require(++metadata_epoch!=0,"metadata epoch overflow");
  /* Rebuild interning without dead bodies. A future request for a discarded
   * body gets a fresh symbol and a genuine kernel definition, never an
   * unchecked restoration of the old theorem. */
  /* The surviving node definitions contain the entire index. Release the
   * old table before allocating its replacement: retaining both can double
   * a large index's peak memory even when collection does not shrink it. */
  free(definitions);
  definition_capacity=128;
  while (definition_capacity/2<node_definitions) definition_capacity*=2;
  definitions=calloc(definition_capacity,sizeof(*definitions));
  theory_require(definitions!=NULL,"live definition index allocation");
  definition_count=0;
  for (size_t page=0;page<page_count;++page) if (nodes[page]) {
    size_t begin=page<<NODE_PAGE_BITS,end=begin+NODE_PAGE_SIZE;
    if (end>symbol_count) end=symbol_count;
    for (size_t s=begin;s<end;++s) {
      TheoryNode *n=node_page_at(nodes[page],s-begin);
      if (!n || !n->definition) continue;
      ThmBody h=*get_thm(n->definition);
      size_t bucket=definition_bucket(h.f,h.x,h.y,definition_capacity);
      while (definitions[bucket]) {
        ThmBody previous=*get_thm(definitions[bucket]);
        if (previous.f==h.f && previous.x==h.x && previous.y==h.y) break;
        bucket=(bucket+1)&(definition_capacity-1);
      }
      /* Imported/fresh definitions can have duplicate bodies. Preserve the
       * earliest live representative, just as ordinary interning does. */
      if (!definitions[bucket]) { definitions[bucket]=n->definition; ++definition_count; }
    }
  }
}

void theory_collect_definitions(bool force) { collect_definitions(force,false); }
void theory_collect_temporary_definitions(bool force) { collect_definitions(force,true); }

static void record_node(Symbol s, const char *name, Theorem definition) {
  theory_require(s == symbol_count, "all new nodes must use the theory API");
  *node_create(s)=(TheoryNode){ .name=name, .definition=definition };
  if (definition) definition_owner[definition]=s;
  node_definitions+=definition!=0;
  ++symbol_count;
}

Theorem theory_import_input_limit(Theorem used) {
  return imported_zero && used==imported_zero+imported_zero_width ? imported_zero : used;
}

void theory_import_replay(void) {
  if (!imported_zero) return;
  ScratchMark mark=theory_scratch_mark();
  Theorem refs=theory_scratch_reserve(3);
  for (unsigned i=0;i<imported_zero_width;++i) {
    ThmBody h=*get_thm(i);
    theory_require(rule_refl(h.x,refs) && rule_refl(h.y,refs+1) &&
                   rule_refl(h.out,refs+2) &&
                   rule_substitute1(i,refs,refs+1,refs+2,imported_zero+i),
                   "copy imported theorem zero");
  }
  theory_scratch_reset(mark);
}
Theorem theory_import_theorem(Theorem t) {
  if (t==UINT64_MAX) return 0;
  if (t) return imported_zero_width==2 && t==1 ? imported_zero+1 : t;
  if (!imported_zero) {
    ThmBody h=*get_thm(0), next=*get_thm(1);
    /* Preserve the adjacency required by saved constant-law pairs. */
    imported_zero_width=(h.out==h.f && h.x==X && h.y==X &&
                         next.out==h.out && next.f==h.f && next.x==Y && next.y==Y) ? 2 : 1;
    imported_zero=theory_reserve(imported_zero_width);
    if (imported_zero_width==2) theory_retain(1);
    if (recording) theory_import_replay();
    else {
      /* Import aliases, not new premises. Compact export identifies these
       * bodies with the original slots; raw export replays copies at begin.
       * Leave no preparatory reflexivities outside the input snapshot. */
      for (unsigned i=0;i<imported_zero_width;++i) {
        ThmBody body=*get_thm(i);
        theory_require(_set_thm(body.out,body.f,body.x,body.y,imported_zero+i),
                       "import theorem zero");
      }
    }
  }
  return imported_zero;
}

void theory_import_begin(Theorem theorem_limit) {
  theory_require(symbol_count == 2 && slot_capacity == 0 && scratch_depth == 0 &&
                 theorem_limit > 1 && theorem_limit - 1 <= SIZE_MAX,
                 "declaration import requires an unused theory");
  theory_require(theory_reserve((size_t)(theorem_limit - 1)) == 1, "declaration theorem prefix");
  memset(slots+1,SLOT_IMPORTED,(size_t)theorem_limit-1);
}

/* Imports can reclaim unnamed dummy facts. Named dummy facts are retained
 * before this pass. No kernel operations occur. */
void theory_import_reclaim_empty(void) {
  for (size_t t=1;t<slot_extent;) {
    ThmBody h=*get_thm(t);
    if (slots[t]!=SLOT_IMPORTED || references[t] || h.out || h.f || h.x || h.y) { ++t; continue; }
    size_t first=t++;
    while (t<slot_extent && slots[t]==SLOT_IMPORTED && !references[t]) {
      h=*get_thm(t); if (h.out || h.f || h.x || h.y) break;
      ++t;
    }
    reserved_count-=t-first;
    release_slots(first,t-first);
  }
}

void theory_recording(bool active) { recording=active; }
void theory_snapshot_boundary(void) {
  theory_require(!recording,"finish proof recording before saving theory state");
  theory_require(scratch_depth==0,"reset scratch frames before saving theory state");
  for (size_t t=1;t<slot_extent;++t)
    theory_require(slots[t]!=SLOT_CACHE && slots[t]!=SLOT_KEPT_CACHE,"close recipe caches before saving theory state");
}
uint64_t theory_clear_unused(void) {
  theory_snapshot_boundary();
  Theorem count=get_thm_used_space();
  uint64_t cleared=0;
  for (Theorem t=1;t<count;++t) {
    if (theory_is_reserved(t)) continue;
    ThmBody h=*get_thm(t);
    if (!h.out && !h.f && !h.x && !h.y) continue;
    /* This is the trivially true X=X(X,X), not an admission. Clearing only
     * unowned slots leaves every live handle and the symbol numbering intact. */
    theory_require(rule_proj1(X,X,t),"clear discarded theorem");
    ++cleared;
  }
  return cleared;
}

/* Kernel dumping trims all trailing zero facts. If a named dummy theorem
 * would otherwise disappear, append one harmless nonzero fact after it. */
void theory_snapshot_anchor(Theorem after) {
  theory_snapshot_boundary();
  theory_require(after<SIZE_MAX,"snapshot anchor index");
  size_t t=(size_t)after+1;
  for (;;) {
    while (t>=slot_capacity) grow_slots();
    if (slots[t]==SLOT_FREE) break;
    ++t;
  }
  theory_require(slots[t]==SLOT_FREE,"snapshot anchor slot");
  size_t first=t;
  while (first>1 && slots[first-1]==SLOT_FREE) --first;
  size_t end = first + slot_aux[first];
  unlink_free(first);
  slots[t]=SLOT_RESERVED; ++reserved_count;
  if (t+1>slot_extent) slot_extent=t+1;
  if (first<t) link_free(first,t-first);
  if (t+1<end) link_free(t+1,end-t-1);
  theory_require(rule_refl(X,t),"snapshot dummy anchor");
  sample_slots();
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
    while (definitions[slot]) {
      ThmBody entry = *get_thm(definitions[slot]);
      /* External builders may give equal bodies distinct named symbols
       * (e.g. repeated SAT clauses). Keep each node's actual definition;
       * ordinary interning continues to choose the first representative. */
      if (entry.f == h.f && entry.x == h.x && entry.y == h.y) break;
      slot = (slot + 1) & (definition_capacity - 1);
    }
    if (!definitions[slot]) {
      definitions[slot] = definition;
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
  Theorem previous=node_create(s)->constant;
  if (previous!=laws) {
    theory_retain(laws);theory_retain(laws+1);
    node_create(s)->constant = laws;
    if (previous) {theory_release(previous);theory_release(previous+1);}
  }
  theory_require(++metadata_epoch != 0,"metadata epoch overflow");
}

void theory_unary(Symbol s, Theorem law) {
  theory_require(s >= 2 && s < symbol_count && theory_is_reserved(law) &&
                body_is(law, s, s, X, X),
                "unary registration");
  /* Registration outlives temporary clients that may retain this same law
   * in an application cache and release it when that cache is destroyed. */
  Theorem previous=node_create(s)->unary;
  if (previous!=law) {
    node_create(s)->unary = theory_retain(law);
    if (previous) theory_release(previous);
  }
  theory_require(++metadata_epoch != 0,"metadata epoch overflow");
}
uint64_t theory_metadata_epoch(void) { return metadata_epoch; }

TheoryNode theory_node(Symbol s) {
  theory_require(s < symbol_count, "symbol lookup");
  if (s < 2) return (TheoryNode){ .name = s == X ? "X" : "Y" };
  TheoryNode *node=node_at(s);
  return node ? *node : (TheoryNode){0};
}

Theorem theory_lookup_definition(Symbol f, Symbol x, Symbol y) {
  if (!definition_capacity) return 0;
  size_t slot=definition_bucket(f,x,y,definition_capacity);
  while (definitions[slot]) {
    ThmBody e=*get_thm(definitions[slot]);
    if (e.f==f && e.x==x && e.y==y) return definitions[slot];
    slot=(slot+1)&(definition_capacity-1);
  }
  return 0;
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
  while (definitions[slot]) {
    ThmBody entry = *get_thm(definitions[slot]);
    if (entry.f == f && entry.x == x && entry.y == y) return definitions[slot];
    slot = (slot + 1) & (definition_capacity - 1);
  }
  Theorem t = theory_reserve(1);
  errno = 0;
  Symbol s = new_node_def(f, x, y, t);
  if (!s) {
    int error=errno;
    fprintf(stderr,"Definition failure: f=%llu x=%llu y=%llu last_symbol=%llu "
      "slot=%llu kernel_capacity=%llu (%.1f MiB), reserved=%zu symbols=%zu "
      "slot_capacity=%zu allocator_arrays=%.1f MiB definition_index=%.1f MiB; errno=%d (%s)\n",
      (unsigned long long)f,(unsigned long long)x,(unsigned long long)y,
      (unsigned long long)get_last_const(),(unsigned long long)t,
      (unsigned long long)get_thm_limit(),get_thm_limit()*(double)sizeof(ThmBody)/1048576.,
      reserved_count,symbol_count,slot_capacity,
      (slot_capacity*(double)(sizeof(*slots)+sizeof(*slot_aux)+sizeof(*references)+sizeof(*definition_owner))+
       free_link_page_capacity*(double)sizeof(*free_link_pages)+
       (free_link_page_live+(free_link_spare!=NULL))*(double)sizeof(FreeLinkPage))/1048576.,
      definition_capacity*(double)sizeof(*definitions)/1048576.,error,strerror(error));
  }
  theory_require(s != 0, "definition");
  record_node(s, NULL, t);
  definitions[slot] = t;
  ++definition_count;
  return t;
}

/* Failure-only rendering deliberately does not depend on the dump printer. */
static void diagnostic_symbol(Symbol s) {
  fprintf(stderr,"s%llu",(unsigned long long)s);
  if(s>=symbol_count)return;
  const char *name=theory_node(s).name;
  if(!name)return;
  fputs("[\"",stderr);
  unsigned i=0;
  for(;name[i] && i<64;++i){
    unsigned char c=(unsigned char)name[i];
    if(c<' ' || c>=127 || c=='"' || c=='\\')fprintf(stderr,"\\x%02x",c);
    else fputc(c,stderr);
  }
  if(name[i])fputs("...",stderr);
  fputs("\"]",stderr);
}
static void diagnostic_term(Symbol s,unsigned depth,unsigned *budget) {
  if(!*budget){fputs("...",stderr);return;}--*budget;
  diagnostic_symbol(s);
  if(!depth || s>=symbol_count)return;
  Theorem d=theory_node(s).definition;if(!d)return;
  ThmBody h=*get_thm(d);fputc('(',stderr);
  diagnostic_symbol(h.f);fputc(' ',stderr);
  diagnostic_term(h.x,depth-1,budget);fputc(' ',stderr);
  diagnostic_term(h.y,depth-1,budget);fputc(')',stderr);
}
static TheoryBudget *active_budget;
void theory_budget_begin(TheoryBudget *b,const char *label,Symbol first,Symbol second,
                         uint64_t steps,uint64_t unfolds) {
  theory_require(b && label,"proof budget scope and label");
  theory_require(!steps || recording,"kernel-call budget requires active proof recording");
  for(TheoryBudget *p=active_budget;p;p=p->previous)
    theory_require(p!=b,"proof budget scope already active");
  *b=(TheoryBudget){.label=label,.first=first,.second=second,
    .step_limit=steps,.unfold_limit=unfolds,.previous=active_budget};
  active_budget=b;
}
void theory_budget_end(TheoryBudget *b) {
  theory_require(b && active_budget==b,"proof budget scopes close in LIFO order");
  active_budget=b->previous;
}
static void budget_exhausted(const TheoryBudget *b,const char *kind) {
  fprintf(stderr,"Proof budget exhausted (%s): %.120s\n"
    "  kernel calls: %llu (limit %llu); definition unfoldings: %llu (limit %llu)\n",
    kind,b->label,(unsigned long long)b->steps,(unsigned long long)b->step_limit,
    (unsigned long long)b->unfolds,(unsigned long long)b->unfold_limit);
  unsigned fuel=24;fputs("  first: ",stderr);diagnostic_term(b->first,3,&fuel);
  fuel=24;fputs("\n  second: ",stderr);diagnostic_term(b->second,3,&fuel);
  fputs("\n  recent unfolded definitions (oldest first):",stderr);
  uint64_t start=b->unfolds>8?b->unfolds-8:0;
  for(uint64_t i=start;i<b->unfolds;++i){fputc(' ',stderr);diagnostic_symbol(b->recent[i%8]);}
  fputc('\n',stderr);proof_profile_diagnose(stderr);
  fputs("Check missing folds or a small conversion lemma; no proof fallback was attempted.\n",stderr);
  exit(EXIT_FAILURE);
}
void theory_budget_step(void) {
  for(TheoryBudget *b=active_budget;b;b=b->previous) {
    ++b->steps;
    if(b->step_limit && b->steps>b->step_limit)budget_exhausted(b,"kernel calls");
  }
}
void theory_budget_unfold(Symbol op) {
  for(TheoryBudget *b=active_budget;b;b=b->previous) {
    b->recent[b->unfolds%8]=op;++b->unfolds;
    if(b->unfold_limit && b->unfolds>b->unfold_limit)budget_exhausted(b,"definition unfoldings");
  }
}
void theory_diagnose_terms(const char *op,Symbol expected,Symbol actual) {
  proof_profile_diagnose(stderr);
  fprintf(stderr,"Proof mismatch: %s\n  expected: ",op);unsigned budget=24;
  diagnostic_term(expected,3,&budget);fputs("\n  actual:   ",stderr);budget=24;
  diagnostic_term(actual,3,&budget);fputs("\n  structural difference: root",stderr);
  for(unsigned i=0;i<12 && expected!=actual;++i){
    if(expected>=symbol_count || actual>=symbol_count)break;
    Theorem da=theory_node(expected).definition,db=theory_node(actual).definition;
    if(!da || !db)break;
    ThmBody a=*get_thm(da),b=*get_thm(db);
    if(a.f!=b.f){fputs(".f",stderr);expected=a.f;actual=b.f;break;}
    if(a.x!=b.x){fputs(".x",stderr);expected=a.x;actual=b.x;}
    else if(a.y!=b.y){fputs(".y",stderr);expected=a.y;actual=b.y;}
    else break;
  }
  fputs(": ",stderr);diagnostic_symbol(expected);fputs(" vs ",stderr);diagnostic_symbol(actual);fputc('\n',stderr);
  fputs("  differing subterms: ",stderr);budget=20;diagnostic_term(expected,3,&budget);
  fputs(" vs ",stderr);budget=20;diagnostic_term(actual,3,&budget);fputc('\n',stderr);
}
void theory_diagnose_theorem(const char *op,Theorem t) {
  proof_profile_diagnose(stderr);
  ThmBody h=*get_thm(t);
  fprintf(stderr,"Proof shape: %s; theorem %llu = {%llu,%llu,%llu,%llu}\n",op,
    (unsigned long long)t,(unsigned long long)h.out,(unsigned long long)h.f,
    (unsigned long long)h.x,(unsigned long long)h.y);
}

/* Restartable producer state. Rebuild the allocator's free-list links rather
 * than persisting pointers or stale interior free-run bookkeeping. */
static bool checkpoint_theory(FILE *f,bool write) {
  if(!checkpoint_header(f,"theory-1",write))return false;
  size_t old_symbols=symbol_count;
  size_t ns=symbol_count,nslots=slot_capacity,nscratch=scratch_depth,ndefs=definition_capacity;
  if(!CP_VALUE(f,ns,write)||!CP_VALUE(f,nslots,write)||!CP_VALUE(f,nscratch,write)||!CP_VALUE(f,ndefs,write))return false;
  if(ns!=get_last_const()+1 || ns<2 || !nslots ||
     nslots>SIZE_MAX/sizeof(*slot_aux) || nslots>SIZE_MAX/sizeof(*scratch_blocks) ||
     nscratch>nslots || ndefs>SIZE_MAX/sizeof(Theorem) || (ndefs&&(ndefs&(ndefs-1))))return false;
  if(!write){
    free(slots);free(references);free(definition_owner);free(slot_aux);free(scratch_blocks);free(definitions);
    reset_free_link_pages();
    slots=calloc(nslots,1);references=calloc(nslots,sizeof(*references));
    definition_owner=calloc(nslots,sizeof(*definition_owner));slot_aux=calloc(nslots,sizeof(*slot_aux));
    scratch_blocks=calloc(nscratch?nscratch:1,sizeof(*scratch_blocks));
    definitions=calloc(ndefs?ndefs:1,sizeof(*definitions));
    if(!slots||!references||!definition_owner||!slot_aux||!scratch_blocks||!definitions||
       !grow_free_link_index(nslots))return false;
    slot_capacity=nslots;scratch_depth=scratch_capacity=nscratch;definition_capacity=ndefs;
    for(size_t p=0;p<capacity;++p)if(nodes[p])for(size_t j=0;j<nodes[p]->count;++j){
      TheoryNode *n=&nodes[p]->records[j];
      *n=(TheoryNode){.name=n->name};
    }
    symbol_count=ns;
    size_t pages=(ns+NODE_PAGE_SIZE-1)>>NODE_PAGE_BITS;
    if(pages>capacity){
      NodePage **expanded=realloc(nodes,pages*sizeof(*nodes));if(!expanded)return false;
      nodes=expanded;memset(nodes+capacity,0,(pages-capacity)*sizeof(*nodes));capacity=pages;
    }
  }
#define CP_SCALAR(v) if(!CP_VALUE(f,v,write))return false
  CP_SCALAR(metadata_epoch);CP_SCALAR(imported_zero);CP_SCALAR(imported_zero_width);
  CP_SCALAR(collected_at);CP_SCALAR(reserved_count);CP_SCALAR(scratch_live);CP_SCALAR(scratch_peak);
  CP_SCALAR(slot_extent);CP_SCALAR(node_definitions);CP_SCALAR(definition_count);
#undef CP_SCALAR
  if(!CP_ARRAY(f,slots,nslots,write)||!CP_ARRAY(f,references,nslots,write)||
     !CP_ARRAY(f,definition_owner,nslots,write)||!CP_ARRAY(f,scratch_blocks,nscratch,write)||
     !CP_ARRAY(f,definitions,ndefs,write))return false;
  if(slot_extent>nslots||definition_count>ndefs||slots[0]!=SLOT_RESERVED)return false;
  for(size_t t=1;t<nslots;++t)if(slots[t]>SLOT_IMPORTED||slots[t]==SLOT_CACHE||slots[t]==SLOT_KEPT_CACHE)return false;
  if(write){
    for(Symbol s=2;s<ns;++s){TheoryNode n=theory_node(s);
      if(!n.definition&&!n.unary&&!n.constant)continue;
      if(!CP_VALUE(f,s,true)||!CP_VALUE(f,n.definition,true)||!CP_VALUE(f,n.unary,true)||!CP_VALUE(f,n.constant,true))return false;
    }
    Symbol end=UINT64_MAX;if(!CP_VALUE(f,end,true))return false;
  }else{
    Symbol previous=1;
    for(;;){Symbol s;TheoryNode n={0};if(!CP_VALUE(f,s,false))return false;if(s==UINT64_MAX)break;
      if(s<=previous||s>=ns||!CP_VALUE(f,n.definition,false)||!CP_VALUE(f,n.unary,false)||!CP_VALUE(f,n.constant,false))return false;
      previous=s;
      Theorem ids[]={n.definition,n.unary,n.constant};
      for(unsigned k=0;k<3;++k)if(ids[k]&&(ids[k]>=nslots||slots[ids[k]]==SLOT_FREE))return false;
      if(n.definition){ThmBody h=*get_thm(n.definition);if(h.out!=s||h.f>=s||h.x>=s||h.y>=s)return false;}
      TheoryNode *dest=node_create(s);if(s<old_symbols)n.name=dest->name;*dest=n;
    }
    memset(free_heads,0,sizeof(free_heads));memset(free_bins,0,sizeof(free_bins));
    size_t reserved=0,live=0;
    for(size_t i=1;i<nslots;){
      if(slots[i]==SLOT_FREE){size_t begin=i++;while(i<nslots&&slots[i]==SLOT_FREE)++i;link_free(begin,i-begin);}
      else {if(slots[i]==SLOT_SCRATCH)++live;else ++reserved;++i;}
    }
    if(reserved!=reserved_count||live!=scratch_live)return false;
    for(size_t i=0;i<nscratch;++i){ScratchBlock b=scratch_blocks[i];
      if(!b.first||b.first>=nslots||b.count>nslots-b.first)return false;
      for(size_t t=b.first;t<b.first+b.count;++t)if(slots[t]==SLOT_SCRATCH)slot_aux[t]=i;
    }
    for(size_t i=0;i<ndefs;++i)if(definitions[i]&&(definitions[i]>=nslots||!definition_owner[definitions[i]]))return false;
  }
  return !ferror(f);
}
bool theory_checkpoint_write(FILE *f){return checkpoint_theory(f,true);}
bool theory_checkpoint_read(FILE *f){return checkpoint_theory(f,false);}
