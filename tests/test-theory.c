#include <stdio.h>
#include "prover/core/theory.h"

static unsigned char model[65536];
static void model_allocate(size_t first,size_t count) {
  theory_require(first>0 && first<sizeof(model) && count<=sizeof(model)-first,
                 "allocator reference model capacity");
  for (size_t i=first;i<first+count;++i) {
    theory_require(model[i]==0,"allocation overlaps neither scratch nor reserved slots");
    model[i]=1;
  }
}

static void allocator_stress(Symbol a) {
  for (size_t i = 1; i < sizeof(model); ++i) model[i] = theory_is_reserved(i) ? 2 : 0;
  struct { Theorem first; size_t count; ScratchMark mark; } blocks[4096];
  size_t depth = 0;
  uint32_t random = 0x82af1243;
  ScratchMark initial = theory_scratch_mark();
  for (unsigned step = 0; step < 4096; ++step) {
    random ^= random << 13; random ^= random >> 17; random ^= random << 5;
    if (!depth || random % 5 < 3) {
      size_t count = step == 0 ? 20000 : 1 + random % 129;
      ScratchMark mark = theory_scratch_mark();
      Theorem first = theory_scratch_reserve(count);
      model_allocate(first,count);
      blocks[depth].first = first; blocks[depth].count = count; blocks[depth].mark = mark;
      ++depth;
      if (random % 7 == 0) {
        Theorem kept = first + (random >> 8) % count;
        theory_require(rule_refl(a, kept), "allocator stress retained body");
        theory_keep(kept);
        model[kept] = 2;
      }
    } else {
      size_t to = (random >> 8) % depth;
      theory_scratch_reset(blocks[to].mark);
      while (depth > to) {
        --depth;
        for (size_t i = blocks[depth].first; i < blocks[depth].first + blocks[depth].count; ++i)
          if (model[i] == 1) model[i] = 0;
      }
    }
  }
  theory_scratch_reset(initial);
  for (size_t i = 1; i < sizeof(model); ++i)
    if (model[i] == 2) theory_require(theory_is_reserved(i), "stress reservations survive reset");
}

/* Keep adjacent slots across link-page boundaries, then grow metadata with
 * live free-run heads. Reserved bodies must survive coalescing and reuse. */
static void free_link_page_boundaries(Symbol a, Symbol b) {
  ScratchMark mark = theory_scratch_mark();
  Theorem first = theory_scratch_reserve(512);
  Theorem boundary = first + (128 - first % 128);
  const Theorem kept[] = {boundary - 1, boundary, boundary + 127, boundary + 128};
  theory_require(kept[0] / 128 != kept[1] / 128 && kept[2] / 128 != kept[3] / 128,
                 "reservations straddle absolute link-page boundaries");
  for (size_t i = 0; i < 4; ++i) {
    Theorem t = kept[i];
    theory_require(rule_refl(a, t), "page-boundary reservation body");
    theory_keep(t);
  }
  theory_scratch_reset(mark);
  size_t capacity = theory_slot_capacity();
  /* A request as large as the old capacity cannot fit while reserved slots
   * remain. It forces metadata/index growth regardless of the prelude. */
  Theorem block = theory_scratch_reserve(capacity);
  theory_require(theory_slot_capacity() > capacity, "metadata grew with live free-run heads");
  for (size_t i = 0; i < capacity; ++i) {
    for (size_t j = 0; j < 4; ++j)
      theory_require(block + i != kept[j], "page-boundary slot protected");
    theory_require(rule_refl(b, block + i), "page-boundary scratch body");
  }
  theory_scratch_reset(mark);
  for (size_t i = 0; i < 4; ++i)
    theory_require(get_thm(kept[i])->out == a, "page-boundary body preserved");
}

static void returned_ownership(Symbol a,Symbol b) {
  ScratchMark outer=theory_scratch_mark();
  theory_scratch_reserve(3);
  ScratchMark inner=theory_scratch_mark();
  Theorem block=theory_scratch_reserve(7),result=block+3;
  theory_require(rule_refl(a,result),"returned interior result");
  theory_require(theory_scratch_return(inner,result)==result &&
    theory_scratch_mark()==inner+1,"interior result owns surviving frame");
  ScratchMark newer=theory_scratch_mark();
  theory_scratch_reserve(65);
  theory_require(theory_scratch_return(newer,result)==result &&
    theory_scratch_mark()==newer,"older result needs no new frame");
  theory_require(theory_scratch_return(outer,result)==result &&
    theory_scratch_mark()==outer+1,"return transfers result to outer frame");
  Theorem overwrite=theory_scratch_reserve(128);
  for (size_t i=0;i<128;++i)
    theory_require(overwrite+i!=result && rule_refl(b,overwrite+i),"returned slot stays protected");
  theory_require(get_thm(result)->out==a,"returned theorem body survives reuse");
  theory_scratch_reset(outer);
}

static void multiple_results(Symbol a, Symbol b) {
  ScratchMark outer=theory_scratch_mark();
  Theorem old=theory_scratch_reserve(1);
  theory_require(rule_refl(a,old),"older multiple-return result");
  ScratchMark mark=theory_scratch_mark();
  Theorem block=theory_scratch_reserve(64);
  for (size_t i=0;i<64;++i) theory_require(rule_refl(i%2 ? a : b,block+i),"multiple return bodies");
  Theorem keep[]={old,block+1,block+32,block+1};
  size_t reserved=theory_reserved_count();
  theory_scratch_return_many(mark,4,keep);
  theory_require(theory_scratch_mark()==mark+2 && theory_reserved_count()==reserved,"multiple return deduplicates local results");
  for (size_t i=0;i<80;++i) {
    Theorem t=theory_scratch_reserve(1);
    theory_require(t!=old && t!=block+1 && t!=block+32 && rule_refl(b,t),"multiple results survive scratch reuse");
  }
  theory_require(get_thm(old)->out==a && get_thm(block+1)->out==a && get_thm(block+32)->out==b,"multiple result statements");
  theory_scratch_reset(mark);
  theory_require(theory_scratch_reserve(64)==block,"multiple result slots are released");
  theory_scratch_reset(mark);
  /* More surviving results than the original number of allocation blocks. */
  Theorem many=theory_scratch_reserve(128), all[128];
  for (size_t i=0;i<128;++i) {
    all[i]=many+i;
    theory_require(rule_refl(a,all[i]),"many return bodies");
  }
  theory_scratch_return_many(mark,128,all);
  theory_require(theory_scratch_mark()==mark+128,"multiple return grows block metadata");
  theory_scratch_return_many(mark,0,NULL);
  theory_require(theory_scratch_reserve(128)==many,"empty return releases all results");
  theory_scratch_reset(outer);
}
static void disposable_ownership(Symbol f,Symbol a,Symbol b) {
  ScratchMark mark=theory_scratch_mark();
  Theorem t=theory_scratch_reserve(1);
  theory_require(rule_refl(a,t),"owned certificate");
  theory_retain(t); theory_retain(t);
  theory_release(t);
  theory_scratch_reset(mark);
  theory_require(theory_is_reserved(t) && get_thm(t)->out==a,"shared certificate survives first release");
  theory_release(t);
  theory_require(!theory_is_reserved(t),"last owner releases certificate");

  Theorem cached=theory_cache_reserve();
  theory_require(rule_refl(b,cached),"lazy cache certificate");
  theory_keep(cached); theory_cache_release(cached);
  theory_require(theory_is_reserved(cached),"kept template survives cache end");
  theory_retain(cached); theory_release(cached);
  cached=theory_cache_reserve();
  theory_require(rule_refl(a,cached),"borrowed cache certificate");
  theory_retain(cached); theory_release(cached);
  theory_require(theory_is_reserved(cached),"cache remains an owner after borrower releases");
  theory_retain(cached); theory_cache_release(cached);
  theory_require(theory_is_reserved(cached),"borrower survives cache release");
  theory_release(cached);

  Symbol child=get_thm(theory_define(f,a,b))->out;
  Symbol parent=get_thm(theory_define(f,child,b))->out;
  Symbol unused=get_thm(theory_define(f,parent,parent))->out;
  TheoryRoots *roots=theory_roots(&parent,1);
  theory_collect_definitions(true);
  theory_require(theory_node(parent).definition && theory_node(child).definition &&
    !theory_node(unused).definition,"symbol roots preserve precisely their dependency graph");
  theory_require(get_thm(theory_define(f,a,b))->out==child,"live interned definition is shared");
  Symbol recreated=get_thm(theory_define(f,parent,parent))->out;
  theory_require(recreated>unused,"collected body is proved by a fresh kernel definition");
  theory_roots_end(roots);
  t=theory_scratch_reserve(1);
  theory_require(rule_refl(parent,t),"ordinary theorem roots its symbols");
  theory_retain(t); theory_scratch_reset(mark);
  theory_collect_definitions(true);
  theory_require(theory_node(parent).definition && !theory_node(recreated).definition,
    "retained theorem roots definitions without retaining unrelated bodies");
  theory_release(t);
  Theorem d=theory_retain(theory_node(parent).definition);
  theory_collect_definitions(true);
  theory_require(theory_node(parent).definition==d,"explicit definition ownership is a root");
  theory_release(d); theory_collect_definitions(true);
  theory_require(!theory_node(parent).definition && !theory_node(child).definition,
    "unreachable definitions release their slots");

  /* Rebuilding from node definitions must handle equal bodies, including
   * the case where collection removes their former representative. */
  Symbol first=get_thm(theory_define(f,a,b))->out;
  Theorem duplicate=theory_reserve(1);
  Symbol second=new_node_def(f,a,b,duplicate);
  theory_import_node(second,NULL,duplicate);
  Symbol pair[]={first,second};roots=theory_roots(pair,2);
  theory_collect_definitions(true);
  theory_require(get_thm(theory_define(f,a,b))->out==first,
    "rebuild preserves earliest duplicate representative");
  pair[0]=second;
  theory_collect_definitions(true);
  theory_require(!theory_node(first).definition &&
    get_thm(theory_define(f,a,b))->out==second,
    "rebuild indexes surviving duplicate after former representative dies");
  theory_roots_end(roots);theory_collect_definitions(true);
}
static void collected_arity(Symbol f) {
  Theorem definition=theory_define(f,X,X);
  Symbol value=get_thm(definition)->out;
  ScratchMark mark=theory_scratch_mark();
  Theorem projection=theory_scratch_reserve(1),arity=theory_reserve(1);
  theory_require(rule_proj1(X,X,projection) &&
    rule_substitute2(definition,projection,projection,definition,arity),"derived unary metadata");
  theory_unary(value,arity);theory_scratch_reset(mark);
  theory_collect_definitions(true);
  theory_require(theory_node(value).definition && theory_node(value).unary,
    "ordinary collection preserves cached arity behavior");
  theory_retain(arity);theory_collect_temporary_definitions(true);
  theory_require(theory_node(value).definition,"external arity owner roots its definition");
  theory_release(arity);
  TheoryRoots *roots=theory_roots(&value,1);
  theory_collect_temporary_definitions(true);
  theory_require(theory_node(value).unary==arity,"explicit symbol root preserves metadata");
  theory_roots_end(roots);
  uint64_t epoch=theory_metadata_epoch();
  theory_collect_temporary_definitions(true);
  theory_require(!theory_node(value).definition && !theory_node(value).unary &&
    !theory_is_reserved(arity) && theory_metadata_epoch()>epoch,
    "unreachable metadata and definition are reclaimed together");
  theory_require(get_thm(theory_define(f,X,X))->out>value,"collected arity body receives a fresh symbol");
}

static void collected_pages(Symbol f,Symbol a) {
  for (unsigned pass=0;pass<3;++pass) {
    Symbol chain[4096],last=a;
    for (size_t i=0;i<4096;++i) last=chain[i]=get_thm(theory_define(f,a,last))->out;
    TheoryRoots *roots=theory_roots(&last,1);
    theory_collect_definitions(true);
    for (size_t i=0;i<4096;++i)
      theory_require(theory_node(chain[i]).definition!=0,"root closure crosses metadata pages");
    theory_roots_end(roots);theory_collect_definitions(true);
    for (size_t i=0;i<4096;++i)
      theory_require(!theory_node(chain[i]).definition,"collected page remains readable as empty metadata");
    theory_require(theory_symbol_count()>last,"collection preserves symbol numbering");
  }
}

static void packed_pages_checkpoint(Symbol f, Symbol a) {
  /* Two sparse pages, with live records on both sides of a bitmap boundary. */
  while (theory_symbol_count()%128) theory_opaque(NULL);
  Symbol name=theory_opaque("sparse page");
  Symbol child=get_thm(theory_define(f,a,name))->out;
  Symbol dead=get_thm(theory_define(f,name,a))->out;
  while (theory_symbol_count()%128!=65) theory_opaque(NULL);
  Symbol parent=get_thm(theory_define(f,a,child))->out;
  while (theory_symbol_count()%128) theory_opaque(NULL);
  Symbol root=get_thm(theory_define(f,a,parent))->out;
  while (theory_symbol_count()%128) theory_opaque(NULL);
  theory_opaque(NULL);
  TheoryRoots *roots=theory_roots(&root,1);

  ScratchMark mark=theory_scratch_mark();
  Theorem witness=theory_scratch_reserve(1);
  theory_require(rule_refl(a,witness),"checkpoint scratch witness");
  FILE *state=tmpfile();
  theory_require(state && theory_checkpoint_write(state),"write allocator checkpoint");

  theory_collect_definitions(true);
  theory_collect_definitions(true);
  theory_require(theory_node(name).name && theory_node(child).definition &&
                 theory_node(parent).definition && !theory_node(dead).definition,
                 "packed pages preserve names and backward dependencies");
  theory_require(get_thm(theory_define(f,a,child))->out==parent,
                 "packed definitions remain interned");
  rewind(state);
  theory_require(theory_checkpoint_read(state),"restore allocator checkpoint");
  fclose(state);
  theory_require(theory_node(name).name && theory_node(dead).definition &&
                 get_thm(theory_define(f,name,a))->out==dead,"restore slots missing from packed pages");
  theory_require(get_thm(witness)->out==a,"restore scratch theorem");
  theory_scratch_reset(mark);
  Theorem after=theory_scratch_reserve(1);
  theory_require(rule_refl(name,after),"allocate theorem after resetting restored scratch");
  theory_scratch_reset(mark);
  theory_roots_end(roots);
  theory_collect_definitions(true);
  theory_require(!theory_node(root).definition && !theory_node(parent).definition &&
                 !theory_node(child).definition && theory_node(name).name,
                 "discard unrooted packed definitions and retain names");
}

int main(void) {
  theory_require(init(), "kernel initialization");
  Symbol f = theory_opaque("f"), g = theory_opaque("g"), a = theory_opaque("a"), b = theory_opaque("b");
  enum { count = 2048 };
  Symbol forward[count], reversed[count], other[count], previous = b;
  for (unsigned i = 0; i < count; ++i) {
    forward[i] = get_thm(theory_define(f, a, previous))->out;
    reversed[i] = get_thm(theory_define(f, previous, a))->out;
    other[i] = get_thm(theory_define(g, a, previous))->out;
    theory_require(forward[i] != reversed[i] && forward[i] != other[i], "definition keys include f,x,y");
    previous = forward[i];
  }
  size_t reserved = theory_reserved_count(), symbols = theory_symbol_count();
  previous = b;
  for (unsigned i = 0; i < count; ++i) {
    Theorem t = theory_define(f, a, previous);
    ThmBody h = *get_thm(t);
    theory_require(h.out == forward[i] && h.f == f && h.x == a && h.y == previous, "definition survives rehash");
    theory_require(get_thm(theory_define(f, previous, a))->out == reversed[i], "reversed key survives rehash");
    theory_require(get_thm(theory_define(g, a, previous))->out == other[i], "operator key survives rehash");
    previous = forward[i];
  }
  theory_require(theory_reserved_count() == reserved && theory_symbol_count() == symbols,
                 "indexed lookup allocates no duplicate definitions");

  ScratchMark mark = theory_scratch_mark();
  Theorem block = theory_scratch_reserve(7);
  theory_require(rule_refl(a, block + 2), "retained result");
  Theorem kept = theory_keep(block + 2);
  theory_scratch_reset(mark);
  Theorem three = theory_scratch_reserve(3);
  theory_require(three == block + 3, "multi-slot allocation skips short free hole");
  Theorem one = theory_scratch_reserve(1), next = theory_scratch_reserve(1);
  theory_require(one == block && next == block + 1, "skipped holes remain usable below reservations");
  Theorem two = theory_scratch_reserve(2);
  theory_require(two == block + 6, "free run across old allocation end");
  theory_scratch_reset(mark);
  theory_require(theory_scratch_reserve(2) == block, "release makes the small hole reusable");
  theory_require(theory_is_reserved(kept) && get_thm(kept)->out == a, "reserved theorem survives reuse");
  theory_scratch_reset(mark);
  returned_ownership(a,b);
  multiple_results(a,b);
  free_link_page_boundaries(a, b);
  allocator_stress(a);
  disposable_ownership(f,a,b);
  collected_pages(f,a);
  collected_arity(f);
  packed_pages_checkpoint(f,a);
  theory_require(theory_scratch_mark() == 0, "theory scratch released");
  printf("Passed definition-index checks for %u terms and 4096 allocator operations against a slot-ownership model.\n", 3 * count);
  return 0;
}
