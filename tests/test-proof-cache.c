#include "prover/core/setup.h"
#include <stdio.h>
#include <string.h>
#include "prover/logic/fol.h"
#include "prover/core/cache.h"
#include "prover/core/record.h"

static void same_body(Theorem t, ThmBody expected) {
  theory_require(!memcmp(get_thm(t), &expected, sizeof(expected)), "cached theorem body");
}

static Theorem supplied_application(void *data,Symbol f,Symbol x,Symbol y) {
  Theorem fact=*(Theorem *)data;
  ThmBody h=*get_thm(fact);
  return h.f==f && h.x==x && h.y==y ? fact : proof_app(f,x,y);
}

/* Independent recursive reference, without local or global memoization. */
static Theorem reference_substitute(Symbol s, Symbol x, Symbol y) {
  ScratchMark mark=theory_scratch_mark();
  TheoryNode node=theory_node(s);
  if (s<2 || node.constant || !node.definition || (x==X && y==Y))
    return theory_scratch_return(mark,proof_app(s,x,y));
  ThmBody h=*get_thm(node.definition);
  Theorem u=reference_substitute(h.x,x,y), v=h.x==h.y ? u : reference_substitute(h.y,x,y);
  Theorem applied=proof_app(h.f,get_thm(u)->out,get_thm(v)->out), result=theory_scratch_reserve(1);
  theory_require(rule_substitute2(node.definition,u,v,applied,result),"reference substitution");
  return theory_scratch_return(mark,result);
}
static Theorem reference_instantiate(Theorem law, Symbol x, Symbol y) {
  ScratchMark mark=theory_scratch_mark();
  ThmBody h=*get_thm(law);
  Theorem u=reference_substitute(h.x,x,y), v=reference_substitute(h.y,x,y);
  Theorem out=reference_substitute(h.out,x,y), result=theory_scratch_reserve(1);
  theory_require(rule_substitute1(law,u,v,out,result),"reference instantiation");
  return theory_scratch_return(mark,result);
}
static void local_substitution(Symbol f, Symbol a, Symbol b) {
  Symbol diamond=term(f,X,Y), chain=diamond;
  for (unsigned i=0;i<5;++i)
    diamond=term(f,term(f,diamond,X),term(f,Y,diamond));
  for (unsigned i=0;i<160;++i) chain=term(f,chain,X);
  Symbol raw=get_thm(theory_define(boolean.Not,X,Y))->out;
  Symbol terms[]={diamond,chain,raw,term(f,boolean.True,context.Id)};
  Symbol inputs[][2]={{a,b},{a,a},{X,Y},{Y,X},{boolean.True,boolean.False}};
  /* Definitions legitimately persist. Warm every normal form before testing
   * that the proof batches themselves retain no additional theorem slots. */
  for (unsigned i=0;i<4;++i) for (unsigned j=0;j<5;++j) {
    ScratchMark mark=theory_scratch_mark();
    Symbol x=inputs[j][0], y=inputs[j][1];
    reference_substitute(terms[i],x,y);
    reference_substitute(terms[i],y,x);
    reference_instantiate(theory_node(terms[i]).definition,x,y);
    theory_scratch_reset(mark);
  }
  for (unsigned cached=0;cached<2;++cached) {
    if (cached) proof_cache_begin(1); /* overwrite the global cache repeatedly */
    size_t reserved=theory_reserved_count();
    for (unsigned i=0;i<4;++i) for (unsigned j=0;j<5;++j) {
      ScratchMark mark=theory_scratch_mark();
      Symbol x=inputs[j][0], y=inputs[j][1];
      ThmBody expected=*get_thm(reference_substitute(terms[i],x,y));
      Theorem kept=proof_substitute(terms[i],x,y);
      same_body(kept,expected);
      proof_substitute(terms[(i+1)%4],y,x);
      same_body(kept,expected);
      Theorem law=theory_node(terms[i]).definition;
      expected=*get_thm(reference_instantiate(law,x,y));
      same_body(proof_instantiate(law,x,y),expected);
      theory_scratch_reset(mark);
    }
    theory_require(theory_reserved_count()==reserved+(cached ? proof_cache_stats().occupied : 0),
      "substitution batches retain only populated cache entries");
    if (cached) proof_cache_end();
    theory_require(theory_reserved_count()==reserved,"cache releases its lazy reservations");
  }
  ScratchMark mark=theory_scratch_mark();
  Theorem law=theory_node(diamond).definition;
  uint64_t start=record_proof_input_steps();
  ThmBody expected=*get_thm(reference_instantiate(law,a,b));
  uint64_t reference=record_proof_input_steps()-start;
  start=record_proof_input_steps();
  same_body(proof_instantiate(law,a,b),expected);
  theory_require(record_proof_input_steps()-start<reference,"batch sharing reduces repeated diamond substitution");
  theory_scratch_reset(mark);
}

static void shared_derivation(Symbol a,Symbol b,const Symbol *heads,size_t count) {
  Symbol args[]={X,Y,a,b,boolean.Pair,term(boolean.Pair,a,b)};
  /* Compare all application normal forms against the unshared builder. */
  ThmBody expected[16][6][6];
  theory_require(count<=16,"shared application test capacity");
  for (size_t i=0;i<count;++i) for (size_t j=0;j<6;++j) for (size_t k=0;k<6;++k) {
    ScratchMark mark=theory_scratch_mark();
    expected[i][j][k]=*get_thm(proof_app(heads[i],args[j],args[k]));
    theory_scratch_reset(mark);
  }
  size_t reserved=theory_reserved_count();
  proof_share_begin();
  for (unsigned pass=0;pass<2;++pass) {
    uint64_t before=record_proof_input_steps();
    for (size_t i=0;i<count;++i) for (size_t j=0;j<6;++j) for (size_t k=0;k<6;++k) {
      ScratchMark mark=theory_scratch_mark();
      same_body(proof_app(heads[i],args[j],args[k]),expected[i][j][k]);
      theory_scratch_reset(mark);
    }
    if (pass) theory_require(record_proof_input_steps()==before,
      "shared applications survive scratch resets without copying");
  }
  /* Keep and retain both transfer ownership without copying; the remaining
   * entries must disappear at end, including after hash-table growth. */
  Theorem kept=theory_keep(proof_refl(a)), retained=theory_retain(proof_refl(b));
  uint64_t before=record_proof_input_steps();
  theory_require(proof_refl(a)==kept && proof_refl(b)==retained &&
    record_proof_input_steps()==before,"shared identities reuse the same slots");
  proof_share_end();
  same_body(kept,(ThmBody){a,a,X,Y}); same_body(retained,(ThmBody){b,b,X,Y});
  theory_require(theory_reserved_count()==reserved+2,"shared scope releases temporary reservations");
  theory_release(retained); theory_retain(kept); theory_release(kept);
  theory_require(theory_reserved_count()==reserved,"shared retained result cleanup");

  proof_share_begin();
  theory_require(!proof_share_get((ThmBody){a,a,X,Y}),"new sharing scope forgets old slots");
  ScratchMark mark=theory_scratch_mark();
  before=record_proof_input_steps();
  same_body(proof_refl(a),(ThmBody){a,a,X,Y});
  theory_require(record_proof_input_steps()==before+1,"new sharing scope derives its own identity");
  theory_scratch_reset(mark);
  proof_share_end();
  theory_require(theory_reserved_count()==reserved,"repeated sharing scope cleanup");

  /* A recursive callback can deliberately use a different, proved output.
   * A warmed ordinary application must not suppress that supplied equation. */
  mark=theory_scratch_mark();
  Symbol neg_true=unary(boolean.Not,boolean.True);
  Theorem fact=proof_as_application(proof_symm(bool_evaluate(neg_true)),
                                   boolean.Not,boolean.True,boolean.True);
  proof_share_begin();
  same_body(proof_app(boolean.Not,boolean.True,b),(ThmBody){neg_true,boolean.Not,boolean.True,b});
  same_body(proof_app_with(boolean.Not,boolean.True,b,supplied_application,&fact),
            (ThmBody){boolean.False,boolean.Not,boolean.True,b});
  proof_share_end();
  theory_scratch_reset(mark);
}

static void identity_cache(Symbol a,Symbol b,Symbol f) {
  size_t reserved=theory_reserved_count();
  proof_cache_begin(2); proof_cache_identities(2);
  Theorem first=proof_cache_identity(a),second=proof_cache_identity(b);
  theory_require(first && second && !proof_cache_identity(f),"bounded identity cache");
  uint64_t before=record_proof_input_steps();
  proof_cache_clear();
  ScratchMark mark=theory_scratch_mark();
  same_body(proof_refl(a),(ThmBody){a,a,X,Y});
  theory_scratch_reset(mark);
  theory_require(proof_cache_identity(a)==first && proof_cache_identity(b)==second &&
                 record_proof_input_steps()==before,"identities survive clears without copying");
  theory_retain(first);
  proof_cache_end();
  same_body(first,(ThmBody){a,a,X,Y});
  theory_require(!proof_cache_identity(a) && theory_reserved_count()==reserved+1,
                 "identity cache releases all except explicitly retained results");
  theory_release(first);
  theory_require(theory_reserved_count()==reserved,"identity cache cleanup");
}

static void selective_invalidation(Symbol a) {
  size_t reserved=theory_reserved_count();
  proof_cache_begin(64);
  Theorem fact=proof_refl(a);
  ProofCacheKey kept={PROOF_CACHE_SUBSTITUTE,a,X,Y},removed={PROOF_CACHE_EVALUATE,a,X,Y};
  uint64_t started=proof_cache_stats().requests;
  for (unsigned i=0;i<4;++i) (void)proof_cache_get(kept);
  proof_cache_put(kept,fact,started);
  proof_cache_put(removed,fact,started);
  theory_require(proof_cache_get(kept) && proof_cache_get(removed),"distinct cache kinds stored");
  proof_cache_invalidate(PROOF_CACHE_EVALUATE);
  theory_require(!proof_cache_get(removed) && proof_cache_stats().occupied==1,
                 "selective invalidation releases only matching entries");
  same_body(proof_cache_get(kept),(ThmBody){a,a,X,Y});
  proof_cache_end();
  theory_require(theory_reserved_count()==reserved,"selective invalidation cleanup");
}

int main(void) {
  theory_require(init(), "kernel initialization");
  axioms_init();
  Symbol a=theory_opaque("a"), b=theory_opaque("b"), f=theory_opaque("f");
  Symbol args[]={X,Y,a,b,boolean.Pair,term(boolean.Pair,a,b),term(boolean.Pair,X,a)};
  Symbol heads[]={X,Y,boolean.True,boolean.False,boolean.Not,boolean.P0,boolean.P1,boolean.Pair,f};
  Symbol nested=X;
  for (unsigned i=0;i<12;++i) nested=unary(boolean.Not,nested);
  FILE *snapshot=tmpfile(), *trace=tmpfile();
  theory_require(snapshot && trace && dump_theorems(snapshot), "cache test snapshot");
  theory_require(record_proof_begin_raw(trace), "cache test recording");

  local_substitution(f,a,b);
  shared_derivation(a,b,heads,sizeof(heads)/sizeof(*heads));
  /* Constructing a symbol must agree with the proof-producing API without
   * generating any proof steps once the definition exists. */
  for (size_t i=0;i<sizeof(heads)/sizeof(*heads);++i)
    for (size_t j=0;j<sizeof(args)/sizeof(*args);++j)
      for (size_t k=0;k<sizeof(args)/sizeof(*args);++k) {
        ScratchMark mark=theory_scratch_mark();
        Symbol expected=get_thm(proof_app(heads[i],args[j],args[k]))->out;
        uint64_t before=record_proof_input_steps();
        theory_require(term(heads[i],args[j],args[k])==expected, "term agrees with application proof");
        theory_require(record_proof_input_steps()==before, "term lookup emits no proofs");
        theory_scratch_reset(mark);
      }

  ScratchMark outer=theory_scratch_mark();
  /* One entry forces every different stored key to evict the previous one. */
  identity_cache(a,b,f);
  selective_invalidation(a);
  proof_cache_begin(1);
  ScratchMark caller=theory_scratch_mark();
  Theorem original=proof_substitute(nested,a,b);
  ThmBody expected=*get_thm(original);
  uint64_t before=record_proof_input_steps(), hits=proof_cache_stats().hits;
  Theorem retained=proof_substitute(nested,a,b);
  theory_require(proof_cache_stats().hits==hits+1 && record_proof_input_steps()-before<=4,
                 "cache hit skips recursive substitution");
  theory_require(retained!=original, "cache returns a fresh caller-owned result");
  same_body(retained,expected);
  proof_substitute(nested,b,a);
  same_body(retained,expected);
  same_body(original,expected);
  theory_scratch_reset(caller);
  proof_substitute(nested,a,b);
  theory_scratch_reset(caller);
  size_t reserved=theory_reserved_count();
  hits=proof_cache_stats().hits;
  same_body(proof_substitute(nested,a,b),expected);
  theory_require(proof_cache_stats().hits==hits+1, "cache survives caller scratch reset");
  theory_require(theory_reserved_count()==reserved, "cache does not reserve intermediate theorems");
  same_body(proof_refl(X),(ThmBody){X,X,X,Y});
  same_body(proof_refl(Y),(ThmBody){Y,Y,X,Y});
  before=record_proof_input_steps();
  same_body(proof_app(X,X,Y),(ThmBody){X,X,X,Y});
  same_body(proof_app(Y,X,Y),(ThmBody){Y,Y,X,Y});
  theory_require(record_proof_input_steps()==before,"identity applications reuse stable projection facts");

  ProofCacheKey key={PROOF_CACHE_SUBSTITUTE,nested,a,b};
  theory_unary(boolean.Not,theory_node(boolean.Not).unary);
  theory_require(proof_cache_get(key)==0, "metadata registration invalidates cached normal forms");
  same_body(proof_substitute(nested,a,b),expected);
  size_t occupied=proof_cache_stats().occupied;
  proof_cache_end();
  theory_require(theory_scratch_mark()==outer && theory_reserved_count()==reserved-occupied,
                 "cache scope releases all temporary theorems");
  theory_require(proof_cache_identity(X)==0, "cached identities expire with scope");
  /* A subsequent scope must not see old entries. */
  proof_cache_begin(2);
  theory_require(!proof_cache_stats().occupied && theory_reserved_count()==reserved-occupied,
    "empty cache allocates no theorem entries");
  theory_require(proof_cache_get(key)==0, "new cache scope starts empty");
  proof_cache_end();

  /* Extraction stores exact meet equalities; callers still own their
   * implication results after cache eviction and scratch resets. */
  Symbol ab=term(boolean.And,a,b), guard=term(boolean.And,ab,term(boolean.And,f,a));
  proof_cache_begin(1);
  caller=theory_scratch_mark();
  same_body(logic_extract(guard,b),(ThmBody){boolean.True,boolean.Impl,guard,b});
  before=record_proof_input_steps(); hits=proof_cache_stats().hits;
  retained=logic_extract(guard,b);
  uint64_t cached_cost=record_proof_input_steps()-before;
  theory_require(proof_cache_stats().hits>hits,"extraction reuses a meet path");
  logic_extract(guard,f);
  same_body(retained,(ThmBody){boolean.True,boolean.Impl,guard,b});
  theory_scratch_reset(caller);
  before=record_proof_input_steps();
  same_body(logic_extract(guard,b),(ThmBody){boolean.True,boolean.Impl,guard,b});
  theory_require(record_proof_input_steps()-before>cached_cost,"shared extraction avoids path reconstruction");
  theory_scratch_reset(caller);
  hits=proof_cache_stats().hits;
  same_body(logic_extract(guard,b),(ThmBody){boolean.True,boolean.Impl,guard,b});
  theory_require(proof_cache_stats().hits>hits,"extraction survives caller reset");
  same_body(logic_weaken(guard,logic_assume(ab)),(ThmBody){boolean.True,boolean.Impl,guard,ab});
  proof_cache_clear();
  theory_require(!proof_cache_stats().occupied && proof_cache_identity(X),
    "phase clear releases entries while retaining the projection identities");
  proof_cache_end();
  theory_require(theory_scratch_mark()==outer,"extraction cache scope cleanup");

  ThmBody final=*get_thm(proof_refl(a));
  theory_require(record_proof_end(), "cache test trace completion");
  theory_scratch_reset(outer);
  rewind(snapshot); rewind(trace);
  ThmBody replayed;
  theory_require(load_theorems(snapshot) && proof_stream_replay(trace,&replayed) &&
                 !memcmp(&final,&replayed,sizeof(final)), "cache operations independently replay");
  fclose(snapshot); fclose(trace);
  puts("Passed symbol construction, cache reuse, eviction, scratch lifetime, invalidation, and raw replay checks.");
  return 0;
}
