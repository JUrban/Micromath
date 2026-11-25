#ifndef FOUR_COLOR_DIRECT_GROUND_H
#define FOUR_COLOR_DIRECT_GROUND_H
#include <functional>
#include <array>
#include <map>
#include <memory>
#include <set>
#include <string>
#include <vector>
extern "C" {
#include "prover/core/theory.h"
#include "definitions/four-color/bulk-tables.h"
#include "definitions/four-color/ordered-trees.h"
}
/* Fixed recipes are compiled before instance data. Runtime results have the
 * native kernel shape value=f(a,b), never an equality between rebuilt terms.
 * No runtime definition unfolding or fallback to the generic evaluator. */
struct DirectGroundConfig {
 Symbol succ,norm,cons,len,concat,listnorm,at,lt,add,sub;
 std::map<std::string,Theorem> equations;
 std::map<Symbol,std::string> folds;
 std::vector<Symbol> roots;
 // External consumers return actual native kernel facts, checked before caching.
 std::set<Symbol> external;
 std::function<Theorem(Symbol,Symbol,Symbol)> resolve;
 // Optional profiling; unnamed expression work belongs to its nearest named
 // consumer. Does not affect theorem construction or cache policy.
 std::map<Symbol,std::string> profile_names;
 // Client-owned data witnesses may outlive their last cached application.
 // Append their definition roots only when collection actually runs.
 std::function<void(std::vector<Symbol>&)> collection_roots{};
 std::set<Symbol> profile_consumers{};
 bool profile_routing=false;
 Symbol box_subset=0,box_disjoint=0;
 Symbol box_meet=0;
 std::map<Symbol,std::string> prefix_counts{};
 // Bound reuse of index queries and their normalization/range facts across
 // row checkpoints. Retains results, not their temporary derivation trees.
 size_t retained_index_counts=65536;
 bool verify_list_recipes=false;
 bool shared_applications=true;
 bool block_naturals=true;
 bool direct_booleans=true;
 bool constructive_lookups=true;
 bool constructor_list_equality=true;
 bool shared_head_equality=true;
 Symbol full_count=0,prefix_count=0,absent=0;
 Symbol natural_keys=0,index_full_count=0,index_prefix_count=0;
 // Exact count/map bridge; zero-count expressions are compiled to absence.
 bool normalized_index_counts=true;
 bool incremental_cache_trim=true,verify_cache_trim=false;
 bool witness_membership=true;
 bool prepared_membership=true;
 std::function<Symbol(unsigned)> table_view{};
 bool table_length_views=false;
 unsigned eager_length_min=64; // zero: reuse existing concrete views only
 std::array<Symbol,BT_COUNT> bulk{};
 std::array<Symbol,NR_COUNT> numeric_range{};
 bool range_counts=true;
 Symbol numeric_sorted=0;
 std::array<Symbol,NS_COUNT> sorted_summary{};
 bool sorted_counts=true;
 std::array<Symbol,SV_COUNT> sorted_view{};
 bool sorted_views=true;
 std::array<Symbol,OT_OPS> ordered{};
 std::array<std::array<Symbol,OS_OPS>,OK_KINDS> order_summary{};
 Symbol prefix_inter=0,prefix_group=0,prefix_edge=0;
 bool ordered_queries=true;
 bool bulk_lookups=false;
 unsigned bulk_min_size=64;
 // Syntax only, for reserved slots awaiting a recorded proof. start() checks
 // every actual kernel theorem against this contract before using it.
 std::map<Theorem,ThmBody> deferred_equations{};
 // Only explicitly designated catalog transformations are shared across
 // evaluators. The owner retains and checks actual native kernel endpoints.
 std::set<Symbol> shared_operations{};
 std::function<Theorem(Symbol,Symbol,Symbol)> shared_lookup{};
 std::function<void(Theorem)> shared_remember{};
 // Typed representation queries. Zero declines; a result must have the exact
 // requested native endpoint, checked by run before it enters the cache.
 std::function<Theorem(Symbol,Symbol,Symbol)> query{};
 std::set<Symbol> query_operations{};
 // Suggested factorizations, checked by kernel substitution during prepare.
 // These are expressions, never unchecked equalities or admitted recipes.
 std::map<Symbol,Symbol> factorizations{};
 // Optional once-prepared bridge when a factorization also reassociates
 // Boolean tests. Must return the exact kernel equality original=expanded.
 std::function<Theorem(Symbol,Symbol)> factorization_equal{};
 Symbol count_same=0; // proved rearrangements replace permutation-index witnesses
 std::array<Symbol,IV_OPS> indexed_view{};
};
struct DirectGroundStats {
 uint64_t membership_witnesses=0,membership_calls=0,membership_preparation=0;
 uint64_t preparation=0,applications=0,compositions=0,selections=0,hits=0,invariant_uses=0,external_hits=0;
 size_t programs=0,cache=0;
 size_t owned_theorems=0,complete_views=0,index_counts=0;
 uint64_t verified_list_recipes=0;
 uint64_t sorted_view_preparation=0,sorted_view_queries=0,sorted_view_builds=0;
 uint64_t lookup_preparation=0,table_view_calls=0,table_lookup_calls=0,table_lookups=0,table_views=0;
 uint64_t trim_full_scans=0,trim_incremental_scans=0,trim_visits=0;
};
class DirectGround {
 struct Impl;std::unique_ptr<Impl> p;
public:
 DirectGround(const DirectGroundConfig&,std::map<Symbol,unsigned>&,
  std::set<Symbol>&,std::map<Symbol,std::pair<Symbol,Symbol>>&,
  std::map<Symbol,std::pair<Symbol,Symbol>>&,
  std::function<Symbol(unsigned)>,std::function<Theorem(Symbol)>);
 ~DirectGround();
 void start(const Theorem boolean_left[2][2],const Theorem negation[2]);
 Theorem apply(Symbol,Symbol,Symbol); // borrowed until clear/destroy
 Theorem equation(const std::string&,Symbol,Symbol); // prepared rule application
 // Shared proof for an unconstrained suffix. Zero declines a non-universal
 // list. Derived from the ordinary offset-empty/offset-any equations.
 Theorem unconstrained_offset(Symbol,Symbol,Symbol);
 void forget_external(const std::set<Symbol>&); // completed semantic scope only
 Theorem cached(Symbol,Symbol,Symbol) const; // zero if absent; same lifetime
 std::map<Symbol,size_t> cache_counts() const; // diagnostic only
 DirectGroundStats stats() const;
 std::map<std::string,std::array<uint64_t,3>> equality_profile() const;
 // operation/caller/consumer/preparing-accessor -> misses,hits,own,inclusive,max
 std::map<std::string,std::array<uint64_t,5>> routing_profile() const;
 // Disjoint kernel-call attribution to the nearest logical row/root consumer.
 // Values are consumer entries and own calls, including its scalar helpers but
 // excluding work owned by nested row consumers.
 std::map<std::string,std::array<uint64_t,2>> consumer_profile() const;
 std::map<std::string,uint64_t> lookup_phase_profile() const;
 // Optional host-only provenance; never used to select or discharge a proof.
 void tag_input(Symbol,const std::string&);
 std::vector<std::string> table_view_profile() const;
 std::map<std::string,std::array<uint64_t,3>> query_profile() const;
 std::vector<std::array<uint64_t,10>> benchmark_membership(unsigned);
 std::map<std::string,std::array<uint64_t,3>> profile() const; // misses, own, inclusive
 // Called only between completed applications; retained facts stay valid.
 // A policy key promises that keep's decision for an existing key does not
 // change while this set stays equal. NULL conservatively scans everything.
 // Built-in cache limits are tracked separately and always invalidate it.
 size_t trim(const std::function<bool(Symbol,Symbol,Symbol)>& keep,
             const std::set<Symbol>* immutable_policy=nullptr);
 // Opt-in standalone boundary; all other active clients must root C-held symbols.
 void collect_temporaries();
 std::vector<std::array<uint64_t,8>> benchmark_counts(unsigned);
 std::vector<std::array<uint64_t,10>> benchmark_ordered(unsigned);
 void verify_count_ranges();
 void verify_bulk_recipes(); // diagnostic: all facts are ordinary kernel derivations
 void clear();
};
#endif
