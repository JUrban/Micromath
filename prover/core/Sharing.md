# Handle-only shared theorem index

Design basis: the existing scope contract in `cache.h`, the adoption/release
states in `theory.c`, and the 27 November 2026 NEC shared-table allocation
failure. This is an ordinary representation change to the existing open-addressed
table, not a new theorem-sharing algorithm or a paper implementation.

## Representation and lifetime checklist

- `cache.c` owns a zero-initialized array of `Theorem` handles. Zero is an empty
  bucket. The old duplicate `ThmBody` is removed; exact keys remain the four
  fields of the kernel theorem, not just a hash or symbol metadata.
- `proof_share_save` accepts only scratch results, adopts them with
  `theory_cache_adopt`, and admits no duplicate statement. All indexed theorems
  are read-only until scope end, including after `theory_keep`/`theory_retain`.
  These operations change ownership, not the theorem body. No eviction occurs.
- Scratch resets and borrower releases cannot reclaim a cache-owned theorem.
  `proof_share_end` releases each indexed theorem once before freeing the index;
  explicit keep/retain preserves the theorem through that release.
- Lookups copy their query by value and compare it immediately with
  `get_thm(handle)`. Lookup and rehash emit no proof steps or theorem-creating
  kernel-rule calls. Never retain
  a `get_thm` pointer across kernel/theory allocation: theorem storage may move.
- Rehash preserves the existing hash, probing order, half-full growth threshold,
  and handles. Read each old key by value from its still-owned kernel theorem,
  insert into the new zeroed array, then free the old array.
- Expected lookup/insertion remains O(1) and growth is expected O(capacity);
  teardown is O(capacity). Collision-heavy lookup is O(capacity), and
  collision-heavy rehash can be quadratic in capacity. The table is still
  unbounded unless a bounded sharing scope is used.
- A cell falls from 40 to 8 bytes on the measured 64-bit platform. Growth still
  holds old and double-sized new arrays simultaneously. The read-only
  `proof_share_stats` reports current entries/capacity/table bytes and peak
  simultaneous table bytes; it excludes theorems, instances and allocator
  overhead. Do not interpret this as a whole-process memory total.

## Proof obligations and verification

Preserve exact equality, admission, kernel-rule sequence and immutable handle
identity. Keep kernel, axioms and independent checking untouched. Exercise many
distinct statements across repeated rehashes, duplicate admission, absent keys,
kernel theorem-storage growth, scratch resets, full/zero bounded scopes, retained
and kept results, and a fresh sharing scope after teardown. Use only real kernel
rules to construct regression facts; replay their raw proof independently.

Run the cache regression under release and ASan/UBSan, the SAT/filter/LRA/LIA
suites, and fresh randomized producer/kernel checks. Replay the saved remaining
NEC failure at 5 GiB per-process address space and interleave the four saved
application controls with the prior combined candidate. A smaller table is not
evidence of recovered proof acceptance or faster runtime without those runs.
