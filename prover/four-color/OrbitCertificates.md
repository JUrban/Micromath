# Indexed orbit certificates

The optional `--indexed-orbits` mode implies `--sparse` and `--direct`.
It preserves the original structural/encoding conclusions, using fixed
experimental mathematical interfaces. It does not prove those interfaces or
finish the four-color theorem.

## Local certificate and its mathematical contract

For a permutation candidate `p`, table of cycle lists `O`, and position table `I`,
check the table lengths equal `n = length(p)`. For every `d < n`, let
`c = O[d]`, `i = I[d]`, `e = p[d]`. Check:

1. `e < n`;
2. `i < length(c)`;
3. `c[i] = d`;
4. `O[e] = c`;
5. `I[e] = (i + 1) mod length(c)` (one successor/wrap test, not division).

These are defined by `structureOrbitRow` and its fold. Each row is checked by
native kernel applications; input tables and host dictionaries are not evidence.
Equality of two equal shared cycle nodes uses the existing reflexivity theorem,
not a host assertion. No orbit membership or occurrence-count search is used in
this local validation.

Why this is sufficient: iterate `p` from d. By (1) every iterate stays in the
checked domain. By (4) its cycle list stays c, and by (5) its position advances
through every position of c. By (3), that position contains exactly the current
dart. Thus every entry of c is in range, c contains d, and p follows the listed
cycle including its closing edge. A dart occurring twice would have two distinct
values of its single position I[d], so entries are distinct. If two lists
intersect, following the same argument to their common dart identifies both with
that dart's O entry. Hence the lists form a partition with consistent heads.
This is the intended finite-induction proof of the global interface, still to
be formalized. It needs no universes or cardinality oracle.

Apply this generic checker twice, to the node and face permutations. The new
structural base omits the old per-cycle distinctness scans and own-dart membership
checks. Face-orbit nonmembership of an edge mate, and four radius membership
checks, use equality/inequality of orbit heads instead. Their dart bounds remain
explicit, and the partition justifies these replacements. Other graph, ring,
contract, connectivity, radius and encoding obligations remain.

The input is `Q=(W,(nodePositions,facePositions))`, where W is the sparse
incidence input and `D=p0(p0(Q))` is the unchanged original data. The text header
is `MM4CT-STRUCTURE-ORBITS-1`: the original 18 fields, two sparse witness tables,
then two position tables. The proposer only supplies candidate positions.

## Fixed interfaces and direct consumers

The experiment supplies the fixed implications

```
indexedCheck(Q) -> structureConclusion(D)
indexedCheck(Q) && encodingCheck(D,payload) -> encodingConclusion(D,payload)
```

They compose the orbit-partition argument, sparse incidence argument and existing
structural/encoding soundness obligations. They are **admitted**, before input;
there are no new graph-specific assumptions. The exporter does not first convert
back to either obsolete checker predicate. Its consumer statements are unchanged.
Old cycle/dart scan recurrences and definitions are not loaded into this path.
Two indexed fold families replace the two old cycle/dart fold families.

The initial fixed schema inventory was **58** for structure and **88** with
encoding, versus 59/89 for sparse-only. Subsequent count, lookup and equality
recipes bring the current indexed counts to **62 / 94**, and sparse-only to
63 / 95. See [full catalog costs](FullCatalogCosts.md) for the current measured
implementation. These counts include computational recurrence schemas; they
are not counts of independently proved mathematical theorems.

## Cost and proof ordering

The measurements below describe the initial indexed-orbit implementation.
The later full-catalog optimization is recorded in FullCatalogCosts.md.

The indexed condition checks the remaining structural base first, then the node
and face partitions. These are conjunctions: the order does not change the
obligation. Putting both partitions first lengthened the lifetime of intermediate
facts later reused by the base. The exported maximum theorem slot rose to 34,707,
versus 20,756 with base first; many references crossed a LEB128 width boundary.
Both orders used exactly 360,222 exported steps on cf219, but the bytes were
4,248,089 versus 3,904,677. The sparse-only baseline maximum slot was 20,991.
These are exported slots, distinct from the generator's much larger retained
cache/slot counts below. Proof order is part of the certificate design.

Matched fresh runs, same binary and encoding conclusion, both checkers passing:

| Graph | Sparse steps | Indexed steps | Sparse bytes | Indexed bytes |
|---|---:|---:|---:|---:|
| cf001 | 108,478 | 103,775 | 1,098,134 | 1,051,795 |
| cf002 | 123,898 | 118,673 | 1,254,412 | 1,202,843 |
| cf004 | 151,585 | 146,360 | 1,534,202 | 1,482,467 |
| cf006 | 228,006 | 220,024 | 2,313,547 | 2,234,711 |
| cf110 | 397,320 | 388,156 | 4,521,716 | 4,390,027 |
| cf219 | 372,052 | 360,222 | 4,052,115 | 3,904,677 |
| cf328 | 222,450 | 214,478 | 2,256,499 | 2,177,487 |

Totals: **1,603,789 -> 1,551,688 exported steps** (3.25% saving),
**17,030,625 -> 16,444,007 bytes** (3.44%). Generated calls decrease
**1,964,866 -> 1,911,851**. These sums include fresh preparation for every graph.
Individual-run generation/export times total 1.58 -> 1.49 s; timings vary.
The gain is modest because these graphs have short cycles and the previous
backend already cached cycle checks. It should not be described as a dramatic
improvement or extrapolated to a full-catalog estimate.

On cf219: **439,818 generated calls**, including **9,754** Boolean/recipe
preparation calls, versus 452,113 and 9,645. Generator theorem slots decrease
348,758 -> 340,360; export-process peak RSS 113,864 -> 110,464 KiB.
Runtime template unfolding remains zero. Ordinary fixed recipes and lookup
proofs still cost steps; this is not a claim of one step for an entire row.

Reports: `build/four-color/orbits-comparison-v1/comparison.json`, individual
summaries, and compact trial/ordering reports. Large certificates are deleted.

## Verification and remaining work

```
make -j2 check-four-color-indexed-orbits
python3 prover/four-color/experiment/structure-replay.py cf219 \
  --indexed-orbits --with-encoding --output build/four-color/NEW-ORBIT-TRIAL
```

Six structural fixtures pass both checkers, with **34 malformed structural
witnesses** rejected. Tests include truncated/wrong/non-injective positions,
repeated full cycles, an interior face with incorrect wraparound, and inconsistent
successor orbit lists. The encoding suite rejects 14 mutations and accepts its
alternate list shapes and reversed contract orientation. Corrupt proofs are
rejected by both checkers; sparse and direct regressions also pass.

An independent bounded model regression exhausts 97,344 two-dart candidate
tables, including ghost entries and repeated/oversized cycles: all three accepted
partitions satisfy the old cycle contract. This is a test of the intended
admitted lemma, not evidence in exported proofs or its formal proof.

[NativeConsumers.md](NativeConsumers.md) now records integration into quiz,
quiz-match and local-bound generation. These consume indexed structural evidence
directly and reuse source facts. Hubcap/presentation component assembly, cache
trimming and unavoidability coverage remain unfinished. No ordinary axioms,
kernel, independent checker, or Mathematics.md were changed.
