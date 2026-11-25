# Invariant matching restrictions

The closed-restriction step of the [matching semantic bridge](MatchingSemantics.md)
is proved, including its application to the interior of a chord. These are
ordinary finitary proofs, with no new assumptions. [Evenness](MatchingEvenness.md) and the [first-chord split](MatchingSplit.md)
are now proved too; the Catalan semantic recurrence remains open.

## Carrier-level interface

`noncrossingMatchingOn(D,m)` has the same three conditions as the existing
natural-port predicate, using D directly:

- m is a permutation of D;
- every x in D has m(x) != x and m(m(x)) = x;
- no two chords have interleaving endpoints, with membership as the order
  relation on port labels.

This predicate does not separately assert finiteness or linear order. Those
properties come from the carrier in its consumers. For arbitrary D, it is still
meaningful as exactly the displayed conditions. Subcarriers of natural port
sets inherit their original labels; they are not normalized back to an initial
segment.

`matching-carrier` proves the unconditional equality:

```
noncrossingMatching(n,m) = noncrossingMatchingOn(toNat(n),m).
```

The definition builder shares the body construction between the predicates.
The old predicate's kernel definition is unchanged: the three previous matching
challenges and their fresh/continuation/reuse certificates remain byte-identical.
The new equality is a kernel-checked proof, not identification by metadata.

## Restriction theorem and integration

`matching-restriction`, with X=(D,m), Y=S, proves:

```
noncrossingMatchingOn(D,m) && matchingSelection(m,S)
=> noncrossingMatchingOn(D intersect S, graphRestrict(m,S)).
```

There is no S subset D hypothesis; elements outside D are ignored. The proof:

1. Uses the function library to identify the domain of the restriction as
   D intersect S and inherit functionality and injectivity.
2. For x in that domain, r(x)=m(x). Mask invariance keeps m(x) in the restricted
   domain, and original involution gives r(r(x))=x. Fixed points remain absent.
3. Proves this quantified pointwise bundle once. A general involution lemma
   gives image(r)=domain(r); the same bundle supplies the matching's involution
   condition without repeating its proof.
4. Rewrites only the two mate values in a proposed crossing. The old matching's
   noncrossing condition rules it out.

`matching-chord-restriction`, with X=(n,m), Y=a, combines this theorem with the
previous chord-selection theorem. Write N=toNat(n) and
I=select(m(a), i. a in i). It proves:

```
noncrossingMatching(n,m) && a in N
=> noncrossingMatchingOn(N intersect I, graphRestrict(m,I)).
```

The explicit intersection is the restriction's exact carrier. In particular,
the theorem preserves original indices and works for adjacent/reversed chords
without a separate case split. No even-cardinality assertion has been smuggled
into the conclusion.

## Reusable function lemmas

These live in `prover/sets/graphs.{c,h}`, independently of four-color theory:

- `fun_restrict_domain_intersection`: domain(restrict(g,S)) equals
  domain(g) intersect S, even when g is not a function.
- `fun_involution_range`: a function mapping its domain into itself with
  f(f(x))=x on that domain has image equal to its domain.

Both use shared library recipes and are tested with arbitrary symbolic inputs.
The matching proof consumes both; their certificates are therefore also
covered by its independent replay.

## Measurement and verification

Report: `build/proof-dev/four-color-restriction-verified/report.json`.

| Fresh result from finitary axioms | Generated | Exported | Bytes | CPU s |
|---|---:|---:|---:|---:|
| Natural/carrier equality | 404 | 132 | 1,289 | 0.001 |
| Invariant restriction | 43,909 | 31,326 | 293,674 | 0.020 |
| Chord restriction, including all prerequisites | 99,359 | 69,371 | 653,890 | 0.040 |

These are shared preparation costs, not per-matching enumeration. The final
assembly contributes **515** generated calls in the fresh run and **289** in
the recorded continuation; nested named prerequisites account for the rest
apart from 10/6 outside calls. The general restriction's fresh target includes
20,780 calls, including unnamed lazy recipe preparation; named prerequisites
account for 23,119. Do not sum inclusive fresh rows.

The continuation batch totals 105,578 generated / 74,473 exported / 700,614
bytes across separate certificates. Saved-result reuse is 6 generated /
4 exported / 32 bytes for each result.

```sh
python3 tools/proof-dev.py four-color-finitary \
  matching-carrier matching-restriction matching-chord-restriction \
  --fragment finitary --mode verify --profile
make check-four-color-finitary
make build/tests/test-functions
./build/tests/test-functions
```

All seventeen finitary statements pass fresh/reuse checks with both checkers;
the new restriction also passes with recipes and caches disabled. The function
suite passes 162 checks. The three earlier matching results were rerun in all
modes and compared byte-for-byte against their earlier challenges/certificates
(`build/proof-dev/four-color-restriction-regression/report.json`). No kernel,
axiom, or independent implementation changes. No bulk cf219 rerun: the
experimental exporter is unchanged and **21,713** admissions still remain.

The quantified bundle and existing graph recipes avoided rederiving range and
involution separately. The main friction was the named/raw application boundary:
keep graphApply folded for the matching proof, then unfold just that operator
when feeding the general function lemma. Similarly, folding intersection once
keeps domain transport out of its indexed-union definition. Existing fold and
mismatch tools were sufficient; no new framework was needed.

Follow-up: [finite fixed-point-free involution evenness](MatchingEvenness.md)
and the [odd first-chord split](MatchingSplit.md) are now proved. Next extend
the recursive interval interface and connect it to the checked Boolean cover compiler.
