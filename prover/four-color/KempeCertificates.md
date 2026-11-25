# Proposed Kempe certificate interface

This is a design, not an implemented or kernel-checked Kempe proof. The existing
cf219 LRAT core needs 3,391 boundary blocks, 3,384 of them Kempe-dependent.
The current certificates check the Boolean refutation **assuming** those blocks;
they do not check the graph interpretation or Kempe computation.

The main unit of certification should be an **excluded family of boundary
colorings**, shared between blocks. A short block can include colorings repaired
by different switches and in different rounds. Reconstructing a switch sequence
independently for every completion would lose the benefit of generalizing blocks.
Palette-renaming deduplication is deferred. The ordinary mathematical palette
invariance needed to interpret edge traces is still part of the soundness proof.

## Semantic interface and the elimination lemma

Fix the configuration D with an ordered boundary. Let E be its extendable
boundary colorings. Fix an arbitrary compatible planar exterior H, and let K
be the boundary colorings realizable by colorings of H. If the glued graph is
uncolorable, then K is disjoint from E. K has the planar Kempe closure property.
This refers to **all colorings of the same exterior**, not a single coloring
whose failure to extend is presumed preserved by arbitrary switches.

For a family F, use the reusable assertion

```
Excluded(E,F) :=
  for every Kempe-closed K disjoint from E, K is disjoint from F.
```

This packages the arbitrary exterior once. Its basic laws are exclusion of E,
downward closure, union, and the following Kempe rule. For a fixed color direction
delta, suppose every coloring c in F and every compatible noncrossing matching w
admit a coloring d in the matching class of c,w that lies in an already excluded
family R. Then F is excluded.

The proof is short: if c belonged to K, closure would provide a compatible w
whose **entire class** belongs to K. The coverage hypothesis gives d in that
class and in R, contradicting exclusion of R. Prove this argument once, with
F and R as parameters. Several target families can be combined by the union law.
Different directions may be used on different source subfamilies.

The reference contract is `Kempe_closed` in `chromogram.v`; `Kempe_map` in
`kempe.v` proves it for the appropriate planar remainder map. A chromogram
records a noncrossing pairing of active **edge-trace positions**, including
endpoint parity. It is not just a partition of equally colored boundary vertices.
The vertex-color/trace interface, including the boundary anchor and palette
transport, must be proved once. The reference proves closure directly on maps;
we need not introduce a separate topological path reconstruction for each check.

## Facts obtained from the graph, once per configuration

1. The finite indexed vertices, edges, cyclic boundary, and the combinatorial
   embedding/gluing interface. Check the actual order and incidence, not just
   an unlabeled adjacency graph. The exterior-to-Kempe-closure theorem is global.
2. The selected contraction's validity and coloring transport. Multiple selected
   edges and the reference's sparsity/triad obligations are separate from Kempe
   closure. A repair of one selected edge is not automatically a repair of all.
3. The vertex-color/edge-trace conversion for this ordered boundary, with shared
   projection terms. Neighbor trace entries are XOR differences of vertex colors.
4. Extension families. For a fixed coloring of the interior, check interior
   edges once; each boundary vertex then has an allowed-color mask determined by
   its interior neighbors. Every proper boundary coloring satisfying those masks
   extends. The proof is an edge-condition fold, not a check of every completion.
   Different interior witnesses may cover different parts of the same block.
5. Optional separator facts: a vertex partition with no edges between two parts,
   identifying which side contains the chosen endpoint, other endpoint and ring.
   Cache a used cut's graph fact; never rescan all graph edges for every coloring.

It is sufficient to certify the extension families actually used by the proof;
the exact full set E need not be evaluated if a certified subset suffices. Using
a subset is sound but can make elimination less powerful. The existing bulk
extension computation is another possible supplier, with its own proof cost.

## Facts obtained from SAT colors

Use the existing one-hot atoms `color(v)=q`. Their range, exactly-one and proper
edge-color conditions belong to a shared guard. Do not perform integer arithmetic
to reason about the four colors. A positive assignment selects a singleton mask;
a negative assignment deletes a color from a mask. Prepare the finite mask laws
globally, and combine the actual premises only where a witness needs them.

A block pattern P defines a family F(P): proper boundary colorings satisfying
its stated colors/non-colors. Missing vertices are unrestricted. Do not replace
F(P) by its lex representatives or by contraction-extendable completions.

For a shared semantic guard G asserting the bad exterior and a compatible
contracted coloring, the output consumed by SAT is

```
false = G && P
```

or the equivalent absorption theorem for the clause `!P`. Every block uses the
same G and the existing SAT reasoning convention. These clauses are not globally
true statements about arbitrary four-color assignments. Exclusion plus the
current boundary coloring's membership in K supplies this guard specialization.
The connection between the original coloring problem, palette/lex symmetry and
the interpreted SAT atoms must also be proved, rather than assuming arbitrary
Boolean solutions describe colors.

## What one switch witness contains

A witness is `(delta, S, target, source-condition, matching-condition)`:

- S is a subset of active boundary trace positions.
- The matching condition guarantees no chord joins S to its complement.
  Consequently S is a union of whole matching chords.
- Flipping the other two trace colors at S preserves compatibility with w.
- The source condition guarantees the resulting coloring belongs to the earlier
  target family. No claim is made about all other source colorings.

All four implications are checked. In particular, an arbitrary subset of trace
positions is not a legal switch. For fixed delta and S, target vertex colors
are source vertex colors XOR a prefix-offset vector. A generic conversion lemma
accounts for the anchor and cyclic closure; an even number of flipped positions
follows from the whole-chord condition. Cache the concrete offset vector and its
proof. Pulling an allowed-color box back through this map is just a permutation
of each four-color mask, not enumeration of its members.

One especially small matching condition is a list of chords pairing all positions
of S internally. Two positions need one chord premise; four positions need two.
Additional premise deletion is allowed only with a proof that the structural
matching constraints imply the missing isolation facts. No full matching has
to be reconstructed to use this witness.

An optional graph-local shortcut avoids matchings entirely: a separator whose
vertices avoid colors a,b encloses the a,b-component of an endpoint away from the
other endpoint and the entire ring. Swapping that component changes no exterior
colors. The clause must include the endpoint-color condition if it was not
already implied. Use the shortcut only when its conclusion repairs the required
configuration or satisfies an explicitly proved progress invariant. The current
generalized catalog blocks cannot all be justified this way.

## How to prove a family efficiently

For source family F and witnesses i, prove the coverage equality

```
F(c) && Compatible_delta(c,w) && !(W1(c,w) || ... || Wk(c,w)) = false.
```

Each Wi is its source condition AND its matching condition. Separately, its
switch theorem gives a member of an already excluded target family. The generic
elimination lemma combines these into `Excluded(E,F)`. This has the important
quantifier order **every source coloring, every compatible matching, some
successful witness**. Checking one matching or one source coloring is not enough.

Use a shared decision DAG for the residual coverage obligation. Branch on a
needed color or matching constructor; a witness that covers a whole residual
region closes it immediately. A branch with impossible structure closes through
the matching laws. Matching construction keeps the noncrossing stack and parity;
the operation cache key includes this state and the remaining width. A suitable
small SAT refutation can also certify this precise coverage formula, but SAT is
not required for the elementary switch, mask, or family-inclusion facts.

The general-purpose fallback is the existing Allowed/Supported recurrence from
[Sharing.md](Sharing.md), with proof-producing shared operations. Demand only
the subcomputations needed to establish the selected exclusions. If no compact
cover exists, a hard family can still require a substantial recurrence DAG;
short CNF width does not imply a short theory proof.

Multiple-switch reasoning is a DAG of these exclusions. A target must precede
its source node, or have a strictly smaller certified elimination rank. Reuse
its theorem rather than replay its repair sequence. Mixed direct/Kempe families
are covered by unions of extension leaves and Kempe nodes. Finally prove each
requested block family is included in the shared excluded family, using a
memoized inclusion/intersection computation, and apply downward closure.
This last inclusion check must cover all completions of the partial assignment.

## Kernel proof layout and cost accounting

Keep large data as hash-consed constructor terms. Use balanced products for
fixed-width tuples and masks; use ordered branching DAGs for families. Balancing
the container does not justify reordering cyclic boundary positions. Preserve
matching structure and do not encode each family as a flat list of its members.

Prepare kernel equations for constructor-level mask intersection, union,
pullback, restriction and empty residuals. Then each distinct recursive operation
result receives one proof, shared by every consumer. Operations on the same
kernel node need no surrounding congruence reconstruction. Prepare sibling
descent/join templates so a linear traversal does not repeatedly retrieve every
leaf from the root with logarithmic cost. Do not hide unchecked computations
behind a host mask or a node identifier.

Global preparation owns the exclusion rules, closure/trace bridge, graph coloring
laws and operation templates. Shape preparation owns the fixed graph facts,
extension witnesses and reused cuts/offsets. The remaining costs are the visited
coverage/inclusion DAG operations, switch instances, and final block assembly.
A prepared rule has bounded application overhead only **after** its actual
coverage and target premises have been proved; those premises are not free.

Measure these separately. The cost target is proportional to unique certificate
DAG operations plus used witness data and block literals, rather than number of
blocks times complete colorings times matching cases. No numerical kernel-step
prediction is justified until the templates and witness extraction are tested.
Some supporting families absent from the final LRAT may still be indispensable
Kempe dependencies. Release temporary theorem applications after last use and
retain only shared nodes with future consumers and the final block theorems.

## Next experiment

Use the existing cf219 core and start with its direct block 7671, Kempe-only
block 433, and mixed width-four block 2988. The last covers 29,524 proper boundary
colorings; it detects a certificate strategy that silently falls back to
completion-by-completion reasoning. Extract an acyclic, independently host-audited
family/witness certificate before building a large kernel exporter. Report unique
operation nodes, extension witnesses, switch witnesses, shared dependencies and
coverage depth. Then measure kernel replay with explicit provisional interfaces
in the isolated experiment, before undertaking their mathematical proofs.

Retain separate reports for global preparation, shape preparation, shared Kempe
certificate and per-block assembly. Compare all three together as well as alone
to expose actual sharing. Leave color-renaming compression for a later comparison.
