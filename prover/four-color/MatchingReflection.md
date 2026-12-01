# M3.10: weighted coverage to matching coverage

The consumer is the unchanged native implication
`colorClosedMoveCover(ticks,moves) -> colorSemanticMoveCover(ticks,moves)`.
It is applied once per shared cover. This proof concerns Boolean polynomials
and noncrossing matchings, not the compiler's derivation history.

Let n be `listLength(ticks)` and fix a noncrossing matching M on n.
Supply chord rows whose forward (i,j) weight is `eq(j,M(i))`.
The all-zero mask makes M's product true, so its factor is true.
Instantiate closed coverage with those rows. The rounded coverage law gives
one move and one matching N with a true product. Every increasing edge of N
must be an edge of M, hence N=M. Its bit-agreement factors say precisely that
`colorMaskSelection(mask)` is closed under M. This witnesses matching coverage.
All arguments include n=0, malformed list arguments (normalized to empty),
short masks (missing bits are zero), and arbitrary raw Boolean mask entries.

## Exact supporting interfaces

1. **Rounded semantic views:**
   - `color-matching-product-round`: round(product(W,M)) is the bounded
     universal of its chord predicates.
   - `color-matching-factor-round`: round(factor(W)) is existence of a
     noncrossing matching with that product true.
   - `color-move-coverage-round`: round(coverage(ticks,(moves,rows))) is
     existence of a move in the normalized move list's image with its factor true.
   - `color-mask-selection-member`: membership is in-range AND the rounded bit.
   These apply the already proved finite-fold theorems; no new fold induction.

2. **Finite row data:** `color-row-realization` supplies nested pairs for every
   entry of an arbitrary normalized list. `color-matrix-realization` applies it
   to a list of lists. This is finite representability of a valuation, not a
   trace predicate or a theorem about compiler execution. Only the one-dimensional
   representability lemma uses list induction; the matrix application uses
   choice and function graphs.

3. **Orientation:** `matching-oriented-equality` identifies two matchings from
   agreement on the increasing edges of the first one.
   `matching-oriented-selection` extends selection agreement on increasing
   edges to the whole involution. These are order cases and involution laws;
   no matching enumeration or induction.

4. **Valuation and mask interpretation are proved.** `color-chord-valuation`
   chooses a finite
   n-by-n Boolean table whose entry (i,k) is
   `eq(ordSucc(i)+k, graphApply(M,i))`. Matrix representability supplies
   the nested pairs. For i<j<n, reverse-index partition gives
   `ordSucc(i)+reverseIndex(j,i)=j`, and the reverse-index bounds place
   the lookup inside the table. This proves the required chord weight for
   every increasing pair of indices (one paired quantifier). Its graph argument
   is arbitrary; matching is needed only by the next consumer.
   `color-matching-factor-selected` applies product-round and the orientation
   lemmas to prove equality with matchingSelection under the valuation premise.
   `color-mask-bit-member` and `color-chord-round` give the local observation
   equations, including zero-padded masks. `color-matching-coverage-reflection`
   then uses factor-round and coverage-round to assemble the final implication.
   Do not assume the bits are propositions: use roundBool's
   homomorphism and the proved selection membership equation.

5. **Native integration is implemented:** the ordinary getter supplies the
   exact implication; coverReflection's admission is removed. The native
   application statement and runtime algorithm are unchanged. Fresh/reuse and
   the small two-wheel batch pass both checkers; see Current.md for costs.

Keep row representability and orientation shared globally. No new work is
performed for each concrete coloring, matching case, or graph. Completion and
measurements belong in Current.md and the checked reports.
