# Reference accessibility (2.14)

Target: the existing `jordan-curve-access` statement, unchanged. A supplied
simple subarc A of a simple closed curve C, an interior point x of A, and an
outside point p are given. Another outside point q is assumed not arc-joined
to p outside C. Construct an access arc p -> x, whose intersections with C lie
in A and whose outside parameters form an initial segment.

The complete assembly uses these interfaces:

1. `curveOutsidePrefix(f,C)` names the existing paired-parameter prefix
   predicate. `arc-terminal-prefix` proves it when an arc meets C only at
   its terminal endpoint. `concat-boundary-prefix` preserves it when appending
   any curve whose unit image lies in C, using the two affine parameter halves.
2. `subarc-contained` provides the image containment of a restriction between
   arbitrary unit parameters, in either orientation.
3. `arc-follow-boundary` starts with a simple incoming arc E meeting C only at
   E(1), with E(1) and x on a supplied simple boundary arc A contained in C.
   If E(1)=x use E. Otherwise select their unit preimages in A and append the
   oriented subarc between them. The only intersection is the join; the arc
   concatenation and prefix lemmas prove the required output properties.
4. Obtain B complementary to A from 2.12. Its open connected complement
   contains p and q, so open-connected-arc-joined supplies an arc J avoiding B.
   If J avoided A too it would join p,q outside C, contradicting the premise.
5. Apply 2.13 to J and the closed image of A. Its first-contact restriction E
   meets C only at E(1), since it remains inside J and avoids B. Apply step 3
   and transport its initial endpoint to p. This proves the original target.

The construction does not need first contact to be an interior point of A:
its image and single-contact properties suffice for concatenation. The original
challenge's interior hypothesis is retained; its unit-membership part supplies
x in A. No stronger single-contact-at-x claim is substituted for the target.

The full target and each new lemma pass fresh, continuation, saved-result reuse
and independent checking. See [Current.md](Current.md) for costs and the retained
state. This finishes the simple-arc/accessibility package; it does not prove the
arbitrary-curve Jordan theorem.
