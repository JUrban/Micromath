# First-contact restriction (arc milestone 2.13)

The consumer supplies an arc f, a closed target K, f(0) outside K, and an
intersection between curveImage(f) and K. The final endpoint of f need not
belong to K. No finite-contact assumption is made.

Define curveContactParameters(f,K) as the unit parameters t for which f(t) is
in K. Define firstContactParameter(f,K) as its selected real minimum and
firstContactArc(f,K) as subarcC(f,(0,firstContactParameter(f,K))). The total
functions have arbitrary behavior outside the stated hypotheses.

1. `curve-contact-compact`: continuous f and closed K imply compactness of
   the contact parameter set. The inverse image of the open complement of K
   is relatively open in the reals. Restrict to [0,1], and apply compactness
   of a relative closed subset. Map typing justifies the complement equation.
2. `curve-contact-nonempty`: a meeting of curveImage(f) with K supplies an
   actual contact parameter through the image membership witness.
3. `closed-real-first-contact`: apply compact-interval-minimum to get the
   attained minimum t. It lies in [0,1], has f(t) in K, and is positive when
   f(0) is outside K. Retain the least-member predicate for later comparisons.
4. `first-contact-restriction`: the 2.11 subarc laws give simplicity, endpoints,
   exact interval image and containment in the original image. A contact on
   this restriction has original parameter u <= t; minimality gives t <= u,
   hence u=t. Its intersection with K is therefore exactly its final endpoint.
   Injectivity also shows that every parameter in [0,1) avoids K.

All four results are implemented and pass fresh, continuation, reuse and
independent certificate checking. See [Current.md](Current.md) for measured
costs and the retained report. The result discharges the incoming arc
construction in 2.14; it does not itself establish accessibility.
