# Jordan proof-route research

Preserved from the original development plan. This is background research,
not evidence that the chosen formal route has been completed.

## Earlier inspection of the formal K3,3 argument (historical)

The [HOL Light source](https://github.com/jrh13/hol-light/blob/master/Jordan/jordan_curve_theorem.ml)
is more informative than the article's Figure 13. Relevant named results are
`trap_triple_seg`, `triple_par_cell_distinct`, `trap_odd_cell`,
`meeting_lemma`, `par_cell_even_imp`, `par_cell_odd_imp`,
`k33_rectagon_two_even`, `k33_rectagon_two_odd`, and
`k33_rectagon_hyp_false` (roughly lines 40553–43423).
Three arcs with common endpoints give three pairwise-union rectagons. The
proof uses component containment and parity under edge union to compare their
regions. `meeting_lemma` transfers a side assignment through a common closure
point outside the separator. The final contradiction uses three chords and
the two possible side assignments.

Micromath has not ported this chain. Its six local sector-transfer laws are an
alternative implementation of one geometric comparison, not a replacement for
all the reference's region lemmas. In particular, component count alone does
not supply the needed attachment-side assertions. The current edge-family
support reflection and auxiliary containment laws close a representation gap;
they do not prove that missing region comparison. Do not estimate completion
from the brevity of Figure 13 or from the existence of the final assembly.

## Step-4 reference audit (2026-11-18)

Continuous K3,3 nonplanarity is now checked. The next construction follows two
separate sections of the reference: `jordan_curve_no_inj3` for the upper bound
on components, and `jordan_curve_not_one_sided` for the lower bound. The former
uses overlapping access arcs, private terminal cuts, and disjoint-star extraction;
it does not assume accessibility produces disjoint arcs. The latter constructs
outer and middle crosscuts using attained coordinate extrema, then joins them
under the hypothesis of a connected complement.

[SeparationMilestones.md](SeparationMilestones.md) records the sixteen proposed
Micromath contracts, the reference theorem names, the existing reusable library,
and the missing interfaces. The adaptations use parametrized restrictions and
our labelled embedding predicate rather than porting abstract graph enumeration.
The corresponding DAG is contract-only until builders and checked reports exist.

## Research and choice of proof

**Recommendation: the Thomassen/Hales rectilinear polygon and planarity route.**
Hales's formal proof supplies a precedent with the needed generality. Its outline
is: prove separation for rectilinear polygons; establish that a simple arc does
not separate the plane; turn a counterexample to Jordan into an embedding of
K3,3; approximate that finite embedding rectilinearly and contradict polygon
separation. The arc and graph approximation steps are substantial. Hales also
reports expensive symmetry infrastructure, suggesting we should prefer direct
local coordinate lemmas. This is a reason to select the route, not an estimate of
Micromath's eventual certificate size.
[Hales, *The Jordan Curve Theorem, Formally and Informally* (2007), §§2–4](https://cse-robotics.engr.tamu.edu/dshell/cs625/Hales-Jordan-Curve.pdf).
The underlying paper is
[Thomassen, *The Jordan–Schönflies Theorem and the Classification of Surfaces* (1992)](https://doi.org/10.1080/00029890.1992.11995820).
We only need its planar separation part, not Schönflies or surface classification.

**Alternative: Tverberg's polygon-limit proof.** It has few analytic prerequisites:
compactness, uniform continuity and positive separation of disjoint compact sets.
Its two quantitative polygon lemmas prevent a bounded region disappearing in the
limit and control paths staying away from the boundary. Their proofs involve
maximal inscribed disks and a moving disk, respectively. These are potentially
awkward to formalize. Merely approximating a Jordan curve by simple polygons does
not justify passing the number of components to the limit. I would retain this as
an alternative if its quantitative lemmas turn out easier than the finite-graph
work, rather than attempt both complete proofs.
[Tverberg, *A Proof of the Jordan Curve Theorem* (1980)](https://www.maths.ed.ac.uk/~v1ranick/jordan/tverberg.pdf).

**Alternative: Maehara via fixed points.** The short proof uses Brouwer's fixed
point theorem and Tietze extension. Neither is currently provided by our library.
The short final argument would therefore hide considerable preliminary work.
This becomes attractive if fixed-point and extension theorems are independently
wanted, but is not the first route for this project.
[Maehara, *The Jordan Curve Theorem Via the Brouwer Fixed Point Theorem* (1984)](https://webhomes.maths.ed.ac.uk/~v1ranick/jordan/maehara.pdf).

A winding-number or homology route would likewise introduce a large new theory.
We should not use Green's theorem or a result whose proof already invokes Jordan.
No numerical computation or drawing can substitute for the general topological
arguments: the input curve is arbitrary.
