# How the four-color proof went from 2,636,235,353 instructions to 599,155,587

We saved **2,037,079,766 native instructions (77.27%)** on the same public
four-color theorem. The redesigned producer made 1,340,964,236 kernel calls
while building the proof and wrote **1,017,691,073** instructions to its
exported proof. Compaction of that complete proof removed **418,535,486**
instructions. Both C checkers accepted the resulting certificate with the original
challenge, zero admissions and no fixed assumptions. The independent count
excludes the end marker. Zstandard compression came afterwards and affects
only the download size. [Replay the published certificate](README.md#check-the-599-million-step-certificate).

For the illustrated preprint with worked examples and an independent count of each native instruction type, see the [paper (PDF)](paper/four-color-compression.pdf) or its [LaTeX source](paper/four-color-compression.tex).

## What there was to shorten

Suppose a smallest counterexample to the four-color theorem exists. The proof
has two large computations. **Reducibility** shows that certain small patches
of a map, called configurations or disks, cannot occur in that counterexample.
Each disk has a boundary ring. The proof must account for the colorings that a
smaller replacement could present at that ring. **Discharging** shows that the
counterexample must contain at least one of the excluded disks. It distributes
charge between neighboring faces. The map starts with positive total charge,
the transfers preserve the total, and avoiding all the disks would leave every
face with charge at most zero. These two conclusions give the contradiction.
The same disk exclusion can supply many cases in the discharging argument.
[Original disk producer](experiment/flip-certificate.cpp) · [Original discharging producer](experiment/discharge-certificate.cpp)

### Choose cheaper contractions and recolorings

There can be several ways to contract a disk to a smaller graph. The choice
can change which boundary colorings we have to handle. We searched alternative
contractions and the order in which to establish those colorings, then built
both the coloring witness and the structural proof for the chosen contraction.
For example, on `cf286` one change reduced the difficult boundary colorings
from 2,468 to 1,306. On the same public disk challenge the compact count fell
from 23,145,576 to 22,512,595. An early complete producer run changed the
witnesses for 538 of the original 633 disks and reached **1,377,806,162**
instructions after global compaction.

A **seed** is a boundary coloring with a known extension to the disk's
interior. Other boundary cases can be resolved by a Kempe switch, which swaps
two colors on a connected two-color component. Outside the disk, paths using
those colors can pair boundary positions in several ways. A valid rule must
cover every admissible pairing and lead to colorings already justified. Many
rows of the original witness repeated essentially the same case analysis.

We searched for switch patterns that work on many rows, reused complete rules
from other disks with the same ring length, and tried rotations, reflections
and color renamings. On each receiving disk the producer still proved its own
seeds, coverage and predecessor steps. Allowing extra intermediate colorings
sometimes shortened the proof because several targets could refer back to the
same row. A rule book learned on 472 disks illustrates what this buys. On
161 held-out disks the same 146,202 target colorings needed 4.23 million
coverage cases, down from 10.91 million, even though the number of individual
switches rose slightly. On `cf110` and `cf279`, reusable rules reduced their
*joint* checked proof from 27,594,448 to 23,413,760 instructions. Another search on `cf110`
found fewer individual switches but produced a slightly longer proof. We
therefore selected variants by native replay on the same challenge. The
Gauthier-inspired part was the search for a sufficient pattern that handles
many cases. [Gauthier's work on generalizing configurations](https://aitp-conference.org/2025/abstract/AITP_2025_paper_3.pdf)

### Prove families of boundary colorings together

Even a direct seed can be expensive if the proof reads a long boundary word,
checks its interior extension and reconstructs much of the same argument for
the next word. We factored the finite color constraints and built shared
circuits for the seed sets. The producer checked a circuit's connection to
the graph and then proved membership for each required word. It built cases
on demand, reused transitions for common portions of words, and consumed
several boundary symbols together when the original list encoding permitted it.

There was a complementary saving on the refutation side. Eliminating interior
color variables produced smaller constraints on the boundary. A native theorem
connected these constraints to the original graph, and a checked SAT
refutation (LRAT) discharged the remaining cases. This let the producer share
intermediate results across many clauses. On a fixed conjunction of 86 disk
exclusions, the earlier proof used 191,426,138 instructions. Shared seed
proofs brought it to 144,845,364, and demand-driven construction to
143,935,661. These are counts for the same 86-disk statement.

The published run used factored constraints for the SAT proofs on **294 disks**
and shared proofs for the seeds on **414 disks**. A disk could use both. We
started with 218 shared seed plans and extended the technique to 196 more
disks after measuring candidates. Separately, an earlier round had improved
the coloring witnesses on 459 disks while keeping their original seeds. For
the final run we pooled same-ring rules and compared their instruction counts
in groups of disks. We selected new witnesses for 55 disks. Of these, 45
superseded an earlier choice and ten improved an additional disk.

### Change which disks the discharging proof needs

Some of the original disks were expensive to exclude. Adding a little more
of the neighborhood to a disk can constrain its boundary colorings enough to
make the larger disk easier to exclude. The trade-off is that the larger disk
occurs in fewer neighborhoods, so several replacements may be needed. We
searched existing configurations and disks grown around local neighborhoods.
For each proposed exchange we had to
prove that every new disk was reducible, show where it occurred on the actual
map, and recheck the charge inequalities with the new set of exclusions.

The final roster retained **538** original disks, dropped **95**, and added
**109**, giving **647**. In a matched test with the same initializer, the 95
original exclusions used 292,479,565 instructions and their replacements
used 255,862,122. The disk proofs saved 36,617,443 before compaction. The
associated arithmetic cost 11,305,198 extra instructions, leaving 25,312,245
at that stage. Geometry, final assembly and global sharing still had to be
measured in a complete proof. The 538 here counts retained original disks.
The earlier 538-witness experiment changed proofs on a roster of 633.

### Prove one signed charge bound and exploit rotation

At a face, an incoming transfer and an outgoing transfer can depend on the
same neighboring degrees. Bounding each contribution separately loses that
relationship. We expressed the net charge as one signed sum over the actual
ordered transfer catalog. A Boolean test records whether a degree is in a
given interval. Every transfer with the same test can reuse it. A neighborhood
with positive net charge would have to obey those tests and avoid every
forbidden configuration placement. The producer turned that
combination into a finite contradiction, checked the SAT proof, and connected
each numerical test to its geometric meaning on the map.

A whole-proof control held all **633 disk proofs fixed**. Changing just the
degree-7 through degree-9 arguments took the producer's output from
**2,071,995,918 to 1,646,552,379** instructions, saving **425,443,539 before
compaction**. We also shortened the refutations by reusing derived clauses,
trimming their justification lists, and solving again from the premises a
proof actually used. On one unchanged degree-9 challenge a fresh derivation
reduced the native count from 44,919,813 to 22,660,509.

The neighbors of a face form a cycle. Picking a different first directed edge
changes how the neighborhood is written, even though its charge is the same.
We proved that a suitable starting edge exists, proved the bound at that
edge, and transported it back to the original edge. This avoided repeating
large portions of the arithmetic for equivalent starts. The final producer
used rooted arguments for degrees 7 through 11. At degrees 7, 8 and 9 it
selected representatives by proof cost, including the cost of the map
argument. At degree 9, for example, the chosen argument used 532 placements
of 88 distinct disks. At degrees 10 and 11 it sufficed to rule out some of
the possible starts while keeping a representative of every neighborhood.

## Where the savings showed up in whole proofs

Each row below is a complete proof of the public theorem, checked after
compaction. The last two columns partition that count at the end of the last
disk. The first interval includes initialization and shared lemmas emitted
there. The second includes the remaining arithmetic and final assembly.

| 647-disk producer | Before compaction | Through the last disk | Arithmetic and assembly | Final count |
| --- | ---: | ---: | ---: | ---: |
| Mixed roster with factored disk proofs | 1,292,720,600 | 585,728,460 | 272,074,810 | 857,803,270 |
| Shared seed and boundary proofs, revised coloring witnesses and charge bounds | 1,143,838,791 | 484,565,775 | 238,664,434 | 723,230,209 |
| Rooted charge bounds through degree 11 | 1,022,325,613 | 484,565,826 | 132,870,035 | 617,435,861 |
| Expanded seed plans, pooled recolorings and cost-selected starts | 1,017,691,073 | 472,407,084 | 126,748,503 | **599,155,587** |

The 723M-to-617M change is particularly informative. The compact disk interval
grew by just **51** instructions while the final interval shrank by
**105,794,399**. In the last change both intervals improved, by **12,158,742**
and **6,121,532** respectively. Earlier complete 633-disk milestones were
**1,013,516,763** with shared recoloring rules and signed bounds, and
**891,552,170** with learned recolorings and shorter charge arguments. Between
those two runs, 235,658,088 of the 269,817,053 instructions saved *before*
compaction came from the disk stage. Savings from standalone tests overlap
because each test can pay for the same setup.

## Compact the complete native instruction stream

The final exporter saw proof dependencies across every disk and degree.
Three operations worked together.

1. **Merge private names.** Two definitions with the same defining application
   after earlier names have been identified can share one symbol. A fresh
   private opaque declaration supplies a name without proving a property of
   it. The exporter could consistently instantiate such names throughout the
   proof while preserving the challenge's symbols. The final input census
   found 44,834,290 definition aliases and 60,853 private opaque aliases.
2. **Reuse exact facts across the whole proof.** The exporter indexed the
   actual kernel theorem body after symbol remapping. When two derivations
   produced the same fact, a later reader could use the earlier result. An
   eight-part index kept the search within memory limits while finding matches
   arbitrarily far apart in the stream.
3. **Work backward from the final theorem.** A theorem slot can be overwritten,
   so each read must resolve to the write that supplied it. The exporter traced
   those dependencies, kept the declarations needed by the surviving steps,
   renumbered symbols, and recycled slots after their last use. Redirecting
   one fact could make its former derivation and all its private inputs dead.

Together these passes took the last producer's **1,017,691,073** instructions
to **599,155,587**. The exporter reported **73,227,554** removed declarations.
The highest written theorem slot fell from **47,156,191** to **11,978,690**.
The alias and removal counts describe overlapping work. Both original checkers
then replayed the exported instructions from the public challenge.
[Native instruction format](../../Formats.md) · [Certificate hashes and checker commands](README.md#check-the-599-million-step-certificate)

## How much came from rewriting the original proof?

Before changing the producer, we tried to shorten the published stream
directly. Backward slicing alone took it to **2,526,875,792**, a saving of
109,359,561. Inspired by Wernhard and Zombori's grammar analysis, we mined
recurring subproofs and searched for shorter native substitutions with the
same premises and conclusion. One five-step derivation had a four-step
replacement that saved exactly **34,649** instructions on top of the
64-rule control. The whole first rewrite reached **2,521,772,866**. [Wernhard and Zombori on grammar-compressed proof terms](https://arxiv.org/abs/2505.12305)

Sharing exact facts and compacting their declarations reached **2,242,078,859**.
Merging private names as well brought the count to **1,817,305,293**.
We then searched for short substitution sequences, reused previously proved
equalities and Boolean identities, and used congruence to prove equalities
between applications from equalities between their parts. That line reached
**1,677,434,017**. The final exporter retained global sharing, name merging
and slicing. Its input for the published certificate was the redesigned
producer's 1,017,691,073-instruction stream in the last row of the table.
