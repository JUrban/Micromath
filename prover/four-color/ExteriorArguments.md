# Exterior swap arguments

Recolor the exterior by whole bichromatic-component swaps, then choose a new
interior coloring. The interior does not need to follow a Kempe sequence.
An extension witness is used only at the end. This replaces the earlier
whole-graph shortest-swap diagnostic as the relevant cost model.

## One argument per conflict

A fixed argument records:

1. Its exterior connectivity assumptions and initial color premises.
2. For each swap: the two colors, a connected vertex set S, and its frontier.
   All vertices of S have one of the two colors; all exterior neighbors outside
   S avoid both colors. Thus S is an entire bichromatic component.
3. A final interior coloring compatible with the resulting boundary colors.

Pull each color requirement backward through the preceding fixed swaps. Their
intersection gives initial per-vertex color masks. Minimize these premises only
when proper coloring plus the remaining premises still implies **all the same
requirements**. Do not substitute a different repair or appeal to a survivor
table to remove a premise. The resulting conflict is conditional on the recorded
exterior structure; it is not automatically valid for every possible exterior.

For an unspecified exterior, the remaining task is to represent and cover the
possible connections outside the ring. Each branch must carry a concrete swap
argument. Exhausting colorings of one specified exterior does not provide that
coverage. This remains an open obligation in the full cf219 pipeline.

## A three-swap cf219 example

[Diagram (SVG)](figures/cf219-exterior-argument.svg),
[PDF](figures/cf219-exterior-argument.pdf),
[complete input and checked report](figures/cf219-exterior-argument.json).

The first four disks depict the same specified exterior; the fifth depicts the
interior, glued along matching boundary labels. The swaps are:

| Step | Colors | Entire exterior component |
|---|---|---|
| 1 | 0 / 1 | v15, v18 |
| 2 | 1 / 3 | v14, v13 |
| 3 | 0 / 3 | v12, v14 |

Then fill the interior with
`v0=3, v1=1, v2=2, v3=0, v4=3, v5=0, v6=0, v7=2`.
The original edge v1–v2 is now properly colored.

Independent C++ and Python exhaustive searches agree on the exact shortest
distances for this exterior. Of its 2,048 proper colorings up to palette
permutation, 90 extend to the contracted configuration:

| Minimum exterior swaps before an original interior extension | Colorings |
|---|---:|
| 0 | 20 |
| 1 | 59 |
| 2 | 10 |
| 3 | 1 |

The pictured starting coloring is the last case. These are **not** counts over
all cf219 exteriors. The independent Python search computes interior extensions
directly by backtracking, rather than trusting exported extension tables.

The very same starting boundary coloring needs only **one** swap if the exterior
is the bare ring: swap colors 1/2 on its singleton component `{v9}`. Thus minimum
component-swap distance is not a function of the boundary word alone. The
regression checks this example as well. A histogram for the unknown-exterior
proof would need guaranteed bounds over compatible exteriors, not the recorded
bulk elimination-round histogram. For all 11,794 cf219 target classes, 3,322
extend directly and 8,472 require at least one swap; the latter have not yet
been split by guaranteed whole-component swap count.

The fixed argument initially requires 34 color-exclusion literals. Minimization
leaves 18, covering five labeled exterior colorings, all repaired by the same
three swaps and the same interior witness. The premises are inclusion-minimal
under proper coloring; minimum cardinality is not claimed. Nor is three the
minimum required for every one of those five colorings.

## Verification and cost

The Boolean implication from minimized premises to the fixed argument's color
requirements has a checked LRAT certificate: 16 additions, 739 bytes. Its
Micromath replay generated 23,070 kernel calls and exported 14,729 steps /
138,715 bytes; generation took about 0.0085 seconds and independent checking
about 0.0013 seconds on this machine. This includes Boolean preparation.

This certificate proves only the premise implication. Connectivity, Kempe-swap
soundness, and interior extension are independently host-checked here, not yet
kernel-proved. Consequently these numbers are not the cost of a complete
Micromath Kempe certificate or a full cf219 refutation.

```sh
make check-four-color-exterior
make build-axioms sat/build-challenge sat/prove-lrat check-solution proof-slots
python3 prover/four-color/experiment/exterior-argument.py \
  --kernel --output build/four-color/exterior-repeat
```

The output directory must be new. The default input is the self-contained JSON
beside the diagram. Temporary CNF, LRAT, and Micromath files are removed after
checking; only the compact report remains. Remove the repeat directory after
comparison. The regression also rejects an alleged swap with a component member
removed, and checks minimized premises over every palette permutation.

## Workflow observations

Exact whole-component BFS and an independently computed extension predicate
settled the swap metric; the fixed-witness mask interface made minimization
auditable. The major remaining difficulty is mathematical coverage of unknown
exteriors, not finding more interior colorings. Bulk pruning rounds, auxiliary
family counts, and whole-graph distances must not be reported as swap counts.
