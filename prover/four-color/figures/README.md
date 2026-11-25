# Configuration drawings

[cf110.svg](cf110.svg) / [cf110.pdf](cf110.pdf) show a costly ring-14 example
from the reference catalog, including the prescribed contracted edge.
The underlying graph, ring order, program, contract and drawing positions are
in [cf110.json](cf110.json). See [Sharing.md](../Sharing.md) for the computation
and its limitations, and [attribution](../data/NOTICE.md).

Reproduce from the already downloaded catalog (requires numpy and matplotlib):

```sh
python3 prover/four-color/experiment/draw-configuration.py \
  build/four-color/reference/configurations.v cf110 \
  prover/four-color/figures/cf110
```

The script obtains the triangulation as the dual of the reference cubic map,
places the boundary on a circle, and solves the barycentric equations for
interior vertices. It verifies that the straight-line drawing has no crossings,
coincident vertices, or vertices in unrelated edges. This visualization is not a
Micromath certificate. Other catalog names can be passed to the same command.
