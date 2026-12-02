# M9 in execution order: from a plane drawing to four colors

The public target is `finitePlanarGraphC(G) ⇒ chromaticNumber(G) ≤ⁱ 4`, checked against the ordinary one-universe dump of `challenge.fourcolor.four-color.v2`. The plane-graph proof uses the supplied continuous edge arcs throughout. Plane topology supplies two operations: a simple cycle bounds two regions, and an arc across one of those regions divides it in two. All subsequent changes to face walks, dart permutations and colors are finite graph operations.

**Steps 2 and 3 are checked.** The crosscut theorem accepts either supplied
Jordan component. The general ear insertion on the original drawing returns
the same face-walk and component invariant for a second insertion. The
[continuation record](M9-Current.md#crosscut-and-ear-insertion) links the exact
statements, costs and independent replays.

**Steps 4–7 are checked.** The [map milestone](M9-Current.md#active-map-assembly)
and [conditional theorem](M9-Current.md#conditional-four-color-theorem) are
independently reusable. Step 8 is the separate server assignment.

## 1. Rule out a component touching all three arms

**Checked.** See the [statement, construction and replay evidence](M9-Current.md#theta-closure-exclusion) for `theta-component-misses-arm`. The original argument outline follows.

This is the high-risk part of the general theta theorem. Quantify over **every** complementary component, including the unbounded one. The premise supplies only the three arcs, the endpoint incidences and z. Contact points, access arcs and side assignments must all be obtained in the proof.

1. Suppose the closure of W meets all three open arms. At a closure point on the first open arm choose a ball missing the other two compact traces. It also misses the common endpoints. Pick a point of W inside the ball and take a straight segment to the closure point. Its first contact with the closed union of traces lies on this open arm. The segment up to that contact, with the contact removed, stays in W. Repeat for the other arms. This selects **some** accessible point on each arm; it never requires accessibility of the prescribed closure point.
2. Join a common point of the open connected set W to each of the three approach segments inside W. Use `open-connected-arc-joined`, `first-contact-restriction` and `two-arcs-join` to obtain three arcs reaching their distinct leaves and otherwise staying in W. Handle a coincident start by using the segment directly. Apply `three-arcs-disjoint-star`. It preserves the leaves and trace containment and may change the center. The new center still lies in W: the only points of the old trace union outside W are the three leaves, and the star center differs from each.
3. Split each original arm at its selected leaf using `arc-split-interior`. The six resulting subarcs and three spokes are the nine edges of K₃,₃. One vertex class is a, b and the star center; the other is the three leaves. Prove the exact endpoint intersections by the arc splits, the original incidence hypotheses, and avoidance of the theta trace by each open spoke. Feed those nine arcs to the existing finite incidence assembler and apply `continuous-k33-obstruction`. This is the connection to the rectangular JCT development: its previously checked proof supplies the obstruction for continuous drawings.

Useful entry points are the [arc and star contracts](../jordan/Interfaces.md#disjoint-three-arm-stars-43), the [first-contact theorem](../../definitions/jordan/first-contact.c), and an [existing caller of `topology_k33_assemble`](../jordan/five-arcs-k33.c). Put the new statement under `definitions/jordan/` and its proof in the Jordan/topology library. Use ordinary getters. A theorem assuming that the spokes or their accessible endpoints already exist is only an intermediate result. A grid theta example cannot discharge this gate.

## 2. Identify the three regions and prove the crosscut theorem

For the same theta curve write A, B and P for the traces. For each pair, form its Jordan curve by reversing one arc and concatenating. The open third arm is connected, so it lies on one side. The opposite side is already a whole component of the theta complement and its frontier is exactly the chosen pair, by `jordan-common-boundary`.

For exhaustion, take an arbitrary component W of the theta complement. Its frontier lies on the theta trace (components of an open plane set are relatively closed and open). Step 1 gives an open arm missed by its closure. Thus W has frontier contained in the other two arms, and is open and relatively closed in their complement. It is an entire Jordan side. It must be the side opposite the missed arm, since that arm belongs to the complement of the other two and is disjoint from W. The three resulting components are distinct because their frontiers are distinct.

**Exit theorem for the graph library.** Given a Jordan curve J, its supplied complementary components U,V, and a simple arc P meeting J exactly at its distinct endpoints with its open trace in U, use `closed-curve-cut-points` to split J into A and B at those endpoints. Return exactly two path components partitioning U minus P, with frontiers A∪P and B∪P respectively. V remains the same component. This includes unbounded U. Prove the theta classification and this specialization in the same assignment. The consumers need the region identities as well as the count. [Jordan subarc contracts](../jordan/Interfaces.md#boundary-cuts-and-access-windows-45)

## 3. Insert one ear and recover the full induction hypothesis

Start with a partial 2-connected drawn graph and an incidence map whose oriented face walks correspond bijectively to the actual complementary components. Each face walk is a simple graph cycle with trace equal to the frontier of its component. Each dart occurs once and the darts with a common tail form one node orbit.

Add an ear: an original path with distinct old endpoints, new edges and new internal vertices. Its concatenation is a simple arc by the drawing incidences. Its open trace lies in a single old face by connectedness. The endpoints lie on the frontier. Show once that a complementary region with Jordan frontier is a whole side of that curve (it is relatively closed and open in the curve complement). Apply step 2 in that region. Split the old oriented boundary walk at the two endpoint corners, closing one part by the ear and the other by its reverse. Preserve the correspondence for every other face. Verify the node permutations at the two old endpoints and at each new vertex. For k edges the increments in (vertices, edges, faces) are (k−1,k,1).

**Pass condition.** Return the *same* face/component and dart invariant on the enlarged graph, ready for another insertion. Exercise the cycle base with its two distinct faces having the same point-set boundary, a length-one chord, and a path with internal vertices. The component containing the open ear selects the correct oriented walk. Once this general insertion checks, the remaining work has concrete interfaces and can proceed as a single assignment.

## 4. Retire the polygonal access experiment

**Checked.** The [retirement record](M9-Current.md#active-map-assembly) links the post-cleanup proofs.

Trace callers of the old edge-and-turn, indexed polygonal side and retained-square-turn builders. Remove the experiment-only chain, its exclusive definitions, registrations, build entries and tests. Retain the checked historical record, the theta dart-orientation regression, and shared geometry such as `plane-side-reversal` and `plane-side-endpoints` used by the transverse Jordan theorem. Fresh-build and replay the surviving M9.7 results and steps 1–3 after cleanup. The earlier rectangular JCT and continuous K₃,₃ proofs remain dependencies.

## 5. Build an Euler-planar map for every finite drawn graph

**Checked.** The [map milestone](M9-Current.md#active-map-assembly) includes
componentwise planarity and the independent checker verdicts.

The [map assembly contracts](M9-Map.md) state the exact intermediate witnesses.

Start each 2-connected block on at least three vertices with a drawn cycle and its two opposite face walks. Prove finite ear existence. A connected component outside the current vertex set has at least two distinct attachments, by 2-connectivity; a simple path through it gives the next ear. Once all vertices are in, add any remaining edges as single-edge ears. Strict edge growth terminates. Use step 3 at each insertion. `grid-two-connected-ear` gives a worked finite argument with stronger geometric premises; place the general finite graph argument in the graph library.

Split a connected graph at cut vertices. Splice a corner from each of the two maps at their shared vertex; one node and one face are merged, and the edge counts add. Handle a single bridge by its two-dart map. Assemble disconnected components separately. The reusable exit is a loopless plain primal map with Euler identity componentwise, a node-orbit representative for each nonisolated vertex, and paired darts witnessing every original edge with its correct endpoints. At cut vertices this existential map suffices, whatever the nesting of the original blocks. Test two cycles sharing a vertex, a bridge, an isolated vertex and the empty graph.

## 6. Transport the combinatorial coloring and bound the chromatic number

**Checked.** The [finitary milestones](M9-Current.md#active-map-assembly)
give the eligible dual, the vertex-color transfer and the chromatic bound.

Work from the [map conventions](../../definitions/four-color/Finitary.md) and [geometric challenge](../../definitions/four-color/README.md). Cone each primal face to a fresh center, using its boundary **occurrences** so that repeated vertices and bridges are allowed. For every old dart d use triangle sides (d,0..2) in cyclic order. Pair side 0 with (E(d),0), side 1 with (F(d),2) and side 2 with (inverseF(d),1). Recover N′ = E′ inverseF′. Identify all node orbits (one per old vertex orbit or face), face orbits (one per triangle) and components, and verify Euler's equation. Dualize with node permutation inverseF′ and face permutation inverseN′. Triangles give cubic nodes, and looplessness gives distinct dual faces at each edge. Prove the exact `mapEligible` predicate and pull its four face colors back through side 0 to the primal vertices.

Extend the coloring by zero on isolates. Prove that the function has precisely the original vertex domain, values in the ordinal 4, and unequal colors on each edge. Use `membership-minimum` and ordinal comparison with the witness 4 to prove the least ordinal palette is natural and at most 4. Check edgeless graphs including the empty one. Keep map and palette lemmas finitary.

## 7. Check the conditional theorem locally

**Checked.** Both C checkers accepted the exact implication from the ordinary
one-universe base. [Verification record](M9-Current.md#conditional-four-color-theorem)

Assemble steps 5–6 into the single implication from the closed `combinatorialFourColor` proposition to the public geometric challenge. Verify fresh, continuation and reuse from ordinary one-universe axioms. Replay with `check-solution` and the independent C checker. Record dependency preparation, target calls, certificate steps/bytes and peak slots. This checks every geometric and coloring bridge without paying for the catalog. See the [proof workflow](../ProofDevelopment.md).

## 8. Record and replay the unconditional theorem on the server

Local readiness checked on the conditional fixture. The full catalog replay
is pending. [Handoff record](M9-Current.md#topological-server-handoff)

Extend the [server runner](ServerRun.md) to audit the exact ordinary one-universe geometric base, challenge body and roles. Pin the proved step-7 implication. Replay the M8 computation in this same recording with all 633 configurations and seven degree roots, preserve the resulting closed combinatorial theorem through the final checkpoint, and apply the implication. The last fact is `true = challenge X Y`. The [M8 record](M8-Current.md) distinguishes checked bounded runs from the full clean server replay.

Test the geometric producer locally on bounded inputs with an explicit conditional endpoint, and test final application and resume on a small proved fixture. Reject an extra premise, mismatched base or missing tail. On the server, bind the challenge and input hashes to the journal, retain compressed chunks, and stream the proof through both C checkers. Publish the exact invocation, both verdicts, empty admission inventory, hashes, steps, bytes, elapsed time and peak memory. A server run is the last operation in this plan.
