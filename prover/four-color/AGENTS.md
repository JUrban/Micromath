# Four-color certificate design

Read the root AGENTS.md and Current.md. The current experimental authorization
allows fixed, input-independent mathematical schemas; it does not authorize
per-configuration, per-coloring, per-search-node or per-branch admissions.
Ordinary axioms, kernel and implementations remain protected.

The purpose of implementing computation BEFORE proving its mathematical
interfaces is to find an efficient certificate, not to reproduce a program
through expensive definitional evaluation. Design the global lemmas around the
consumer and the kernel's native theorem shapes. See DirectCertificates.md
and NativeConsumers.md.

Before extending a certificate generator:

1. State the exact semantic conclusion, the witnesses, and the generic lemmas.
   Distinguish a real proof of completeness from a host-side enumeration/check.
2. Count the intended lemma applications and table-access proofs. Include
   witness validation, packing, Boolean combination and final assembly.
3. Prefer native application facts `value = f(a,b)`, prepared row/block recipes,
   sparse incidence witnesses and shared lookup facts. Do not rebuild a term
   and normalize it merely to recover the same fact.
4. Make all preparation visible. Compile fixed recipes once before processing
   instances; derive their elementary adapters once. No hidden runtime unfolding
   or silent fallback in a backend being measured as direct.
5. Measure generated calls AND exported steps/bytes on the same inputs. Preserve
   the exact consumer statement and run both checkers plus corrupted witnesses.
   One kernel operation per unnecessary scan item is still unnecessary work.
6. Resolve an unexpectedly large cost before multiplying it over the catalog.
   Legacy interpreter measurements are baselines, not intrinsic proof costs.

Semantic composition is the default, including while replacing admissions.
An efficient native equation can itself state a semantic decomposition; its
symbol need not denote a program trace. A separate evaluator and inductive
soundness layer require demonstrated kernel-step savings over that direct
interface. "One global proof" or "no second concrete traversal" is not a
justification by itself. M2's seed interface and M3's partner accumulator both
exposed this issue; check the remaining interfaces before repeating it.

The purpose is also to simplify mathematical proof development: prove the
individual semantic inference rules, and let the C generator compose their
kernel-checked applications. Do not first wrap those rules in a recursive
program and then unwrap them with an induction proving that program correct.
An induction genuinely needed for the mathematical rule is a different matter.

Keep generic evaluation as an explicitly selected comparison/coverage tool.
Do not silently reintroduce it into a direct path. Unsupported operations must
fail clearly until an appropriate recipe exists. Cross-graph sharing must reuse
actual proved theorems, not names or unchecked host identities.

The active work is replacing fixed mathematical admissions. Follow Current.md,
M7-Current.md and MathematicalStages.md. M1–M7 are complete; the next handoff is
[M8-Sol.md](M8-Sol.md), with the local server-readiness gate in
[m8-plan.json](m8-plan.json). Do not run the full catalog locally.
The M5/M6 handoffs remain references for their existing interfaces.
EndToEndPlan.md describes the computational pipeline, not the next mathematical
task. Preserve the native, efficient structural consumers; do not restart their
redesign without a measured need. M8 introduces no new admissions,
including fixed ones. Proposed theorem names
in a plan are not existing getters or evidence that an obligation is proved.
Milestone verification uses check-solution and the alternative C checker built
from implementations/check.c, not the educational Python checker. The ordinary
proof-dev runner invokes only check-solution; claim both checkers only when the
additional C check actually ran.
Preserve the 5 GB workspace limit and remove large experimental artifacts after
independent checks.

Current efficiency target: all non-coloring computational certificates together
should cost at most one tenth of coloring, including shared preparation once.
This is a target, not an established achievable bound. If it cannot be met,
identify and measure the necessary mathematical checks/case splits; existing
implementation overhead is not evidence of necessity.
See SemanticBounds.md for the replacement of search-program validation by direct
semantic bounds. Do not run expensive jobs: establish costs on small bounded
examples first. Host-time savings alone do not meet the kernel-step budget.
