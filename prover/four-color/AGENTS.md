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

Keep generic evaluation as an explicitly selected comparison/coverage tool.
Do not silently reintroduce it into a direct path. Unsupported operations must
fail clearly until an appropriate recipe exists. Cross-graph sharing must reuse
actual proved theorems, not names or unchecked host identities.

Computational structural closure is complete. Follow EndToEndPlan.md next:
close presentation coverage and the complete computational assembly before
proving difficult global mathematical interfaces. Preserve the native, efficient
structural consumers; do not restart their redesign without a measured need.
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
