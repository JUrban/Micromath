# Ordinary four-color server replay

## M9.8 Topological four-color theorem

### Fresh clone through checked proof

Use Linux with Git, curl, Python 3.10 or newer and matching development headers
(`python3-dev`, providing `python3-config`), GCC/G++, GNU Make, GMP development
headers, GNU `timeout`, and `zstd`. Run the following from the server.

**1. Clone and download the pinned inputs**

```sh
git clone --branch four-color --single-branch https://git.olsak.net/mirek/Micromath.git um-four-color
cd um-four-color
python3 prover/four-color/data/fetch-server-dependencies.py
```

The downloader fetches CaDiCaL 3.0.1 at its pinned Git revision and checks
each Rocq reference file against the committed SHA-256 manifest.
[CaDiCaL release](https://github.com/arminbiere/cadical/releases/tag/rel-3.0.1)
[Reference pins](data/reference.sha256)

**2. Build the tools**

```sh
make -j4 four-color-topological-replay-tools
```

This builds CaDiCaL, the challenge builder, the proof generator, and both
C checkers.

**3. Generate and print the challenge**

```sh
work=build/four-color
mkdir -p "$work/result"
./build-axioms --universes 1 "$work/one-universe.umd"
./definitions/four-color/build-challenge four-color \
  "$work/one-universe.umd" "$work/result/challenge.umd"
./print-dump --math "$work/result/challenge.umd"
```

**4. Prepare the computational witnesses**

```sh
python3 prover/four-color/experiment/server-run.py prepare \
  --jobs 4 --memory-mib 16384 --workspace-mib 262144 \
  --output "$work/prepared"
```

This generates the seven degree archives and the native witnesses for all
633 configurations from the downloaded sources. Both phases use up to
`--jobs` worker processes. Each worker has its own `--memory-mib` limit.
It records input hashes in
`prepared/run-inventory.json` and `prepared/prepared-inputs.json`. The
configuration cache defaults to `build/four-color/server-input-cache`.
Compiled preparation handles map construction, structural witnesses, interval
classification, quiz matching/navigation and archive encoding. Python retains
orchestration and search decisions. Set `UM4CT_PYTHON_HOST_PREPARE=1` to
compare map, interval and encoding loops with Python, or
`UM4CT_PYTHON_MATCH_SEARCH=1` for Python quiz matching. Both libraries are
included in the run inventory. Options and witness headers use `UM`. Regenerate prepared
inputs made with earlier headers before using this build.
On the same complete degree-6 proposal, moving the remaining host loops into
C++ reduced preparation from 5.01 to 2.14 seconds (2.3× faster). Peak RSS was
109 and 114 MiB respectively. Witness bytes and search statistics matched
exactly. This measures degree-6 preparation only.
If preparation stops, rerun with a fresh `--output` directory. Verified
archives and cache entries from the same build are reused automatically.

**5. Generate and extract the proof**

```sh
python3 prover/four-color/experiment/server-run.py prove --target topological \
  --challenge "$work/result/challenge.umd" --reuse-inputs "$work/prepared" \
  --jobs 4 --checkpoints --memory-mib 32768 --workspace-mib 262144 \
  --output "$work/run"

python3 prover/four-color/experiment/extract-proof.py "$work/run/checkpoints" \
  --output "$work/result/four-color.ump"
```

The runner audits the challenge and inputs before generation, then streams
the certificate through both C checkers. Size `--memory-mib` per process and
`--workspace-mib` for the whole checkout. Extraction writes the uncompressed
proof alongside the compressed journal, so allow disk space for both.

**6. Check the standalone proof**

```sh
./check-solution "$work/result/challenge.umd" "$work/result/four-color.ump"
(cd "$work/result" && ../independent-check < four-color.ump)
```

Both checkers should report `challenge proven`.

### Reuse existing inputs or resume

If you already have prepared inputs using the current `UM` headers, use
those in place of step 4. Regenerate older input sets in a fresh checkout.
The run needs the seven degree archives, the prepared cache, and the old
run's `prepared-inputs.json` and `run-inventory.json`. Start a fresh
topological journal using `--reuse-inputs`.

```sh
make -j4 four-color-topological-replay-tools
./build-axioms --universes 1 build/four-color/one-universe.umd
definitions/four-color/build-challenge four-color \
  build/four-color/one-universe.umd build/four-color/topological.umd
definitions/four-color/build-challenge --audit-topological build/four-color/topological.umd

python3 prover/four-color/experiment/server-run.py prove --target topological \
  --challenge build/four-color/topological.umd \
  --reuse-inputs /path/to/old-m8-run --input-cache /path/to/prepared-cache \
  --checkpoints --memory-mib 32768 --workspace-mib 262144 \
  --output build/four-color/m9-server --check-inputs
```

Use the same command without `--check-inputs` for the production run. Preflight
audits the exact definitions and axiom inventory and inspects all 633 cached
configurations and the seven archives. The production exporter records the
Step 7 bridge before retaining its first checkpoint. After the seven degree
roots, stage 10 retains the proved combinatorial proposition. The exporter
applies the bridge after that boundary and emits the public challenge as its
last fact. Both C checkers consume the same stream from the original base.

Resume only from a topological checkpoint with the same producer and proof
windows. Keep the existing topological challenge, replace `--reuse-inputs`
with `--resume-run build/four-color/m9-server`, and choose a new output
directory. Both C checkers replay the saved prefix before the suffix.

Keep `run-inventory.json`, `inputs.json`, `summary.json`, `fixed.assumptions`,
both checker logs and the completed checkpoint journal. The summary records
the challenge and proof hashes, generated and exported steps, streamed and
compressed bytes, elapsed time and peak child RSS. `fixed.assumptions` and the
consumer admission inventories must be empty. Use `extract-proof.py` on the
topological checkpoint directory if a standalone certificate is needed.

Use `--jobs N` to load and verify presentation archives and prepare or copy
configuration inputs concurrently. The final certificate uses a single
recording, with stable configuration order and shared native proofs. The
`bounds` mode runs independent degree proofs concurrently with `--jobs N`.
Each active proof and checker has its own `--memory-mib` limit, so choose the
worker count and workspace budget for the machine. The default is one worker.

## M8 Finitary combinatorial four-color theorem

The M8 target is `all M. mapEligible(M) => mapColorable(M)` for finite
combinatorial maps. See [the implementation status](M8-Current.md) and
[release gates](M8-Sol.md). The unconditional theorem requires a full server
replay through both C checkers.

## Finitary server command

From the server checkout, copy the pinned reference directory and the seven
degree archives. Keep the existing prepared-input cache and the previous run's
`prepared-inputs.json` and `run-inventory.json`. Both manifest and cache paths
may point to the old checkout. Build the tools and the clean challenge locally
on the server.

The older experiment's input cache can be reused with its original manifests.
M8 pins eleven more Coq reference files used for the M4.1 and M5 proof audits.
Copy the added files into the server reference directory too. An older inventory
can omit those additions. Every reference hash it recorded still has to match,
and preflight checks the complete current set of reference files on disk.

```sh
make -j4 four-color-replay-tools build-axioms print-dump
./build-axioms --fragment finitary build/four-color/finitary.umd
definitions/build-four-color-finitary-challenge four-color-combinatorial \
  build/four-color/finitary.umd build/four-color/combinatorial.umd
definitions/build-four-color-finitary-challenge --audit-combinatorial \
  build/four-color/combinatorial.umd
./print-dump --math build/four-color/combinatorial.umd
```

In the next command, set the cache and input-run paths to the copied inputs.
Run with `--check-inputs` first. The dry pass audits the challenge and hashes
the pinned reference, all 633 cache entries and all seven proposal archives.
It checks structural and coloring input headers before any proof generation.
Remove `--check-inputs` to launch the production recording.

```sh
python3 prover/four-color/experiment/server-run.py prove --target combinatorial \
  --challenge build/four-color/combinatorial.umd \
  --reuse-inputs /path/to/old-run --input-cache /path/to/server-input-cache \
  --checkpoints --memory-mib 32768 --workspace-mib 65536 \
  --output build/four-color/m8-server --check-inputs
```

`--workspace-mib` caps allocated space under the checkout, including prior runs.
Check usage with `du -sh .` and filesystem availability with `df -h .`. The seven
archives take about 1.09 GiB to unpack. Leave additional space for the new journal
and two producer states. Large artifacts from earlier runs can be moved outside
the checkout while retaining the two input manifests and the prepared cache.
Use a larger workspace limit only when the filesystem has room for the run.

The recording starts from the supplied challenge bytes. All mathematical
preparation and computational proofs are emitted from that base. The
checkpoint boundaries are shared mathematics (stage 0), all exclusions (1),
reflection (2), outside bound (3), and degrees 5 through 11 (4 through 10).
Checkpoints contain compressed frames with ordered offsets, hashes and
uncompressed lengths, plus the bound generation state. Keep the producer
binary, profile, proof window and cache identity when resuming. After a rebuild,
start a new journal with `--reuse-inputs`.

```sh
python3 prover/four-color/experiment/server-run.py prove --target combinatorial \
  --challenge build/four-color/combinatorial.umd \
  --resume-run build/four-color/m8-server --input-cache /path/to/server-input-cache \
  --memory-mib 32768 --workspace-mib 65536 --output build/four-color/m8-resumed
```

### Resume after the stage-2 provider failure

If the run committed stage 2 and then hit a `fol_equal` binder mismatch while
preparing the uniform charge cap, build in a clean checkout of the M8 provider
fix at `061e943`. The server-setup Python and documentation updates can be
applied there. The stage-2 audit checks the native source inventory, including
the Makefile, so keep subsequent mathematical changes in their own checkout.
Use the failed run's manifests, cache and journal from that run.

```sh
old_run=/path/to/old-checkout/build/four-color/m8-server-try2
cache=/path/to/old-checkout/build/four-color/server-input-cache
checkpoints="$old_run/checkpoints"

read -r window_steps window_facts < <(python3 - "$checkpoints/latest.json" <<'PY'
import json
from pathlib import Path
import sys

state = json.loads(Path(sys.argv[1]).read_text())
assert state['version'] == 2 and state['stage'] == 2
print(state['identity']['window'], state['identity']['facts'])
PY
)
resume=(prove --target combinatorial
  --challenge build/four-color/combinatorial.umd
  --resume-run "$old_run" --resume-stage2-provider-fix
  --checkpoint-dir "$checkpoints" --input-cache "$cache"
  --proof-window-steps "$window_steps" --proof-window-facts "$window_facts"
  --memory-mib 32768 --workspace-mib 262144
  --output build/four-color/m8-server-try3)
python3 prover/four-color/experiment/server-run.py "${resume[@]}" --check-inputs
```

Run the same command without `--check-inputs` after preflight passes. The dry
pass checks the challenge, prefix hash, producer migration, proof windows, cache
and archives. Both C checkers replay the saved bytes before the new suffix. If the
native source audit rejects the old inventory, use a checkout matching that
inventory plus the audited fix, or start a fresh M8 journal with `--reuse-inputs`.
Once a later stage is committed, resume normally with the rebuilt producer.

### Check a completed replay

Use the report directory of the successful run and its
`checkpoint-location.json` to recover the certificate. Allow disk space
for an additional copy of the uncompressed stream if extracting it.
Both C checkers must report `challenge proven` on the same challenge.

```sh
python3 prover/four-color/experiment/extract-proof.py build/four-color/m8-server/checkpoints \
  --output build/four-color/combinatorial.ump
./check-solution build/four-color/combinatorial.umd build/four-color/combinatorial.ump
verify_dir=$(mktemp -d)
ln -s "$PWD/build/four-color/combinatorial.umd" "$verify_dir/challenge.umd"
proof="$PWD/build/four-color/combinatorial.ump"
checker="$PWD/build/four-color/independent-check"
(cd "$verify_dir" && "$checker" < "$proof")
```

The report records generated calls, exported steps, uncompressed stream bytes,
compressed proof bytes, peak memory and theorem slots. Use the actual result
to size future runs. The following sections preserve the experimental drawing
profile's history and relocation details.

---

# Historical geometric experiment

The generator covers the reference's computational command families. A host
preflight has traversed **all 34,060 local bounds / 541,270 local DAG nodes** in
all seven saved degree presentations. It checked hint arithmetic, indices,
split child boxes, and the signed compiler's allowance preconditions. All
passed; the largest scalar allowance is 10, below its 4096 implementation
limit. None needs the unsupported empty-target/branch-only source-credit case.
This preflight is **not kernel evidence** for those instances.

Kernel tests cover the individual constructors, scopes, negative cases and
integrated small consumers. The remaining gate is the actual full server
replay, including all required coloring exclusions and roots 7–9. No completed
4CT proof is claimed before that run succeeds. Difficult, fixed mathematical
interfaces remain explicit assumptions; no concrete result is admitted.

## Transfer and build

### Updating through Git or using a fresh clone

Source code comes from the `four-color` branch. The generated/reference inputs
are deliberately **not in Git**. A fresh clone needs the following from the old
checkout, preserving their locations relative to the new repository root:

| Data | What to keep/copy | Purpose |
| --- | --- | --- |
| `build/four-color/reference/` | Files listed in `prover/four-color/data/reference.sha256` (copying the directory is easiest) | Pinned reference catalog and presentations |
| `build/four-color/degree5-archive/` … `degree11-archive/` | `plan.json` and `presentation.gz` in each directory | Saved untrusted unavoidability proposals |
| `build/four-color/server-input-cache/` | Entire cache, including hash-named directories and `entry.json` files | Avoid repeating coloring search and SAT solving |
| The old run selected by `--reuse-inputs` | **`prepared-inputs.json` and `run-inventory.json`** | Select and verify the exact old cache entries |
| Checkpoint directory, only for `--resume-run` | Entire directory, including proof chunks, states, `latest.json` and `prefix.umd` | Continue proof generation, then replay its full prefix in both checkers |

The cache need not be copied if the old checkout is still accessible: pass
`--input-cache /path/to/old/build/four-color/server-input-cache`. Likewise,
`--reuse-inputs` can point directly to the old run. Neither option searches for
inputs automatically in other checkouts. The two small run manifests alone do
**not** contain the cached witnesses or LRAT files. Cache identity/content
checks survive a directory move; source fixes are allowed with explicit reuse.

For example, run this **from the new checkout**, replacing the old path and run
name as appropriate:

```sh
old_repo=/path/to/old/micromath
mkdir -p build/four-color
rsync -a "$old_repo/build/four-color/reference" build/four-color/
for degree in 5 6 7 8 9 10 11; do
  rsync -a "$old_repo/build/four-color/degree${degree}-archive" build/four-color/
done
```

Also retain the CaDiCaL checkout under `sat/cadical/` (it is not in Git). Copy
its sources if needed, and rebuild it and the Micromath tools in the new clone:

```sh
mkdir -p sat/cadical
rsync -a --exclude=.git --exclude=build "$old_repo/sat/cadical/" sat/cadical/
(cd sat/cadical && ./configure && make -j4)
make -j4 four-color-replay-tools
```

Check the layout **without starting search or proof generation**:

```sh
python3 prover/four-color/experiment/server-run.py prove --target geometric \
  --reuse-inputs "$old_repo/build/four-color/server-witness-fixed" \
  --input-cache "$old_repo/build/four-color/server-input-cache" \
  --checkpoints --workspace-mib 65536 \
  --output build/four-color/server-checkpointed --check-inputs
```

Then run the same command **without `--check-inputs`**. Preflight checks
presence and cache sizes, without creating the output directory. Reference,
archive and cache content hashes are still checked during replay. It is not a
proof check. Preparation tools including CaDiCaL are currently required even
with reused inputs because the provenance inventory records their binaries.

Do not copy `diagram-batch-*`, `full-replay-*`, `cost-survey-*`, object files or
old binaries. These are scratch/build products, not reusable inputs. Old
`.ump` files are not needed for `--reuse-inputs`. Keep old logs for diagnosis,
but they are not required inputs. If moving the entire project off the old
filesystem, copy the cache and two run manifests too, then use their new paths.
The workspace watchdog covers the new repository tree; allow separately for
cache/checkpoint directories kept outside it.

To resume a moved checkpoint, add an explicit location:

```sh
python3 prover/four-color/experiment/server-run.py prove --target geometric \
  --resume-run /copied/old-run \
  --checkpoint-dir /copied/checkpoints \
  --input-cache /copied/server-input-cache \
  --workspace-mib 65536 --output build/four-color/server-resumed --check-inputs
```

Remove `--check-inputs` to launch. Without the override, the runner first looks
for `old-run/checkpoints/latest.json`, then uses `checkpoint-location.json`.
The latter may still contain the old absolute directory name. An old run
without a committed checkpoint supports input reuse only.

Failures now print one short error at the failing layer. A native child failure
includes its log path and a bounded tail. Python details go to
`error-details.txt` when a run directory already exists; `UM4CT_DEBUG=1` restores
full tracebacks. Parent wrappers do not repeat giant subprocess argument lists.
Use a fresh output directory for each actual attempt; a successful preflight
does not create it.

### Alternative: portable bundle

The portable bundle includes the **current working-tree sources** (including
uncommitted changes), CaDiCaL source, pinned reference files, and all seven saved
presentation proposals. It contains no proof files, compiled binaries, Git
repositories or credentials. Create it locally:

```sh
python3 prover/four-color/experiment/server-bundle.py \
  --output build/four-color/server-bundle.tar.gz
```

Copy that file to the server. In a new directory:

```sh
tar -xzf server-bundle.tar.gz
cd micromath
python3 prover/four-color/experiment/server-bundle.py --verify server-manifest.json
(cd sat/cadical && ./configure && make -j4)
make -j4 four-color-replay-tools build/four-color/presentation-certificate \
  build/four-color/archive-audit
make check-proof-window check-four-color-window check-four-color-archive-audit
```

Linux, Python 3, GCC/G++, Make and gzip are required; checkpointing also needs
the `zstd` command. The two checkers are the main
kernel checker and `implementations/check.c`, compiled independently. Neither
has been changed for this run.

## Inventory and optional isolated bound replay

```sh
python3 prover/four-color/experiment/server-run.py inventory \
  --output build/four-color/server-inventory
python3 prover/four-color/experiment/archive-coverage.py \
  --output build/four-color/server-archive-audit
```

Inventory verifies gzip content, degree/header, byte count and SHA-256 for all
seven archives without writing their expanded contents. The actual expanded
set is **1,165,366,198 bytes**; the full driver's old 512 MiB default was too
small and is now 2048 MiB. These commands make no kernel-proof claim.

To exercise every unavoidability instance before the coloring work:

```sh
python3 prover/four-color/experiment/server-run.py bounds \
  --output build/four-color/server-bounds
```

This checks the seven complete presentations one at a time through both kernels.
Configuration exclusions remain explicit hypotheses. It is optional because
the final run proves these presentations again while discharging those
hypotheses with actual coloring certificates. A failure records the degree
and subprocess diagnostics; it never silently substitutes the legacy backend.

## Full run

For a single pass:

```sh
python3 prover/four-color/experiment/server-run.py prove --target geometric \
  --output build/four-color/server-full
```

Or prepare and inspect the challenge and fixed assumption inventory first:

```sh
python3 prover/four-color/experiment/server-run.py prefix --target geometric \
  --output build/four-color/server-prefix
python3 prover/four-color/experiment/server-run.py prove --target geometric \
  --load-prefix build/four-color/server-prefix/challenge.umd \
  --output build/four-color/server-full
```

The second route reuses hash-checked **untrusted inputs**, not previous proofs,
from `build/four-color/server-input-cache`. It avoids repeating Kempe witness
search and SAT solving. Kernel proofs are regenerated; exact prefix comparison
precedes replay. The cache key pins source/binary/reference provenance. A
corrupt entry fails explicitly rather than being silently regenerated.
After a source/binary change a different cache key is used; old cache versions
remain available for explicit reuse. To skip search and SAT solving after a
fix, keep both the old run directory and `server-input-cache`, and use:

```sh
python3 prover/four-color/experiment/server-run.py prove --target geometric \
  --reuse-inputs build/four-color/server-full-3 \
  --output build/four-color/server-full-4
```

Keep the previous resource options (or choose appropriate new ones). This mode
requires every requested configuration in the old `prepared-inputs.json`, pins
the reference hashes, and verifies the original cached input sizes/hashes. A
missing or corrupt entry fails; it never silently starts expensive preparation.
The old producer identity is recorded even across chained retries. These are
untrusted computation inputs, not imported axioms or previously proved results.
Definitions and kernel proofs are still regenerated and independently checked.
Changing the underlying input format may require a deliberate migration instead.

Ordinary temporary proofs/inputs are removed automatically. `--reuse-inputs`
alone reuses preparation, not a proof. A run without `--checkpoints` must
restart its kernel recording after failure.
In particular, `build/four-color/diagram-batch-*` is scratch space and disappears
on failure too. Logs and resource reports stay in the requested output directory;
the reusable inputs stay in `server-input-cache`. Files appearing in scratch
space are not evidence that proof export has begun: check
`stream-progress.json`'s `certificate_bytes_read` instead.

The first full-server attempts exhausted the 16 GiB address-space cap while
preparing all graphs together, before emitting any proof bytes. The corrected
closed-consumer pipeline materializes one coloring input at a time. It retains
the first graph and the fixed interface vocabulary in the prefix, then records
later graph definitions as ordinary kernel steps. Completed private compilers,
temporary theorem slots and unreachable definitions are retired between graphs.
Shared scan/flip/cover lemmas and proved source exclusions remain available.
Small schema-only scaffolds for later graphs remain in memory to keep theorem
shapes independent of arity laws derived during the proof. They contain neither
boundary tables nor coloring clauses.

For the final four-color consumer, uniform-bound and degree input terms are
also deferred until their proofs. Their expected endpoints are independently
defined in the prefix, and must match the parsed inputs. A cheap degree/header
check still rejects a swapped degree before export; the full check occurs in
the recorded proof. No new assumptions may be introduced after the prefix.

The scan cache now stores only visited scan expressions and grows with new
states; it no longer allocates seven arrays indexed by every kernel symbol.
The flip-law cache grows with the shared program arena. This preserves reusable
library proofs without preparing every concrete graph first.

This does not promise constant total memory: shared mathematical facts, the
current graph, and the current degree proof still require storage. Full-catalog
peak memory is not yet measured through completion. The next server run reached
all 633 coloring exclusions at about 6 GiB exporter RSS, with each checker near
1 GiB, before the runtime-witness failure described below.
`UM4CT_EAGER_BATCH=1` retains the old schedule
for matched small comparisons, not as the recommended server path.

After updating sources and rebuilding, reuse the existing inputs, for example:

```sh
make build/four-color/flip-certificate
python3 prover/four-color/experiment/server-run.py prove --target geometric \
  --reuse-inputs build/four-color/server-full-3 \
  --output build/four-color/server-full-5 \
  --memory-mib 32768
```

The 32 GiB cap is optional headroom on the larger server, **per child process**;
it is not the memory fix. Keep the proof window enabled (the server default),
and use a fresh output directory. Old large prefixes cannot be loaded into the
new schedule; reuse the untrusted input cache instead. Proof bytes are piped to
both checkers, not accumulated as a certificate file. Logs show each streamed
graph's preparation/retirement and the surviving slot count. Resource reports
must end in success before any full-proof claim.

### Repair for `semantic-map-root: direct index natural`

The run which emitted 49,898,493,008 bytes failed in the final degree processing,
after the coloring exclusions. A bounded live reproduction located a cached
orbit-count witness whose definition had been collected. The corrected owner
supplies roots for its cached source and orbit witnesses whenever the direct
evaluator collects temporary definitions. The correction does not add kernel
steps, disable collection, or keep all temporary theorems.

Copy `build/four-color/witness-retention-update.tar.gz` to the server and extract
it at the repository root. This is an incremental source update for the server
that already received `sequential-preparation-update.tar.gz`:

```sh
tar -xzf witness-retention-update.tar.gz
make -j2 build/four-color/flip-certificate \
  build/four-color/guarded-bound-certificate
python3 tests/test-four-color-witness-retention.py
python3 prover/four-color/experiment/server-run.py prove --target geometric \
  --reuse-inputs build/four-color/server-full-3 \
  --output build/four-color/server-witness-fixed \
  --memory-mib 32768
```

Choose an unused output directory. The regression passes both checkers and
fails when the new root callback is disabled. It is not a full-catalog result.
The previous 49.9 GB is a partial, unverified stream, already above the earlier
coloring-only forecast; final bytes and peak memory remain to be measured.

When the exporter fails, the streaming runner kills the waiting checker
processes. Thus their simultaneous `exit: -9` does not itself indicate OOM or
a rejected proof. New resource reports record `terminated_by_runner` for this
case. Failure messages now include degree/hubcap/bound coordinates, and stage
completion messages flush immediately even when stdout is redirected.

Defaults, adjustable on `server-run.py`:

- `--memory-mib 16384`: address-space cap **per process**. The producer and both
  checkers run concurrently, so this is not a 16 GiB total-machine guarantee.
- `--workspace-mib 32768`: watchdog for the repository, cached inputs and
  temporary files. It is not the predicted certificate size.
- `--seconds 86400`: deadline per preparation/replay subprocess, not a global
  deadline for the entire multi-stage run.
- `--proof-window-steps 262144`: about 24 MiB for bounded export history on
  64-bit platforms. `0` selects the unpruned streaming control.
- `--proof-window-facts 262144`: bounded exact-fact sharing between windows.
  Use `0` to disable it; keep this setting unchanged when resuming.

Temporary-theorem collection is enabled. The optimized signed profile now
preserves workspace, collection and diagnostic controls instead of clearing
them. An inherited `UM4CT_KERNEL_CALL_BUDGET` still limits proof generation;
unset a local 6M development limit before a full run.

Proof bytes are streamed to **both checkers**. Without `--checkpoints` they
are not stored on disk. Reports
include actual step/byte counts, the stream hash, peak process memory and CPU
time. `stream-progress.json` shows a long run's current stage and bytes read;
partial bytes or a prefix dump do not count as success. Read the final
`summary.json`, both checker logs and `final.assumptions`. The final scope must
name the original four-color challenge and `remaining_degrees` must be empty.

## Resuming proof generation

### Extracting the completed proof

A successful checkpointed run retains the complete proof in compressed journal
chunks. To assemble one uncompressed `.ump` file:

```sh
python3 prover/four-color/experiment/extract-proof.py \
  build/four-color/server-checkpointed/checkpoints \
  --output build/four-color/four-color.ump
```

Use the checkpoint directory recorded in the successful run's
`checkpoint-location.json`; a resumed run normally keeps using the original
journal. The tool reads **`complete.json`**, including the final assembly after
the last resumable checkpoint. It follows manifest order, not filename order,
checks compressed SHA-256 hashes and decompressed chunk lengths, and prints
the final raw certificate's SHA-256 (comparable to `certificate_sha256` in
`stream-resources.json`). It uses bounded memory and needs additional disk
space equal to the manifest's uncompressed `bytes` count.

An existing output is never overwritten. The tool writes a temporary file next
to the requested output, publishes it only after success, and removes it on
ordinary errors or interruption. A forced kill or power failure may leave a
hidden `.NAME.*.part` file to remove. Extraction refuses an active producer's
journal lock. It does not modify or delete the checkpoints.

Extraction verifies storage integrity, not the mathematical proof. Check the
result against the successful run's challenge as usual:

```sh
./check-solution build/four-color/server-fold-fixed/challenge.umd \
  build/four-color/four-color.ump
```

Regression: `make check-four-color-extract-proof` uses only tiny synthetic
chunks and tests ordering, final-tail inclusion, corruption and partial cleanup.

### Degree-7 prefix-fold stack failure

The server trace through `DirectGround::Impl::run`, `program`, `use_law` and
the fold branch of `atom` exposed recursion proportional to the prefix length.
The evaluator now schedules uncached accumulator prefixes bottom-up, applying
the same zero/step laws and retaining the same native theorem endpoints. This
does not raise the stack limit or change assumptions. The separate short-circuit
bit-comparison scan keeps its lazy evaluation.

`make check-four-color-fold-stack` checks true/false Boolean and counting folds
in raw export, so even benchmark facts unused by the final challenge are checked
by both kernels. At length 128 the old/new runs both use 5,640 benchmark calls,
2,928,285 total raw steps and 36,338,782 bytes. At length 4,096 the recursive
control exceeds depth 512; the iterative path passes that limit on an 8 MiB
stack (3,102,877 total raw steps). These are bounded regressions, not a completed
degree-7/server proof. `UM4CT_RECURSIVE_FOLDS=1` exists only as a regression
control; leave it unset on the server. `UM4CT_NATIVE_DEPTH_LIMIT` is now retained
by the signed diagnostic profile.

After updating and rebuilding `build/four-color/flip-certificate`, use
`--resume-run build/four-color/server-checkpointed` with a fresh output directory.
The committed stage-5 checkpoint skips generation through degree 6. Both
checkers still replay the saved proof prefix. Keep the same proof-window/fact
settings and specify `--input-cache` if using a cache outside this checkout.
The bounded checkpoint regression also passes with `--recursive-prefix`: it
creates a checkpoint using the old fold schedule and resumes with the new one,
then checks the full stream in both kernels (fact caches 0/4096/262144).

Enable durable checkpoints on a new server run:

```sh
python3 prover/four-color/experiment/server-run.py prove --target geometric \
  --reuse-inputs build/four-color/server-witness-fixed \
  --checkpoints --workspace-mib 65536 \
  --output build/four-color/server-checkpointed
```

After a failure, rebuild the producer if fixing a bug, then use a fresh report
directory and resume the last committed boundary:

```sh
python3 prover/four-color/experiment/server-run.py prove --target geometric \
  --resume-run build/four-color/server-checkpointed \
  --workspace-mib 65536 \
  --output build/four-color/server-resumed
```

The first checkpoint is **after all coloring proofs**, then reflection, uniform
cap, and each degree 5 through 11. There are no per-graph checkpoints yet. A
failure during coloring still requires regenerating that phase. Stage numbers
are 1 (coloring), 2 (reflection), 3 (cap), and 4–10 (degrees 5–11).

This mode stores compressed proof bytes in independent 64 MiB raw frames and
retains the latest two compressed producer states. `latest.json` is published
only after the matching proof prefix and state files are hashed and synced.
Retain the checkpoint directory, the run reports and the input cache. The
checkpoint directory is locked against concurrent runs. A failed tail is
discarded; committed frames remain necessary. Disk usage is therefore larger
than pure streaming: allow room for the compressed journal plus two states,
inputs and scratch. The workspace limit is a limit, not a size prediction.

Resume reconstructs and compares the original challenge, validates input and
state hashes, restores theorem ownership and the exporter's slot mapping, and
continues generation. Named library lemmas survive; temporary proof caches are
recreated. **Both unchanged checkers replay every saved byte from the original
challenge**, followed by the new tail. The state dump is not an assumption or
proof evidence. Checkpoints use a private native-machine format; incompatible
formats, settings or changed challenge prefixes are rejected. Compatible source
fixes need not invalidate the checkpoint. Replaying the saved prefix still costs
checker time, but does not regenerate its proof.

Old runs which discarded the proof stream cannot retroactively resume proof
generation. Use their prepared inputs once to start a checkpointed run.
`checkpoint-location.json` lets subsequent resumed report directories point to
the same journal.

The producer now prints a best-effort backtrace on a fatal signal, using an
alternate stack. Preserve `batch.log`, the run inventory and the matching
`build/four-color/flip-certificate` binary. Resolve reported `(+0xOFFSET)`
frames with `addr2line -Cfipe build/four-color/flip-certificate 0xOFFSET ...`.
No large core dump is required. Backtraces are diagnostics, not proof evidence;
the handler cannot guarantee useful output after arbitrary memory corruption.

Bounded regressions:

```sh
make check-four-color-checkpoint check-proof-window
python3 tests/test-four-color-final-live.py \
  --checkpoints --signed-bounds --seconds 60 --memory-mib 2048
```

The first test interrupts after coloring and resumes with fact caches of 0,
4096 and 262144 entries. The second integration interrupts after the cap and
degree 5. Both replay the complete resulting proof in both checkers; this
small integration keeps missing degrees as explicit challenge hypotheses.

The roughly 30 GB figure is a coloring forecast, **not a measured full-proof
size**. No new total is extrapolated from the small window-pruning experiment.

## Bounded-memory pruning

`server-run.py` now defaults to `--proof-window-facts 262144`. It requires a
nonzero proof window; pass `--proof-window-facts 0` for the original slicing-only
path. Other drivers still use `MICROMATH_PROOF_WINDOW_FACTS`. Run provenance
records this setting. Keep it unchanged when resuming a checkpoint. Do not
interrupt an already running proof to enable it.

This experimental option reduces exported steps 15–18% on three checked sample
batches. It adds about 50–56 MiB producer memory on those samples and makes
generation slower. The dictionary is bounded, but source/output slot maps add
memory proportional to slot high-water marks; these can occupy hundreds of MiB
on a full server run. Both checkers are unchanged. Unlike slicing alone, this
option remaps theorem slots and reuses emitted exact facts across windows,
while preserving symbol IDs. See [the measurements](RemainingCosts.md).

`MICROMATH_PROOF_WINDOW_STEPS=N` enables window slicing in the raw recorder;
the command-line switch above sets it. This keeps the existing `.ump` format
and kernel/checker unchanged:

1. Record at most N operations, with dependency edges to the exact source
   versions captured before destination overwrites.
2. At a boundary, retain **every current destination-slot value**: any may be
   read by a later proof, including a cache lookup. Walk their dependencies
   backwards and discard unused overwritten intermediates.
3. Keep every symbol ID. An unused defining equation becomes an opaque
   allocation; if a current/future theorem needs the equation, its dependency
   keeps the definition instead. No symbol or theorem-slot renumbering occurs.
4. Emit the surviving operations in their original order and forget the window.
   The final window needs only the actual final theorem.

Memory is O(N), rather than O(total proof steps). A 262,144-step window on the
matched cf001/cf004 coloring+reflection test reduced **2,547,288 → 2,446,288
steps**, **33,028,462 → 31,717,451 bytes**. Producer RSS grew from about 79 to
102 MiB; generation was about 0.78 versus 0.85 CPU seconds in that run. Both
checkers passed with the same challenge and generated-call count. Windows of
4096 and 65,536 steps also passed. These are modest, measured savings, not a
prediction for the full graph catalog.

This bounds **export history only**. Live kernel theorems, definitions, prover
caches and prepared graph inputs still require memory. It also cannot discard
all long-lived facts that ultimately turn out unused. A stronger next design
would flush at explicit graph/hubcap/RUP boundaries with an exact survivor
contract, retaining the returned results, shared lemmas and cache roots. That
requires auditing all those roots; inferring liveness from theorem names or
discarding everything except the last fact would be unsound for subsequent
replay. The conservative implementation is suitable for the server trial now;
the stronger variant is not implemented or included in size estimates.
