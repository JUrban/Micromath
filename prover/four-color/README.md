# The four-color theorem in Micromath

Every finite simple graph that can be drawn in the complex plane with edges
meeting only at common endpoints has a vertex coloring with at most four
colors. The Micromath (uM) proof uses the standard axioms with one universe.
Both C checkers accepted the **599,155,587-step certificate in this branch**
for the same public challenge as the original proof. It saves 2,037,079,766
instructions (77.27%). [Explore the challenge and its definitions](https://olsak.net/mirek/micromath-4-color/).

| Metric | Original certificate | Compact certificate |
| --- | ---: | ---: |
| Configurations used by the producer | 633 | 647 |
| Generated kernel calls | 3,911,039,530 | 1,340,964,236 |
| Exported instructions (excluding END) | 2,636,235,353 | 599,155,587 |
| Native proof size | 50,031,235,713 bytes (46.60 GiB) | 10,485,894,858 bytes (9.77 GiB) |
| Compressed proof payload | 20,176,836,640 bytes (XZ) | 3,675,545,862 bytes (Zstandard) |

- [Check the 599-million-step certificate](#check-the-599-million-step-certificate)
- [How the proof was reduced to 599,155,587 instructions](Compression.md)
- [Compact certificate timings](#compact-certificate-timings)
- [Stream the original proof from a mirror](#stream-the-original-proof-from-a-mirror)
- [Rebuild the original proof](#rebuild-the-original-proof)
- [Original server measurements](#original-server-measurements)

## Acknowledgements

- **Jordan curve theorem.** Our proof follows Thomas C. Hales's HOL Light
  formalization of the Thomassen argument. It uses rectilinear grid separation
  and rules out a plane drawing of K₃,₃. Micromath uses a finite rectangular
  grid built from the polygon's own coordinates and tracks the pair of
  complementary components along its boundary. We prove a crosscut theorem
  that identifies the two regions split by a new arc. Inserting ears into
  the original drawing then gives a combinatorial map whose face walks
  correspond to the complementary regions.
  [Hales's paper](https://cse-robotics.engr.tamu.edu/dshell/cs625/Hales-Jordan-Curve.pdf)
  · [Grid argument](../jordan/GridArgument.md)
  · [From drawings to maps](M9-Sol.md)
- **Four-color theorem.** The combinatorial proof follows Georges Gonthier and
  collaborators' Coq development, now maintained for Rocq. It uses their
  discharging rules and unavoidability case splits. The original Micromath
  certificate uses their catalog of 633 configurations. Micromath starts from
  a vertex-coloring problem for graphs drawn by continuous arcs. It builds an
  Euler-planar map from the drawing, triangulates and dualizes the map, then
  pulls back a face coloring to the original vertices. Gonthier verifies the
  finite cases by computational reflection
  in Coq. Micromath replays explicit coloring and Kempe-chain witnesses and
  LRAT certificates for SAT refutations as kernel inferences.
  [Gonthier's proof account](https://www.microsoft.com/en-us/research/wp-content/uploads/2012/10/4colproof.pdf)
  · [Rocq formalization](https://github.com/rocq-community/fourcolor)
  · [Reference data and license](data/NOTICE.md)

## Check the 599-million-step certificate

Use Git, GNU Make, a C compiler, Bash, tar and Zstandard. To get the compact
proof, clone this branch from GitHub. The sparse checkout keeps the 3.68 GB
compressed payload in Git and skips writing a second copy into the working tree.

```sh
git clone --branch four-color --single-branch --sparse https://github.com/JUrban/Micromath.git um-four-color
cd um-four-color
git sparse-checkout set --no-cone '/*' '!/prover/four-color/certificates/599155587/frames/'
```

From the repository root, run the following in Bash. The 157 Zstandard frames
stream from Git in order. Both checkers use the committed public challenge
and should print `challenge proven`. The compact proof uses zero admissions.

```bash
set -o pipefail
make -j4 check-solution build/four-color/independent-check
root=$(pwd)
challenge_dir=definitions/four-color/www
proof() {
  git archive HEAD prover/four-color/certificates/599155587/frames |
    tar -xO | zstd -qdc
}

proof | ./check-solution "$challenge_dir/challenge.umd" -
proof | (cd "$challenge_dir" && "$root/build/four-color/independent-check")
```

To keep a standalone proof file, run `proof > four-color-compact.ump`.
Allow 9.77 GiB for that file.

| SHA-256 | Digest |
| --- | --- |
| Public challenge | `5d09e0b08ebd1b2378d0f4221a9f8b5cbd2e676a8ac06746f5f70df3a55d052c` |
| Native proof (`proof \| sha256sum`) | `bfcde34691c7f25f0673870ecb1d3134d923b0af2a8c620693fd5cfdcad10528` |
| Concatenated compressed frames | `2749356ad0ef8f22d275299ccd4bb6875ccb732bc81b3dd6f65a6be36247f626` |

### Compact certificate timings

Each checker ran separately on a Linux x86-64 host with an Intel Xeon Platinum
8173M (2.00 GHz). The Git timings cover the commands above, including tar,
decompression and checking, after cloning and building. The standalone timings
start with the decoded proof already in RAM. Peak RSS is for the checker
process during the Git run.

| Checker | Wall time from local Git | Wall time from decoded proof | Peak checker RSS |
| --- | ---: | ---: | ---: |
| `check-solution` | 1 min 23.01 s | 1 min 14.31 s | 526,892 KiB (515 MiB) |
| Independent C checker | 1 min 17.56 s | 1 min 08.43 s | 526,892 KiB (515 MiB) |

The compact producer first exported 1,017,691,073 instructions. Generating
that stream and checking it concurrently took **1 h 13 min 02 s**, with
7.72 GiB peak RSS recorded for the producer. A subsequent pass merged duplicate
declarations and removed unused steps to reach 599,155,587. The timing covers
the initial export and checks only. End-to-end time including input preparation
and final compaction was unmeasured.

<a name="check-the-proof-by-streaming"></a>

## Stream the original proof from a mirror

The archive below serves the original **2,636,235,353-step** proof as a
20.18 GB XZ file. The pipeline decompresses and checks it as it arrives.
The original server run recorded 2.54 GiB peak RSS for the checker. Allow
about 4 GiB of available RAM for this pipeline.

### Get the checker

Use a 64-bit system with Git, GNU Make, a C compiler, Bash, curl and xz.

```sh
git clone --branch four-color --single-branch https://git.olsak.net/mirek/Micromath.git um-four-color
cd um-four-color
make -j4 check-solution print-dump
```

### Get the challenge

**Download the challenge.**

```sh
curl --fail --location --output challenge.umd \
  https://olsak.net/mirek/micromath-4-color/challenge.umd
```

**Or build the challenge from source.**

```sh
make -j4 build-axioms definitions/four-color/build-challenge
./build-axioms --universes 1 one-universe.umd
./definitions/four-color/build-challenge four-color \
  one-universe.umd challenge-from-source.umd
```

If you only built the challenge, use it for the check.

```sh
cp challenge-from-source.umd challenge.umd
```

If you downloaded and built it, compare them byte for byte. `cmp` prints
nothing when the files agree.

```sh
cmp challenge.umd challenge-from-source.umd
```

### Print the statement and check the proof

Inspect the axioms, definitions and challenge in the dump.

```sh
./print-dump --math challenge.umd
```

Run the checker on a streamed binary proof from the Internet.
The download progress bar goes to the terminal while the proof bytes go to the checker.
The original mirror test took approximately 50 minutes including the download,
which accounted for most of the elapsed time.

```bash
(
  set -o pipefail
  curl --fail --location --progress-bar https://storage.olsak.net/four-color.ump.xz |
    xz -dc |
    ./check-solution challenge.umd -
)
```

A successful run exits with status zero and prints `challenge proven`.

<a name="build-and-check-the-proof"></a>

## Rebuild the original proof

This walkthrough regenerates the original 633-configuration certificate
with the upstream producer. Use a 64-bit Linux server. The extracted proof
and compressed checkpoint frames occupied **76.09 GiB (81.70 GB)** together
in the measured run. Allow additional disk space for checkpoint state,
prepared inputs and the checkout.
The example below sets a 100 GiB workspace cap for preparation and generation.
Adjust it to suit your filesystem.

Plan for around 32 GiB of RAM for proof generation and the two concurrent
checkers. The measured run gives per-process peaks in the table below.
Proof generation uses a single thread to share intermediate proofs and keep
the certificate small. More cores mainly speed up input preparation.

Install Git, curl, GCC/G++, GNU Make, GMP development headers, GNU `timeout`,
`zstd`, Python 3.10 or newer, and matching Python development headers
(`python3-dev` on Debian or Ubuntu).

### Clone and build the tools

```sh
git clone --branch four-color --single-branch https://git.olsak.net/mirek/Micromath.git um-four-color
cd um-four-color
git checkout --detach a0be60c64bb4f63d30dc090b81d2820c3cb2d764
python3 prover/four-color/data/fetch-server-dependencies.py
jobs=$(nproc)
make -j"$jobs" four-color-topological-replay-tools
```

The downloader fetches the pinned CaDiCaL 3.0.1 source and verifies the Rocq
reference files against their SHA-256 manifest. The build compiles the
challenge builder, proof generator and both checkers.
[CaDiCaL release](https://github.com/arminbiere/cadical/releases/tag/rel-3.0.1)
· [Reference hashes](data/reference.sha256)

### Generate the challenge

```sh
work=build/four-color
workspace_mib=102400
mkdir -p "$work/result"
./build-axioms --universes 1 "$work/one-universe.umd"
./definitions/four-color/build-challenge four-color \
  "$work/one-universe.umd" "$work/result/challenge.umd"
./print-dump --math "$work/result/challenge.umd"
```

### Prepare the computational witnesses

```sh
python3 prover/four-color/experiment/server-run.py prepare \
  --jobs "$jobs" --memory-mib 16384 --workspace-mib "$workspace_mib" \
  --output "$work/prepared"
```

This step builds seven degree archives and the witnesses for all 633
configurations. Use the number of available cores for `--jobs`, as in the
example, or fewer if RAM is tight. The `--memory-mib` limit applies per child
process and `--workspace-mib` limits the whole checkout. After an interrupted
preparation, use a fresh output directory. The runner reuses verified cache
entries.

### Generate, extract and check the proof

```sh
python3 prover/four-color/experiment/server-run.py prove --target topological \
  --challenge "$work/result/challenge.umd" --reuse-inputs "$work/prepared" \
  --jobs "$jobs" --checkpoints --memory-mib 32768 --workspace-mib "$workspace_mib" \
  --output "$work/run"
```

The runner audits the challenge and prepared inputs, records a checkpoint
journal and streams the certificate through both C checkers. Here `--jobs`
controls input loading and verification. To reuse previously prepared inputs
or continue an interrupted proof, see the [resume instructions](ServerRun.md#reuse-existing-inputs-or-resume).

Allow another 46.60 GiB for extraction after generation finishes. Extract the
standalone proof next to the challenge, then check it with both
implementations.

```sh
python3 prover/four-color/experiment/extract-proof.py "$work/run/checkpoints" \
  --output "$work/result/four-color.ump"

./check-solution "$work/result/challenge.umd" "$work/result/four-color.ump"
(cd "$work/result" && ../independent-check < four-color.ump)
```

Both checkers should print `challenge proven`. Keep the result files
`build/four-color/result/challenge.umd` and `build/four-color/result/four-color.ump`
for future checks.

<a name="measured-server-run"></a>

### Original server measurements

Checking the original, extracted `four-color.ump` with `check-solution`
took **8 min 36.15 s** of wall time, with 497.87 s of user CPU time and
18.21 s of system CPU time. Peak RSS was **2.54 GiB** (2,662,060 KiB).

The proof pipeline finished in **3 h 23 min 15 s**. That period covers proof
generation, overlapping checks and checkpoint journaling. Preparation,
input loading and extraction are outside that measurement. The generator
used 11,447.5 s of CPU time.

| Process during the proof pipeline | Peak RSS |
| --- | ---: |
| Proof generator (`flip-certificate`) | 13.24 GiB |
| `check-solution` | 2.54 GiB |
| Independent C checker | 2.54 GiB |

The memory figures are per-process peaks. Whole-machine peak RAM and workspace
usage were unmeasured.

Generation wrote 31,673,502,969 bytes (29.50 GiB) of compressed checkpoint
proof frames. The original proof was distributed separately as the 20.18 GB XZ file.

The runner records proof counts, hashes and resource figures in
`build/four-color/run/summary.json` under `shared`.

The SHA-256 of the uncompressed `four-color.ump` from this run is
`9e103b656c3b6440724dc0a426ae923ecc24fd222857717aa50be8e4a303b9f6`.

## Further reading

- [Micromath foundations and notation](../../Mathematics.md)
- [Formal graph and plane embedding definitions](../../definitions/four-color/README.md)
- [Combinatorial proof](M8-Sol.md) and [geometric bridge](M9-Sol.md)
- [Earlier project milestones](History.md#early-project-overview)
