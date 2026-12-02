# Micromath file formats

Micromath uses two binary formats:

- **`.umd` — uM dump.** It contains the kernel state followed by symbol names and other metadata. An axiom dump supplies the starting theory. A challenge dump also contains the statement to prove.
- **`.ump` — uM proof.** It contains instructions replayed against a particular dump. The same format represents a proof, a disproof, or a proof of inconsistency.

Both formats have a mandatory eight-byte header at the beginning. File extensions are conventions; the header determines whether the contents have the expected format. Neither format contains a checksum or a cryptographic identifier for its corresponding file.

The minimal dump reader is [snapshot.c](snapshot.c); [theorem-dump.c](theorem-dump.c) also reads extended metadata. Proof instructions are read by [proof-stream.c](proof-stream.c). For the meaning of the logic and its axioms, see [Mathematics.md](Mathematics.md).

## Basic objects

A **symbol** is an unsigned 64-bit integer. Symbols `0` and `1` are the built-in projections `X` and `Y`. Other symbols are allocated consecutively, starting at `2`.

A **theorem slot** is also an unsigned 64-bit integer, in a separate namespace. It holds four symbols in this order:

```text
out, f, x, y
```

Their meaning is the equation `out = f(x,y)`. The symbols themselves denote binary functions; this is an equation between functions, not an evaluation at particular values. The two substitution rules implement composition. Theorem slots can be overwritten and reused.

## Dumps: `.umd`

Counts, lengths and IDs in a dump use **eight-byte unsigned little-endian encoding**. Arity and binder flags use one byte each. Records are packed without padding or alignment bytes. Lengths count bytes, not characters.

The complete layout is:

| Field | Encoding |
| --- | --- |
| Header | Eight bytes: `MiMATH`, zero, version |
| `last_const` | Largest allocated symbol ID; at least `1` |
| Theorem count `n` | Number of serialized theorem slots |
| Theorems | `n` records, each containing `out`, `f`, `x`, `y` |
| Semantic roles | Three symbol IDs: `true`, `false`, `challenge`; zero means absent |
| Metadata byte length | Total length of the extended metadata below |
| Name count | Number of symbol-name entries |
| Names | Entries described below |
| Infix count | Number of infix-notation entries |
| Infix entries | Entries described below |
| Property count and properties | Numeric properties |
| Syntax count and syntax entries | Arity and binder hints |
| Symbol identifier count and entries | Stable keys mapping to symbol IDs |
| Theorem identifier count and entries | Stable keys mapping to theorem slots |

Writers always use version `4`:

```text
4d 69 4d 41 54 48 00 04
```

All six extended-metadata tables have a count, even when empty. Their byte length includes those counts, but excludes the length field itself. It is calculated before writing; no seeking or temporary copy of the metadata is needed. The header is checked before the kernel state is loaded or storage for its theorems is allocated.

The general loader and printer also accept versions `1`–`3`. The minimal checker accepts only version `4`.

### Kernel state

The kernel section starts at byte offset `8` and has length `16 + 32*n`. It is exactly the output of the kernel's `dump_theorems` function. The wrapper adds the header and metadata without changing the kernel's format.

Theorems are serialized in slot order, starting at slot `0`. Internal unused slots contain four zeroes. Trailing all-zero slots are omitted by the writer. A stored all-zero theorem is indistinguishable from an unused slot; it expresses the trivial built-in projection equation. Allocated theorem capacity is not serialized.

`last_const` records allocated symbols, including opaque symbols that have no definition or name. It is not a count of metadata entries. The kernel permits some theorem references to future symbol IDs; those references do not themselves allocate symbols.

A dump supplies the kernel's starting facts directly. Loading it does **not** verify that those facts follow from a particular axiom system. The challenge dump must therefore be chosen and reviewed independently of an untrusted proof.

### Symbol names and infix notation

Each name or infix entry has this layout:

```text
symbol ID : uint64
length    : uint64
text      : length bytes
```

There is no terminating NUL byte. Embedded NUL bytes are rejected. Infix text preserves spaces and UTF-8 bytes, for example ` && ` or ` ∈ `. When using infix notation, the printer rejects malformed UTF-8, including truncated sequences, overlong encodings, surrogates, and code points above U+10FFFF.

The printer requires identifier names and at most one name per symbol. Multiple IDs bearing the same name produce a warning when names are enabled, listing all their IDs; printing continues. Duplicate detection sorts an index of the name entries and scans adjacent entries. Reserved name patterns are `s[0-9]+` for automatic names, `b[0-9]+` for bound variables, `[XY][01]+` for projected variables, and `b[0-9]+_[01]+` / `bvar0_[01]+` for projected local variables. Infix entries must refer to named symbols and contain nonempty text without line breaks. These presentation conventions are checked by the printer, rather than by the kernel.

The names `true`, `false`, and `challenge` are reserved, even when their roles are absent. The printer assigns these names from the role record. If an ordinary name entry uses one of them for another symbol, the printer warns and ignores that entry. Ordinary names cannot create or redirect a semantic role. Writers omit matching legacy role-name entries and reject conflicting ones.

### Semantic roles and the minimal checker

Each nonzero role ID must be greater than `1`, no greater than the loaded kernel's `last_const`, and distinct from the other nonzero roles. These bounds are checked before proof replay, so a proof cannot allocate a symbol to fill a role. Zero denotes an absent role, not projection `X`. All three roles are needed for challenge verdicts. The inconsistency verdict needs none.

The checker loads the role record and skips exactly the declared number of metadata bytes, using a fixed-size buffer. It checks truncation and end of file, but does not parse names, keys, infix text, or any other extension content. Consequently, malformed extension contents may be rejected by the printer or prover while being irrelevant to the checker. A missing or truncated block is still rejected by all readers.

### Stable symbol and theorem identifiers

The last two tables have the same entry layout as numeric properties below: a uint64 value, uint64 key length, and key bytes. Symbol-table values are existing kernel symbol IDs; theorem-table values are existing theorem slot indices. Keys are nonempty, NUL-free, and unique within each table. The two tables have independent namespaces. Display names may change without changing these keys.

The full loader checks ranges and duplicate keys; duplicate detection sorts an index, taking O(n log n) comparisons. A theorem identifier locates a fact already present in the kernel snapshot; it does not prove that fact or certify its derivation. Consumers must check the statement they expect. Slot 0 is a valid theorem and definition handle; the axiom builder leaves no reserved holes. The prover internally uses 0 for an absent handle, so import relocates a referenced theorem 0 to a nonzero slot. Raw proofs establish this copy with ordinary kernel rules; compact proofs can refer directly to the original input fact. The axiom builder populates these tables: for example, `bool.And` identifies the conjunction symbol and `axiom.bool.commutative` its commutativity axiom. The prover resolves these keys and checks the corresponding equations through a read-only interpretation of the same declarations. It does not reconstruct a numbered axiom prefix. Display names and theorem slot order can change without changing these keys. Existing dumps without these identifiers must be rebuilt for the updated provers.

In memory, loaded metadata and metadata built with the `add_*` APIs have hash
indexes for identifiers, properties, display names, infix symbols and syntax.
Lookup takes expected constant table probes after hashing the key. Indexes
incorporate appended entries incrementally; API-owned arrays grow geometrically.
The indexes are not serialized and do not change table order or dump bytes.
Borrowed, read-only table views can also use the getters, with a linear fallback;
`theorem_metadata_index` enables indexing explicitly. Before changing existing
keys or reordering entries, call `theorem_metadata_unindex`; appending entries
does not require invalidation. `free_theorem_metadata` releases the indexes.

Saved shared recipes use keys of the form `lemma.recipe.v1/<name>/<arity>/<equation>/<kind>/<parameter>`. The arity fixes the balanced packing of formal arguments; kind distinguishes ordinary, many-argument, and parameterized recipes. The parameter is a fixed symbol ID or a recipe-specific numeric parameter. These IDs refer to the same kernel snapshot on resume. Recipe names are persistent identifiers: changes to a schema or packing convention require a new key/version. Loaded templates are kernel facts, checked for the required application shape and consumed by ordinary substitution rules; names never admit new facts.

Named definitions use versioned keys such as `definition.function.v1` and
`challenge.cantor-bernstein.v1` in the symbol-identifier table. The getters in
`definitions/` reuse the identified symbol without executing the constructor;
a missing key runs the constructor, which may request other definitions.
A loaded result must have a kernel definition. These keys describe a library
contract in the trusted dump, independently of display names. Changing the
meaning of a definition requires a new key/version. Definitions moved out of
the axiom builder retain their existing keys (`bool.Xor`, `bool.Iff`,
`context.Keep`, `set.Select`, `set.Intersect2`), so an older dump containing
them can still supply the same definitions. New definitions also carry their
name, arity, binder mask and optional infix notation.

The prover's `lemma_store_lookup` accepts an exact expected statement, used
for derived setup laws. `lemma_require` adds an in-memory lookup and a proof
callback, invoked only on a miss; its request cache is also hashed. It validates both loaded and newly derived
statements and rejects dependency cycles. These named library results survive
until `lemma_store_end`; callers retain them if needed longer. This scope is
separate from the bounded recipe caches and temporary per-clause proofs.
`lemma_store_begin(&metadata, true)` enables publishing and retaining newly
proved lemmas in the theorem-identifier table; `false` leaves new results
unpublished. Published facts remain reserved for the prover state's lifetime.
For example, `theorem.cantor-bernstein.v1` identifies the fact
`true = challenge X Y`. The stored metadata can be written as a prover checkpoint using
`prover_state_save`, described below.

### Theory checkpoints

A prover checkpoint is an ordinary version-4 `.umd`, containing the same
kernel and metadata sections as an axiom/challenge dump. No new format header
or checker dependency is required. `prover/core/state.h` provides
`prover_state_load(FILE *, TheoremMetadata *, AxiomFragment)` and
`prover_state_save(FILE *, TheoremMetadata *, ProverStateStats *)`.
The loader requires an unused prover registry and checks the requested
foundation. The metadata must remain alive throughout the prover session.

Saving requires proof recording and cache scopes to have ended, and scratch
frames to have been reset. Every reserved theorem and definition is retained;
unowned slots are replaced by the kernel's all-zero dummy fact `X = X X X`.
The kernel trims trailing zeros itself. Symbols and surviving theorem slots
are not renumbered, and the running prover can continue after saving. Empty
unnamed reservations are not restored as reservations. A named dummy theorem
is preserved; if it would otherwise be trimmed, the saver adds a harmless
reflexivity fact after it to keep it within the serialized range.

Checkpoint-specific entries in the theorem-identifier table record:

| Key | Value |
| --- | --- |
| `state.definition.v1/<symbol>` | The prover's chosen defining theorem |
| `state.unary.v1/<symbol>` | A theorem `s = s X X` |
| `state.constant.v1/<symbol>` | The first of consecutive theorems `s = s X X` and `s = s Y Y` |

The loader checks the referenced equations before using them. Definition
handles are also honored by the standalone definition builder. They prevent
an earlier reused slot containing another qualifying equation from changing
the chosen definition on resume. The printer still classifies equations by
its documented first-qualifying-equation convention; these records describe
construction and normalization choices, not additional assumptions.

On loading, nonempty facts and explicitly named dummy facts are reserved;
other empty slots are available immediately. A new fact allocated in one of
those gaps has ordinary ownership and can later be released. Constructor
sharing and unary/constant normalization are restored without rederivation,
apart from the theorem-0 relocation described above. Named lemma getters reuse saved theorems, and missing results can be
proved normally. All retained definitions are saved; optional definition
collection remains a separate prover operation.

`prover/prove-cantor-bernstein INPUT.umd PROOF.ump --save-state THEORY.umd` enables
publication of library lemmas, writes the usual proof, then saves the state.
`THEORY.umd` can subsequently be used as the input dump. Its path must differ
from both input and proof output. A checkpoint is a trusted starting state,
as any input `.umd` is: the optimized `.ump` proves the selected challenge,
not the entire contents of the checkpoint, and may use different internal
symbol and slot numbers. A resumed proof is checked against its own input
checkpoint. Failure to write a checkpoint can leave the working state pruned
but still usable; it does not alter any retained fact.

### Numeric properties

The property table (introduced in version `2`) contains entries of this form:

```text
value      : uint64
key length : uint64
key        : key length bytes
```

Keys must be nonempty, unique, and contain no NUL bytes. Unknown keys are preserved when metadata is loaded and written. Values are unsigned integers; their meaning is defined by the producer. The metadata loader does not interpret them as symbol references.

SAT challenge dumps contain the property **`sat.variables`**, holding the declared DIMACS variable count. This includes unused variables and resolves the cases where variables are represented directly by unnamed `X` or `Y`. Clause counts and literals are recovered from the named clause definitions, so the proof and model translators do not need the original DIMACS file.

SMT challenge dumps contain **`smt.declarations`**, the number of source declarations, and **`smt.declaration.1`**, **`smt.declaration.2`**, …, their encoded symbol IDs in signature order. This preserves the association with source names even when the printer names were escaped. The SMT prover validates the IDs, matches the original clause trees, and derives the conflict clauses; these properties introduce no kernel assumptions. Rebuild older SMT dumps to add this metadata. The `.primo` input is still needed for its theory conflicts and LRAT atom numbering.

SMT-LIB arithmetic challenges use separate `smt.lra.N.*` and `smt.lia.N.*`
metadata namespaces, where `N` identifies a problem within a saved theory.
Encoding format 3 stores `input.<source-name>` symbol identifiers, a
`challenge.0` symbol identifier, and the `encoding-format.0` property. Source
sorts are recovered from the variable coercions (`roundBool`, `toRat`, or
`toInt`); the assertions are recovered from the challenge definition. SAT
atoms, gate shapes, clause literals and provenance are reconstructed in
memory rather than serialized. Provers select the namespace matching the
challenge role. Legacy encoding formats 1 and 2, which stored SAT internals,
remain readable. The standalone checker only needs kernel data and roles. See
[smt/LRA.md](smt/LRA.md) and [smt/LIA.md](smt/LIA.md) for the source and witness
formats.

### Expected arities and context binders

The syntax table (introduced in version `3`) follows the property table with a uint64 count, then packed ten-byte entries:

```text
symbol ID : uint64
arity     : uint8 (0, 1, or 2)
bind mask : uint8 (bit 0 for the first argument, bit 1 for the second)
```

Each set bit introduces exactly one context variable in that argument. Bits beyond the expected arity must be zero; duplicate symbol IDs are rejected. Missing entries default to arity `2` with no binders, including when loading versions `1` and `2`.

For example, `iunion` has arity `2` and mask `2`; `all` has arity `1` and mask `1`; `allImpl` has arity `2` and mask `3`. `ctxComp` has arity `2` and mask `0`. These are presentation hints, not additional kernel facts. The printer uses them from `--terms arity` and `--terms context` respectively. The pair projections are named `p0` and `p1`.

### Framing and older dumps

The snapshot reader consumes exactly one dump and leaves the stream open immediately after its metadata. The command-line readers require the file to end there; trailing bytes are rejected. Reading and writing do not require seeking.

Versions `1`–`3` have no role record or metadata length. Version `1` contains only names and infix notation; `2` adds properties; `3` adds syntax. When importing them, the general loader recovers roles from unique, in-range names. Ambiguous legacy role names remain available for printer diagnostics. Rewriting valid imported metadata emits version `4` with explicit roles. The checker has no legacy name-table parser: rebuild a challenge with the current builder, or load and rewrite its metadata through the general snapshot API. A metadata-only conversion preserves kernel symbol IDs and theorem slots, and therefore existing proof compatibility.

Development dumps with the header after the kernel section are no longer accepted.

## Proofs: `.ump`

A proof starts with these eight bytes:

```text
4d 69 50 52 4f 4f 46 01    "MiPROOF" followed by version 1
```

Each instruction then consists of a **one-byte opcode** followed by a fixed number of **unsigned LEB128 operands**. The operands are unsigned 64-bit integers.

In LEB128, each byte contributes seven value bits, least significant group first. Bit 7 means another byte follows. For example, `127` is `7f`, `128` is `80 01`, and `300` is `ac 02`. A number occupies at most ten bytes; the tenth byte, if present, must be `00` or `01`. The writer emits the shortest encoding. The reader also accepts longer encodings of the same value within this limit.

| Opcode | Name | Operands, in order | Effect |
| --- | --- | --- | --- |
| `0` | `END` | None | Finish the proof; EOF must follow |
| `1` | `OPAQUE` | `expected_symbol` | Allocate an opaque symbol and check its ID |
| `2` | `DEFINE` | `expected_symbol, f, x, y, dest` | Allocate `s = f(x,y)`, check `s` against the expected ID, and store its definition in `dest` |
| `3` | `PROJ1` | `x, y, dest` | Store `x = X(x,y)` |
| `4` | `PROJ2` | `x, y, dest` | Store `y = Y(x,y)` |
| `5` | `REFL` | `a, dest` | Store `a = a(X,Y)` |
| `6` | `SUB1` | `main, subst_u, subst_v, subst_x, dest` | Apply `rule_substitute1` |
| `7` | `SUB2` | `main, subst_u, subst_v, subst_x, dest` | Apply `rule_substitute2` |

`dest` and the four source operands of each substitution instruction are theorem slot IDs. Other operands are symbol IDs. In `DEFINE`, `f`, `x`, and `y` must already be allocated. There is no instruction for admitting an axiom, replacing the loaded state, changing metadata, or selecting an arbitrary final theorem.

For the substitution rules, suppose the source slots contain:

```text
main:    r  = f(u,v)
subst_u: u' = u(a,b)
subst_v: v' = v(a,b)
```

`SUB1` additionally requires `subst_x` to contain `r' = r(a,b)` and concludes `r' = f(u',v')`. `SUB2` instead requires `subst_x` to contain `r' = f(u',v')` and concludes `r' = r(a,b)`. The kernel checks these matches exactly.

Destinations use the kernel's normal overwrite semantics and may coincide with source slots. Instructions refer to the current contents of those slots. Unused or out-of-range source slots yield the kernel's all-zero dummy theorem; they are not treated as undefined memory.

The explicit `END` instruction is mandatory. Unknown opcodes, unsupported versions, incomplete operands, integer overflow, failed kernel operations, and bytes after `END` cause rejection. A stream must establish at least one theorem; allocating opaque symbols alone is insufficient.

### Proofs, disproofs, inconsistency, and the final verdict

Run:

```sh
./check-solution challenge.umd solution.ump
```

The checker loads the trusted dump and replays the proof. To enable challenge verdicts, it also requires all three role IDs and looks for a theorem defining `challenge` in the initial dump: its output is the challenge ID and all three RHS symbol IDs are smaller. The challenge-definition requirement and presence of roles do not apply to the inconsistency verdict; the dump must still have valid framing and role values.

The final fact is the result of the last theorem-producing instruction, regardless of its destination slot. Later `OPAQUE` instructions do not change it.

| Final fact | Output |
| --- | --- |
| `X = Y(X,Y)`, exactly `{0,1,0,1}` | `Inconsistency proven!` |
| `true = challenge(X,Y)` | `challenge proven` |
| `false = challenge(a,b)`, for any symbol IDs `a,b` | `challenge disproven` |
| Anything else, or any load/replay failure | `invalid solution` |

The first three verdicts exit successfully; `invalid solution` exits with failure. Diagnostics go to stderr, and the verdict goes to stdout. The inconsistency verdict takes precedence and requires no `true`, `false`, or `challenge` names or challenge definition. It still requires a valid dump and complete successful proof replay; a stored inconsistency alone, an earlier inconsistency followed by another final fact, or a malformed proof does not suffice.

Proofs depend on the initial symbol IDs and theorem slots of their challenge dump. The header identifies the format, not the intended challenge. The checker establishes a result relative to the dump actually supplied.

`proof-slots FILE.ump` prints the highest zero-based theorem slot read or written in a proof, or `none` if there are no theorem operands. It also accepts `.ump.zst` and uncompressed stdin (`-`). It scans in constant memory, validates the encoding, and does not replay the proof. Symbol IDs do not count, nor do unused slots in the initial dump.

## Compression and text output

Proof tools accept **`.ump.zst`** for streaming compression through the external `zstd` executable. Writers default to level `19`. Both `sat/prove-lrat` and `smt/prove-lrat` accept `--zstd-level N` (1–19): use `--zstd-level 1` for fast compression, optionally combined with `--raw` for streaming proof export. The level only affects `.zst` output; readers decompress before checking the `MiPROOF` header. Other output suffixes produce ordinary uncompressed proofs. A proof path of `-` selects uncompressed stdin or stdout where the command supports it. Decompressor failure is checked even if it emitted a complete proof first.

The axiom builder, challenge builders, and printer support `-` for stdout and stdin. Use `definitions/build-cantor-bernstein-challenge AXIOMS.umd CHALLENGE.umd` for Cantor–Bernstein, or `sat/build-challenge AXIOMS.umd INPUT.cnf CHALLENGE.umd` for SAT. Any path can be `-`; the two SAT inputs cannot both use stdin. Dumps do not have built-in `.zst` handling; an external pipeline can be used:

```sh
./build-axioms - | zstd -19 > axioms.umd.zst
zstd -dc axioms.umd.zst | ./print-dump -
```

`print-dump [OPTIONS] FILE` renders a dump for inspection. `-h` and
`--help` show usage (also for `build-axioms`). Presentation has independent
settings; the former numeric `-l` levels are replaced by these options:

| Option | Values, in increasing order of interpretation |
| --- | --- |
| `--names` | `none`, `roles` (only `true`, `false`, `challenge`), `all`, `infix` |
| `--terms` | `raw`, `classified`, `expanded`, `arity`, `context`, `fullcontext` |
| `--[no-]projections` | Abbreviate projection chains, including local variables. |
| `--[no-]numbers` | Recognize canonical numerals. |
| `--[no-]omit-true` | Print `axiom true = RHS` as `axiom RHS`; requires `classified` terms or above. |

`--names=infix` and `--names infix` are equivalent. Explicit settings override
the selected preset regardless of argument order; the last occurrence of a
particular setting wins. The last preset selects the defaults for settings not
explicitly given.

| Preset option | Names | Terms | Enabled switches |
| --- | --- | --- | --- |
| `--kernel` | none | raw | none |
| `--checker` | roles | raw | none |
| `--named` | all | classified | none |
| `--sat` | infix | expanded | projections, omit-true |
| `--smt` | infix | expanded | projections, numbers, omit-true |
| `--math` (default) | infix | fullcontext | projections, numbers, omit-true |

For example, `print-dump --smt challenge.umd` keeps implicit arguments
short while recognizing numbers. Add `--names all` for prefix notation, or
`--no-omit-true` to keep the full equations.

`raw` prints every equation as `out = f x y`, without dropping repeated
arguments. `X` and `Y` always keep their kernel names. The unmodified `kernel`
preset includes empty slots through the last nonempty slot and ends with the last allocated symbol ID. Other presentations warn about
symbols above `last_const`; these are never expanded, assigned numeral labels,
or interpreted using arity/infix metadata. Duplicate metadata names produce
warnings when names are enabled.

`classified` adds `def`, `axiom`, and `declare`. The first qualifying equation
for an output whose three RHS IDs are strictly smaller is a `def`; other
equations are `axiom`. The built-in projections are never definitions. These
labels describe the stored equations' shape, not their provenance or a verified
distinction between admitted and proved facts. `--omit-true` never hides the
definition of `true` itself, and works independently of numeral notation.

Before an equation first exposes a metadata-named constant, the printer emits
`declare TERM`, unless that equation introduces it with `def`. A later definition
does not suppress an earlier declaration. The term uses the selected standalone
notation, for example `declare (X && Y)` or `declare (all (b0. X b0))`. Built-in
`X,Y` receive no declarations. Names hidden by `--names` are displayed as
`s<ID>`; they still mark boundaries for expansion and receive declarations.
Constants whose occurrences disappear during rendering need no declaration.

`expanded` additionally unfolds anonymous definitions. Repeated prefix arguments
are displayed once; infix applications retain both arguments. A prefix call
`f X Y` is displayed as `f`. Built-in projection applications are simplified.
Unnamed symbols without qualifying definitions retain `s<ID>` names. Omitted
definitions that were never expanded produce warnings.

`arity` replaces the repeated-argument heuristic with arities from metadata.
Bare function symbols receive their implicit `X,Y` arguments, then unused
arguments are dropped according to arity. Exact equations `a = a X X` and
`a = a Y Y` are displayed as independence statements.

`--projections` works independently of those term modes: `p0` becomes `X0`,
`p0 Y` becomes `Y0`, and `p0 p1` becomes `X10`. Local projections use an
underscore: `bvar0_010` outside a known context, or `b2_010` when the root is the
binder named `b2`. These generated identifier patterns are reserved.

`context` introduces `(b0. body)` for arguments marked as binding in metadata.
Free variables carry current context arguments, for example `(X10 b0 b1)`.
`bvar0` becomes the innermost variable, and `ctxLift` removes one context entry.
In an empty context both retain their full notation. The left side of `ctxComp`
and the argument of `ctxKeep` start with an empty context; the right side of
`ctxComp` retains the current context. Infix expressions are parenthesized,
except directly after a binder; pairs retain parentheses there too.

`fullcontext` additionally interprets recognized context maps and shows
`let b0 := value; body`. On a variable body, assigned values become context
arguments: `b0. let u (b1. let v (b2. X10 b0 b1 b2))` becomes
`b0. X10 b0 u v`. Substituted values keep their original scope. Local projection
suffixes follow the substituted variable; a projection of a compound value
stays an explicit application. Named definition heads retain ordinary call
notation, except that the head of the `let` definition is displayed as
`(let b0 := X; Y b0)`. Its variable-body shortcut is suppressed there so the
name being defined remains visible.

Recognized maps are built from `ctxId`, `ctxTail`, `ctxKeep R`, and `R ** S`.
`ctxTail` drops the newest context entry; `ctxKeep R` preserves that entry and
applies `R` to the older entries; composition processes `S` before `R`.
For example, `X ** ctxKeep(ctxTail)` under `b0,b1` prints as `X b1`. Bound names
and substituted values keep their identities after erasure, and new binders do
not reuse names still in lexical scope. Maps reaching below the known stack,
unrecognized or named map definitions, and bodies containing explicit low-level
environment operations retain explicit composition. No pair eta law is assumed.

`--numbers` recognizes `two`, iterated `intSquare`, and canonical digiCons blocks
constructed by `definitions/numerals.c`. It uses the fixed Boolean role IDs and
stable library identifiers (`set.Two`, `definition.arithmetic.intSquare.v1`,
`definition.arithmetic.intMul.v1`, and `definition.arithmetic.intAdd.v1`), not
arbitrary display names. `false` and `true` display as `0` and `1`, even when
names are disabled. Other named aliases retain their names; their expanded
bodies can display numerals.

With unexpanded terms, canonical numerals label anonymous nodes while their
right-hand sides remain structural. For example:

```text
def 4 = intSquare 2 2
def s255 = intMul X 4
def digiCons1 = intAdd s255 Y
def 9 = digiCons1 2 1
```

Here `digiCons1` is the shared radix-4 constructor; generated IDs such as `s255` vary.
Expanded products/sums from the old numeral representation now remain explicit.
The printer does not evaluate general arithmetic: `intAdd 1 1` remains
explicit, since the standard form of 2 is `two`. Decimal conversion uses
arbitrary-precision buffers. Expansion stops above 65,536 bits to prevent a tiny
square chain from requesting astronomical output; larger terms retain structural
notation. No binary-format change or additional kernel fact is involved.

The identifier `definition.arithmetic.intNeg.v1` enables minus notation only when applied to a recognized natural numeral: `intNeg 42`
prints as `-42`. With unexpanded terms an anonymous negative literal receives
a label such as `def -42 = intNeg 42 42`. This is notation, not evaluation: `intNeg 0` prints as `-0`,
general `intNeg X` stays explicit, and `intNeg (intNeg 9)` prints as
`intNeg -9` (with the usual application parentheses). Negative literals do not
extend recognition of canonical natural products, sums or squares. No general
unary-minus notation is imposed on future extensions of integer arithmetic.

Infix text is checked for valid UTF-8, nonemptiness, and absence of CR/LF, but
these checks do not establish unambiguous mathematical notation. In particular,
metadata can assign misleading or overlapping operator text. Use `--names all`
for prefix notation when inspecting that concern.

The printed form is for reading. There is currently no parser that reconstructs a dump or proof from it.

## SAT text inputs

`sat/build-challenge` accepts DIMACS CNF with a `p cnf VARIABLES CLAUSES` header, signed integer literals, and a zero terminating every clause. A zero alone is an empty clause. Comments start with `c` at the beginning of a line, allowing leading whitespace. Clauses may span lines. Variable bounds, the clause count, and terminators are checked.

The resulting dump names projected variables `x1`, `x2`, … except when their expressions are already `X` or `Y`. It names clauses `cl1`, `cl2`, …, combines them into `cnf`, and defines `challenge = not(cnf)`. Variables, disjunctions, and the top-level conjunction use balanced trees. Literal order and duplicates are preserved.

`sat/prove-lrat CHALLENGE.umd INPUT.lrat SOLUTION.ump` accepts **text LRAT with RUP additions and deletions**. Original clause IDs follow DIMACS order, starting at `1`. An addition has `id literals... 0 hints... 0`; a deletion has `id d clause_ids... 0`. Addition IDs must increase. Negative RAT hints and binary LRAT are not supported. The translator must establish a contradiction to finish the proof.

`sat/disprove-model CHALLENGE.umd MODEL SOLUTION.ump` accepts a plain signed-integer list, MiniSat's `SAT` model output, or SAT-competition output with `s SATISFIABLE` and `v` lines. A final zero is required. Repeated identical assignments are allowed; conflicting assignments are rejected. Unspecified variables default to false, and that completed assignment must satisfy every clause. The generated disproof records a concrete pair-tree assignment for `X` and `Y`.

## SMT statement inputs

The standalone Primo text format is described in [smt/Primo.md](smt/Primo.md).
See [smt/README.md](smt/README.md) for conflict checking, propositional reduction,
and the Micromath statement builder's encoding into `.umd`.
`smt/prove-lrat CHALLENGE.umd INPUT.primo INPUT.lrat SOLUTION.ump` combines
congruence proofs and the same text-RUP replay used by SAT. Conflict clauses
follow the original clause IDs and are proved globally. The final kernel
fact is `true = challenge X Y` for the original CNF challenge.
