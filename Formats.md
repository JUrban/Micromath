# Micromath file formats

Micromath uses two binary formats:

- **`.umd` — Micromath dump:** the kernel state, followed by symbol names and other metadata. An axiom dump supplies the starting theory; a challenge dump also contains the statement to prove.
- **`.ump` — Micromath proof:** instructions replayed against a particular dump. The same format represents a proof, a disproof, or a proof of inconsistency.

Both formats have a mandatory eight-byte header at the beginning. File extensions are conventions; the header determines whether the contents have the expected format. Neither format contains a checksum or a cryptographic identifier for its corresponding file.

The binary readers are [theorem-dump.c](theorem-dump.c) and [proof-stream.c](proof-stream.c). For the meaning of the logic and its axioms, see [Mathematics.md](Mathematics.md).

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
| Header | Eight bytes: `MLMETA`, zero, version |
| `last_const` | Largest allocated symbol ID; at least `1` |
| Theorem count `n` | Number of serialized theorem slots |
| Theorems | `n` records, each containing `out`, `f`, `x`, `y` |
| Name count | Number of symbol-name entries |
| Names | Entries described below |
| Infix count | Number of infix-notation entries |
| Infix entries | Entries described below |
| Property count and properties | Present in versions `2` and `3` |
| Syntax count and syntax entries | Present in version `3` |

The three accepted headers, in hexadecimal, are:

```text
4d 4c 4d 45 54 41 00 01    version 1: names and infix notation
4d 4c 4d 45 54 41 00 02    version 2: also contains numeric properties
4d 4c 4d 45 54 41 00 03    version 3: also contains arities and binder flags
```

Writers use version `3` when syntax entries are present, `2` for numeric properties alone, and `1` otherwise. The axiom builder writes version `3`. The header is checked before the kernel state is loaded or storage for its theorems is allocated.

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

The printer requires identifier names and at most one name per symbol. Multiple IDs bearing the same name produce a warning at levels 1–8 listing all their IDs; printing continues. Duplicate detection sorts an index of the name entries and scans adjacent entries. Reserved name patterns are `s[0-9]+` for automatic names, `b[0-9]+` for bound variables, and `[XY][01]+` for projected variables. Infix entries must refer to named symbols and contain nonempty text without line breaks. These presentation conventions are checked by the printer, rather than by the kernel.

For challenge verdicts, the checker resolves the three names `true`, `false`, and `challenge`. Each must occur exactly once across all name entries, and the three IDs must be distinct, greater than `1`, and no greater than the loaded kernel's `last_const`. These bounds are checked before proof replay, so the proof cannot allocate a symbol to fill one of these roles. The inconsistency verdict uses only the kernel projections `X` and `Y`, independently of symbol names. Other names, infix text, arities and binder flags do not affect the checker's verdict.

### Numeric properties

Version `2` adds a property count followed by entries of this form:

```text
value      : uint64
key length : uint64
key        : key length bytes
```

Keys must be nonempty, unique, and contain no NUL bytes. Unknown keys are preserved when metadata is loaded and written. Values are unsigned integers; their meaning is defined by the producer. The metadata loader does not interpret them as symbol references.

SAT challenge dumps contain the property **`sat.variables`**, holding the declared DIMACS variable count. This includes unused variables and resolves the cases where variables are represented directly by unnamed `X` or `Y`. Clause counts and literals are recovered from the named clause definitions, so the proof and model translators do not need the original DIMACS file.

SMT challenge dumps contain **`smt.declarations`**, the number of source declarations, and **`smt.declaration.1`**, **`smt.declaration.2`**, …, their encoded symbol IDs in signature order. This preserves the association with source names even when the printer names were escaped. The SMT prover validates the IDs, matches the original clause trees, and derives the conflict clauses; these properties introduce no kernel assumptions. Rebuild older SMT dumps to add this metadata. The `.primo` input is still needed for its theory conflicts and LRAT atom numbering.

### Expected arities and context binders

Version `3` follows the property table with a uint64 syntax count, then packed ten-byte entries:

```text
symbol ID : uint64
arity     : uint8 (0, 1, or 2)
bind mask : uint8 (bit 0 for the first argument, bit 1 for the second)
```

Each set bit introduces exactly one context variable in that argument. Bits beyond the expected arity must be zero; duplicate symbol IDs are rejected. Missing entries default to arity `2` with no binders, including when loading versions `1` and `2`.

For example, `iunion` has arity `2` and mask `2`; `all` has arity `1` and mask `1`; `allImpl` has arity `2` and mask `3`. `ctxComp` has arity `2` and mask `0`. These are presentation hints, not additional kernel facts. The printer uses them from levels 6 and 7 respectively. The pair projections are named `p0` and `p1`.

### Framing and older dumps

The snapshot reader consumes exactly one dump and leaves the stream open immediately after its metadata. The command-line readers require the file to end there; trailing bytes are rejected. Reading and writing do not require seeking.

Older development dumps put the `MLMETA` header *after* the kernel section. They are no longer accepted. To preserve an old proof, convert its dump by moving those eight header bytes to the beginning and leaving all other bytes unchanged. In that old layout, `n` is at byte offset `8`, and the header is at offset `16 + 32*n`. This relocation preserves symbol IDs and theorem slots. Rebuilding a dump from a changed axiom setup may instead change those IDs.

## Proofs: `.ump`

A proof starts with these eight bytes:

```text
4d 4c 50 52 4f 4f 46 01    "MLPROOF" followed by version 1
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

The checker loads the trusted dump and replays the proof. To enable challenge verdicts, it also checks the three role names and looks for a theorem defining `challenge` in the initial dump: its output is the challenge ID and all three RHS symbol IDs are smaller. These requirements do not apply to the inconsistency verdict.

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

Proof tools accept **`.ump.zst`** for streaming compression through the external `zstd` executable. Writers default to level `19`. Both `sat/prove-lrat` and `smt/prove-lrat` accept `--zstd-level N` (1–19): use `--zstd-level 1` for fast compression, optionally combined with `--raw` for streaming proof export. The level only affects `.zst` output; readers decompress before checking the `MLPROOF` header. Other output suffixes produce ordinary uncompressed proofs. A proof path of `-` selects uncompressed stdin or stdout where the command supports it. Decompressor failure is checked even if it emitted a complete proof first.

The axiom builder, challenge builders, and printer support `-` for stdout and stdin. Use `build-cantor-bernstein-challenge AXIOMS.umd CHALLENGE.umd` for Cantor–Bernstein, or `sat/build-challenge AXIOMS.umd INPUT.cnf CHALLENGE.umd` for SAT. Any path can be `-`; the two SAT inputs cannot both use stdin. Dumps do not have built-in `.zst` handling; an external pipeline can be used:

```sh
./build-axioms - | zstd -19 > axioms.umd.zst
zstd -dc axioms.umd.zst | ./print-dump -
```

`print-dump [-l N] FILE` renders a dump for inspection. The default level is `8`; `-h` and `--help` show usage (also for `build-axioms`). Levels are cumulative:

| Level | Additional presentation |
| --- | --- |
| 0 | Raw `out = f x y`, using `X`, `Y`, and `s<ID>`; last line reports the largest allocated ID. |
| 1 | Also name `true`, `false`, `challenge`; warn about duplicate names and IDs above `last_const`. Omit the last-ID line. |
| 2 | Use all symbol names; prefix each equation with `def` or `axiom`. |
| 3 | Expand unnamed definitions using prefix notation. |
| 4 | Use infix notation. |
| 5 | Compose projections into variables: `p0` → `X0`, `p0 Y` → `Y0`, `p0 p1` → `X10`. |
| 6 | Honor expected arities, including implicit `X,Y` arguments to bare function symbols. Describe exact independence equations in words. |
| 7 | Show context arguments as `(b0. body)`, interpret `bvar0` as the innermost variable, and remove one context level under `ctxLift`. Reset the context on the left of `ctxComp`, retaining it on the right; reset it in the argument of `ctxKeep`. |
| 8 | Interpret recognized context maps. Show `let b0 := value; body`; when the body is a variable, append assigned values to its context arguments. |

From level 2, the first equation for an output whose three RHS IDs are strictly smaller is a `def`; other equations are `axiom`. The built-in projections are never definitions. These labels describe the stored equations' shape, not their provenance or a verified distinction between admitted and proved facts.

Before an equation first exposes a named constant, the printer emits `declare TERM`, unless that equation introduces it with `def`. A later definition does not suppress an earlier declaration. The term uses the selected level's standalone notation, for example `declare (X && Y)` or `declare (all (b0. X b0))`. Built-in `X,Y`, automatic `s<ID>` names, and names hidden by the rendering do not receive declarations.

At levels 3–5 repeated prefix arguments are displayed once; infix applications retain both arguments. From level 6, arity metadata replaces this heuristic. Built-in projection applications are simplified. Unnamed symbols without definitions receive `s<ID>` names. Symbols above `last_const` always retain explicit names. Omitted definitions that were never expanded also produce a warning.

Infix applications have parentheses, except directly after a binder (pairs retain them). Free variables carry the current context arguments: `(X10 b0 b1)`. Without a context, `bvar0` and `ctxLift` retain their full names. At level 8, `b0. let u (b1. let v (b2. X10 b0 b1 b2))` becomes `b0. X10 b0 u v`; the projection suffix is preserved. Substituted values keep their original scope. Named definition heads retain their ordinary call notation, except that level 8 displays the head of the `let` definition as `(let b0 := X; Y b0)`. Its variable-body shortcut is suppressed there to keep the name being defined visible.

Level 8 recognizes maps built from `ctxId`, `ctxTail`, `ctxKeep R`, and `R ** S`. `ctxTail` drops the newest context entry; `ctxKeep R` preserves that entry and applies `R` to the older entries; composition processes `S` before `R`. For example, `X ** ctxKeep(ctxTail)` under `b0,b1` prints as `X b1`. Bound names and substituted values keep their identities after erasure, and new binders do not reuse names still in lexical scope. Maps reaching below the known stack, unrecognized or named map definitions, and bodies containing explicit low-level environment operations retain explicit composition. This processing is confined to level 8; no pair eta law is assumed.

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
