# TPTP to Micromath

This directory translates untyped TPTP CNF/FOF problems into Micromath
challenges and replays Vampire refutations exported by Isinglass. The example
below uses the bundled equality problem; replace the Vampire and Isinglass
paths with your local installations.

```sh
make build-axioms tptp/build-challenge tptp/prove-ir check-solution
mkdir -p build/tptp
./build-axioms --fragment quantifiers build/tptp/axioms.umd

input=tptp/examples/local/equality.p
./tptp/build-challenge build/tptp/axioms.umd "$input" build/tptp/challenge.umd
/vampire/build/vampire --proof tptp --newcnf off --avatar on \
    --include tptp/examples -t 15 "$input" > build/tptp/proof.tstp
swipl -q -s tptp/export-ir.pl -- /isinglass \
    < build/tptp/proof.tstp > build/tptp/proof.mir
./tptp/prove-ir build/tptp/challenge.umd build/tptp/proof.mir build/tptp/solution.ump
./check-solution build/tptp/challenge.umd build/tptp/solution.ump
```

The last command should print `challenge proven`. The challenge is built from
the original problem, while the proof file is an untrusted certificate: Vampire
and Isinglass do not add assumptions to Micromath. The replay exports a proof
checked independently by `check-solution`. The C challenge builder and checker
do not require Vampire or SWI-Prolog.

The saved TPTP campaign covered **17,603 CNF and FOF problems** using Vampire
in CASC mode. Vampire found **11,495 refutations**; Isinglass translated
**11,146**, leaving 349 without an Isinglass translation. Micromath initially
checked 10,408 during the campaign. After translation fixes, the complete
saved set of 11,146 Isinglass proofs was replayed and independently checked;
**all 11,146 passed**.

Recorded CPU time for the full saved set was approximately:

| Stage | CPU time |
| --- | ---: |
| Isinglass export | 5,277 seconds (1 h 28 min) |
| Micromath challenge import and proof generation | 4,922 seconds (about 1 h 22 min) |
| Independent Micromath checking | 527 seconds (about 9 min) |

These are campaign totals, not isolated performance benchmarks. The corpus
audit records further validation and implementation measurements in
[`audit-largest-full-corpus-2026-11-09.json`](audit-largest-full-corpus-2026-11-09.json),
[`audit-translator-quality-2026-11-09.json`](audit-translator-quality-2026-11-09.json),
and [`audit-replay-structure-2026-11-09.json`](audit-replay-structure-2026-11-09.json).

## More detail

- [Encoding](Encoding.md): supported input syntax, symbol interpretation,
  domain premises, and challenge construction.
- [IR and replay](IR.md): Isinglass proof format, replay phases, ownership,
  and implementation boundaries.
- [Coverage](Coverage.md): supported proof forms and the current restrictions.
- `make check-tptp-ir`: run saved encoding, replay, definition, Skolem,
  equality-rewrite, and AVATAR tests. The suite uses saved fixtures and does
  not require Vampire or SWI-Prolog.
