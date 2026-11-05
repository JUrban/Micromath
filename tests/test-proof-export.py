"""Certificate reduction must preserve kernel derivations and final verdicts."""
import pathlib
import struct
import subprocess
import tempfile


def u64(n):
    return struct.pack("<Q", n)


def number(n):
    result = bytearray()
    while n >= 128:
        result.append((n & 127) | 128)
        n >>= 7
    return bytes(result) + bytes([n])


def op(code, *args):
    return bytes([code]) + b"".join(map(number, args))


def stream(*steps):
    return b"MLPROOF\1" + b"".join(steps) + b"\0"


def snapshot(body=(4, 0, 2, 1), extra=None, name=None):
    bodies = [(0, 0, 0, 0), body] + ([extra] if extra else [])
    names = []
    if name:
        names.append(name)
    extension = u64(len(names)) + b"".join(u64(s) + u64(len(n)) + n for s, n in names) + bytes(40)
    return (b"MLMETA\0\4" + u64(4) + u64(len(bodies)) + b"".join(struct.pack("<4Q", *b) for b in bodies)
            + struct.pack("<4Q", 2, 3, 4, len(extension)) + extension)


def instructions(data):
    assert data[:8] == b"MLPROOF\1"
    pos, result = 8, []
    while data[pos]:
        code = data[pos]
        pos += 1
        count = {1: 1, 2: 5, 3: 3, 4: 3, 5: 2, 6: 5, 7: 5}[code]
        args = []
        for _ in range(count):
            value, shift = 0, 0
            while True:
                b = data[pos]
                pos += 1
                value |= (b & 127) << shift
                if not b & 128:
                    break
                shift += 7
            args.append(value)
        result.append((code, args))
    assert pos == len(data) - 1
    return result


with tempfile.TemporaryDirectory(prefix="mini-logic-export-") as directory:
    root = pathlib.Path(directory)
    challenge, raw, optimized, again = [root / n for n in ("challenge.dump", "raw.proof", "optimized.proof", "again.proof")]
    checks = 0

    def check(dump, steps, verdict="challenge proven"):
        global checks
        challenge.write_bytes(dump)
        raw.write_bytes(stream(*steps))
        result = subprocess.run(["./build/tests/optimize-proof", str(challenge), str(raw), str(optimized)], capture_output=True)
        assert result.returncode == 0, result.stderr
        for path in (raw, optimized):
            checked = subprocess.run(["./check-solution", str(challenge), str(path)], capture_output=True)
            assert checked.stdout == (verdict + "\n").encode(), checked
            assert (checked.returncode == 0) == (verdict != "invalid solution")
        # Even a valid derivation with the wrong final goal must stay a valid
        # derivation. Replaying it through the optimizer checks all its rules.
        result = subprocess.run(["./build/tests/optimize-proof", str(challenge), str(optimized), str(again)], capture_output=True)
        assert result.returncode == 0, result.stderr
        checks += 1
        return instructions(optimized.read_bytes())

    positive = [op(5, 2, 2), op(5, 1, 3), op(3, 2, 1, 4), op(7, 1, 2, 3, 4, 5)]
    finish = [op(3, 0, 1, 7), op(4, 0, 1, 8), op(5, 2, 9), op(6, 5, 7, 8, 9, 5)]
    check(snapshot(), positive)
    # Overwrite a source theorem, and reuse an equation after its original
    # scratch slot has been overwritten by a different equation.
    check(snapshot(), positive[:-1] + [op(7, 1, 2, 3, 4, 1)])
    dead = [op(1, 5), op(2, 6, 2, 0, 1, 20), op(5, 99, 21)]
    kept = check(snapshot(), dead + positive + [op(5, 99, 5)] + positive + finish)
    assert all(code not in (1, 2) for code, _ in kept)
    assert len(kept) < len(dead + positive + [op(5, 99, 5)] + positive + finish)

    # A live definition is renumbered when an unused symbol before it drops.
    definitions = [op(1, 5), op(2, 6, 0, 2, 1, 20)]
    via_definition = positive[:-1] + [op(7, 20, 2, 3, 4, 21), op(7, 1, 2, 3, 20, 22),
                                     op(3, 0, 1, 7), op(4, 0, 1, 8), op(6, 22, 7, 8, 21, 5)]
    kept = check(snapshot(), definitions + via_definition)
    assert [a[0] for code, a in kept if code == 2] == [5]

    # A symbol needed only as an arbitrary argument needs no defining equation.
    counterexample = [op(3, 6, 3, 2), op(4, 6, 3, 3), op(7, 1, 2, 3, 3, 4)]
    alias_y = snapshot((4, 1, 0, 1))
    kept = check(alias_y, definitions + counterexample, "challenge disproven")
    assert [(code, a) for code, a in kept if code in (1, 2)] == [(1, [5])]
    # Future symbols can occur before allocation; OPAQUE does not change the
    # last proven fact. Reordering and renaming must handle both properties.
    kept = check(alias_y, counterexample + [op(1, 5), op(1, 6)], "challenge disproven")
    assert (1, [5]) in kept and (1, [6]) not in kept

    # Symbols mentioned by initial theorems or metadata must keep their IDs.
    for dump in (snapshot(extra=(6, 6, 0, 1)), snapshot(name=(6, b"future"))):
        kept = check(dump, definitions + via_definition)
        assert (1, [5]) in kept
        assert [a[0] for code, a in kept if code == 2] == [6]

    # Reusing the goal from the snapshot still has to emit a final kernel step.
    initial = snapshot(extra=(2, 4, 0, 1))
    kept = check(initial, [op(3, 0, 1, 7), op(4, 0, 1, 8), op(5, 2, 9), op(6, 2, 7, 8, 9, 5)])
    assert kept
    check(snapshot(), positive + [op(5, 99, 5)], "invalid solution")
    check(snapshot(), [op(6, 999999, 999999, 999999, 999999, 7)], "invalid solution")
    check(snapshot(), [op(5, 2**64 - 1, 17)], "invalid solution")

    # Many overwritten scratch results exercise sharing, hash-table growth
    # and dead-code removal without retaining thousands of checker slots.
    noise = [op(5, i, 20) for i in range(5, 5000)]
    kept = check(snapshot(), noise + positive)
    assert len(kept) <= len(positive)
    # Adjacent-symbol alias chains must not all collide in the fact table.
    chain = [op(2, i, i - 1, 0, 1, 20) for i in range(5, 5005)]
    kept = check(snapshot(), chain + positive)
    assert all(code not in (1, 2) for code, _ in kept)
    assert len(kept) <= len(positive)

    # Every definition is needed, but only its immediate successor needs it.
    # Declaration scheduling must keep replay residency bounded rather than
    # loading all 2,000 definition theorems before the first substitution.
    chain = [op(5, 0, 7), op(5, 1, 8), op(5, 2, 21)]
    previous = 2
    for symbol in range(5, 2005):
        chain += [op(2, symbol, previous, 0, 1, 20), op(7, 20, 7, 8, 21, 21)]
        previous = symbol
    chain.append(op(7, 2, 7, 8, 21, 22))
    kept = check(snapshot(extra=(4, previous, 0, 1)), chain)
    assert sum(code == 2 for code, _ in kept) == 2000
    assert max(args[-1] for code, args in kept if code != 1) < 16

    challenge.write_bytes(snapshot())
    for bad in [b"", stream(), stream(*positive)[:-1], stream(*positive) + b"extra",
                stream(op(7, 1, 0, 0, 0, 2)), stream(op(8))]:
        raw.write_bytes(bad)
        result = subprocess.run(["./build/tests/optimize-proof", str(challenge), str(raw), str(optimized)], capture_output=True)
        assert result.returncode != 0
        checked = subprocess.run(["./check-solution", str(challenge), str(optimized)], capture_output=True)
        assert checked.returncode != 0 and checked.stdout == b"invalid solution\n"
    print(f"Passed {checks} proof-optimizer scenarios and malformed-input checks.")
