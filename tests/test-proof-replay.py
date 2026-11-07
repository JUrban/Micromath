"""Independent fixtures for the proof protocol and final-fact policy."""
import pathlib
import struct
import subprocess
import tempfile


def u64(n):
    return struct.pack("<Q", n)


def varint(n):
    result = bytearray()
    while n >= 128:
        result.append((n & 127) | 128)
        n >>= 7
    result.append(n)
    return bytes(result)


def op(code, *args):
    return bytes([code]) + b"".join(map(varint, args))


def stream(*steps):
    return b"MLPROOF\1" + b"".join(steps) + b"\0"


def snapshot(body, roles=(2, 3, 4), names=()):
    # Role IDs are independent of the optional display-name table.
    extension = (u64(len(names)) + b"".join(u64(s) + u64(len(n)) + n for s, n in names)
                 + bytes(5 * 8))
    return (b"MLMETA\0\4" + u64(4) + u64(2) + bytes(32) + struct.pack("<4Q", *body)
            + struct.pack("<4Q", *roles, len(extension)) + extension)


with tempfile.TemporaryDirectory(prefix="mini-logic-replay-") as directory:
    root = pathlib.Path(directory)
    challenge, solution = root / "challenge.dump", root / "solution.proof"
    constant = snapshot((4, 0, 2, 1))  # challenge = X(true,Y)
    alias_x = snapshot((4, 0, 0, 1))
    alias_y = snapshot((4, 1, 0, 1))
    positive = [op(5, 2, 2), op(5, 1, 3), op(3, 2, 1, 4),
                op(7, 1, 2, 3, 4, 5)]
    checks = 0

    def check(dump, proof, expected="invalid solution"):
        global checks
        challenge.write_bytes(dump)
        solution.write_bytes(proof)
        result = subprocess.run(["./check-solution", str(challenge), str(solution)],
                                capture_output=True)
        assert result.stdout == (expected + "\n").encode(), (result, expected)
        assert (result.returncode == 0) == (expected != "invalid solution"), result
        checks += 1

    check(constant, stream(*positive), "challenge proven")
    # Every remaining opcode, and overwriting the source/destination theorem.
    extension = [op(1, 5), op(2, 6, 4, 0, 1, 6),
                 op(3, 0, 1, 7), op(4, 0, 1, 8), op(5, 2, 9),
                 op(6, 5, 7, 8, 9, 5)]
    check(constant, stream(*positive, *extension), "challenge proven")
    # A counterexample may use arbitrary arguments, including future symbols.
    for a in [0, 1, 123, 2**64 - 1]:
        counterexample = [op(3, a, 3, 2), op(4, a, 3, 3), op(7, 1, 2, 3, 3, 4)]
        check(alias_y, stream(*counterexample), "challenge disproven")
    # A true instance is insufficient to prove a universally stated challenge.
    instance = [op(3, 2, 1, 2), op(4, 2, 1, 3), op(7, 1, 2, 3, 2, 4)]
    check(alias_x, stream(*instance))
    check(constant, stream(*positive, op(5, 2, 6)))  # Only the last fact counts.
    check(constant, stream(op(5, 2, 2)))
    check(constant, stream(op(7, 1, 0, 0, 0, 2)))  # Invalid premises.
    check(constant, stream(*positive, op(7, 1, 0, 0, 0, 2)))
    check(constant, stream(*positive, op(2, 4, 0, 0, 1, 8)))  # Not fresh.
    check(constant, stream(op(2, 5, 99, 0, 1, 8), *positive))  # Future dependency.
    check(constant, stream(op(1, 99), *positive))  # Wrong fresh-symbol ID.
    check(constant, stream(op(8, 2, 4, 0, 1, 2)))  # No admission opcode.
    valid = stream(*positive)
    for malformed in [b"", stream(), b"MLPROOF\2\0", valid[:-1], valid + b"extra",
                      b"MLPROOF\1\5" + b"\xff" * 10,
                      b"MLPROOF\1\5" + b"\x80" * 9 + b"\2",
                      valid[:-1] + b"\xff\0"]:
        check(constant, malformed)
    for length in range(len(valid)):
        check(constant, valid[:length])
    for bad_dump in [b"", constant[:-1], constant + b"extra",
                     snapshot((4, 4, 0, 1)),  # No actual challenge definition.
                     snapshot((4, 0, 2, 1), (2, 3, 0)),
                     snapshot((4, 0, 2, 1), (2, 2, 4)),
                     snapshot((4, 0, 2, 1), (1, 3, 4))]:
        check(bad_dump, valid)

    # Presentation metadata, including reserved names and future IDs, has
    # no authority over semantic roles. The checker skips it without parsing.
    for name in (b"true", b"false", b"challenge"):
        check(snapshot((4, 0, 2, 1), names=[(5, name), (2, name)]), valid, "challenge proven")
    no_roles = snapshot((4, 0, 2, 1), (0, 0, 0),
                        [(2,b"true"),(3,b"false"),(4,b"challenge")])
    check(no_roles, valid)
    # Malformed extension contents are irrelevant to the checker; framing is not.
    prefix = constant[:88+24]
    check(prefix + u64(3) + b"abc", valid, "challenge proven")
    check(prefix + u64(4) + b"abc", valid)
    check(prefix + u64(2) + b"abc", valid)
    check(prefix + u64(2**64-1) + b"abc", valid)
    # Legacy headers are supported by the general loader, not the checker.
    check(b"MLMETA\0\3" + constant[8:88] + bytes(32), valid)

    define_alias = stream(op(2, 5, 4, 0, 1, 2))
    for roles in ((5,3,4),(2,5,4),(2,3,5)):
        check(snapshot((4, 0, 0, 1), roles), define_alias)
    check(snapshot((5, 0, 2, 1), (2,3,5)), valid)

    # A universal X=Y conclusion needs no named semantic roles. Start with
    # actual Boolean axioms plus true=false; the proof derives X=false=Y.
    subprocess.run(["./build/tests/prove-inconsistency", str(challenge), str(solution)], check=True)
    inconsistent, contradiction = challenge.read_bytes(), solution.read_bytes()
    check(inconsistent, contradiction, "Inconsistency proven!")  # No challenge name.
    count, = struct.unpack_from("<Q", inconsistent, 16)
    kernel_end = 24 + 32 * count
    nameless = inconsistent[:kernel_end] + bytes(24) + u64(48) + bytes(48)
    check(nameless, contradiction, "Inconsistency proven!")
    # Even arbitrary optional metadata does not affect an inconsistency verdict.
    irrelevant = inconsistent[:kernel_end] + bytes(24) + u64(3) + b"abc"
    check(irrelevant, contradiction, "Inconsistency proven!")
    # Restore consistency by replacing just the extra axiom with reflexivity.
    repaired = bytearray(nameless)
    extra = 24 + 32 * (count - 1)
    truth, falsity, _, _ = struct.unpack_from("<4Q", repaired, extra)
    struct.pack_into("<4Q", repaired, extra, truth, truth, 0, 1)
    check(repaired, contradiction)
    check(nameless, contradiction[:-1])
    check(nameless, contradiction + b"extra")
    check(nameless, contradiction[:-1] + b"\xff\0")  # Invalid instruction after X=Y.
    check(nameless, contradiction[:-1] + op(5, 0, count) + b"\0")  # Final fact must be X=Y.
    check(nameless, stream(op(4, 2, 0, count)))  # X=Y(2,X) is just a projection.
    check(nameless, stream())  # A dump alone is not a proof.

    # The real statement builder must only append fresh definitions; all
    # original axioms, symbol numbers, names and notation survive unchanged.
    axioms = root / "axioms.dump"
    subprocess.run(["./build-axioms", str(axioms)], check=True)
    subprocess.run(["./definitions/build-cantor-bernstein-challenge", str(axioms), str(challenge)], check=True)

    # Files, stdin, and stdout must produce the exact same challenge dump.
    builder = "./definitions/build-cantor-bernstein-challenge"
    expected = challenge.read_bytes()
    for source, destination in (("-", str(challenge)), (str(axioms), "-"), ("-", "-")):
        result = subprocess.run([builder, source, destination],
                                input=axioms.read_bytes() if source == "-" else None,
                                capture_output=True, check=True)
        assert not result.stderr
        assert (result.stdout if destination == "-" else challenge.read_bytes()) == expected
        if destination != "-":
            assert not result.stdout
    for bad in (b"", axioms.read_bytes()[:-1], axioms.read_bytes() + b"trailing"):
        result = subprocess.run([builder, "-", "-"], input=bad, capture_output=True)
        assert result.returncode and result.stderr and not result.stdout
    for flag in ("-h", "--help"):
        result = subprocess.run([builder, flag], capture_output=True, check=True)
        assert b"Usage: definitions/build-cantor-bernstein-challenge" in result.stdout and not result.stderr

    def read_dump(path):
        data = path.read_bytes()
        last, count = struct.unpack_from("<2Q", data, 8)
        bodies = [struct.unpack_from("<4Q", data, 24 + 32 * i) for i in range(count)]
        offset = 16 + 32 * count
        assert data[:8] == b"MLMETA\0\4"
        offset += 8
        roles = struct.unpack_from("<3Q", data, offset)
        offset += 32
        tables = []
        for _ in range(3):
            count, = struct.unpack_from("<Q", data, offset)
            offset += 8
            entries = []
            for _ in range(count):
                symbol, length = struct.unpack_from("<2Q", data, offset)
                offset += 16
                entries.append((symbol, data[offset:offset + length]))
                offset += length
            tables.append(entries)
        count, = struct.unpack_from('<Q', data, offset)
        offset += 8
        tables.append([struct.unpack_from('<QBB', data, offset + 10*i) for i in range(count)])
        offset += 10*count
        for _ in range(2):
            count, = struct.unpack_from('<Q', data, offset)
            offset += 8
            identifiers = []
            for _ in range(count):
                value, length = struct.unpack_from('<QQ', data, offset)
                offset += 16
                identifiers.append((value, data[offset:offset+length]))
                offset += length
            tables.append(identifiers)
        tables[0] = [(roles[i], name) for i, name in enumerate((b"true", b"false")) if roles[i]] + tables[0]
        if roles[2]: tables[0].append((roles[2], b"challenge"))
        assert offset == len(data)
        return last, bodies, tables

    old_last, old_bodies, old_tables = read_dump(axioms)
    last, bodies, tables = read_dump(challenge)
    assert bodies[:len(old_bodies)] == old_bodies
    additions = bodies[len(old_bodies):]
    assert len(additions) == last - old_last > 0
    for expected, (out, f, x, y) in enumerate(additions, old_last + 1):
        assert out == expected and max(f, x, y) < out
    assert tables[0][:len(old_tables[0])] == old_tables[0]
    assert tables[0][-1] == (last, b"challenge") and tables[1] == old_tables[1]
    assert all(s > old_last for s, _ in tables[0][len(old_tables[0]):])
    assert [name for _, name in tables[0][len(old_tables[0]):]] == [
        b"relation", b"function", b"inverse", b"injectiveFun", b"domain", b"funImage", b"challenge"]
    for mode in ["infix", "expanded"]:
        printed = subprocess.run(["./print-dump", str(challenge), '--named', '--terms', 'classified' if mode=='raw' else 'expanded', '--names', 'infix' if mode=='infix' else 'all'],
                                 capture_output=True, check=True)
        assert not printed.stderr
        lines = printed.stdout.splitlines()
        assert lines[-7].startswith(b"def relation = ")
        assert lines[-6].startswith(b"def function = ")
        assert lines[-6].count(b"allImpl") == 1
        assert b"(p0 bvar0)" in lines[-6] and b"(p1 bvar0)" in lines[-6]
        assert lines[-3] == b"def domain = image X (p0 bvar0)"
        assert lines[-2] == b"def funImage = image X (p1 bvar0)"
        if mode == "infix":
            assert lines[-5] == b"def inverse = image X ((p1 bvar0), (p0 bvar0))"
            assert lines[-4] == b"def injectiveFun = ((function X) && (function (inverse X)))"
            assert lines[-1].decode() == (
                "def challenge = ((((injectiveFun X) && (injectiveFun Y)) && "
                "(((domain X) ⊆ (funImage Y)) && ((domain Y) ⊆ (funImage X)))) => "
                "(exists ((injectiveFun bvar0) && (((domain bvar0) = (ctxLift (domain X))) && "
                "((funImage bvar0) = (ctxLift (domain Y)))))))")
        else:
            assert lines[-5] == b"def inverse = image X (pair (p1 bvar0) (p0 bvar0))"
            assert lines[-4] == b"def injectiveFun = and (function X) (function (inverse X))"
            assert lines[-1] == (
                b"def challenge = implies (and (and (injectiveFun X) (injectiveFun Y)) "
                b"(and (subset (domain X) (funImage Y)) (subset (domain Y) (funImage X)))) "
                b"(exists (and (injectiveFun bvar0) (and (eq (domain bvar0) (ctxLift (domain X))) "
                b"(eq (funImage bvar0) (ctxLift (domain Y))))))")
    print(f"Passed {checks} replay checks and definition-only challenge checks.")
