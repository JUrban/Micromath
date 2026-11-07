"""SAT requires only the fixed Boolean prefix, independently of later axioms."""
from pathlib import Path
import struct
import subprocess
import tempfile


def run(*args, ok=True):
    p = subprocess.run(list(map(str, args)), capture_output=True)
    assert (p.returncode == 0) == ok, (args, p.stdout, p.stderr)
    return p


def read_snapshot(path):
    data = path.read_bytes()
    last, count = struct.unpack_from("<QQ", data, 8)
    bodies = [struct.unpack_from("<4Q", data, 24 + 32*i) for i in range(count)]
    offset = 16 + 32*count
    assert data[:7] == b"MLMETA\0"
    version = data[7]
    assert version == 4
    offset += 8
    roles = struct.unpack_from("<3Q", data, offset)
    offset += 32
    tables = []
    for _ in range(2 + (version >= 2)):
        count, = struct.unpack_from("<Q", data, offset)
        offset += 8
        table = []
        for _ in range(count):
            symbol, length = struct.unpack_from("<QQ", data, offset)
            offset += 16
            table.append((symbol, data[offset:offset+length]))
            offset += length
        tables.append(table)
    if version >= 3:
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
    tables[0] = [(roles[i], name) for i, name in enumerate((b"true", b"false", b"challenge")[:2]) if roles[i]] + tables[0]
    if roles[2]: tables[0].append((roles[2], (b"true", b"false", b"challenge")[2]))
    assert offset == len(data)
    return last, bodies, tables


def write_snapshot(path, last, bodies, tables):
    roles = [next((s for s, n in tables[0] if n == name), 0)
             for name in (b"true", b"false", b"challenge")]
    ordinary = [(s,n) for s,n in tables[0] if n not in (b"true", b"false", b"challenge")]
    extension = b""
    for table in [ordinary, tables[1], tables[2] if len(tables)>2 else []]:
        extension += struct.pack("<Q", len(table))
        extension += b"".join(struct.pack("<QQ", s, len(n)) + n for s, n in table)
    syntax = tables[3] if len(tables)>3 else []
    extension += struct.pack('<Q', len(syntax))
    extension += b''.join(struct.pack('<QBB', *entry) for entry in syntax)
    for table in tables[4:6]:
        extension += struct.pack('<Q',len(table))
        extension += b''.join(struct.pack('<QQ',v,len(k))+k for v,k in table)
    data = b"MLMETA\0\4" + struct.pack("<QQ", last, len(bodies))
    data += b"".join(struct.pack("<4Q", *b) for b in bodies)
    data += struct.pack("<4Q", *roles, len(extension)) + extension
    path.write_bytes(data)


with tempfile.TemporaryDirectory(prefix="sat-foundation-") as directory:
    root = Path(directory)
    boolean, full, extension, bad = [root / name for name in
                                   ("boolean.dump", "full.dump", "extended.dump", "bad.dump")]
    run("./build-axioms", "--boolean", boolean)
    run("./build-axioms", full)
    last, bodies, tables = read_snapshot(boolean)
    full_last, full_bodies, _ = read_snapshot(full)
    assert last < full_last and bodies == full_bodies[:len(bodies)]
    assert {n.decode() for _, n in tables[0]} == {
        "X", "Y", "not", "and", "pair", "p0", "p1", "false", "true", "or", "implies"}
    printed = run("./print-dump", boolean, '--named', '--names', 'infix', '--terms', 'expanded').stdout
    assert sum(line.startswith(b"axiom ") for line in printed.splitlines()) == 10

    # An unrelated future opaque symbol and a harmless extra theorem must not
    # require adding its handle, axioms, or metadata derivations to SAT code.
    extra_tables = [tables[0] + [(last+1, b"futurePrimitive")], tables[1],
                    [(2**64 - 1, b"future.property")], *tables[3:]]
    write_snapshot(extension, last+1, bodies + [(last+1, last+1, 0, 1)], extra_tables)
    changed = list(bodies)
    h = changed[1]
    changed[1] = (1 if h[0] == 0 else 0, *h[1:])
    write_snapshot(bad, last, changed, tables)

    cnf, dump, lrat, model, proof = [root / name for name in
                                   ("input.cnf", "challenge.dump", "input.lrat", "model", "proof")]
    for foundation in (boolean, full, extension, bad):
        cnf.write_text("p cnf 1 2\n1 0\n-1 0\n")
        lrat.write_text("3 0 1 2 0\n")
        run("./sat/build-challenge", foundation, cnf, dump)
        if foundation == extension:
            assert read_snapshot(dump)[2][2] == [(2**64 - 1, b"future.property"), (1, b"sat.variables")]
            # Numeric properties are not symbol references, even at UINT64_MAX.
            assert not run("./print-dump", dump).stderr
        valid = foundation != bad
        p = run("./sat/prove-lrat", dump, lrat, proof, ok=valid)
        if valid:
            assert run("./check-solution", dump, proof).stdout == b"challenge proven\n"
            run("./build/tests/sat/prove-clauses", dump, proof)
            run("./build/tests/sat/check-clauses", dump, proof)
        else:
            assert b"Axiom lookup:" in p.stderr
        cnf.write_text("p cnf 1 1\n1 0\n")
        model.write_text("SAT\n1 0\n")
        run("./sat/build-challenge", foundation, cnf, dump)
        p = run("./sat/disprove-model", dump, model, proof, ok=valid)
        if valid:
            assert run("./check-solution", dump, proof).stdout == b"challenge disproven\n"
        else:
            assert b"Axiom lookup:" in p.stderr


    # Decoder failures must happen before either translator opens its output.
    cnf.write_text("p cnf 4 2\n1 2 3 4 0\n-1 0\n")
    run("./sat/build-challenge", boolean, cnf, dump)
    last, bodies, tables = read_snapshot(dump)
    assert tables[2] == [(4, b"sat.variables")]
    names = {name.decode(): symbol for symbol, name in tables[0]}
    defs = {h[0]: i for i, h in enumerate(bodies)
            if h[0] > max(h[1:])}
    malformed = []
    for count in (0, 2, 3, 5, 2**64 - 1):
        malformed.append((bodies, tables[:2] + [[(count, b"sat.variables")]]))
    malformed.append((bodies, tables[:2]))  # Old metadata: explicit rebuild diagnostic.
    malformed.append((bodies, tables[:2] + [[(4, b"sat.variables"), (4, b"sat.variables")]]))
    malformed.append((bodies, tables[:2] + [[(4, b"")]]))
    renamed = [(symbol, b"x5" if name == b"x4" else name) for symbol, name in tables[0]]
    malformed.append((bodies, [renamed, *tables[1:]]))
    # Wrong projection, self-reference, non-OR clause and unbalanced OR tree.
    for name, body in (
        ("x1", (names["x1"], names["p1"], 0, 0)),
        ("x1", (names["x1"], names["p0"], names["x1"], names["x1"])),
        ("cl1", (names["cl1"], names["and"], names["x1"], names["x2"])),
        ("cl1", (names["cl1"], names["or"], names["x1"], bodies[defs[names["cl1"]]][3])),
    ):
        changed = list(bodies)
        changed[defs[names[name]]] = body
        malformed.append((changed, tables))
    # A unit alias must denote one literal, not another clause tree.
    changed = list(bodies)
    changed[defs[names["cl2"]]] = (names["cl2"], 0, names["cl1"], names["cl1"])
    malformed.append((changed, tables))
    lrat.write_text("")
    model.write_text("1 2 3 4 0\n")
    for bad_bodies, bad_tables in malformed:
        write_snapshot(dump, last, bad_bodies, bad_tables)
        for tool, source in (("./sat/prove-lrat", lrat), ("./sat/disprove-model", model)):
            proof.write_bytes(b"preserve on invalid snapshot")
            result = run(tool, dump, source, proof, ok=False)
            assert result.stderr
            assert proof.read_bytes() == b"preserve on invalid snapshot"

    # A v1 copy still prints, but the minimal checker requires v4 roles.
    cnf.write_text("p cnf 2 2\n1 0\n-1 0\n")
    run("./sat/build-challenge", boolean, cnf, dump)
    lrat.write_text("3 0 1 2 0\n")
    run("./sat/prove-lrat", dump, lrat, proof)
    last, bodies, tables = read_snapshot(dump)
    printed = run("./print-dump", dump, '--named', '--names', 'infix', '--terms', 'expanded').stdout
    legacy = b"MLMETA\0\1" + struct.pack("<QQ", last, len(bodies))
    legacy += b"".join(struct.pack("<4Q", *h) for h in bodies)
    for table in tables[:2]:
        legacy += struct.pack("<Q", len(table))
        legacy += b"".join(struct.pack("<QQ", s, len(n)) + n for s,n in table)
    dump.write_bytes(legacy)
    assert run("./print-dump", dump, '--named', '--names', 'infix', '--terms', 'expanded').stdout == printed
    assert run("./check-solution", dump, proof, ok=False).stdout == b"invalid solution\n"
    result = run("./sat/prove-lrat", dump, lrat, root / "new.proof", ok=False)
    assert result.stderr
    print(f"Rejected {2*len(malformed)} malformed SAT imports; v1 prints but is rejected by the minimal checker.")


print("Boolean-only, full, and extended SAT foundations replayed; altered Boolean axioms rejected.")
