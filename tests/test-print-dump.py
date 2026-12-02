"""Integration checks for the declaration writer and independent reader."""
import pathlib
import struct
import subprocess
import tempfile


def run(*args, data=None):
    return subprocess.run(args, input=data, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, check=True).stdout


with tempfile.TemporaryDirectory(prefix="mini-logic-dump-") as directory:
    dump = pathlib.Path(directory) / "axioms.umd"
    assert run("./build-axioms", str(dump)) == b""
    data = dump.read_bytes()
    assert run("./build-axioms", "-") == data
    for mode in ["infix", "expanded", "raw"]:
        result = subprocess.run(["./print-dump", str(dump), '--named', '--terms', 'classified' if mode=='raw' else 'expanded', '--names', 'infix' if mode=='infix' else 'all'], capture_output=True)
        assert result.returncode == 0 and not result.stderr
        expected = run("./print-dump", str(dump), '--named', '--terms', 'classified' if mode=='raw' else 'expanded', '--names', 'infix' if mode=='infix' else 'all')
        assert expected
        assert all(line.startswith((b"def ", b"axiom ", b"declare ")) for line in expected.splitlines())
        assert run("./print-dump", "-", '--named', '--terms', 'classified' if mode=='raw' else 'expanded', '--names', 'infix' if mode=='infix' else 'all', data=data) == expected
    expanded = run("./print-dump", str(dump), '--named', '--names', 'infix', '--terms', 'expanded')
    assert run("./print-dump", str(dump)) == run("./print-dump", str(dump), '--math')
    contextual = run("./print-dump", str(dump)).decode()
    assert "axiom X = (X ** ctxId)\n" in contextual
    assert "axiom 1 = singleton 0\n" in contextual
    assert "axiom (X = X)\n" in contextual
    named_contextual = run("./print-dump", '--math', '--no-numbers', str(dump)).decode()
    assert "axiom true = singleton false\n" in named_contextual
    assert "axiom (Y ∈ (upair X0 X1)) = ((Y = X0) || (Y = X1))\n" in contextual
    assert ("axiom (Y ∈ (iunion X0 (b0. X1 b0))) = "
            "existsAnd (b0. b0 ∈ X0) (b0. Y ∈ (X1 b0))\n") in contextual
    prefix = run("./print-dump", str(dump), '--named', '--terms', 'expanded')
    assert b"def roundBool = ite X (pair true false)\n" in prefix
    assert b"axiom true = eq X\n" in prefix
    assert "∈".encode() in expanded and "∈".encode() not in prefix
    # Standalone reader must reject partial snapshots, trailing bytes, and
    # unknown modes, with no partial theorem output.
    for bad in [b"", data[:7], data[:16], data[:-1], data + b"extra",
                b"MiPROOF\1\0", b"p cnf 1 1\n1 0\n", b"MiMATH\0\5" + data[8:]]:
        result = subprocess.run(["./print-dump", "-"], input=bad, capture_output=True)
        assert result.returncode != 0 and not result.stdout and result.stderr
    for invalid_mode in ["unknown", "expended", "expanded-prefix"]:
        result = subprocess.run(["./print-dump", str(dump), invalid_mode], capture_output=True)
        assert result.returncode != 0 and not result.stdout
    assert b"Usage: print-dump [OPTIONS] FILE" in run("./print-dump", "--help")
    assert b"Usage: build-axioms [--fragment NAME] [--universes N|w|V] FILE" in run("./build-axioms", "--help")
    for args in [[], [str(dump), '--named', '--names', 'infix', '--terms', 'expanded'], ["dump", str(dump)]]:
        result = subprocess.run(["./build-axioms", *args], capture_output=True)
        assert result.returncode != 0 and not result.stdout and result.stderr
        assert dump.read_bytes() == data

    # A sparse snapshot can mention future symbols in any theorem field or
    # only in metadata. Never inline them, even if they look like definitions.
    def u64(n):
        return struct.pack("<Q", n)

    def table(entries):
        return u64(len(entries)) + b"".join(
            u64(symbol) + u64(len(text)) + text for symbol, text in entries)

    maximum = 2**64 - 1
    bodies = [(0, 0, 0, 0), (5, 2, 0, 1), (3, 2, 5, 5),
              (3, 6, 7, maximum)]
    names = [(0, b"X"), (1, b"Y"), (2, b"f"), (3, b"g"),
             (6, b"futureOp"), (8, b"metadataOnly"), (9, b"infixOnly")]
    extra_prefix = (b"MiMATH\0\1" + u64(3) + u64(len(bodies))
             + b"".join(struct.pack("<4Q", *body) for body in bodies)
             + table(names))
    operators = [(6, b" @@ "), (9, b" !! ")]
    # The infix-only entry s10 has no explicit name. Prefix/raw ignore its
    # formatting, but the boundary check must still include it.
    warning = (b"Warning: symbols above kernel last_const (3): s5, futureOp, "
               b"s7, metadataOnly, infixOnly, s10, s18446744073709551615\n")
    for mode in ["infix", "expanded", "raw"]:
        mode_data = extra_prefix + table(operators + [(10, b" ?? ")])
        mode_warning = warning
        if mode == "infix":
            # Infix metadata normally requires explicit names.
            mode_data = extra_prefix + table(operators)
            mode_warning = warning.replace(b", s10", b"")
        dump.write_bytes(mode_data)
        expected = (b"declare f\ndef s5 = f X Y\ndeclare g\naxiom g = f s5 s5\ndeclare futureOp\naxiom g = futureOp s7 s18446744073709551615\n"
                    if mode == "raw" else
                    b"declare f\ndef s5 = f\ndeclare g\naxiom g = f s5\ndeclare futureOp\naxiom g = futureOp s7 s18446744073709551615\n")
        for source in [str(dump), "-"]:
            result = subprocess.run(["./print-dump", source, '--named', '--terms', 'classified' if mode=='raw' else 'expanded', '--names', 'infix' if mode=='infix' else 'all'],
                                    input=mode_data if source == "-" else None,
                                    capture_output=True)
            assert result.returncode == 0, result.stderr
            assert result.stdout == expected, result.stdout
            assert result.stderr == mode_warning, result.stderr

print("Dump reader checks passed, including nonfatal extra-symbol warnings and explicit names.")
