"""M8's supplied challenge must have exactly the finitary kernel inventory."""
from pathlib import Path
import struct
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / 'build/four-color'
BUILDER = ROOT / 'definitions/build-four-color-finitary-challenge'


def run(*args, check=True):
    return subprocess.run(args, check=check, capture_output=True, timeout=30)


with tempfile.TemporaryDirectory(prefix='clean-challenge-', dir=BUILD) as directory:
    directory = Path(directory)
    axioms = directory / 'finitary.umd'
    challenge = directory / 'challenge.umd'
    repeated = directory / 'challenge-repeat.umd'
    run(ROOT / 'build-axioms', '--fragment', 'finitary', axioms)
    for path in (challenge, repeated):
        run(BUILDER, 'four-color-combinatorial', axioms, path)
    base = challenge.read_bytes()
    assert base == repeated.read_bytes()
    run(BUILDER, '--audit-combinatorial', challenge)
    statement = run(ROOT / 'print-dump', '--math', challenge).stdout.decode()
    assert statement.splitlines()[-1] == (
        'def challenge = allImpl (b0. mapEligible b0) (b0. mapColorable b0)')
    assert 'def (mapColorable X) = exists (b0. mapColoring X b0)' in statement

    def exporter(path, check=True):
        return run(BUILD / 'flip-certificate', '--batch-exclusions', '/dev/null',
                   directory / 'export', '--target', 'combinatorial',
                   '--challenge', path, '--prefix-only', check=check)

    exporter(challenge)
    assert (directory / 'export.umd').read_bytes() == base

    universe = directory / 'universe.umd'
    universe_challenge = directory / 'universe-challenge.umd'
    run(ROOT / 'build-axioms', '--universes', '1', universe)
    run(BUILDER, 'four-color-combinatorial', universe, universe_challenge)

    # Version 4 stores the slot count after the header and last symbol.
    # Insert an anonymous positive theorem while leaving all metadata intact.
    assert base[:8] == b'MiMATH\x00\x04'
    count = struct.unpack_from('<Q', base, 16)[0]
    end = 24 + 32 * count
    truth, _, selected = struct.unpack_from('<3Q', base, end)
    extra = struct.pack('<4Q', truth, selected, 0, 1)
    augmented = directory / 'augmented.umd'
    augmented.write_bytes(base[:16] + struct.pack('<Q', count + 1) + base[24:end] + extra + base[end:])

    # Keep the header, theorem count and all identifiers while changing a body.
    changed = directory / 'changed.umd'
    changed.write_bytes(base[:24] + extra + base[56:])
    for path in (universe_challenge, augmented, changed):
        assert run(BUILDER, '--audit-combinatorial', path, check=False).returncode
        assert exporter(path, check=False).returncode
print('Combinatorial challenge is reproducible and both entry points reject altered theorem inventories')
