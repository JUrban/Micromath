"""Tiny journal extraction tests; no large certificate or producer run required."""
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TOOL = ROOT / 'prover/four-color/experiment/extract-proof.py'


with tempfile.TemporaryDirectory(prefix='four-color-extract-') as temporary:
    directory = Path(temporary)
    # Deliberately reverse filename order. The last chunk represents final
    # assembly and is absent from latest.json, but present in complete.json.
    pieces = [('chunk-z.zst', b'proof prefix\n' * 30000),
              ('chunk-a.zst', b'final assembly\n')]
    rows = []
    for name, raw in pieces:
        compressed = subprocess.run(['zstd', '-q', '-c'], input=raw,
                                    capture_output=True, check=True).stdout
        (directory / name).write_bytes(compressed)
        rows.append(dict(name=name, bytes=len(raw), sha256=hashlib.sha256(compressed).hexdigest()))
    value = dict(checked=True, chunks=rows, bytes=sum(row['bytes'] for row in rows))
    complete = directory / 'complete.json'
    def write():
        complete.write_text(json.dumps(value))
    write()
    (directory / 'latest.json').write_text(json.dumps(dict(chunks=rows[:1])))
    (directory / 'chunk-unused.zst').write_bytes(b'uncommitted junk')
    output = directory / 'proof.ump'
    def run(success=False, message=None):
        result = subprocess.run([sys.executable, TOOL, directory, '-o', output],
                                capture_output=True, text=True, timeout=10)
        assert (result.returncode == 0) == success, result.stderr
        assert 'Traceback' not in result.stderr, result.stderr
        if message:
            assert message in result.stderr, result.stderr
        assert not list(directory.glob('.proof.ump.*.part')), 'partial file leaked'
        return result
    result = run(True)
    expected = b''.join(raw for _, raw in pieces)
    assert output.read_bytes() == expected
    assert hashlib.sha256(expected).hexdigest() in result.stdout
    run(message='refusing to overwrite')
    assert output.read_bytes() == expected
    output.unlink()
    with (directory / '.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        run(message='journal is in use')
    value['checked'] = False; write(); run(message='completed, checked run')
    value['checked'] = True
    value['bytes'] += 1; write(); run(message='do not add up'); value['bytes'] -= 1
    rows[1]['bytes'] += 1; value['bytes'] += 1; write()
    run(message='size mismatch')
    rows[1]['bytes'] -= 1; value['bytes'] -= 1
    original = rows[1]['name']; rows[1]['name'] = '../escape'; write()
    run(message='unsafe or duplicate'); rows[1]['name'] = original
    write()
    (directory / rows[1]['name']).write_bytes(b'corrupt')
    run(message='SHA-256 mismatch')
    rows[1]['sha256'] = hashlib.sha256(b'corrupt').hexdigest(); write()
    run(message='could not decompress')
    complete.unlink(); run(message='complete.json')
    assert not output.exists()
print('Proof extraction: manifest order, final tail, hashes, sizes, corruption, lock and no-overwrite checks passed.')
