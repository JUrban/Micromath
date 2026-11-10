"""Streaming slot inspection: distinguish symbols, sources, and destinations."""
from pathlib import Path
import shutil
import subprocess
import tempfile


def number(value):
    result = bytearray()
    while value >= 128:
        result.append((value & 127) | 128)
        value >>= 7
    result.append(value)
    return bytes(result)


def instruction(op, *args):
    return bytes([op]) + b''.join(map(number, args))


header = b'MiPROOF\1'
maximum = (1 << 64) - 1
with tempfile.TemporaryDirectory(prefix='proof-slots-') as directory:
    path = Path(directory)/'input.ump'

    def run(data, expected=None, stdin=False):
        path.write_bytes(data)
        result = subprocess.run(['./proof-slots', '-' if stdin else str(path)],
                                input=data if stdin else None, capture_output=True)
        if expected is None:
            assert result.returncode and result.stderr and not result.stdout, result
        else:
            assert result.returncode == 0 and result.stdout == expected, result

    cases = [
        (b'', b'none\n'),
        (instruction(1, maximum), b'none\n'),
        (instruction(5, maximum, 0), b'0\n'),
        (instruction(2, maximum, maximum, maximum, maximum, 17), b'17\n'),
        (instruction(3, maximum, maximum, 128), b'128\n'),
        (instruction(4, maximum, maximum, 65536), b'65536\n'),
        (instruction(5, 0, maximum), f'{maximum}\n'.encode()),
        # Every source position counts even when destinations are reused.
        *[(instruction(op, *[1000 if j == i else 3 for j in range(5)]), b'1000\n')
          for op in (6, 7) for i in range(5)],
    ]
    for body, expected in cases:
        run(header+body+b'\0', expected)
        run(header+body+b'\0', expected, stdin=True)
    combined = header+b''.join(body for body, _ in cases)+b'\0'
    run(combined, f'{maximum}\n'.encode())

    for bad in (b'', b'MLPROOF\1\0', b'MiPROOF\2\0', header, header+b'\xff',
                header+b'\x05\x01', header+b'\x05'+b'\x80'*10,
                header+b'\x05'+b'\xff'*9+b'\x02',
                header+b'\0garbage', header+b'\0\0'):
        run(bad)
    missing = subprocess.run(['./proof-slots', str(path.with_name('missing.ump'))], capture_output=True)
    assert missing.returncode and b'No such file' in missing.stderr and not missing.stdout
    for option in ('-h', '--help'):
        help_result = subprocess.run(['./proof-slots', option], capture_output=True)
        assert help_result.returncode == 0 and b'Usage:' in help_result.stdout

    if shutil.which('zstd'):
        compressed = subprocess.run(['zstd', '-q', '-c'], input=combined,
                                    capture_output=True, check=True).stdout
        zipped = path.with_suffix('.ump.zst')
        zipped.write_bytes(compressed)
        result = subprocess.run(['./proof-slots', str(zipped)], capture_output=True)
        assert result.returncode == 0 and result.stdout == f'{maximum}\n'.encode()
        # Decompression can deliver a whole proof before reporting a bad checksum.
        zipped.write_bytes(compressed[:-1]+bytes([compressed[-1] ^ 1]))
        result = subprocess.run(['./proof-slots', str(zipped)], capture_output=True)
        assert result.returncode and not result.stdout and result.stderr

print('Passed proof slot roles, large indices, stdin, malformed input, help, and compression checks.')
