"""The independent Python demo and C builder agree on the exact axiom prefix."""
import runpy
import struct
import subprocess


demo = runpy.run_path('implementations/build_challenge.py')
for fragment in ('bool', 'context', 'equality', 'quantifiers', 'finitary', None):
    args = ['--fragment', fragment] if fragment else []
    data = subprocess.check_output(['./build-axioms', *args, '-'])
    assert data[:8] == b'MiMATH\0\4'
    last, count = struct.unpack_from('<QQ', data, 8)
    expected = demo['thms'][:count]
    assert len(expected) == count
    for i, row in enumerate(expected):
        actual = struct.unpack_from('<4Q', data, 24 + 32*i)
        assert actual == row, (fragment, i, actual, row)
    assert data[24:24 + 32*count] == b''.join(struct.pack('<4Q', *row) for row in expected)
    assert last == max(value for row in expected for value in row), fragment

print('All C axiom fragments match the Python prefix byte-for-byte, including symbol and theorem numbering.')
