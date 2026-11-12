"""Independent Python and C builders agree through the complete CB challenge."""
import runpy
import struct
import subprocess
import tempfile
import sys
from pathlib import Path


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

# Logical equivalence is insufficient: certificates refer to numeric symbols
# and theorem slots. Compare the entire kernel prefix and semantic roles.
with tempfile.TemporaryDirectory(prefix='python-cb-') as directory:
    root=Path(directory)
    axioms, challenge, python_challenge, proof = [root/name for name in
        ('axioms.umd','challenge.umd','python.umd','proof.ump')]
    subprocess.run(['./build-axioms',axioms],check=True)
    subprocess.run(['./definitions/build-cantor-bernstein-challenge',axioms,challenge],check=True)
    with python_challenge.open('wb') as stream:
        demo['dump_challenge'](stream)
    c=challenge.read_bytes()
    python=python_challenge.read_bytes()
    prefix_size=24+32*len(demo['thms'])+24
    assert c[:prefix_size]==python[:prefix_size], 'CB kernel data or roles differ'
    assert python[prefix_size:]==struct.pack('<Q',0), 'empty metadata length'
    for options in ([], ['--inverse-proof'], ['--raw']):
        subprocess.run(['./prover/prove-cantor-bernstein',challenge,proof,*options],
                       check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        for dump in (challenge,python_challenge):
            result=subprocess.check_output(['./check-solution',dump,proof])
            assert result==b'challenge proven\n', result
    # The standalone checker needs only the kernel prefix and role IDs.
    challenge.write_bytes(python)
    with proof.open('rb') as stream:
        result=subprocess.check_output(
            [sys.executable,str(Path('implementations/check.py').resolve())],
            cwd=root,stdin=stream)
    assert result==b'challenge proven\n', result
print('Complete Python CB prefix matches C; both dumps accept optimized, inverse, and raw proofs.')
