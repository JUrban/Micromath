"""Exercise the real Make rules in a tiny isolated tree, without rebuilding math."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

root = Path(__file__).resolve().parents[1]
with tempfile.TemporaryDirectory(prefix='micromath-build-flags-') as tmp:
    tree = Path(tmp)
    for directory in ['tools', 'tests', 'prover/jordan']:
        (tree / directory).mkdir(parents=True)
    for name in ['Makefile', 'tools/build-flags.mk']:
        shutil.copyfile(root / name, tree / name)
    (tree / 'tests/Makefile').write_text('''fixture: build/kernel.o build/prover/jordan/path-parity.o build/main.o
\t$(CC) $(CFLAGS) $^ -o $@
''')
    (tree / 'value.h').write_text('#define VALUE 7\n')
    (tree / 'kernel.c').write_text('''int core_optimized(void) {
#ifdef __OPTIMIZE__
return 1;
#else
return 0;
#endif
}
''')
    proof = tree / 'prover/jordan/path-parity.c'
    proof.write_text('''#include "value.h"
int proof_optimized(void) {
#ifdef __OPTIMIZE__
return VALUE;
#else
return 0;
#endif
}
''')
    (tree / 'main.c').write_text('''#include <stdio.h>
int core_optimized(void); int proof_optimized(void);
int main(void) {printf("%d %d\\n",core_optimized(),proof_optimized());return 0;}
''')
    products = ['build/kernel.o', 'build/prover/jordan/path-parity.o', 'build/main.o', 'fixture']

    def build(*options):
        p = subprocess.run(['make', '-j2', 'fixture', 'CFLAGS=-O2 -g -Wall -Wextra', *options], cwd=tree,
                           capture_output=True, text=True)
        assert p.returncode == 0, (p.stdout, p.stderr)
        return tuple((tree / n).stat().st_mtime_ns for n in products)

    def output():
        return subprocess.check_output([str(tree / 'fixture')], text=True).strip()

    optimized = build()
    assert output() == '1 7'
    assert build() == optimized  # No object compilation or relinking.
    debug = build('PROOF_DEBUG=topology')
    assert output() == '1 0'  # Core must remain optimized.
    assert debug[0] == optimized[0] and debug[2] == optimized[2]
    assert debug[1] != optimized[1] and debug[3] != optimized[3]
    assert build('PROOF_DEBUG=topology') == debug
    restored = build()
    assert output() == '1 7'
    assert restored[0] == debug[0] and restored[2] == debug[2]
    assert restored[1] != debug[1] and restored[3] != debug[3]
    assert build() == restored

    time.sleep(.01)
    with proof.open('a') as f:
        f.write('/* local edit */\n')
    edited = build()
    assert edited[0] == restored[0] and edited[2] == restored[2]
    assert edited[1] != restored[1] and edited[3] != restored[3]
    time.sleep(.01)
    (tree / 'value.h').write_text('#define VALUE 8\n')
    header = build()
    assert output() == '1 8'
    assert header[0] == edited[0] and header[2] == edited[2]
    assert header[1] != edited[1]

    for options in [('CFLAGS=-O1 -g -Wall -Wextra',), ('CPPFLAGS=-I. -DTEST_FLAGS=1',),
                    ('CC=cc',)]:
        before = build()
        after = build(*options)
        assert all(a != b for a, b in zip(before, after)), options
        assert build(*options) == after
    assert build('PROOF_DEBUG=cardinals') == build()  # Unrelated family untouched.
    before = build()
    custom = build('PROOF_DEBUG=topology', 'PROOF_DEBUG_CFLAGS=-O1 -g')
    assert output() == '1 8'
    assert custom[0] == before[0] and custom[2] == before[2]
    assert custom[1] != before[1]
    assert build('PROOF_DEBUG=topology', 'PROOF_DEBUG_CFLAGS=-O1 -g') == custom
    bad = subprocess.run(['make', 'fixture', 'PROOF_DEBUG=typo'], cwd=tree,
                         capture_output=True, text=True)
    assert bad.returncode != 0 and 'Unknown PROOF_DEBUG' in bad.stderr
print('Build configuration: incremental/no-op, debug isolation, flag switches and header dependencies passed')
