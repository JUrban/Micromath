"""Compare complete dumps across C compilers and optimization levels.

This catches argument-order differences in allocation, including allocation
hidden behind helper functions. All artifacts and compiler objects are temporary.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import subprocess
import tempfile


def run(*args):
    p = subprocess.run(list(map(str, args)), capture_output=True)
    assert p.returncode == 0, (args, p.stdout, p.stderr)
    return p.stdout


compilers = [cc for cc in ('gcc', 'clang') if shutil.which(cc)]
assert compilers, 'Need GCC or Clang for the deterministic-construction checks'
if len(compilers) < 2:
    print('Only one C compiler available; comparing its -O0 and -O2 builds.')

sources = ('kernel.c', 'axiom-declarations.c', 'axioms.c', 'theorem-dump.c',
           'build-axioms.c', 'challenge-cantor-bernstein.c', 'sat/build-challenge.c', 'smt/build-challenge.c')
programs = {
    'axioms': ('kernel.c', 'axiom-declarations.c', 'axioms.c', 'theorem-dump.c', 'build-axioms.c'),
    'cb': ('kernel.c', 'theorem-dump.c', 'challenge-cantor-bernstein.c'),
    'sat': ('kernel.c', 'theorem-dump.c', 'sat/build-challenge.c'),
    'smt': ('kernel.c', 'theorem-dump.c', 'smt/build-challenge.c'),
}


def compile_variant(task):
    root, cc, optimization = task
    path = root / (cc + optimization)
    path.mkdir()
    objects = {s: path / (s.replace('/', '-') + '.o') for s in sources}
    for source in sources:
        run(cc, '-std=gnu11', optimization, '-Wall', '-Wextra', '-I.',
            '-c', source, '-o', objects[source])
    for name, inputs in programs.items():
        run(cc, optimization, *(objects[s] for s in inputs), '-o', path / name)
    return path


def construct(path, cnfs):
    files = {}
    for fragment in ('bool', 'context', 'equality', 'quantifiers', 'finitary', 'universes'):
        name = 'axioms-' + fragment
        files[name] = path / (name + '.umd')
        run(path / 'axioms', '--fragment', fragment, files[name])
    for spec in ('0', '1', '2', '3', '184467440737095516160', 'w', 'V'):
        name = 'universes-' + spec
        files[name] = path / (name + '.umd')
        run(path / 'axioms', '--universes', spec, files[name])
    for foundation in ('axioms-finitary', 'axioms-universes', 'universes-0', 'universes-w', 'universes-V'):
        name = 'cb-' + foundation
        files[name] = path / (name + '.umd')
        run(path / 'cb', files[foundation], files[name])
    for foundation in ('axioms-bool', 'axioms-universes'):
        for case, cnf in cnfs.items():
            name = 'sat-' + foundation + '-' + case
            files[name] = path / (name + '.umd')
            run(path / 'sat', files[foundation], cnf, files[name])
    for foundation in ('axioms-equality', 'axioms-universes'):
        name = 'smt-' + foundation
        files[name] = path / (name + '.umd')
        run(path / 'smt', files[foundation], 'smt/example.primo', files[name])
    return files


with tempfile.TemporaryDirectory(prefix='micromath-determinism-') as directory:
    root = Path(directory)
    cnfs = {case: Path('sat/examples') / (case + '.cnf') for case in ('sat5', 'unsat5')}
    for case, text in {
        'no-clauses': 'p cnf 0 0\n',
        'empty-clause': 'p cnf 0 1\n0\n',
        'units': 'p cnf 1 2\n1 0\n-1 0\n',
        'unbalanced': 'p cnf 7 4\n1 -2 3 -4 5 -6 7 0\n7 7 -1 0\n-3 0\n0\n',
    }.items():
        cnfs[case] = root / (case + '.cnf')
        cnfs[case].write_text(text)
    tasks = [(root, cc, optimization) for cc in compilers for optimization in ('-O0', '-O2')]
    with ThreadPoolExecutor(max_workers=4) as pool:
        variants = list(pool.map(compile_variant, tasks))
    reference = None
    for variant in variants:
        files = construct(variant, cnfs)
        data = {name: path.read_bytes() for name, path in files.items()}
        if reference is None:
            reference = data
        else:
            assert data.keys() == reference.keys()
            for name, actual in data.items():
                assert actual == reference[name], (variant.name, name, 'dump differs from first build')

    # Feed the last compiler's output to the ordinarily built proof generators
    # and independent checker, exercising their expected-prefix comparison.
    for challenge, generator, extra, verdict in (
        ('cb-axioms-universes', './prove-cantor-bernstein', (), b'challenge proven\n'),
        ('sat-axioms-bool-unsat5', './sat/prove-lrat', ('sat/examples/unsat5.lrat',), b'challenge proven\n'),
        ('sat-axioms-bool-sat5', './sat/disprove-model', ('sat/examples/sat5.model',), b'challenge disproven\n'),
    ):
        proof = root / (challenge + '.ump')
        run(generator, files[challenge], *extra, proof)
        assert run('./check-solution', files[challenge], proof) == verdict
    print(f'{len(reference)} dumps are byte-identical across {", ".join(p.name for p in variants)}; '
          'Cantor–Bernstein, LRAT, and model certificates replayed.')
