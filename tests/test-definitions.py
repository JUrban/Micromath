"""Lazy definitions and theorems across separate processes and construction orders."""
from pathlib import Path
import subprocess
import tempfile


def run(*args, ok=True):
    p = subprocess.run(list(map(str, args)), capture_output=True)
    assert (p.returncode == 0) == ok, (args, p.stdout, p.stderr)
    return p


with tempfile.TemporaryDirectory(prefix='definitions-') as directory:
    root=Path(directory)
    base, partial, goal, repeated, state, proof = [root/n for n in
        ('base.umd','partial.umd','goal.umd','repeated.umd','state.umd','proof.ump')]
    run('./build-axioms','--fragment','finitary',base)
    run('./build/tests/test-definitions','collect-constants',base,'-')
    run('./build/tests/test-definitions','auxiliary-adapter',base,repeated)
    run('./build/tests/test-definitions','auxiliary',base,partial)
    run('./build/tests/test-definitions','auxiliary-load',partial,repeated)
    assert repeated.read_bytes()==partial.read_bytes()
    printed=run('./print-dump',partial,'--math', '--no-numbers', '--no-omit-true').stdout.decode()
    for name in ('xor','iff','ctxKeep','select','intersect2'):
        assert name in run('./print-dump',partial,'--named').stdout.decode()
    assert ' ^^ ' in printed and ' <=> ' in printed and ' ∩ ' in printed
    assert 'select X (b0.' in printed
    for mode in ('standalone','adapter'):
        run('./build/tests/test-definitions',mode,base,partial)
        run('./build/tests/test-definitions','load',partial,repeated)
        assert repeated.read_bytes()==partial.read_bytes()
        # Named dependencies built earlier are reused to complete the challenge.
        run('./definitions/build-cantor-bernstein-challenge',partial,goal)
        run('./definitions/build-cantor-bernstein-challenge',goal,repeated)
        assert repeated.read_bytes()==goal.read_bytes()
        run('./prover/prove-cantor-bernstein',goal,proof)
        assert run('./check-solution',goal,proof).stdout==b'challenge proven\n'
    for mode, diagnostic in (('cycle',b'dependency cycle'),('opaque',b'loaded definition')):
        assert diagnostic in run('./build/tests/test-definitions',mode,base,partial,ok=False).stderr
    # A named theorem can supply its own missing definitions, and on resuming
    # neither construction nor mathematical proof preparation runs again.
    print(run('./build/tests/test-definitions','cb-save',base,state).stdout.decode().strip())
    print(run('./build/tests/test-definitions','cb-load',state,'-').stdout.decode().strip())
    run('./prover/prove-cantor-bernstein',state,proof)
    assert run('./check-solution',state,proof).stdout==b'challenge proven\n'

print('Lazy definitions, dependency reuse, DEFINE-only construction, and saved theorem reuse passed.')
