"""Stable axiom keys survive changed slots, symbol IDs, and display names."""
from pathlib import Path
import struct
import subprocess
import tempfile


def run(*args, ok=True):
    p = subprocess.run(list(map(str, args)), capture_output=True)
    assert (p.returncode == 0) == ok, (args, p.stdout, p.stderr)
    return p


def read(path):
    data = path.read_bytes()
    assert data[:8] == b'MiMATH\0\4'
    last, count = struct.unpack_from('<QQ', data, 8)
    bodies = [struct.unpack_from('<4Q', data, 24+32*i) for i in range(count)]
    offset = 24+32*count
    roles = struct.unpack_from('<3Q', data, offset)
    length, = struct.unpack_from('<Q', data, offset+24)
    offset += 32
    assert offset+length == len(data)
    tables = []
    for j in range(6):
        n, = struct.unpack_from('<Q', data, offset)
        offset += 8
        entries = []
        for _ in range(n):
            if j == 3:
                entries.append(struct.unpack_from('<QBB', data, offset))
                offset += 10
            else:
                v, size = struct.unpack_from('<QQ', data, offset)
                offset += 16
                entries.append((v, data[offset:offset+size]))
                offset += size
        tables.append(entries)
    assert offset == len(data)
    return last, bodies, roles, tables


def write(path, last, bodies, roles, tables):
    extension = b''
    for j, entries in enumerate(tables):
        extension += struct.pack('<Q', len(entries))
        for entry in entries:
            extension += (struct.pack('<QBB', *entry) if j == 3 else
                          struct.pack('<QQ', entry[0], len(entry[1])) + entry[1])
    path.write_bytes(b'MiMATH\0\4' + struct.pack('<QQ', last, len(bodies)) +
                     b''.join(struct.pack('<4Q', *h) for h in bodies) +
                     struct.pack('<4Q', *roles, len(extension)) + extension)


def rearrange(source, target):
    last, bodies, roles, tables = read(source)
    # Preserve the first qualifying definition of each symbol, but move all
    # assumptions, split consecutive constant laws, and add unused slots.
    seen, definitions, rest = set(), [], []
    for t, h in enumerate(bodies):
        out, f, x, y = h
        if out > max(f,x,y) and out not in seen:
            seen.add(out)
            definitions.append(t)
        else:
            rest.append(t)
    shifted = lambda s: s+11 if s>1 else s
    result = [(0,0,0,0)]*7
    slot_map = {}
    for t in definitions + list(reversed(rest)):
        slot_map[t] = len(result)
        result += [tuple(map(shifted,bodies[t])), (0,0,0,0)]
    for j in (0,1,3,4):
        tables[j] = [(shifted(v), *tail) for v,*tail in tables[j]]
    tables[5] = [(slot_map[v],key) for v,key in tables[5]]
    # Change only axiom presentation names; mathematical lookup uses keys.
    tables[0] = [(v, b'renamed_'+name if v>1 else name) for v,name in tables[0]]
    write(target,last+11,result,tuple(map(shifted,roles)),tables)


with tempfile.TemporaryDirectory(prefix='axiom-lookup-') as d:
    root=Path(d)
    original, changed, goal, proof = [root/n for n in ('base.umd','changed.umd','goal.umd','proof.ump')]
    run('./build-axioms','--boolean',original)
    rearrange(original,changed)
    run('./sat/build-challenge',changed,'sat/examples/unsat5.cnf',goal)
    run('./sat/prove-lrat',goal,'sat/examples/unsat5.lrat',proof)
    assert run('./check-solution',goal,proof).stdout == b'challenge proven\n'

    # The same input accepts an axiom, a definition, or an empty slot at 0.
    # Exercise both exporters: a relocation must never become a new premise.
    for zero in ('axiom', 'definition', 'empty'):
        last, bodies, roles, tables = read(original)
        if zero == 'definition':
            t = next(i for i, (out, f, x, y) in enumerate(bodies) if out > max(f, x, y))
            bodies[0], bodies[t] = bodies[t], bodies[0]
            tables[5] = [(t if v == 0 else 0 if v == t else v, k) for v, k in tables[5]]
            tables[5].append((0, f'state.definition.v1/{bodies[0][0]}'.encode()))
        elif zero == 'empty':
            bodies.insert(0, (0, 0, 0, 0))
            tables[5] = [(v + 1, k) for v, k in tables[5]]
        variant = root / f'zero-{zero}.umd'
        write(variant, last, bodies, roles, tables)
        run('./sat/build-challenge', variant, 'sat/examples/unsat5.cnf', goal)
        for options in ((), ('--raw',)):
            run('./sat/prove-lrat', goal, 'sat/examples/unsat5.lrat', proof, *options)
            assert run('./check-solution', goal, proof).stdout == b'challenge proven\n'

    # Named library preparation can be resumed without rebuilding templates.
    library=root/'library.umd'
    first=run('./build/tests/test-lemma-store','save',changed,library)
    second=run('./build/tests/test-lemma-store','load',library,'-')
    assert b'recipe builds 0' in second.stdout
    print(first.stdout.decode().strip())
    print(second.stdout.decode().strip())
    # Constantness uses two adjacent laws. Relocating the first from slot 0
    # must preserve both laws, including when resuming saved theory metadata.
    last, bodies, roles, tables = read(library)
    assert bodies[0] == (0, 0, 0, 0)
    bodies.insert(1, (0, 0, 0, 0))
    tables[5] = [(v + 1 if v else 0, k) for v, k in tables[5]]
    t, key = next((v, k) for v, k in tables[5] if v > 2 and k.startswith(b'lemma.constant.v1/') and k.endswith(b'/0'))
    assert t > 1
    tables[5].append((t, b'state.constant.v1/' + key.split(b'/')[1]))
    mapping = {0: t, 1: t + 1, t: 0, t + 1: 1}
    for a, b in ((0, t), (1, t + 1)):
        bodies[a], bodies[b] = bodies[b], bodies[a]
    tables[5] = [(mapping.get(v, v), k) for v, k in tables[5]]
    constant_zero = root / 'constant-zero.umd'
    write(constant_zero, last, bodies, roles, tables)
    assert b'recipe builds 0' in run('./build/tests/test-lemma-store', 'load', constant_zero, '-').stdout

    for mode in ('disabled','full'):
        print(run('./build/tests/test-lemma-store',mode,library,'-').stdout.decode().strip())
    assert b'recursive named lemma' in run('./build/tests/test-lemma-store','cycle',library,'-',ok=False).stderr
    assert b'statement mismatch' in run('./build/tests/test-lemma-store','bad-statement',library,'-',ok=False).stderr
    # Persisted non-Boolean templates are covered by the shared recipe engine;
    # separately exercise relocated context assumptions with an SMT proof.
    run('./build-axioms','--fragment','equality',original)
    rearrange(original,changed)
    run('./smt/prove-conflicts',changed,'smt/cejtin.primo',goal,proof)
    assert run('./check-solution',goal,proof).stdout == b'challenge proven\n'

    for spec in ('0','999999','w','V'):
        run('./build-axioms','--universes',spec,original)
        rearrange(original,changed)
        run('./build/tests/test-lemma-store','universe:'+spec,changed,'-')

    run('./build-axioms','--fragment','finitary',original)
    rearrange(original,changed)
    run('./definitions/build-cantor-bernstein-challenge',changed,goal)
    run('./prover/prove-cantor-bernstein',goal,proof)
    assert run('./check-solution',goal,proof).stdout == b'challenge proven\n'

    # Correct keys pointing at wrong actual facts must fail before output.
    last,bodies,roles,tables=read(changed)
    original_ids=list(tables[5])
    for mode in ('missing','wrong'):
        tables[5]=[(v,k) for v,k in original_ids if k!=b'axiom.bool.commutative']
        if mode=='wrong':
            other=next(v for v,k in original_ids if k==b'axiom.bool.identity')
            tables[5].append((other,b'axiom.bool.commutative'))
        write(changed,last,bodies,roles,tables)
        run('./definitions/build-cantor-bernstein-challenge',changed,goal)
        proof.write_bytes(b'untouched')
        p=run('./prover/prove-cantor-bernstein',goal,proof,ok=False)
        assert b'Axiom lookup:' in p.stderr and proof.read_bytes()==b'untouched'

print('Stable axiom lookup, relocated foundations, and persistent lemma reuse passed.')
