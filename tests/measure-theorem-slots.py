"""Allocator residency versus exported replay slots; not part of make check.

Run from the repository root: python3 tests/measure-theorem-slots.py
Use --quick for bundled examples only. Results and independently checked
certificates are left in build/theorem-slots (override with --output).
"""
import argparse
import csv
import json
import os
import re
import time
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).parent / 'smt'))
from workloads import small, wide, chain

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--quick', action='store_true')
parser.add_argument('--output', type=Path, default=Path('build/theorem-slots'))
args = parser.parse_args()
root = args.output
root.mkdir(parents=True, exist_ok=True)


def run(*command, profile=False, codes=(0,)):
    env = dict(os.environ)
    env.pop('MICROMATH_SLOT_STATS', None)
    if profile:
        env['MICROMATH_SLOT_STATS'] = '1'
    result = subprocess.run(list(map(str, command)), capture_output=True, env=env, timeout=120)
    assert result.returncode in codes, (command, result.stdout[-2000:], result.stderr[-4000:])
    return result


def replay_slots(dump, proof):
    initial, = struct.unpack_from('<Q', dump.read_bytes(), 16)
    data = proof.read_bytes()
    assert data[:8] == b'MLPROOF\1'
    i, extent, capacity, steps = 8, initial, max(1000, initial), 0
    while data[i]:
        code = data[i]
        i += 1
        values = []
        for _ in range({1: 1, 2: 5, 3: 3, 4: 3, 5: 2, 6: 5, 7: 5}[code]):
            value = shift = 0
            while True:
                byte = data[i]
                i += 1
                value |= (byte & 127) << shift
                if byte < 128:
                    break
                shift += 7
            values.append(value)
        steps += 1
        if code != 1:
            dest = values[-1]
            extent = max(extent, dest + 1)
            if dest >= capacity:
                capacity = max(capacity * 3 // 2, dest + 1)
    assert i + 1 == len(data)
    return initial, extent, capacity, steps


rows = []


def measure(name, dump, proof, command, verdict='challenge proven'):
    started = time.perf_counter()
    result = run(*command, profile=True)
    elapsed = time.perf_counter() - started
    root.joinpath(name + '.log').write_bytes(result.stderr)
    samples = [json.loads(line[6:]) for line in result.stderr.decode().splitlines() if line.startswith('SLOTS ')]
    assert samples and samples[0]['phase'] == 'input'
    last = samples[-1]
    for s in samples:
        assert s['definitions'] <= s['reserved']
        assert s['reserved'] + s['scratch'] <= s['peak_live'] < s['extent']
        assert s['scratch'] <= s['interval_scratch_peak'] <= s['peak_scratch']
    initial, replay, replay_capacity, steps = replay_slots(dump, proof)
    assert run('./check-solution', dump, proof).stdout == (verdict + '\n').encode()
    executed = re.search(rb"(?:/ (\d+) executed kernel steps|of (\d+) kernel steps)", result.stderr)
    assert executed, result.stderr
    row = dict(name=name, input_slots=initial, live_peak=last['peak_live'],
               scratch_peak=last['peak_scratch'], retained=last['reserved'],
               definitions=last['definitions'], allocated_extent=last['extent'],
               generator_capacity=last['kernel_capacity'], replay_extent=replay,
               replay_capacity=replay_capacity, exported_steps=steps, proof_bytes=proof.stat().st_size,
               executed_steps=int(executed[1] or executed[2]), generation_seconds=round(elapsed, 4))
    rows.append(row)
    root.joinpath('results.json').write_text(json.dumps(rows, indent=2) + '\n')
    print(f"{name:24} peak {row['live_peak']:9,} retained {row['retained']:9,} "
          f"definitions {row['definitions']:9,} replay {replay:9,}", flush=True)


run('make', '-j4', 'build-axioms', 'sat/build-challenge', 'sat/prove-lrat',
    'sat/disprove-model', 'smt/build-challenge', 'smt/prove-cnf', 'smt/prove-lrat', 'check-solution')
boolean, equality = root/'bool.umd', root/'equality.umd'
run('./build-axioms', '--fragment', 'bool', boolean)
run('./build-axioms', '--fragment', 'equality', equality)


def sat(name, variables=None, clauses=None, lrat=None, cnf=None, model=None):
    if cnf is None:
        cnf = root/(name + '.cnf')
        cnf.write_text(f'p cnf {variables} {len(clauses)}\n' + ''.join(
            ' '.join(map(str, c + [0])) + '\n' for c in clauses))
    dump, proof = root/(name + '.umd'), root/(name + '.ump')
    run('./sat/build-challenge', boolean, cnf, dump)
    if model:
        measure(name, dump, proof, ['./sat/disprove-model', dump, model, proof], 'challenge disproven')
    else:
        hints = root/(name + '.lrat')
        if lrat is None:
            run('sat/cadical/build/cadical', '--lrat', '--no-binary', cnf, hints, codes=(20,))
        else:
            hints.write_text(lrat)
        measure(name, dump, proof, ['./sat/prove-lrat', dump, hints, proof])


def smt(name, source, lrat=None):
    path = root/(name + '.primo')
    path.write_text(source)
    dump, proof, cnf, hints = [root/(name + suffix) for suffix in ('.umd', '.ump', '.cnf', '.lrat')]
    run('./smt/build-challenge', equality, path, dump)
    if lrat is None:
        run('./smt/prove-cnf', path, cnf, hints, '--cadical', 'sat/cadical/build/cadical')
    else:
        hints.write_text(lrat)
    measure(name, dump, proof, ['./smt/prove-lrat', dump, path, hints, proof])


sat('sat-unsat5', cnf='sat/examples/unsat5.cnf', lrat=Path('sat/examples/unsat5.lrat').read_text())
sat('sat-model5', cnf='sat/examples/sat5.cnf', model='sat/examples/sat5.model')
for name in ('example', 'branching', 'cejtin'):
    smt('smt-' + name, Path(f'smt/{name}.primo').read_text())

if not args.quick:
    for n in (4, 16, 64, 256):
        # Learn n+1: the wide hint first infers n, then (-n | n+1) conflicts
        # with the RUP assumption. The initial unit -(n+1) closes the proof.
        # Inferring n directly would only test a terminal conflicting hint.
        clauses=[list(range(1,n+1))]+[[-i] for i in range(1,n)]
        clauses += [[-n,n+1],[-n-1]]
        sat(f'sat-wide-unit-{n}',n+1,clauses,
            f'{n+3} {n+1} 0 1 {n+1} 0\n{n+4} 0 {n+3} {n+2} 0\n')
        # A chain keeps every one of 32 wide unit hints in the final proof,
        # separating cold template preparation from repeated applications.
        rounds=32
        clauses=[[-i] for i in range(1,n-1)]+[[n-1]]
        previous=n-1; hints=[]
        for i in range(rounds):
            target=n+2*i; output=target+1
            clauses += [[-previous]+list(range(1,n-1))+[target],[-target,output]]
            hints.append((output,n+2*i,n+2*i+1)); previous=output
        clauses.append([-previous]); initial=len(clauses)
        trace=''.join(f'{initial+i+1} {out} 0 {wide} {gate} 0\n'
                      for i,(out,wide,gate) in enumerate(hints))
        trace+=f'{initial+rounds+1} 0 {initial+rounds} {initial} 0\n'
        sat(f'sat-wide-chain-{n}',previous,clauses,trace)
    for n in (128, 1024, 4096):
        clauses = [[1, 2]] + [[-i, i+1] for i in range(2, n)] + [[-n, 1]]
        clauses += [[-x for x in c] for c in clauses]
        text = f'{2*n+1} 1 0 ' + ' '.join(map(str, range(1, n+1))) + ' 0\n'
        text += f'{2*n+2} -1 0 ' + ' '.join(map(str, range(n+1, 2*n+1))) + ' 0\n'
        text += f'{2*n+3} 0 {2*n+1} {2*n+2} 0\n'
        sat(f'sat-chain-{n}', n, clauses, text)
    for holes in (5, 6, 7):
        v = lambda pigeon, hole: pigeon*holes + hole + 1
        clauses = [[v(p, h) for h in range(holes)] for p in range(holes+1)]
        clauses += [[-v(p, h), -v(q, h)] for h in range(holes)
                    for p in range(holes+1) for q in range(p+1, holes+1)]
        sat(f'sat-pigeonhole-{holes+1}-{holes}', holes*(holes+1), clauses)
    for n in (32, 256, 1024):
        # All n different-guard theory conflicts participate in one UP chain.
        clauses = ['(clause (= a0 b0))']
        clauses += [f'(clause (not (= (f a{i}) (f b{i}))) (= a{i+1} b{i+1}))' for i in range(n-1)]
        clauses += [f'(clause (not (= (f a{n-1}) (f b{n-1}))))']
        source = small(n).replace('(cnf )', '(cnf ' + ' '.join(clauses) + ')')
        hints = [1]
        for i in range(n):
            hints.append(n+2+i)
            if i+1 < n:
                hints.append(i+2)
        smt(f'smt-conflicts-{n}', source,
            f'{2*n+2} 0 ' + ' '.join(map(str, hints)) + ' 0\n')
    for n in (64, 256):
        clauses = ' '.join(f'(clause (= a{i} b{i}))' for i in range(n))
        left = '(h ' + ' '.join(f'a{i}' for i in range(n)) + ')'
        right = '(h ' + ' '.join(f'b{i}' for i in range(n)) + ')'
        clauses += f' (clause (not (= {left} {right})))'
        smt(f'smt-arity-{n}', wide(n).replace('(cnf )', '(cnf ' + clauses + ')'),
            f'{n+3} 0 {n+2} 0\n')
        clauses = ' '.join(f'(clause (= a{i} a{i+1}))' for i in range(n))
        clauses += f' (clause (not (= a0 a{n})))'
        smt(f'smt-transitivity-{n}', chain(n).replace('(cnf )', '(cnf ' + clauses + ')'),
            f'{n+3} 0 {n+2} 0\n')

with root.joinpath('results.csv').open('w') as out:
    writer = csv.DictWriter(out, fieldnames=rows[0].keys())
    writer.writeheader()
    writer.writerows(rows)
print(f'Results and phase traces: {root}')
