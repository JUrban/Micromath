#!/usr/bin/env python3
"""Bounded, independently checked persistent-table transport pilot.

This does not prove H/Y preservation or the complete graph validator. It checks
all concrete reads and sparse replacements proposed by the local constructor.
"""
import importlib.util
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT/'build/four-color'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT/path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


catalog = load('tuple_catalog', 'tests/test-four-color-catalog-extraction.py')
trace = load('tuple_trace', 'prover/four-color/experiment/construction-trace.py')
reference = load('tuple_reference', 'prover/four-color/experiment/draw-configuration.py')
inputs = load('tuple_inputs', 'prover/four-color/experiment/bulk-input.py')
probe = catalog.probe


def padded(values, size=None):
    n = size or 1 << (len(values)-1).bit_length()
    return list(values)+[0]*(n-len(values))


class MeasuredTrace(trace.Trace):
    def __init__(self, instructions=False):
        super().__init__()
        self.records = []
        self.instructions = instructions

    def read(self, table, index):
        value = super().read(table, index)
        self.records.append(['R', padded(table), index, value])
        return value

    def extend(self, up):
        before = [self.edge[:], self.node[:], self.face[:]]
        super().extend(up)
        after = [self.edge, self.node, self.face]
        size = 1 << (len(self.edge)-1).bit_length()
        step=self.steps[-1]
        planned=({}, step['node_updates'], step['face_updates'])
        for old, new, writes in zip(before, after, planned):
            length=len(old)
            old, new = padded(old, size), padded(new, size)
            if self.instructions:
                positions=sorted(set(writes)|{length,length+1})
                changes=[(i,new[i]) for i in positions]
            else:
                changes = [(i, b) for i, (a, b) in enumerate(zip(old, new)) if a != b]
            self.records.append(['W', old, changes, new])


def graph_records(name, instructions=False):
    path = ROOT/'prover/four-color/data'/f'{name}.config'
    if path.exists():
        words = path.read_text().split()
        k = int(words[2])
        program, indices = words[3+k:-1], list(map(int, words[3:3+k]))
    else:
        program, indices = next((p, i) for n, p, i in inputs.read_catalog(BASE/'reference/configurations.v') if n == name)
    state = MeasuredTrace(instructions).run(program)
    # Independent existing producer, not merely the updated arrays themselves.
    actual = state.map(indices)
    expected = reference.configuration(program, indices, with_map=True)['dart_map']
    for field in ('edge', 'node', 'face', 'ring', 'contract'):
        assert actual[field] == expected[field], (name, field)
    return state.records


def split_writes(records):
    out = []
    for kind, source, changes, expected in records:
        if kind == 'R' or len(changes) <= 1:
            out.append([kind, source, changes, expected])
            continue
        now = source[:]
        for index, value in changes:
            updated = now[:]
            updated[index] = value
            out.append(['W', now, [(index, value)], updated])
            now = updated
        assert now == expected
    return out


def write(path, records):
    with path.open('w') as out:
        out.write(f'UM4CT-TUPLE-PATCH-1 {len(records)}\n')
        for kind, source, action, expected in records:
            depth = len(source).bit_length()-1
            assert 1 << depth == len(source)
            words = [kind, depth, *source]
            if kind == 'R':
                words += [action, expected]
            else:
                words += [len(action), *(v for pair in action for v in pair), *expected]
            out.write(' '.join(map(str, words))+'\n')


def main():
    env = dict(os.environ, UM4CT_KERNEL_CALL_BUDGET='6000000')
    report = {}
    with tempfile.TemporaryDirectory(prefix='tuple-patch-', dir=BASE) as temp:
        d = Path(temp)

        def check(name, records, cold=False):
            write(d/'input', records)
            prefix = d/name
            probe.run([BASE/'tuple-patch-pilot', d/'input', prefix, *(['--cold'] if cold else [])], env=env)
            dump, proof = prefix.with_suffix('.umd'), prefix.with_suffix('.ump')
            assert b'challenge proven' in probe.run([ROOT/'check-solution', dump, proof]).stdout
            shutil.copyfile(dump, d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in probe.run([BASE/'independent-check'], stdin=stream, cwd=d).stdout
            result = json.loads(prefix.with_suffix('.json').read_text())
            result.update(dump_bytes=dump.stat().st_size, proof_bytes=proof.stat().st_size)
            dump.unlink();proof.unlink()
            report[name] = result
            return result

        rng = random.Random(5301)
        cases = []
        for depth in range(6):
            n = 1 << depth
            for positions in ([], [0], [n-1], list(range(n)), list(range(0, n, 2))):
                original = [rng.randrange(80) for _ in range(n)]
                changes = [(i, rng.randrange(80)) for i in positions]
                expected = original[:]
                for i, value in changes:
                    expected[i] = value
                cases.append(['W', original, changes, expected])
                cases.extend(['R', expected, i, v] for i, v in enumerate(expected))
        check('edge-cases', cases)
        check('single-empty', [['W', [12], [], [12]]])
        check('symbolic', [
            ['R', ['X', 'Y'], 0, 'X'],
            ['R', ['X', 'Y', 'Y', 'X'], 3, 'X'],
            ['W', ['X', 'Y'], [(0, 'Y'), (1, 'X')], ['Y', 'X']],
            ['W', ['X', 'Y', 'Y', 'X'], [(0, 1), (2, 'X')], [1, 'Y', 'X', 'X']],
        ])
        combined = []
        for name in ('cf001', 'cf110', 'cf219'):
            records = graph_records(name)
            combined.extend(records)
            batch = check(name+'-batch', records)
            single = check(name+'-single', split_writes(records))
            assert batch['updates'] <= single['updates'], (name, batch, single)
            if name == 'cf219':
                cold = check(name+'-cold', records, True)
                assert batch['reads']+batch['updates'] < cold['reads']+cold['updates']
        shared = check('three-graphs-shared', combined)
        assert shared['reads']+shared['updates'] < sum(report[n+'-batch']['reads']+report[n+'-batch']['updates'] for n in ('cf001', 'cf110', 'cf219'))
        for name, bad in {
            'wrong-read': [['R', [1, 2, 3, 4], 2, 9]],
            'wrong-write': [['W', [1, 2, 3, 4], [(2, 9)], [1, 2, 3, 4]]],
            'changed-sibling': [['W', [1, 2, 3, 4], [(2, 9)], [8, 2, 9, 4]]],
            'duplicates': [['W', [1, 2], [(0, 3), (0, 4)], [4, 2]]],
            'out-of-range': [['W', [1, 2], [(2, 3)], [1, 2]]],
            'unordered': [['W', [1, 2], [(1, 3), (0, 4)], [4, 3]]],
        }.items():
            write(d/'bad', bad)
            result = subprocess.run([BASE/'tuple-patch-pilot', d/'bad', d/name], capture_output=True,
                                    timeout=20, preexec_fn=probe.limits, env=env)
            assert result.returncode and (b'rejected' in result.stderr or b'sorted distinct' in result.stderr), result.stderr
        report['scope'] = 'Actual table transport only; no H/Y preservation or graph-validity theorem.'
        report['negative_cases'] = 6
    (BASE/'tuple-patch-regression.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
