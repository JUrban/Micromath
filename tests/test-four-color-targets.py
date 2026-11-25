#!/usr/bin/env python3
"""Truth-table and non-vacuity checks for target-set SAT coverage encoding."""
import importlib.util
import itertools
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'
spec = importlib.util.spec_from_file_location('coverage', ROOT / 'prover/four-color/experiment/target-coverage.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


def solve(formula, path, extra=()):
    with path.open('w') as stream:
        stream.write(f'p cnf {formula.n} {len(formula.cs) + len(extra)}\n')
        for clause in list(formula.cs) + list(extra):
            stream.write(' '.join(map(str, clause)) + ' 0\n')
    result = subprocess.run([ROOT / 'sat/cadical/build/cadical', '--quiet', path],
                            capture_output=True, text=True, timeout=10)
    assert result.returncode in (10, 20), result.stderr
    return result.returncode


with tempfile.TemporaryDirectory(prefix='test-targets-', dir=BASE) as temp:
    directory = Path(temp)
    words = set(itertools.product(range(4), repeat=3))
    for selected in (set(), words, {w for w in words if w[1] == 1},
                     {w for w in words if w[0] == w[2] or w[1] == 2}):
        formula = m.old.full.check.CNF()
        eq = [[formula.var() for _ in range(4)] for _ in range(3)]
        for row in eq:
            formula.add(row)
            for a, b in itertools.combinations(row, 2):
                formula.add([-a, -b])
        result = m.target_dag(formula, eq, selected)
        assert result['accepted_words'] == len(selected)
        for word in words:
            pins = [[eq[i][c]] for i, c in enumerate(word)]
            assert solve(formula, directory / 'truth.cnf', pins) == (20 if word in selected else 10)

    data = (ROOT / 'prover/four-color/data/cf001.config').read_text().split()
    k = int(data[2]);indices = list(map(int, data[3:3+k]));program = data[3+k:-1]
    graph = m.old.full.survey.drawing.configuration(program, indices)
    prefix = directory / 'bulk'
    line = 'cf001 ' + ' '.join(program) + ' | ' + ' '.join(m.old.inputs.contraction(program, indices)) + '\n'
    subprocess.run([BASE / 'bulk', '--initial', '--dump', prefix], input=line,
                   text=True, capture_output=True, check=True)
    targets = m.old.read_states(prefix.with_suffix('.contract'), len(graph['ring']))
    assert len(targets) == 15
    for missing in (None, min(targets)):
        images = {image for word in targets if word != missing for image in m.old.boundary_palette_images(word)}
        for encoding in ('exact', 'dag'):
            formula, eq = m.old.diagram_formula(graph, 'onehot')
            selectors = [eq[v] for v in graph['ring']]
            if encoding == 'dag':
                m.target_dag(formula, selectors, images)
            else:
                for word in images:
                    formula.add([-selectors[i][c] for i, c in enumerate(word)])
            assert solve(formula, directory / 'coverage.cnf') == (20 if missing is None else 10)
print('Target DAG truth tables, exact/DAG graph coverage and missing-target rejection passed.')
