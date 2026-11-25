#!/usr/bin/env python3
"""SAT certificates for contracted-diagram boundary coverage, without Kempe.

Refute: proper contracted coloring AND boundary not in the computed target set.
The set may be encoded by exact forbidden words or a shared decision DAG.
Graph interpretation and palette-symmetry soundness remain library obligations.
"""
import argparse
import csv
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import time
import importlib.util

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('enumerated', HERE / 'enumerated-diagram.py')
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
ROOT, BASE = old.ROOT, old.BASE


def target_dag(formula, selectors, words, node_records=None):
    """Encode NOT membership using a reduced four-way decision DAG.

    selectors[level] are the existing one-hot color atoms. Under exactly-one,
    each node is equivalent to the child selected by that vertex's color.
    """
    width = len(selectors)
    words = sorted(set(tuple(w) for w in words))
    if any(len(w) != width or any(c not in range(4) for c in w) for w in words):
        raise ValueError('malformed target boundary word')
    nodes = [None, None]
    variables = [None, None]
    shared = {}

    def build(level, lo, hi):
        if lo == hi:
            return 0
        if level == width:
            return 1
        children = []
        at = lo
        for color in range(4):
            end = at
            while end < hi and words[end][level] == color:
                end += 1
            children.append(build(level + 1, at, end))
            at = end
        assert at == hi
        if len(set(children)) == 1:
            return children[0]
        key = (level, tuple(children))
        if key in shared:
            return shared[key]
        node = len(nodes)
        nodes.append(key)
        var = formula.var()
        variables.append(var)
        if node_records is not None:
            node_records.append((level, tuple(children)))
        shared[key] = node
        for selected, child in zip(selectors[level], children):
            if child == 0:
                formula.add([-selected, -var])
            elif child == 1:
                formula.add([-selected, var])
            else:
                formula.add([-selected, -var, variables[child]])
                formula.add([-selected, var, -variables[child]])
        return node

    root = build(0, 0, len(words))
    # Independent checks of the represented finite set: every supplied word is
    # accepted, and the DAG accepts exactly that many words (including skips).
    for word in words:
        node = root
        while node > 1:
            level, children = nodes[node]
            node = children[word[level]]
        assert node == 1
    counts = {}

    def count(node, start):
        if node < 2:
            return 4 ** (width - start) if node else 0
        key = (node, start)
        if key not in counts:
            level, children = nodes[node]
            assert start <= level < width
            counts[key] = 4 ** (level - start) * sum(count(c, level + 1) for c in children)
        return counts[key]

    assert count(root, 0) == len(words)
    if root == 1:
        formula.add([])
    elif root:
        formula.add([-variables[root]])
    return {'nodes': len(nodes) - 2, 'accepted_words': len(words),
            'semantic_check': 'all input words accepted; exact DAG word count agrees'}


def trial(entry, output, encoding='dag', kernel=False, temp_root=None,
          bulk_limit=8000000, seconds=120):
    name, program, indices = entry
    graph = old.full.survey.drawing.configuration(program, indices)
    report = {'configuration': name, 'scope': 'Contracted coloring implies membership in the target boundary set; no Kempe assumptions or computations',
              'target_encoding': encoding, 'phase': 'initial target construction'}
    output = Path(output)

    def save():
        temporary = output.with_suffix('.tmp')
        temporary.write_text(json.dumps(report, indent=2) + '\n')
        temporary.replace(output)

    save()
    with tempfile.TemporaryDirectory(prefix='target-coverage-', dir=temp_root or BASE) as temp:
        directory = Path(temp)
        prefix = directory / 'target'
        program_text = name + ' ' + ' '.join(program) + ' | ' + ' '.join(old.inputs.contraction(program, indices)) + '\n'
        start = time.perf_counter()
        result = subprocess.run([BASE / 'bulk', '--initial', '--dump', prefix, '--limit', str(bulk_limit)],
                                input=program_text, text=True, capture_output=True, check=True, timeout=seconds)
        row = next(csv.DictReader(io.StringIO(result.stdout)))
        assert int(row['rounds']) == 0
        width = len(graph['ring'])
        targets = old.read_states(prefix.with_suffix('.contract'), width)
        assert len(targets) == int(row['contract'])
        report['target_set'] = {'palette_classes': len(targets), 'ring': width,
                                'seconds': time.perf_counter() - start,
                                'sha256': hashlib.sha256(json.dumps(sorted(targets)).encode()).hexdigest()}
        report['phase'] = 'Boolean encoding'; save()
        start = time.perf_counter()
        formula, eq = old.diagram_formula(graph, 'onehot')
        selectors = [eq[v] for v in graph['ring']]
        base_clauses = len(formula.cs)
        images = sorted({image for word in targets for image in old.boundary_palette_images(word)})
        if encoding == 'exact':
            for word in images:
                formula.add([-selectors[i][color] for i, color in enumerate(word)])
        else:
            report['dag'] = target_dag(formula, selectors, images)
        cnf = Path(str(prefix) + '.coverage.cnf')
        with cnf.open('w') as stream:
            stream.write(f'p cnf {formula.n} {len(formula.cs)}\n')
            for clause in formula.cs:
                stream.write(' '.join(map(str, clause)) + ' 0\n')
        report['encoding'] = {'vertices': graph['vertices'], 'variables': formula.n,
                              'palette_order': old.palette_order(graph), 'symmetry': 'lex',
                              'target_words': len(images), 'base_clauses': base_clauses,
                              'target_clauses': len(formula.cs) - base_clauses,
                              'clauses': len(formula.cs), 'cnf_bytes': cnf.stat().st_size,
                              'seconds': time.perf_counter() - start}
        report['phase'] = 'SAT'; save()
        lrat = prefix.with_suffix('.lrat'); start = time.perf_counter()
        result = subprocess.run([ROOT / 'sat/cadical/build/cadical', '--quiet', '--lrat', '--no-binary', cnf, lrat],
                                text=True, capture_output=True, timeout=seconds)
        assert result.returncode == 20, result.stdout[-2000:] + result.stderr[-2000:]
        report['sat'] = {'seconds': time.perf_counter() - start, 'returncode': result.returncode}
        report['phase'] = 'LRAT check'; save()
        start = time.perf_counter()
        report['lrat'] = old.full.survey.check.check_lrat(cnf, lrat)
        report['lrat']['check_seconds'] = time.perf_counter() - start
        if kernel:
            report['phase'] = 'Micromath generation and check'; save()
            base = directory / 'bool.umd'
            old.full.replay.measured([ROOT / 'build-axioms', '--fragment', 'bool', base])
            report['micromath'] = old.full.replay.replay(prefix, base)
        report['phase'] = 'complete'; report['result'] = 'UNSAT'; save()
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--configuration', default='cf219')
    parser.add_argument('--catalog', type=Path, default=BASE / 'reference/configurations.v')
    parser.add_argument('--encoding', choices=('exact', 'dag'), default='dag')
    parser.add_argument('--kernel', action='store_true')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--temp-root', type=Path)
    parser.add_argument('--bulk-limit', type=int, default=8000000)
    parser.add_argument('--bulk-seconds', type=float, default=120)
    args = parser.parse_args()
    entries = old.inputs.read_catalog(args.catalog)
    entry = next((entry for entry in entries if entry[0] == args.configuration), None)
    if entry is None:
        parser.error('unknown configuration')
    print(json.dumps(trial(entry, args.output, args.encoding, args.kernel,
                           args.temp_root, args.bulk_limit, args.bulk_seconds), indent=2))
