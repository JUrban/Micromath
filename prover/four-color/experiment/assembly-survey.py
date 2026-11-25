#!/usr/bin/env python3
"""Single-diagram assembly planning: audit seed witnesses and compare SAT interfaces.

The seed audit is host computation. Optional kernel certificates prove only the
explicit Boolean CNFs, not graph/Kempe semantics or the combined theorem.
"""
import argparse
import csv
import importlib.util
import io
import itertools
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('coverage', HERE / 'target-coverage.py')
coverage = importlib.util.module_from_spec(spec)
spec.loader.exec_module(coverage)
old = coverage.old
ROOT, BASE = old.ROOT, old.BASE
PALETTES = tuple(itertools.permutations(range(4)))


def canonical(word):
    names = {}
    return tuple(names.setdefault(c, len(names)) for c in word)


def permute_masks(masks, palette):
    return tuple(sum(1 << palette[c] for c in range(4) if m >> c & 1) for m in masks)


def seed_families(graph):
    """Keep one actual interior witness per unanchored mask family orbit."""
    ring = graph['ring']
    inside = sorted(set(range(graph['vertices'])) - set(ring))
    adjacency = [set() for _ in range(graph['vertices'])]
    for a, b in graph['edges']:
        adjacency[a].add(b)
        adjacency[b].add(a)
    colors = [-1] * graph['vertices']
    families = {}
    assignments = 0

    def visit(at):
        nonlocal assignments
        if at < len(inside):
            v = inside[at]
            for color in range(4):
                if all(colors[u] != color for u in adjacency[v]):
                    colors[v] = color
                    visit(at + 1)
                    colors[v] = -1
            return
        assignments += 1
        masks = tuple(15 ^ sum({1 << colors[u] for u in adjacency[v] if colors[u] >= 0}) for v in ring)
        if not all(masks):
            return
        normalized, palette = min((permute_masks(masks, p), p) for p in PALETTES)
        witness = tuple(palette[colors[v]] for v in inside)
        families.setdefault(normalized, witness)

    visit(0)
    return inside, families, assignments


def audit_seeds(graph, inside, families):
    """Independently check every witness edge and enumerate compatible boundaries."""
    ring = graph['ring']
    ii = {v: i for i, v in enumerate(inside)}
    ri = {v: i for i, v in enumerate(ring)}
    inner = [(ii[a], ii[b]) for a, b in graph['edges'] if a in ii and b in ii]
    cross = [(ri[a], ii[b]) if a in ri else (ri[b], ii[a])
             for a, b in graph['edges'] if (a in ii) != (b in ii)]
    boundary = [(ri[a], ri[b]) for a, b in graph['edges'] if a in ri and b in ri]
    trees, local_edges, local_masks = set(), set(), set()

    def tree(witness, lo, hi):
        if hi == lo:
            return ()
        if hi - lo == 1:
            a, b = inner[lo]
            key = (lo, witness[a], witness[b])
            local_edges.add(key)
            return key
        mid = (lo + hi) // 2
        key = (tree(witness, lo, mid), tree(witness, mid, hi))
        trees.add(key)
        return key

    seeds = set()
    for masks, witness in families.items():
        assert len(witness) == len(inside) and all(0 <= c < 4 for c in witness)
        assert all(witness[a] != witness[b] for a, b in inner), 'improper interior witness'
        assert all(not masks[a] >> witness[b] & 1 for a, b in cross), 'incompatible boundary mask'
        for pos, mask in enumerate(masks):
            local_masks.add((pos, mask))
        tree(witness, 0, len(inner))
        word = []

        def extend(pos):
            if pos == len(ring):
                seeds.add(canonical(word))
                return
            for color in range(4):
                if not masks[pos] >> color & 1:
                    continue
                if any((a == pos and b < pos and word[b] == color) or
                       (b == pos and a < pos and word[a] == color) for a, b in boundary):
                    continue
                word.append(color)
                extend(pos + 1)
                word.pop()

        extend(0)
    return seeds, {'interior_edges': len(inner), 'cross_edges': len(cross), 'boundary_edges': len(boundary),
                   'edge_checks_without_sharing': len(families) * len(inner),
                   'distinct_edge_color_checks': len(local_edges),
                   'balanced_conjunction_nodes_without_sharing': len(families) * max(0, len(inner) - 1),
                   'distinct_balanced_conjunction_nodes': len(trees),
                   'distinct_position_masks': len(local_masks)}


def family_clauses(formula, selectors, families):
    """Under proper boundary and NOT good, exclude every compatible seed family."""
    masks = sorted({permute_masks(m, p) for m in families for p in PALETTES})
    for m in masks:
        formula.add([selectors[i][c] for i in range(len(m)) for c in range(4) if not m[i] >> c & 1])
    return len(masks)


def run(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    if int(subprocess.check_output(['du', '-s', ROOT], text=True).split()[0]) * 1024 > 4 * 1024**3:
        raise RuntimeError('need temporary disk headroom within workspace budget')
    if shutil.disk_usage(ROOT).free < 1024**3:
        raise RuntimeError('need 1 GiB free disk')
    entry = next(e for e in old.inputs.read_catalog(args.catalog) if e[0] == args.configuration)
    name, program, indices = entry
    graph = old.full.survey.drawing.configuration(program, indices)
    inside, families, assignments = seed_families(graph)
    seeds, counts = audit_seeds(graph, inside, families)
    report = {'scope': 'Host seed-witness audit and kernel-checked Boolean SAT interfaces; NOT a combined reducibility proof.',
              'configuration': name, 'vertices': graph['vertices'], 'ring': graph['ring'],
              'inside': inside, 'interior_assignments': assignments, 'seed_families': len(families),
              'seed_classes': len(seeds), 'sharing_obligations_not_kernel_steps': counts, 'runs': []}
    (output / 'seed-witnesses.json').write_text(json.dumps({'graph': graph, 'inside': inside,
        'families': [{'masks': masks, 'interior': witness} for masks, witness in sorted(families.items())]}, indent=2) + '\n')
    with tempfile.TemporaryDirectory(prefix='assembly-', dir=BASE) as temp:
        directory = Path(temp)
        prefix = directory / 'bulk'
        line = name + ' ' + ' '.join(program) + ' | ' + ' '.join(old.inputs.contraction(program, indices)) + '\n'
        result = subprocess.run([BASE / 'bulk', '--initial', '--dump', prefix], input=line,
                                text=True, capture_output=True, check=True, timeout=120)
        row = next(csv.DictReader(io.StringIO(result.stdout)))
        assert int(row['rounds']) == 0
        reference_seeds = old.read_states(prefix.with_suffix('.initial'), len(graph['ring']))
        assert seeds == reference_seeds, 'seed families differ from reference'
        targets = old.read_states(prefix.with_suffix('.contract'), len(graph['ring']))
        report.update(target_classes=len(targets), direct_target_classes=len(targets & seeds))
        base = directory / 'bool.umd'
        if args.kernel:
            old.full.replay.measured([ROOT / 'build-axioms', '--fragment', 'bool', base])
        for mode in ('target-dag', 'seed-clauses-and-residual-dag', 'union-dag'):
            formula, eq = old.diagram_formula(graph, 'onehot')
            selectors = [eq[v] for v in graph['ring']]
            before = len(formula.cs)
            row = {'mode': mode, 'base_clauses': before}
            chosen = targets
            if mode == 'seed-clauses-and-residual-dag':
                row['seed_family_clauses'] = family_clauses(formula, selectors, families)
                chosen = targets - seeds
            elif mode == 'union-dag':
                chosen = targets | seeds
            images = {image for w in chosen for image in old.boundary_palette_images(w)}
            row['dag'] = coverage.target_dag(formula, selectors, images)
            prefix = directory / mode
            cnf = Path(str(prefix) + '.coverage.cnf')
            with cnf.open('w') as stream:
                stream.write(f'p cnf {formula.n} {len(formula.cs)}\n')
                for clause in formula.cs:
                    stream.write(' '.join(map(str, clause)) + ' 0\n')
            row.update(variables=formula.n, clauses=len(formula.cs), cnf_bytes=cnf.stat().st_size)
            lrat = prefix.with_suffix('.lrat')
            row['sat'] = old.full.replay.measured([ROOT / 'sat/cadical/build/cadical', '--quiet', '--lrat', '--no-binary', cnf, lrat], expected=20)
            row['lrat'] = old.full.survey.check.check_lrat(cnf, lrat)
            if args.kernel:
                row['micromath'] = old.full.replay.replay(prefix, base)
                with tempfile.TemporaryDirectory(dir=directory) as checkdir:
                    Path(checkdir, 'challenge.umd').symlink_to(prefix.with_suffix('.umd'))
                    with prefix.with_suffix('.ump').open('rb') as stream:
                        checked = subprocess.run([BASE / 'independent-check'], cwd=checkdir, stdin=stream,
                                                 text=True, capture_output=True, check=True, timeout=60)
                    assert 'challenge proven' in checked.stdout
                row['independent_check'] = True
            report['runs'].append(row)
            (output / 'summary.json').write_text(json.dumps(report, indent=2) + '\n')
            print(mode, row.get('micromath', {}).get('proof', {}).get('exported_steps'), row['dag'], flush=True)
            for p in directory.glob(mode + '.*'):
                p.unlink()
    return report


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--configuration', default='cf219')
    p.add_argument('--catalog', type=Path, default=BASE / 'reference/configurations.v')
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--kernel', action='store_true')
    run(p.parse_args())
