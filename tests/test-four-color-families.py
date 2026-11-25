#!/usr/bin/env python3
"""Independent finite audit of constrained Kempe families and union overhead."""
import functools
import itertools
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'


def run(args, success=True):
    p = subprocess.run(list(map(str, args)), capture_output=True, text=True, timeout=25)
    assert (p.returncode == 0) == success, (args, p.stdout, p.stderr)
    return p


def canonical(w):
    palette = list(dict.fromkeys(w))
    palette += [i for i in range(4) if i not in palette]
    return tuple(palette.index(c) for c in w), sum(palette.index(c) << (2*c) for c in range(4))


@functools.lru_cache(None)
def matchings(points):
    if not points:
        return [()]
    return [((points[0], points[j]),) + a + b
            for j in range(1, len(points), 2)
            for a in matchings(points[1:j]) for b in matchings(points[j+1:])]


def recolor(w, d, physical, palette=228):
    flag = 0
    result = []
    for i, c in enumerate(w):
        if i:
            flag ^= (physical >> (i-1)) & 1
        result.append((palette >> (2*(c ^ (d if flag else 0)))) & 3)
    return tuple(result)


def proper(w):
    return all(w[i] != w[(i+1) % len(w)] for i in range(len(w)))


def words(masks):
    return {w for w in itertools.product(*[[c for c in range(4) if m >> c & 1] for m in masks]) if proper(w)}


def audit(report, n, spokes):
    facts = []
    for i, b in enumerate(report['audit_blocks']):
        assert b['block'] == i
        family = words(b['masks'])
        assert family and len(family) == b['members'] and all(w[0] == 0 for w in family)
        parents = []
        for p in b['parents']:
            assert p['block'] < i
            perm = [(p['parent_palette'] >> (2*c)) & 3 for c in range(4)]
            assert sorted(perm) == list(range(4)) and perm[0] == 0
            parent = {tuple(perm[c] for c in w) for w in facts[p['block']]}
            assert parent == words(p['masks'])
            parents.append(parent)
        if b['seed']:
            # Wheel fixture: one interior vertex adjacent to every boundary.
            center = b['interior_colors'][n]
            assert all(all(w[j] != center for j in spokes) for w in family)
        elif b['join_position'] >= 0:
            assert family == parents[0] | parents[1]
        else:
            source = tuple(map(int, b['source']))
            assert source in family
            active = tuple(j for j in range(n) if source[j] ^ source[(j+1) % n] != b['delta'])
            assert len(active) == 2*b['k']
            for w in family:
                assert active == tuple(j for j in range(n) if w[j] ^ w[(j+1) % n] != b['delta'])
                for p, parent in zip(b['parents'], parents):
                    assert recolor(w, b['delta'], p['mask'], p['permutation']) in parent
            for matching in matchings(active):
                assert any(all((p['mask'] >> a & 1) == (p['mask'] >> c & 1) for a, c in matching) for p in b['parents'])
            compact = [sum(1 << j for j, edge in enumerate(active) if p['mask'] >> edge & 1) for p in b['parents']]
            width = len(active)
            # Independent rotation/reflection/complement invariance of coverage.
            for reflection in (False, True):
                for shift in range(width):
                    transformed = []
                    for mask in compact:
                        image = sum(1 << ((shift + (-j if reflection else j)) % width) for j in range(width) if mask >> j & 1)
                        transformed.append(min(image, image ^ ((1 << width)-1)))
                    for matching in matchings(tuple(range(width))):
                        assert any(all((mask >> a & 1) == (mask >> c & 1) for a, c in matching) for mask in transformed)

        facts.append(family)
    return facts


with tempfile.TemporaryDirectory(prefix='family-regression-', dir=BASE) as tmp:
    td = Path(tmp)
    for n in (4, 6):
        spokes = (0, 1, 2, 3) if n == 4 else (0, 1, 3, 4)
        all_words = sorted({canonical(w)[0] for w in itertools.product(range(4), repeat=n) if w[0] == 0 and proper(w)})
        seeds = {w for w in all_words if len({w[j] for j in spokes}) < 4}
        records = {w: (0, 0, 0, []) for w in sorted(seeds)}
        # Independent greedy explicit closure, allowing every whole-chord union.
        changed = True
        while changed:
            changed = False
            for w in all_words:
                if w in records:
                    continue
                for d in (1, 2, 3):
                    active = tuple(j for j in range(n) if w[j] ^ w[(j+1) % n] != d)
                    moves = {}
                    for matching in matchings(active):
                        found = False
                        for bits in range(1, 1 << len(matching)):
                            physical = sum((1 << a) | (1 << b) for j, (a, b) in enumerate(matching) if bits >> j & 1)
                            v, perm = canonical(recolor(w, d, physical))
                            if v in records:
                                compact = sum(1 << j for j, p in enumerate(active) if physical >> p & 1)
                                moves[compact] = (perm, v)
                                found = True
                                break
                        if not found:
                            break
                    else:
                        records[w] = (len(records), d, len(active)//2, moves)
                        changed = True
                        break
        targets = set(records) - seeds
        print("wheel", n, "seeds", len(seeds), "derived", len(targets), flush=True)
        assert targets
        witness = td / 'input.witness'
        text = f'MMFLIP1 {n} {len(records)}\n'
        for w, (rank, d, k, moves) in records.items():
            text += f'{"".join(map(str,w))} {rank} {int(w in targets)} {d} {k} {len(moves)}\n'
            for mask, (perm, v) in (moves.items() if moves else []):
                text += f'{mask} {perm} {"".join(map(str,v))}\n'
        witness.write_text(text)
        graph = td / 'graph'
        graph.write_text(f'{n+1} {n} {n+len(spokes)}\n' + ' '.join(map(str, range(n))) + '\n' +
                         ''.join(f'{j} {(j+1)%n}\n' for j in range(n)) + ''.join(f'{j} {n}\n' for j in spokes))
        table = td / 'table'
        table.write_text('boundary rank cost target\n' + ''.join(f'{"".join(map(str,w))} 0 0 0\n' for w in sorted(seeds)))
        for opts in ([], ['--synthesize'], ['--synthesize', '--merge'], ['--synthesize', '--singleton-seeds'], ['--synthesize', '--singleton-output'], ['--synthesize', '--singleton-output', '--witness-seeds'],
                     ['--synthesize', '--singleton-output', '--all-directions', '--short-flips', '--seed-bias'],
                     ['--synthesize', '--singleton-output', '--all-directions', '--target-bias', '--reuse-bias', '--exchange-cover'],
                     ['--synthesize', '--singleton-output', '--edge-cost', '--target-bias', '--reuse-bias', '--exchange-cover', '--dependency-weight', 4],
                     ['--synthesize', '--singleton-output', '--dag-passes', 1],
                     ['--synthesize', '--singleton-output', '--dag-passes', 2, '--shared-evaluations'],
                     ['--synthesize', '--singleton-output', '--dag-passes', 1, '--shared-evaluations', '--evaluation-block-size', 5, '--closing-cost', 3]):
            report = td / 'report.json'
            extra = ['--export-singletons', td / 'reselected.witness'] if '--singleton-output' in opts else []
            run([BASE / 'family-blocks', graph, witness, table, report, '--audit', '--cover-shapes', *opts, *extra])
            result = json.loads(report.read_text())
            if '--merge' in opts and n == 6:
                assert result['all_constructed']['union_blocks'] > 0
            facts = audit(result, n, spokes)
            covered = {canonical(w)[0] for f in facts for w in f}
            assert targets <= covered
            if extra:
                prefix = td / 'proof'
                run([BASE / 'flip-certificate', td / 'reselected.witness', prefix, '--raw', '--edge-traces', '--tail-sharing', '--block-size', 3, '--count-cache', 1])
                assert 'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')]).stdout
                (td / 'challenge.umd').unlink(missing_ok=True)
                (td / 'challenge.umd').symlink_to(prefix.with_suffix('.umd'))
                with prefix.with_suffix('.ump').open('rb') as stream:
                    checked = subprocess.run([BASE / 'independent-check'], cwd=td, stdin=stream, capture_output=True, timeout=20)
                assert checked.returncode == 0 and b'challenge proven' in checked.stdout
        if n == 4:
            # Eleven/twelve interior vertices must not trigger the old pilot
            # cap. A chain joined to the preceding three interior vertices has
            # just 24 proper colorings and leaves the wheel's boundary seeds
            # unchanged, so this checks the larger dimension cheaply and exactly.
            for interior_count in (11, 12):
                edges = [(j, (j+1)%n) for j in range(n)] + [(j, n) for j in spokes]
                edges += [(n+i, n+j) for i in range(1, interior_count)
                          for j in range(max(0, i-3), i)]
                graph.write_text(f'{n+interior_count} {n} {len(edges)}\n' +
                                 ' '.join(map(str, range(n))) + '\n' +
                                 ''.join(f'{u} {v}\n' for u, v in edges))
                run([BASE / 'family-blocks', graph, witness, table, report,
                     '--synthesize', '--singleton-output', '--audit'])
                result = json.loads(report.read_text())
                assert result['interior_vertices'] == interior_count
                assert result['proper_labelled_interior_assignments'] == 24
                facts = audit(result, n, spokes)
                assert targets <= {canonical(w)[0] for f in facts for w in f}
                for block in result['audit_blocks']:
                    if block['seed']:
                        colors = block['interior_colors']
                        assert all(colors[u] != colors[v] for u, v in edges if u >= n and v >= n)
        table.write_text('boundary rank cost target\n')
        assert 'reference seed set' in run([BASE / 'family-blocks', graph, witness, table, report], success=False).stderr
print('Family blocks: independent wheel closure, every family member and matching, palette views, exact unions, seed mismatch, exported singleton proof and both checkers pass.')
