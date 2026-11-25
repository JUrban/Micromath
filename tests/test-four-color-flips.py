#!/usr/bin/env python3
"""Assumption-based list-flip experiment; no ordinary theory is strengthened."""
from pathlib import Path
import json
import itertools
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'
WHEEL = '''MMFLIP1 4 3
0102 0 0 0 0 0
0121 0 0 0 0 0
0123 1 1 2 2 2
3 108 0121
6 180 0102
'''


def run(args, success=True, **kwargs):
    result = subprocess.run(list(map(str, args)), capture_output=True, timeout=20, **kwargs)
    assert (result.returncode == 0) == success, (args, result.stdout, result.stderr)
    return result


# Check the representation equation independently, including selected closing
# edges and all six palettes fixing zero. The C evaluator uses the edge rule;
# this audit computes the recolored vertices first.
for width in range(2, 6):
    for tail in itertools.product(range(4), repeat=width-1):
        vertices = (0,) + tail
        edges = tuple(vertices[i] ^ vertices[(i+1) % width] for i in range(width))
        if 0 in edges:
            continue
        for delta in (1, 2, 3):
            active = [i for i, edge in enumerate(edges) if edge != delta]
            for mask in range(1, 1 << len(active)):
                if mask.bit_count() % 2:
                    continue
                selected = {p for j, p in enumerate(active) if mask >> j & 1}
                changed = [0]
                flag = 0
                for i in range(1, width):
                    flag ^= i-1 in selected
                    changed.append(vertices[i] ^ (delta if flag else 0))
                for rest in itertools.permutations((1, 2, 3)):
                    palette = (0,) + rest
                    actual = tuple(palette[changed[i]] ^ palette[changed[(i+1) % width]] for i in range(width))
                    predicted = tuple(palette[edge ^ (delta if i in selected else 0)] for i, edge in enumerate(edges))
                    assert actual == predicted


with tempfile.TemporaryDirectory(prefix='flip-regression-', dir=BASE) as temp:
    d = Path(temp)
    witness = d / 'wheel.witness'
    witness.write_text(WHEEL)
    snapshots = []
    for capacity, raw in ((0, False), (1, False), (128, False), (128, True)):
        prefix = d / f'case-{capacity}-{raw}'
        run([BASE / 'flip-certificate', witness, prefix, '--cache', capacity] + (['--raw'] if raw else []))
        result = json.loads(prefix.with_suffix('.json').read_text())
        assert result['derived'] == 1 and result['flips'] == 2 and result['targets'] == 1
        assert result['count_steps'] == 4 and result['transport_steps'] == 2
        assert result['join_steps'] == 2 and result['close_steps'] == 3 + result['close_preparation']
        if capacity == 0:
            assert result['evaluated_cells'] == 8 and result['flip_steps'] == 16
        assert result['generated'] == sum(result[k + '_steps'] for k in ('seed', 'count', 'flip', 'transport', 'join', 'close', 'final'))
        checked = run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')])
        assert b'challenge proven' in checked.stdout
        link = d / 'challenge.umd'
        link.unlink(missing_ok=True)
        link.symlink_to(prefix.with_suffix('.umd'))
        with prefix.with_suffix('.ump').open('rb') as stream:
            checked = run([BASE / 'independent-check'], cwd=d, stdin=stream)
        assert b'challenge proven' in checked.stdout
        snapshots.append(prefix.with_suffix('.umd').read_bytes())
    assert all(s == snapshots[0] for s in snapshots), 'cache/export mode changed the experimental challenge'
    # The same host witness is checked under vertex and XOR-edge encodings.
    # The second fixture uses identity palettes, exposing unchanged suffixes.
    identity_wheel = WHEEL.replace('0102', '0103').replace('0121', '0323').replace('3 108', '3 228').replace('6 180', '6 228')
    for fixture in (WHEEL, identity_wheel):
        witness.write_text(fixture)
        for edges in (False, True):
            for capacity in (0, 1, 128):
                prefix = d / f'tail-{edges}-{capacity}'
                run([BASE / 'flip-certificate', witness, prefix, '--tail-sharing', '--cache', capacity] + (['--edge-traces'] if edges else []))
                data = json.loads(prefix.with_suffix('.json').read_text())
                assert data['flip_steps'] == 2*data['evaluated_cells'] + data['identity_tails']
                assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')]).stdout
                link = d / 'challenge.umd'
                link.unlink(missing_ok=True)
                link.symlink_to(prefix.with_suffix('.umd'))
                with prefix.with_suffix('.ump').open('rb') as stream:
                    assert b'challenge proven' in run([BASE / 'independent-check'], cwd=d, stdin=stream).stdout
                if fixture == identity_wheel:
                    assert data['identity_tails'] > 0
    for fixture in (WHEEL, identity_wheel):
        witness.write_text(fixture)
        for size in (2, 3, 4, 5, 6):
            for capacity in (0, 1, 128):
                prefix = d / f'block-{size}-{capacity}'
                run([BASE / 'flip-certificate', witness, prefix, '--edge-traces', '--tail-sharing', '--block-size', size,
                     '--cache', capacity, '--count-cache', capacity])
                data = json.loads(prefix.with_suffix('.json').read_text())
                assert data['block_preparation'] > 0 and data['count_preparation'] > 0
                assert b'challenge proven' in run([ROOT / 'check-solution', prefix.with_suffix('.umd'), prefix.with_suffix('.ump')]).stdout
                link = d / 'challenge.umd'; link.unlink(missing_ok=True); link.symlink_to(prefix.with_suffix('.umd'))
                with prefix.with_suffix('.ump').open('rb') as stream:
                    assert b'challenge proven' in run([BASE / 'independent-check'], cwd=d, stdin=stream).stdout
    # Mixed layouts are canonical across all inputs and flip outputs. The
    # untrusted planner can change the layout but not the checked semantics.
    for fixture in (WHEEL, identity_wheel):
        witness.write_text(fixture)
        for flags in (['--adaptive-blocks'], ['--block-layout','2,1,1'], ['--block-layout','1,3']):
            for raw in (False,True):
                prefix=d/'mixed'
                run([BASE/'flip-certificate',witness,prefix,'--edge-traces','--tail-sharing',
                     '--cache',1,'--count-cache',1,*flags,*(['--raw'] if raw else [])])
                data=json.loads(prefix.with_suffix('.json').read_text())
                assert sum(data['block_layout'])==4
                assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')]).stdout
                link=d/'challenge.umd';link.unlink(missing_ok=True);link.symlink_to(prefix.with_suffix('.umd'))
                with prefix.with_suffix('.ump').open('rb') as stream:
                    assert b'challenge proven' in run([BASE/'independent-check'],cwd=d,stdin=stream).stdout
        failed=run([BASE/'flip-certificate',witness,d/'invalid-layout','--block-layout','2,3'],success=False)
        assert b'block layout covers boundary' in failed.stderr
    witness.write_text(WHEEL)
    census=d/'premises.json'
    run(['python3', ROOT/'prover/four-color/experiment/premise-reuse.py',witness,'--output',census])
    reuse=json.loads(census.read_text())
    assert reuse['derived']==1 and reuse['ordered_pairs']['uses']==1
    assert reuse['ordered_pairs']['repeated_uses']==0 and reuse['all_cooccurring_pairs']['maximum']==1
    mutations = {
        'wrong_predecessor': (WHEEL.replace('6 180 0102', '6 180 0121'), b'SUB2'),
        'wrong_count': (WHEEL.replace('0123 1 1 2 2 2', '0123 1 1 1 2 2'), b'count/properness'),
        'missing_case': (WHEEL.replace('0123 1 1 2 2 2', '0123 1 1 2 2 1').replace('6 180 0102\n', ''), b'incomplete matching cover'),
        'bad_palette': (WHEEL.replace('3 108 0121', '3 0 0121'), b'palette permutation'),
        'future_predecessor': (WHEEL.replace('6 180 0102', '6 180 0123'), b'earlier predecessor'),
    }
    for name, (text, diagnostic) in mutations.items():
        witness.write_text(text)
        result = run([BASE / 'flip-certificate', witness, d / name], success=False)
        assert diagnostic in result.stderr, (name, result.stderr)
        result = run([BASE / 'flip-certificate', witness, d / (name + '-traces'), '--edge-traces', '--tail-sharing', '--block-size', 3], success=False)
        assert diagnostic in result.stderr, (name, result.stderr)
    table = d / 'wheel.tsv'
    table.write_text('boundary\trank\tguaranteed_swaps\ttarget\tsegments\tdirection\tmaximum_segments\n'
                     '0101\t-1\t-1\t0\t0\t0\t0\n'
                     '0102\t0\t0\t0\t0\t0\t0\n'
                     '0121\t0\t0\t0\t0\t0\t0\n'
                     '0123\t1\t1\t1\t2\t2\t2\n')
    run(['python3', ROOT / 'prover/four-color/experiment/flip-survey.py', '--table', table,
         '--output', d / 'survey', '--cache-sizes', 1, '--memory-mib', 512, '--seconds', 15])
    survey = json.loads((d / 'survey/summary.json').read_text())
    assert len(survey['runs']) == 2
    assert all(r['kernel_check']['exit'] == r['independent_check']['exit'] == 0 for r in survey['runs'])
    assert not list((d / 'survey').glob('*.ump')) and not list((d / 'survey').glob('*.umd'))
    assert not list((d / 'survey').glob('*.witness'))
print('Experimental list flips: vertex/edge equivalence including closing edges, identity tails, exact local costs, conditional conclusion, cache collisions, raw/pruned export, independent checks and five rejected corruptions pass.')
