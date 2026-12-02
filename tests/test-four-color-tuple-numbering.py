#!/usr/bin/env python3
"""Numbered-table bridge, with the existing fixed experimental background.

No graph invariant is asserted. Every lookup/update and final claim is replayed
by both kernels. Fixed setup and reusable symbolic accessors are separate costs.
"""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('tuple_pilot', ROOT/'tests/test-four-color-tuple-patch.py')
pilot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pilot)
BASE, probe = pilot.BASE, pilot.probe


def main():
    report = {}
    env = dict(os.environ, UM4CT_KERNEL_CALL_BUDGET='6000000')
    with tempfile.TemporaryDirectory(prefix='tuple-numbering-', dir=BASE) as temp:
        d = Path(temp)

        def run(name, records=None, text=None, numbered=True, invalid=False, writes=False, eager=False):
            if records is not None:
                pilot.write(d/'input', records)
            else:
                (d/'input').write_text(text)
            prefix = d/name
            cmd = [BASE/'tuple-patch-pilot', d/'input', prefix,
                   '--numeric-writes' if writes else '--numbered' if numbered else '--successor-values']
            if eager:cmd.append('--eager-patch-views')
            if invalid:
                result = subprocess.run(cmd, capture_output=True, timeout=20,
                                        preexec_fn=probe.limits, env=env)
                assert result.returncode and b'rejected' in result.stderr, result.stderr
                return
            probe.run(cmd, env=env)
            dump, proof = prefix.with_suffix('.umd'), prefix.with_suffix('.ump')
            assert b'challenge proven' in probe.run([ROOT/'check-solution', dump, proof]).stdout
            shutil.copyfile(dump, d/'challenge.umd')
            with proof.open('rb') as stream:
                assert b'challenge proven' in probe.run([BASE/'independent-check'], stdin=stream, cwd=d).stdout
            result = json.loads(prefix.with_suffix('.json').read_text())
            result.update(dump_bytes=dump.stat().st_size, proof_bytes=proof.stat().st_size)
            assert result['fixed_background_rules'] == (27 if writes else 23)
            assert result['generated'] == sum(result[key] for key in (
                'reads', 'updates', 'final_views', 'claim_closure', 'export_finalization',
                'numbering_initialization', 'accessor_preparation', 'patch_preparation'))
            dump.unlink();proof.unlink()
            report[name] = result
            return result

        # Symbolic payloads ensure accessors prove a parametric selection, not
        # equality of coincidentally equal concrete entries. Include empty and
        # non-power-of-two prefixes and queries outside their logical length.
        lines = []
        for depth in range(5):
            n = 1 << depth
            source = ['X' if i % 2 else 'Y' for i in range(n)]
            for length in range(n+1):
                lines.append(' '.join(map(str, ['F', depth, *source, length, *source[:length]])))
                for index in range(n+1):
                    want = source[index] if index < length else '0'
                    lines.append(' '.join(map(str, ['P', depth, *source, length, index, want])))
        run('prefixes', text=f'UM4CT-TUPLE-PATCH-1 {len(lines)}\n'+'\n'.join(lines)+'\n')
        run('single-outside', text='UM4CT-TUPLE-PATCH-1 1\nP 2 X Y X Y 3 3 0\n')
        run('single-empty', text='UM4CT-TUPLE-PATCH-1 1\nP 1 X Y 0 1 0\n')
        patches=[]
        for depth in range(6):
            n=1<<depth
            for positions in ([], [0], [n-1], list(range(n)), list(range(0,n,2))):
                source=['X' if i%2 else 'Y' for i in range(n)]
                changes=[(i, 'Y' if i%2 else 'X') for i in positions]
                result=source[:]
                for i,v in changes:result[i]=v
                patches.append(['W',source,changes,result])
        run('symbolic-writes',patches,writes=True)
        run('wrong-numeric-write', [['W',[1,2,3,4],[(2,9)],[1,2,3,4]]],writes=True,invalid=True)
        run('changed-numeric-sibling', [['W',[1,2,3,4],[(2,9)],[8,2,9,4]]],writes=True,invalid=True)
        for name, text in {
            'wrong-value': 'R 2 1 2 3 4 2 4',
            'wrong-prefix': 'P 2 1 2 3 4 2 2 3',
            'wrong-empty': 'P 1 X Y 0 1 Y',
            'wrong-final-view': 'F 2 1 2 3 4 3 1 2 4',
            'wrong-final-order': 'F 2 1 2 3 4 4 1 3 2 4',
        }.items():
            run(name, text=f'UM4CT-TUPLE-PATCH-1 1\n{text}\n', invalid=True)

        combined, combined_final, instruction_batch = [], [], []
        for graph in ('cf001', 'cf110', 'cf219'):
            records = pilot.graph_records(graph)
            combined.extend(records)
            run(graph+'-raw', records, numbered=False)
            run(graph+'-numbered', records)
            run(graph+'-numeric-writes',records,writes=True)
            instructions=pilot.graph_records(graph,instructions=True)
            instruction_batch.extend(instructions)
            run(graph+'-instruction-writes',instructions,writes=True)
            if graph=='cf219':
                control=run(graph+'-eager-numeric-writes',records,writes=True,eager=True)
                candidate=report[graph+'-numeric-writes']
                for metric in ('patch_preparation','generated','exported','proof_bytes'):
                    assert candidate[metric]<control[metric], (metric,candidate,control)
            pilot.write(d/'with-views', records)
            body=(d/'with-views').read_text().splitlines()[1:]
            writes=[r for r in records if r[0]=='W']
            length=2+2*(len(writes)//3)
            for _, _, _, table in writes[-3:]:
                body.append(' '.join(map(str, ['F', len(table).bit_length()-1, *table, length, *table[:length]])))
            run(graph+'-final-views', text=f'UM4CT-TUPLE-PATCH-1 {len(body)}\n'+'\n'.join(body)+'\n')
            combined_final.extend(body)
        run('three-graphs-raw', combined, numbered=False)
        shared = run('three-graphs-numbered', combined)
        assert shared['accessor_preparation'] < sum(report[g+'-numbered']['accessor_preparation'] for g in ('cf001', 'cf110', 'cf219'))
        run('three-graphs-final-views', text=f'UM4CT-TUPLE-PATCH-1 {len(combined_final)}\n'+'\n'.join(combined_final)+'\n')
        run('three-graphs-numeric-writes', text=f'UM4CT-TUPLE-PATCH-1 {len(combined_final)}\n'+'\n'.join(combined_final)+'\n',writes=True)
        run('three-graphs-instruction-writes',instruction_batch,writes=True)
        report['negative_cases'] = 7
        report['scope'] = 'Numbered reads, numeric sparse writes and final canonical list views; no H/Y preservation or full graph validation.'
    (BASE/'tuple-numbering-regression.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
