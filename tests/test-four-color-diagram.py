#!/usr/bin/env python3
"""One-stream diagram certificate: both checkers and rejected corrupt inputs."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / 'build/four-color'
spec = importlib.util.spec_from_file_location('diagram', ROOT / 'prover/four-color/experiment/diagram-replay.py')
m = importlib.util.module_from_spec(spec);spec.loader.exec_module(m)

with tempfile.TemporaryDirectory(prefix='diagram-regression-', dir=BASE) as temp:
    d = Path(temp)
    witness = d / 'input.witness';witness.write_text(m.WHEEL)
    # A wheel plus a pendant interior vertex. Its interior edge must actually
    # be checked; the one-interior-vertex wheel alone cannot exercise that.
    graph = {'vertices': 6, 'ring': [2,3,4,5],
             'edges': [[0,1],[0,2],[0,3],[0,4],[0,5],[2,3],[3,4],[4,5],[2,5]],
             'contract': [[0,2]]}
    for dag,broad,merge,native in ((False,False,False,False),(True,False,False,False),(False,True,False,False),(False,False,True,False),(False,True,True,False),(False,True,False,True),(False,False,False,True)):
        bundle, cnf = m.inputs(graph, witness, d, dag,broad,native=native)
        lrat = d / 'input.lrat'
        solver_cnf=cnf
        if merge:
            solver_cnf=d/'augmented.cnf'
            prefix_steps,mapping,last,stats=m.merger.augment(cnf,graph,solver_cnf)
        sat = subprocess.run([ROOT/'sat/cadical/build/cadical','--quiet','--lrat','--no-binary',solver_cnf,lrat],capture_output=True,timeout=20)
        assert sat.returncode == 20
        if merge:lrat.write_text(prefix_steps+m.merger.remap_lrat(lrat.read_text(),mapping,last))
        m.assembly.old.full.survey.check.check_lrat(cnf,lrat)
        chosen=witness
        if broad:chosen,selection=m.trim_witness(witness,cnf,lrat,graph,d/'selected.witness')
        for raw,blocks in ([(False,False),(True,False)] + ([(False,True),(True,True)] if native else [])):
            prefix = d / 'proof'
            cmd = [BASE/'flip-certificate',chosen,prefix,'--edge-traces','--tail-sharing','--block-size','4',
                   '--count-cache','1','--cache','1','--diagram',bundle,'--lrat',lrat]
            if raw:cmd.append('--raw')
            result = subprocess.run(cmd,capture_output=True,text=True,timeout=20,env=dict(os.environ,MICROMATH_DIAGRAM_BLOCKS=str(int(blocks))))
            assert result.returncode == 0, result.stderr
            for command, kwargs in (([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')],{}),
                                    ([BASE/'independent-check'],{'cwd':d})):
                (d/'challenge.umd').unlink(missing_ok=True)
                (d/'challenge.umd').symlink_to(prefix.with_suffix('.umd'))
                with prefix.with_suffix('.ump').open('rb') as stream:
                    checked = subprocess.run(command,stdin=stream,capture_output=True,text=True,timeout=20,**kwargs)
                assert checked.returncode == 0 and 'challenge proven' in checked.stdout, checked.stderr
            report = json.loads(Path(str(prefix)+'.diagram.json').read_text())
            if broad:assert report['family_calls'] > 0
            if native:
                assert report['native_eval_calls'] == sum(report[k] for k in (
                    'native_uncons_calls','native_compose_calls','native_transition_calls',
                    'native_good_calls','native_finish_calls'))
                assert report['native_cells'] and report['native_observations']
                if blocks:assert report['native_block_uses'] and report['native_block_preparation']
            assert report['interior_check_calls'] > 0 and (report['native_eval_calls'] if native else report['observation_calls']) > 0 and report['sat_replay_calls'] > 0
        original = bundle.read_text().splitlines()
        # The first supplied interior witness has equal endpoint colors.
        witness_line = 2 + len(graph['edges']) + len(graph['contract'])
        corrupt = original.copy();colors = corrupt[witness_line].split();colors[1] = colors[0]
        corrupt[witness_line] = ' '.join(colors);bundle.write_text('\n'.join(corrupt)+'\n')
        failed = subprocess.run(cmd,capture_output=True,text=True,timeout=20)
        assert failed.returncode and (broad or 'kernel-checked seed witness and compatibility' in failed.stderr), failed.stderr
        bundle.write_text('\n'.join(original)+'\n')
        # A SAT image may only refer to a boundary actually proved by Kempe.
        # Replace all target words with the same word, keeping clause IDs stable.
        header = list(map(int, original[0].split()[1:]))
        start = witness_line + header[4]
        corrupt = original.copy()
        for i in range(start, start+header[5]):corrupt[i] = '0000'
        bundle.write_text('\n'.join(corrupt)+'\n')
        failed = subprocess.run(cmd,capture_output=True,text=True,timeout=20)
        assert failed.returncode, 'accepted unproved SAT target images'
print('Combined diagram: checked interior witnesses, Kempe exclusions, exact/DAG/family SAT, native filters, RUP compression, raw/pruned replay and corruption rejection passed.')
