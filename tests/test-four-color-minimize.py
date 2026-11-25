#!/usr/bin/env python3
"""Verify short theory-conflict interfaces and both Boolean replay routes."""
import importlib.util
import json
from pathlib import Path
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
s=importlib.util.spec_from_file_location('minimize',ROOT/'prover/four-color/experiment/minimize-survey.py')
m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
with tempfile.TemporaryDirectory(prefix='minimize-test-',dir=BASE) as td:
    d=Path(td);report=m.trial(d/'report.json');rows={(x['case'],x['mode']):x for x in report['cases']}
    for case in ('12-active','14-active'):
        assert rows[case,'prime']['proof']['exported_steps']<rows[case,'cut']['proof']['exported_steps']
        assert rows[case,'prime']['proof']['generated_calls']<rows[case,'cut']['proof']['generated_calls']
        assert rows[case,'prime']['producer']['block_literals']<rows[case,'cut']['producer']['block_literals']
    graph,_=m.survey.graph_fixture(d)
    for word,fixed in [('01210103232301',2),('01010101020213',3)]:
        prefix=d/'prime';m.survey.run([BASE/'symbolic-kempe',graph,word,fixed,prefix,'--conflicts','prime'])
        witness=d/'prime.witness';cnf=d/'prime.coverage.cnf'
        active,_=m.survey.check.check_kempe(graph,witness,cnf)
        chords=[(a,b) for i,a in enumerate(active) for j,b in enumerate(active) if i<j and (j-i)%2]
        matchings=[set(chords.index(e)+1 for e in p) for p in m.survey.pairings(active)]
        # Each prime clause is deletion-minimal relative to T & its own
        # original cut, not merely relative to the final contradictory CNF.
        for cut,blocks in m.conflict.groups(witness):
            for block in blocks:
                for i in range(len(block)):
                    shorter=block[:i]+block[i+1:]
                    assert any(set(cut)&p and all(-lit in p for lit in shorter) for p in matchings)
        # Over-strengthening a semantic clause must be detected before replay.
        lines=witness.read_text().splitlines()
        for i,line in enumerate(lines):
            parts=line.split()
            if parts[0]=='block' and len(parts)>2:
                del parts[1];lines[i]=' '.join(parts);break
        bad=d/'bad.witness';bad.write_text('\n'.join(lines)+'\n')
        try:m.survey.check.check_kempe(graph,bad,cnf)
        except AssertionError:pass
        else:raise AssertionError('invalid conflict strengthening accepted')
print('Conflict reductions preserve coverage; prime clauses are deletion-minimal; direct and bridged Micromath proofs independently pass; malformed reduction rejected.')
