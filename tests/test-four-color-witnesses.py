#!/usr/bin/env python3
"""Witness-first arguments, counted SAT coverage, and rejection of lost reasons."""
import gzip
import importlib.util
import json
from pathlib import Path
import tempfile

ROOT=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('witness',ROOT/'prover/four-color/experiment/witness-survey.py')
witness=importlib.util.module_from_spec(spec);spec.loader.exec_module(witness)
with tempfile.TemporaryDirectory(prefix='test-witness-',dir=witness.BASE) as td:
    d=Path(td);out=d/'result'
    report=witness.trial('cf001',15,out,True)
    assert report['bulk_tables_used'] is False
    assert report['production']['result']=='COMPLETE'
    assert report['production']['main_variables']==40 # one-hot, 10 vertices
    assert report['Boolean_totals']['exported_steps']>0
    assert {r['part'] for r in report['micromath']}=={
        'switch-coverage-1-0','switch-coverage-2-0','switch-coverage-3-0','final-refutation'}
    assert sum(p['queries'] for p in report['audit']['matching_proofs'])==report['production']['repair_derivations']
    for path in out.glob('*.gz'):
        (d/path.stem).write_bytes(gzip.decompress(path.read_bytes()))
    cert=json.loads((d/'full.witnesses.json').read_text())
    assert len(cert['arguments'])==report['production']['repair_derivations']
    assert all(w['target_family']<a['family'] for a in cert['arguments'] for w in a['switches'])
    assert (d/'full.separations').read_text().startswith('palette\n')
    # Endpoint-first lex clauses determine color zero; no extra fixed-color
    # assumption is used. Each witness nevertheless carries the premise.
    assert not json.loads((d/'full.meta').read_text())['fixed_red']
    assert all(int(line.split()[1])==0 for line in (d/'full.separations').read_text().splitlines()[1:])
    # Removing ALL reasons for one argument must invalidate it, even though
    # its source family and the final refutation have been left unchanged.
    events=d/'full.q1.events';original=events.read_text();rows=[];inside=False;removed=False
    for line in original.splitlines():
        if line=='begin' and not removed:inside=True
        if inside and line.startswith('switch '):continue
        rows.append(line)
        if inside and line=='end':inside=False;removed=True
    assert removed;events.write_text('\n'.join(rows)+'\n')
    try:witness.module('full-check').audit(d/'graph',d/'seed',d/'full',tuple(cert['contract']),coverage=True)
    except AssertionError:pass
    else:raise AssertionError('accepted family after deleting all its witness reasons')
print('Witness-only generation, all coverage/final kernel proofs, and missing-reason rejection passed.')
