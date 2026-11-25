#!/usr/bin/env python3
"""Small offline regression for the untrusted census and its witness sampler."""
import csv
import io
from pathlib import Path
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
expected={'cf001':(6,31,16),'cf002':(7,91,39),'cf006':(9,820,266),'cf328':(10,2461,500)}
programs=[]
for name in expected:
    words=(ROOT/f'prover/four-color/data/{name}.config').read_text().split()
    programs.append(name+' '+' '.join(words[3+int(words[2]):-1])+'\n')
def census(lines):
    text=subprocess.run([BASE/'workload','--dag'],input=''.join(lines),text=True,capture_output=True,check=True).stdout
    rows=list(csv.DictReader(io.StringIO(text)))
    for row in rows:
        assert tuple(int(row[k]) for k in ('ring','states','extendable'))==expected[row['name']]
        assert int(row['min_rows'])<=int(row['max_rows'])
        assert sum(map(int,row['min_run_hist'].split(':')))==int(row['missing'])
        assert sum(map(int,row['max_run_hist'].split(':')))==int(row['missing'])
    return rows
rows=census(programs);reverse=census(programs[::-1])
assert rows[-1]['dag_nodes']==reverse[-1]['dag_nodes'],'shared nodes should not depend on catalog order'
with tempfile.TemporaryDirectory(prefix='workload-test-',dir=BASE) as directory:
    d=Path(directory);step=d/'sample.step';prefix=d/'sample'
    subprocess.run([BASE/'workload','--sample',step],input=programs[0],text=True,capture_output=True,check=True)
    proof=subprocess.run([BASE/'coverage-experiment',step,prefix],text=True,capture_output=True,check=True)
    result=subprocess.run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')],text=True,capture_output=True,check=True)
    assert 'challenge proven' in result.stdout
print('Workload census, order-independent DAG sharing, and sampled kernel proof passed.')
