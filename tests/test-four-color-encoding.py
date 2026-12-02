"""Certify the actual coloring code, and reject changed code without host audit."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import sys

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
BINARY=Path(os.environ.get('UM4CT_TEST_BINARY', str(BASE/'structure-certificate')))
indexed='--indexed-orbits' in sys.argv
sparse='--sparse' in sys.argv or indexed
options=['--indexed-orbits'] if indexed else ['--sparse'] if sparse else ['--direct'] if '--direct' in sys.argv else []
spec=importlib.util.spec_from_file_location('structure_input',ROOT/'prover/four-color/experiment/structure-input.py')
source=importlib.util.module_from_spec(spec);spec.loader.exec_module(source)


def run(args,**kw):
    p=subprocess.run(list(map(str,args)),capture_output=True,timeout=30,**kw)
    assert p.returncode==0,(args,p.stdout.decode(),p.stderr.decode())
    return p.stdout


def read(path):
    words=iter(path.read_text().split());assert next(words)=='UM4CT-ENCODING-1'
    def value():
        tag=next(words)
        if tag=='n':return int(next(words))
        if tag=='t':return True
        if tag=='p':return (value(),value())
        assert tag=='l',tag
        return [value() for _ in range(int(next(words)))]
    result=value();assert next(words,None) is None
    return result


def write(path,x):
    def value(x):
        if x is True:return 't'
        if isinstance(x,int):return 'n '+str(x)
        if isinstance(x,tuple):return 'p '+' '.join(map(value,x))
        return 'l '+str(len(x))+' '+' '.join(map(value,x))
    path.write_text('UM4CT-ENCODING-1\n'+value(x)+'\n')


with tempfile.TemporaryDirectory(prefix='encoding-replay-',dir=BASE) as tmp:
    d=Path(tmp);inventory=None;cases=[]
    def checked():
        assert b'challenge proven' in run([ROOT/'check-solution',d/'case.umd',d/'case.ump'])
        shutil.copyfile(d/'case.umd',d/'challenge.umd')
        assert b'challenge proven' in run([BASE/'independent-check'],input=(d/'case.ump').read_bytes(),cwd=d)
    for name in ['cf001','cf002','cf004','cf006','cf110','cf328']:
        words=(ROOT/f'prover/four-color/data/{name}.config').read_text().split()
        count=int(words[2]);indices=list(map(int,words[3:3+count]));program=words[3+count:-1]
        fields=source.witnesses(source.source.maps.configuration(program,indices,with_map=True))
        if sparse:fields=source.sparse_witnesses(fields)
        if indexed:fields=source.orbit_witnesses(fields)
        source.write(d/'input',fields)
        run([BINARY,d/'input',d/'case','--write-encoding',d/'encoding']+options)
        checked();new=(d/'case.assumptions').read_bytes()
        if inventory is None:inventory=new
        assert new==inventory and len(new.splitlines())==json.loads((d/'case.json').read_text())['admissions']
        report=json.loads((d/'case.json').read_text())
        assert report['schema_count']==((95 if indexed else 95 if sparse else 92) + (90 if options else 0)), report
        assert all(line.split()[0] not in (b'structure-soundness', b'encoding-soundness') for line in new.splitlines()), new
        cases.append((fields,read(d/'encoding')))
    # Re-reading flattens ExtensionCode's balanced lists and rebuilds them with a
    # different tree shape. The correspondence must still be proved extensionally.
    fields,original=cases[0];source.write(d/'input',fields);write(d/'encoding',original)
    run([BINARY,d/'input',d/'case','--encoding-file',d/'encoding']+options)
    checked();assert (d/'case.assumptions').read_bytes()==inventory
    names,(layout,(code,contracts))=original
    assert len(layout[0]) and len(layout[1][0]) and len(contracts)
    failures=[]
    def reject(label,edit):
        n,(l,(c,k))=copy.deepcopy(original);edit(n,l,c,k)
        write(d/'bad',(n,(l,(c,k))))
        p=subprocess.run([BINARY,d/'input',d/'bad-result','--encoding-file',d/'bad']+options,capture_output=True,timeout=30)
        assert p.returncode!=0,(label,p.stdout.decode())
        assert b'encoding certificate rejected' in p.stderr,(label,p.stderr.decode())
        assert (d/'bad-result.assumptions').read_bytes()==inventory
        failures.append(label)
    reject('duplicate name',lambda n,l,c,k:n.__setitem__(0,n[1]))
    reject('out-of-range name index',lambda n,l,c,k:l[1][0].__setitem__(0,(len(n),l[1][0][0][1])))
    reject('missing name',lambda n,l,c,k:n.pop())
    reject('boundary rotation',lambda n,l,c,k:l[1][0].append(l[1][0].pop(0)))
    reject('reversed boundary orientation',lambda n,l,c,k:l[1][0].reverse())
    reject('missing interior vertex',lambda n,l,c,k:c[1][1].pop())
    reject('altered interior edge',lambda n,l,c,k:c[0].__setitem__(0,(c[0][0][0],c[0][0][0])))
    reject('missing internal edge in BOTH tables',lambda n,l,c,k:(l[0].pop(),c[0].pop()))
    reject('omission compensated by duplicate',lambda n,l,c,k:(l[0].__setitem__(-1,l[0][0]),c[0].__setitem__(-1,c[0][0])))
    reject('duplicate internal edge in BOTH tables',lambda n,l,c,k:(l[0].append(l[0][0]),c[0].append(c[0][0])))
    reject('boundary name swap',lambda n,l,c,k:c[1][0].__setitem__(0,(c[1][0][1][0],c[1][0][0][1])))
    group=next(i for i,g in enumerate(layout[1][0]) if g[1])
    reject('missing cross edge in BOTH tables',lambda n,l,c,k:(l[1][0][group][1].pop(),c[1][0][group][1].pop()))
    reject('duplicate cross edge in BOTH tables',lambda n,l,c,k:(l[1][0][group][1].append(l[1][0][group][1][0]),c[1][0][group][1].append(c[1][0][group][1][0])))
    reject('incorrect contracted endpoint',lambda n,l,c,k:k.__setitem__(0,(k[0][0],k[0][0])))
    reject('missing contracted edge',lambda n,l,c,k:k.pop())
    duplicated=copy.deepcopy(fields);duplicated[15][0].append(duplicated[15][0][0])
    if sparse:duplicated[18][0].append(duplicated[18][0][0])
    source.write(d/'input',duplicated)
    reject('duplicate original neighbor',lambda n,l,c,k:None)
    source.write(d/'input',fields)
    # A reversed pair denotes the same unordered contracted edge, and should pass.
    n,(l,(c,k))=copy.deepcopy(original);k[0]=(k[0][1],k[0][0]);write(d/'encoding',(n,(l,(c,k))))
    run([BINARY,d/'input',d/'case','--encoding-file',d/'encoding']+options);checked()
print(('Indexed orbits: ' if indexed else 'Sparse recipes: ' if sparse else 'Direct recipes: ' if options else '')+f'Encoding replay: six actual ExtensionCode graphs, both checkers, fixed schema inventory; '
      f'{len(failures)} altered encodings rejected; alternate list trees and contract orientation checked')
