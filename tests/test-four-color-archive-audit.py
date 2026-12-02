"""The host coverage audit must reject bad arithmetic and DAG references."""
import copy
import gzip
import importlib.util
from pathlib import Path
import subprocess
import tempfile
ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
HERE=ROOT/'prover/four-color/experiment'
def module(name):
    s=importlib.util.spec_from_file_location(name,HERE/(name+'.py'));m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
a=module('archive-coverage');reader=module('analyze-charge-cancellation');g=reader.gb
with gzip.open(BASE/'degree5-archive/presentation.gz','rt') as f:
    r=reader.ArchiveReader(f);r.expect('UM4CT-SCOPED-PRESENTATION-1');r.expect('1');case=r.value()
with tempfile.TemporaryDirectory(dir=BASE,prefix='audit-test-') as tmp:
    tables=Path(tmp)/'tables';tables.write_text(g.p.encode(a.table_data(g.lb)))
    def run(c,good):
        data='UM4CT-SCOPED-PRESENTATION-1 1\n'+g.p.encode(c)+'\n'
        r=subprocess.run([BASE/'archive-audit',tables],input=data.encode(),capture_output=True,timeout=20)
        assert (r.returncode==0)==good,r.stderr
    run(case,True)
    f=g.qm.fields(copy.deepcopy(case));row=g.qm.fields(f[2][-1]);row[1]=99;f[2][-1]=g.p.tup(*row);run(g.p.tup(*f),False)
    f=g.qm.fields(copy.deepcopy(case));row=g.qm.fields(f[2][-1]);row[3]=len(f[2]);f[2][-1]=g.p.tup(*row);run(g.p.tup(*f),False)
    f=g.qm.fields(copy.deepcopy(case));cap=f[3][0];bound=cap[1][1][0];data=g.qm.fields(bound[0]);data[4]=9999
    cap[1][1][0]=(g.p.tup(*data),bound[1]);run(g.p.tup(*f),False)
print('Archive audit: complete degree-5 input accepted, three corrupted inputs rejected (host checks only)')
