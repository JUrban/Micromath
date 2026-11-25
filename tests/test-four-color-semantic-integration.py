"""Signed bounds inside complete hubcap and scoped presentation consumers.

All source exclusions/forced-base hypotheses remain explicit. Fixed global
mathematics stays admitted; input-dependent facts are checked by both kernels.
"""
import copy
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
HERE=ROOT/'prover/four-color/experiment'
def load(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

options=load('bound-options');scope=load('presentation-scope-input');typed=load('typed-presentation-input')
hub=load('hubcap-assembly-input');stream=load('stream-check')
probe=load('bound-sat-probe')


def main():
    env=options.signed_environment(integrated=True)
    env['MM4CT_KERNEL_CALL_BUDGET']='6000000'
    assert options.signed_environment({'MM4CT_PROOF_SECONDS':'3','MM4CT_SCALAR_BOUNDS':'1'})['MM4CT_PROOF_SECONDS']=='3'
    assert 'MM4CT_SCALAR_BOUNDS' not in options.signed_environment({'MM4CT_SCALAR_BOUNDS':'1'})
    assert options.signed_environment({'MM4CT_WORKSPACE_MIB':'32768','MM4CT_COLLECT_TEMPORARIES':'1'})['MM4CT_WORKSPACE_MIB']=='32768'
    rows=[]
    with tempfile.TemporaryDirectory(prefix='semantic-integration-',dir=BASE) as tmp:
        root=Path(tmp)
        def run(name,cases,kind,*,invalid=False):
            d=root/name;d.mkdir();prefix=d/'proof';source=d/'input'
            if kind=='hubcap':
                hub.write(source,cases);command=[BASE/'hubcap-assembly-certificate','--raw',source,prefix]
            else:
                scope.write(source,cases);command=[BASE/'presentation-certificate','--scoped','--raw',source,prefix]
            if invalid:
                r=subprocess.run(list(map(str,command)),env=env,capture_output=True,timeout=20,preexec_fn=probe.limits)
                assert r.returncode>0 and any(s in r.stderr for s in
                    (b'rejected',b'cannot close',b'guarded scalar match index')),r.stderr[-2000:]
                return
            measured=stream.run(command,prefix,d,1024,20,env=env)
            result=json.loads(prefix.with_suffix('.json').read_text())
            assumptions=prefix.with_suffix('.assumptions').read_text()
            assert 'local-bound-induction' not in assumptions
            assert 'local-bound-map-transport' not in assumptions
            rows.append(dict(name=name,generated=result['generated'],exported=result['exported'],
                             bytes=measured['certificate_bytes'],resources=measured['resources']))
        sample=hub.sample_case()
        run('hubcap',[sample],'hubcap')
        for name,case in [('scope',scope.scoped(scope.p.sample_case())),
                          ('direct-matches',scope.scoped(scope.p.match_case())),
                          ('high-first',scope.scoped(scope.p.sample_case(),high_first=True)),
                          ('broad-base',scope.reuse_case()),('mirror',scope.mirror_case()),
                          ('closed-rotation',scope.closed_case()),('closed-mirror',scope.closed_case(True))]:
            run(name,[case],'scope')
        # Exact-spoke fan introduction, both split orders and the branch-local
        # base fallback. These are the typed splits used in the large roots.
        for fallback in (False,True):
            for high in (0,1):
                h,part,_,caps,matches=scope.f(scope.p.sample_case())
                part=copy.deepcopy(part);part[3]=(0,[(8,9),*part[3][1][1:]])
                base=copy.deepcopy(part)
                if fallback:base[3]=typed.d.sector()
                first=typed.split(part,3,4,5,high);second=typed.split(part,3,4,5,1-high)
                fb=first if fallback else typed.split(base,3,4,5,high)
                box=typed.g.lb.box;tup=scope.tup
                nodes=[tup(box(first),0,0,0,0,box(fb),[]),
                       tup(box(second),0,0,0,0,box(base),[0]),
                       tup(box(part),8,tup(3,4,5,high,part,base),0,1,box(base),[])]
                run(f'fan-{fallback}-{high}',[tup(h,part,nodes,caps,matches,box(base))],'scope')
        run('shared-label-contexts',[scope.reuse_case(),scope.closed_case(True)],'scope')
        bad=copy.deepcopy(sample);bad[1][1].pop()
        run('missing-bound',[bad],'hubcap',invalid=True)
        bad=copy.deepcopy(sample);bad[1][1][0][1].clear()
        run('missing-source',[bad],'hubcap',invalid=True)
        bad=scope.f(copy.deepcopy(scope.reuse_case()));nodes=[scope.f(n) for n in bad[2]]
        nodes[1][2]=scope.tup(1,*scope.f(nodes[1][2])[1:]);bad[2]=[scope.tup(*n) for n in nodes]
        run('self-label',[scope.tup(*bad)],'scope',invalid=True)
        bad=scope.f(copy.deepcopy(scope.closed_case()));nodes=[scope.f(n) for n in bad[2]]
        nodes[-2][6]=[0];bad[2]=[scope.tup(*n) for n in nodes]
        run('open-label-as-closed',[scope.tup(*bad)],'scope',invalid=True)
    result=dict(scope=__doc__,checked=rows,rejected=4)
    (BASE/'semantic-integration-regression.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
