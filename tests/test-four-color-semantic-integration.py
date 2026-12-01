"""Native signed bounds in hubcap assemblies and scoped presentations.

Both kernels check the optimized certificates. Source exclusions and scoped
root forcing remain explicit hypotheses.
"""
import copy
import importlib.util
import json
from pathlib import Path
import resource
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1];BASE=ROOT/'build/four-color'
HERE=ROOT/'prover/four-color/experiment'
def load(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

options=load('bound-options');scope=load('presentation-scope-input');typed=load('typed-presentation-input')
hub=load('hubcap-assembly-input');replay=load('presentation-replay')
audit=load('certificate-imports')


def main():
    env=options.signed_environment(integrated=True,native_only=True)
    memory=int(env.get('MM4CT_PROOF_MEMORY_MIB','2800'))
    seconds=int(env.get('MM4CT_PROOF_SECONDS','180'))
    assert options.signed_environment({'MM4CT_PROOF_SECONDS':'3','MM4CT_SCALAR_BOUNDS':'1'})['MM4CT_PROOF_SECONDS']=='3'
    assert 'MM4CT_SCALAR_BOUNDS' not in options.signed_environment({'MM4CT_SCALAR_BOUNDS':'1'})
    assert options.signed_environment({'MM4CT_WORKSPACE_MIB':'32768','MM4CT_COLLECT_TEMPORARIES':'1'})['MM4CT_WORKSPACE_MIB']=='32768'
    rows=[]

    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(memory*1024**2,)*2)
        resource.setrlimit(resource.RLIMIT_FSIZE,(1024**3,)*2)
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))

    def execute(command,**kwargs):
        return subprocess.run(list(map(str,command)),env=env,capture_output=True,
                              timeout=seconds,preexec_fn=limits,**kwargs)

    with replay.proof_slot(), tempfile.TemporaryDirectory(prefix='semantic-integration-',dir=BASE) as tmp:
        root=Path(tmp)
        def run(name,cases,kind,*,invalid=False):
            d=root/name;d.mkdir();prefix=d/'proof';source=d/'input'
            if kind=='hubcap':
                hub.write(source,cases);command=[BASE/'hubcap-assembly-certificate','--direct',source,prefix]
            else:
                scope.write(source,cases);command=[BASE/'presentation-certificate','--direct','--scoped',source,prefix]
            if invalid:
                r=execute(command)
                assert r.returncode>0 and any(s in r.stderr for s in
                    (b'rejected',b'cannot close',b'guarded scalar match index')),r.stderr[-2000:]
                rows.append(dict(name=name,rejection=r.stderr.decode(errors='replace').strip().splitlines()[-1]))
                return
            try:
                resources=replay.runner.timed(command,d/'export',memory,seconds,env=env)
            except RuntimeError as err:
                raise RuntimeError(f'{name} failed\n{(d/"export.log").read_text()[-2500:]}') from err
            snapshot=prefix.with_suffix('.umd')
            proof=prefix.with_suffix('.ump')
            (d/'challenge.umd').symlink_to(snapshot)
            primary=execute([ROOT/'check-solution',snapshot,proof])
            with proof.open('rb') as certificate:
                alternative=execute([BASE/'independent-check'],cwd=d,stdin=certificate)
            for check in (primary,alternative):
                assert check.returncode==0 and b'challenge proven' in check.stdout, (check.stdout,check.stderr)
            result=json.loads(prefix.with_suffix('.json').read_text())
            imports=audit.audit(prefix)
            assert result['admissions']==0 and not any(imports.values()),imports
            rows.append(dict(name=name,cases=len(cases),generated=result['generated'],
                             schema_preparation=result['schema_preparation'],exported=result['exported'],
                             bytes=proof.stat().st_size,seconds=result['seconds'],slots=result['slots'],
                             resources=resources,
                             native_imports=imports,kernel_check=True,independent_check=True))
            proof.unlink()
            snapshot.unlink()
        sample=hub.sample_case()
        run('hubcap',[sample],'hubcap')
        scoped=[scope.scoped(scope.p.sample_case()),scope.scoped(scope.p.match_case()),
                scope.scoped(scope.p.sample_case(),high_first=True),scope.reuse_case(),
                scope.mirror_case(),scope.closed_case(),scope.closed_case(True)]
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
                scoped.append(tup(h,part,nodes,caps,matches,box(base)))
        run('scoped-terminals-reuse-and-splits',scoped,'scope')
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
        bad=scope.f(copy.deepcopy(scope.reuse_case()));nodes=[scope.f(n) for n in bad[2]]
        cited,box,shift=scope.f(nodes[1][2])
        nodes[1][2]=scope.tup(cited,box,shift-1);bad[2]=[scope.tup(*n) for n in nodes]
        run('wrong-rotation',[scope.tup(*bad)],'scope',invalid=True)
        bad=scope.f(copy.deepcopy(scope.mirror_case()));nodes=[scope.f(n) for n in bad[2]]
        scope.f(nodes[1][2])[3].pop();bad[2]=[scope.tup(*n) for n in nodes]
        run('short-mirror-source',[scope.tup(*bad)],'scope',invalid=True)
        bad=scope.f(copy.deepcopy(scoped[-1]));nodes=[scope.f(n) for n in bad[2]]
        sector,position,cut,_,part,base=scope.f(nodes[-1][2])
        nodes[-1][2]=scope.tup(sector,position,cut,2,part,base);bad[2]=[scope.tup(*n) for n in nodes]
        run('invalid-typed-orientation',[scope.tup(*bad)],'scope',invalid=True)
    result=dict(scope=__doc__,checked=[r for r in rows if 'rejection' not in r],
                rejected=[r for r in rows if 'rejection' in r])
    (BASE/'semantic-integration-regression.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
