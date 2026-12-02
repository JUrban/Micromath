"""Sequential coloring preparation: growth, retirement, reload, bad late input.

Six real graph instances include newly encountered scan/flip states and repeated
graphs after collection. Both kernels check each positive streamed certificate.
No large catalog search or retained certificate is required.
"""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
HERE=ROOT/'prover/four-color/experiment';BASE=ROOT/'build/four-color'

def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    result=importlib.util.module_from_spec(spec);spec.loader.exec_module(result);return result

def main():
    stream=module('stream-check');typed=module('typed-presentation-input');scope=module('presentation-scope-input')
    env=dict(os.environ,UM4CT_KERNEL_CALL_BUDGET='6000000',UM4CT_COLLECT_TEMPORARIES='1')
    env.pop('UM4CT_EAGER_BATCH',None);env.pop('MICROMATH_PROOF_WINDOW_STEPS',None)
    with tempfile.TemporaryDirectory(prefix='lazy-preparation-',dir=BASE) as temporary:
        root=Path(temporary);cache=root/'cache';prepared=root/'prepared'
        command=[sys.executable,HERE/'diagram-batch.py','--shared-only','--prefix-only',
                 '--configurations','cf001','cf002','cf005','--input-cache',cache,
                 '--output',prepared,'--seconds','20','--memory-mib','1024']
        r=subprocess.run(list(map(str,command)),env=env,capture_output=True,timeout=60)
        assert r.returncode==0,r.stderr[-3000:]
        inputs=json.loads((prepared/'prepared-inputs.json').read_text())
        rows=[]
        for item in inputs:
            d=cache/item['cache_identity']/item['configuration']
            rows.append([d/name for name in ('witness','diagram','lrat','structure')])
        manifest=root/'manifest';manifest.write_text(''.join(' '.join(map(str,row))+'\n' for row in rows*2))
        case,_=typed.build_case(typed.read_reference(BASE/'reference/present5.v'),
            typed.g.catalog_quizzes(BASE/'reference/configurations.v'),reference_base=True,
            flat_ranges=True,pivot_strategy='terminal')
        presentation=root/'degree5';scope.write(presentation,[case])
        results={}
        for name in ('eager','lazy','reload'):
            d=root/name;d.mkdir();prefix=d/'batch'
            cmd=[BASE/'flip-certificate','--batch-exclusions',manifest,prefix,presentation,'--raw']
            if name=='reload':cmd+=['--load-prefix',root/'lazy/batch.umd']
            options=dict(env)
            if name=='eager':options['UM4CT_EAGER_BATCH']='1'
            try:checked=stream.run(cmd,prefix,d,1024,20,env=options)
            except Exception as error:
                raise AssertionError((name,(d/'batch.log').read_text()[-4000:])) from error
            report=json.loads(prefix.with_suffix('.json').read_text())
            report['graph_costs']=[]
            for i in range(6):
                graph=json.loads(Path(str(prefix)+f'-{i}.json').read_text())
                report['graph_costs'].append(dict(
                    index=i+1,generated=graph['generated'],structural=graph['structural_calls'],
                    goodness_preparation=graph['sufficient']['model_goodness_preparation_calls'],
                    goodness_application=graph['sufficient']['model_goodness_application_calls']))
            report['assembly']=json.loads(Path(str(prefix)+'.assembly.json').read_text())
            report.update(checked);report['prefix_bytes']=prefix.with_suffix('.umd').stat().st_size
            assert report['graphs']==6 and report['admissions']==200,report
            assert report['assembly']['catalog_sources']==3
            assert report['assembly']['resident_coloring_compilers']==(6 if name=='eager' else 1)
            results[name]=report
        assert results['lazy']['assembly']['prefix_kernel_slots']<results['eager']['assembly']['prefix_kernel_slots']
        assert results['lazy']['exported']<1.05*results['eager']['exported']
        assert results['reload']['certificate_sha256']==results['lazy']['certificate_sha256']
        assert results['reload']['prefix_bytes']==results['lazy']['prefix_bytes']
        # A corrupt later graph must fail, even though the challenge already
        # exists and earlier certificates have been streamed successfully.
        bad=root/'bad-witness';bad.write_text('not a witness\n')
        broken=root/'broken';broken_rows=[list(r) for r in rows];broken_rows[1][0]=bad
        broken.write_text(''.join(' '.join(map(str,row))+'\n' for row in broken_rows))
        d=root/'rejected';d.mkdir()
        try:stream.run([BASE/'flip-certificate','--batch-exclusions',broken,d/'batch',presentation,'--raw'],d/'batch',d,1024,20,env=env)
        except RuntimeError:pass
        else:raise AssertionError('bad deferred witness accepted')
        assert 'witness header' in (d/'batch.log').read_text()
        rejected=json.loads((d/'stream-resources.json').read_text())
        assert not rejected['successful'] and rejected['certificate_bytes']>0
        (BASE/'lazy-preparation-results.json').write_text(json.dumps(results,indent=2)+'\n')
    print('Six graph instances: sequential/eager/reload checked by both kernels; corrupted late witness rejected.')

if __name__=='__main__':main()
