"""One recording for concrete map/encoding checks and Kempe/SAT coverage."""
import importlib.util
import copy
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
BASE=ROOT/'build/four-color'
HERE=ROOT/'prover/four-color/experiment'

def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    result=importlib.util.module_from_spec(spec);spec.loader.exec_module(result);return result

source=module('structure-input');replay=module('diagram-replay')
bound=module('guarded-bound-input')
quiz=module('quiz-input')
canonical=module('enumerated-diagram').canonical_vertices

def run(args,expected=0,**kw):
    p=subprocess.run(list(map(str,args)),capture_output=True,timeout=45,**kw)
    assert p.returncode==expected,(p.returncode,args,p.stdout[-2000:],p.stderr[-2000:])
    return p

with tempfile.TemporaryDirectory(prefix='structure-assembly-',dir=BASE) as temp:
    d=Path(temp);measured=[];reflection_inventory=None
    for name in ['cf001','cf004']:
        words=(ROOT/f'prover/four-color/data/{name}.config').read_text().split()
        n=int(words[2]);indices=list(map(int,words[3:3+n]));program=words[3+n:-1]
        graph=source.source.maps.configuration(program,indices,with_map=True)
        structure=d/'structure';source.write(structure,source.witnesses(graph))
        contraction=source.source.inputs.contraction(program,indices)
        line=name+' '+' '.join(program)+' | '+' '.join(contraction)+'\n'
        bulk=d/'bulk';run([BASE/'bulk','--audit','--limit','16000000','--dump',bulk,'--initial'],input=line.encode())
        width=len(graph['ring'])
        for suffix,target in [('initial','seeds'),('contract','targets')]:
            rows={''.join(map(str,canonical(int(w),width))) for w in bulk.with_suffix('.'+suffix).read_text().split()}
            (d/target).write_text(''.join(w+'\n' for w in sorted(rows)))
        run([BASE/'swap-cost','--segments-single',d/'seeds',d/'targets',d/'cost','20'])
        run([BASE/'swap-cost','--certificate-input',d/'cost.tsv',d/'input'])
        witness=d/'input.witness';bundle,cnf=replay.inputs(graph,witness,d,native=True)
        lrat=d/'problem.lrat'
        run([ROOT/'sat/cadical/build/cadical','--quiet','--lrat','--no-binary',cnf,lrat],expected=20)
        prefix=d/'proof'
        command=[BASE/'flip-certificate',witness,prefix,'--edge-traces','--tail-sharing','--adaptive-blocks','--cache','256','--count-cache','256','--diagram',bundle,'--lrat',lrat]
        baseline=None
        for assembled,semantic,exclude in ((False,False,False),(True,False,False),(True,True,False),(True,True,True)):
            env=dict(os.environ,MM4CT_COLOR_SPARSE='1',MICROMATH_DIAGRAM_SEMANTIC=str(int(semantic)),MICROMATH_DIAGRAM_EXCLUSION=str(int(exclude)),MICROMATH_DIAGRAM_BOUND='',MICROMATH_DIAGRAM_REFLECTION='')
            run(command+(['--structure',structure] if assembled else []),env=env)
            assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')]).stdout
            link=d/'challenge.umd';link.unlink(missing_ok=True);link.symlink_to(prefix.with_suffix('.umd'))
            with prefix.with_suffix('.ump').open('rb') as proof:
                assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d).stdout
            report=json.loads(prefix.with_suffix('.json').read_text());report['bytes']=prefix.with_suffix('.ump').stat().st_size
            assert report['global_admission_audit']==0
            if not assembled:baseline=report;assert report['structural_calls']==0
            else:
                structural=json.loads(Path(str(prefix)+'.structure.json').read_text())
                assert structural['schema_count']==(188 if semantic else 92) and structural['generated']==report['structural_calls'], (structural, report['structural_calls'])
                assert structural['exported'] is None
                assert report['combined_global_schemas']==report['global_admission_audit']+structural['schema_count']
                assert semantic or report['assembly_calls']==1
                assert report['combined_global_admissions']==report['global_admission_audit']+structural['admissions']
                assert structural['proved_schemas']==structural['schema_count'] and structural['admissions']==0, structural
                row={'name':name,'semantic':semantic,'exclude':exclude,'baseline':{k:baseline[k] for k in ('generated','exported','bytes')},'combined':{k:report[k] for k in ('generated','exported','bytes')},'structural_calls':report['structural_calls']}
                if semantic:
                    row['candidate']=json.loads(Path(str(prefix)+'.candidate.json').read_text())
                    row['admission_fingerprint']=report['global_admission_fingerprint']
                    assert report['combined_global_admissions']==0
                    assert bool(row['candidate']['occurrence'])==exclude
                measured.append(row)
        original=bundle.read_text().splitlines()
        # A different ring order must not inherit the source's exclusion.
        # Its supplied extension seeds may already cease to match, before the
        # structural correspondence is reached.
        changed=original.copy();ring=changed[1].split()
        changed[1]=' '.join(ring[1:]+ring[:1]);bundle.write_text('\n'.join(changed)+'\n')
        bad=subprocess.run(list(map(str,command+['--structure',structure])),capture_output=True,timeout=30,env=env)
        assert bad.returncode and any(message in bad.stderr for message in
            (b'encoding certificate rejected',b'seed has no supplied interior witness')),bad.stderr[-2000:]
        bundle.write_text('\n'.join(original)+'\n')
        # The mirrored source must be justified by finite permutation/ring
        # checks. Coloring is proved only for the original graph.
        reflection=d/'reflection';base=source.witnesses(graph)
        mirror=source.witnesses(quiz.reflect_graph(graph))
        def write_reflection(a,b):
            reflection.write_text('MM4CT-REFLECTION-1 1\n'+source.encode((quiz.tup(*a),quiz.tup(*b)))+'\n')
        write_reflection(base,mirror)
        reflection_env=dict(env,MICROMATH_DIAGRAM_REFLECTION=str(reflection),MM4CT_TEST_CATALOG='1')
        run(command+['--structure',structure],env=reflection_env)
        assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')]).stdout
        with prefix.with_suffix('.ump').open('rb') as proof:
            assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d).stdout
        report=json.loads(prefix.with_suffix('.json').read_text())
        candidate=json.loads(Path(str(prefix)+'.candidate.json').read_text())
        consumer=json.loads(Path(str(prefix)+'.reflection.exclusions.json').read_text())
        assert report['combined_global_admissions']==0 and candidate['reflection_admissions']==0
        proof_laws=Path(str(prefix)+'.reflection.proved-laws.tsv').read_text().splitlines()
        assert any(row.startswith('checker-soundness\t') for row in proof_laws)
        assert consumer['queries']==1 and consumer['closure_calls']>0
        inventory=consumer['admission_fingerprint']
        if reflection_inventory is None:reflection_inventory=inventory
        else:assert inventory==reflection_inventory,'reflection interfaces must not depend on the graph'
        (BASE/f'reflection-{name}-results.json').write_text(json.dumps({'proof':report,'candidate':candidate,'consumer':consumer,'bytes':prefix.with_suffix('.ump').stat().st_size},indent=2)+'\n')
        if name=='cf001':
            for field in range(4):
                corrupted=copy.deepcopy(mirror)
                corrupted[field][0]=(corrupted[field][0]+1)%len(base[0])
                write_reflection(base,corrupted)
                bad=subprocess.run(list(map(str,command+['--structure',structure])),capture_output=True,timeout=45,env=reflection_env)
                assert bad.returncode and b'closed-reflection certificate rejected' in bad.stderr,(field,bad.stderr[-2000:])
            # Numerically identical zero default reads must not hide a missing
            # row: lengths belong to the proved correspondence too.
            corrupted=copy.deepcopy(mirror);corrupted[2].pop()
            write_reflection(base,corrupted)
            bad=subprocess.run(list(map(str,command+['--structure',structure])),capture_output=True,timeout=45,env=reflection_env)
            assert bad.returncode and b'closed-reflection certificate rejected' in bad.stderr,bad.stderr[-2000:]
            # This is a valid involutive reflection relation, but the premise
            # asks for an exclusion which this coloring proof did not supply.
            write_reflection(mirror,base)
            bad=subprocess.run(list(map(str,command+['--structure',structure])),capture_output=True,timeout=45,env=reflection_env)
            assert bad.returncode and b'missing proved configuration exclusion for actual source' in bad.stderr,bad.stderr[-2000:]
        # Consume the live exclusion in a real guarded discharging bound.
        # cf001 supplies the exact source; cf004 must not substitute for it.
        bound_input=d/'bound';bound.write(bound_input,[bound.first_case()[0]])
        bound_env=dict(env,MICROMATH_DIAGRAM_BOUND=str(bound_input),MM4CT_TEST_CATALOG='1')
        r=subprocess.run(list(map(str,command+['--structure',structure])),capture_output=True,timeout=45,env=bound_env)
        if name=='cf001':
            assert not r.returncode,r.stderr[-5000:]
            assert b'challenge proven' in run([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')]).stdout
            with prefix.with_suffix('.ump').open('rb') as proof:
                assert b'challenge proven' in run([BASE/'independent-check'],stdin=proof,cwd=d).stdout
            consumer=json.loads(Path(str(prefix)+'.bound.exclusions.json').read_text())
            assert consumer['queries']==1 and consumer['closure_calls']>0,consumer
            report=json.loads(prefix.with_suffix('.json').read_text())
            candidate=json.loads(Path(str(prefix)+'.candidate.json').read_text())
            assert report['combined_global_admissions']==candidate['bound_admissions']
            structure_report=json.loads(Path(str(prefix)+'.bound.json').read_text())
            (BASE/'catalog-bound-results.json').write_text(json.dumps({'proof':report,'candidate':candidate,'consumer':consumer,'bound':structure_report,'bytes':prefix.with_suffix('.ump').stat().st_size},indent=2)+'\n')
        else:
            assert r.returncode and b'missing proved configuration exclusion for actual source' in r.stderr,r.stderr[-5000:]
        fields=source.witnesses(graph);fields[16]=fields[16][1:]+fields[16][:1]
        source.write(structure,fields)
        bad=subprocess.run(list(map(str,command+['--structure',structure])),capture_output=True,timeout=30,env=env)
        assert bad.returncode and b'structural certificate rejected' in bad.stderr,bad.stderr[-2000:]
        # The host only proposes incidence witnesses. Both missing and invented
        # neighbors must fail the kernel-evaluated sparse check.
        for remove in (False,True):
            fields=source.witnesses(graph)
            if remove:fields[15][0].pop()
            else:fields[15][0].append(next(v for v in range(1,len(fields[15])) if v not in fields[15][0]))
            source.write(structure,fields)
            bad=subprocess.run(list(map(str,command+['--structure',structure])),capture_output=True,timeout=30,env=env)
            assert bad.returncode and b'structural certificate rejected' in bad.stderr,bad.stderr[-2000:]
        source.write(structure,source.witnesses(graph))
        # Bypass the producer: a different actual coloring contract must fail
        # even though the structural witness remains a valid configuration.
        contract_row=2+len(graph['edges'])
        other=next(e for e in graph['edges'] if e not in graph['contract'] and any(v not in graph['ring'] for v in e))
        changed=original.copy();changed[contract_row]=' '.join(map(str,other));bundle.write_text('\n'.join(changed)+'\n')
        bad=subprocess.run(list(map(str,command+['--structure',structure])),capture_output=True,timeout=30,env=env)
        assert bad.returncode and b'encoding certificate rejected' in bad.stderr,bad.stderr[-2000:]
        # Remove an actual non-contracted interior/cross edge, adjust the header,
        # and keep the structural input unchanged. The kernel check must reject.
        changed=original.copy();row=2+graph['edges'].index(other);del changed[row]
        h=changed[0].split();h[3]=str(int(h[3])-1);changed[0]=' '.join(h);bundle.write_text('\n'.join(changed)+'\n')
        bad=subprocess.run(list(map(str,command+['--structure',structure])),capture_output=True,timeout=30,env=env)
        assert bad.returncode and b'encoding certificate rejected' in bad.stderr,bad.stderr[-2000:]
        bundle.write_text('\n'.join(original)+'\n')
    for exclude in (False,True):
        semantic=[r for r in measured if r['semantic'] and r['exclude']==exclude]
        assert len({r['admission_fingerprint'] for r in semantic})==1,'semantic schemas must be graph independent'
    (BASE/'semantic-assembly-results.json').write_text(json.dumps(measured,indent=2)+'\n')
    print(json.dumps(measured,indent=2))
print('Structural/coloring assembly: two fixtures, both checkers; semantic candidate '
      'and actual/reflected configuration exclusions from Kempe/LRAT; live bound closure; '
      'fixed prefixes; mismatched code, ring, reflection and contracts rejected')
