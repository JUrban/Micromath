#!/usr/bin/env python3
"""Compare separate and shared, independently checked diagram certificates.

One kernel recording proves the conjunction of all diagram challenges.
Optional discharging consumers report their fixed mathematical assumptions.
Large inputs and certificates are temporary. No shared-state fact is imported
as an additional assumption.
"""
import argparse
from contextlib import contextmanager
import importlib.util
import json
import multiprocessing
import os
import shutil
import signal
from pathlib import Path
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
BASE=ROOT/'build/four-color'

def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m


def reflected_source(name, config, args, graph=None):
    if name not in args.reflect_configurations:
        return None
    if graph is None:
        program, indices = config
        graph = module('draw-configuration').configuration(program, indices, with_map=True)
    structure = module('structure-input')
    reflected = module('quiz-input').reflect_graph(graph)
    pair = tuple(structure.source_tuple(structure.witnesses(g)) for g in (graph, reflected))
    return structure.encode(pair)


def run_case(task):
    name, config, args, tmp, cache_key, reused = task
    catalog_path = BASE / 'reference/configurations.v'
    replay = module('diagram-replay')
    survey = module('diagram-survey')
    runner = module('flip-survey')
    inventory = module('run-inventory')
    structural = module('structure-input') if args.semantic else None
    logs = args.output.resolve() / name
    logs.mkdir()
    d = tmp / name
    d.mkdir()
    cache = module('input-cache') if args.input_cache else None
    identity = reused['identity'] if reused else cache_key
    expected = reused['inputs'] if reused else None
    cached = cache.load(args.input_cache, identity, name, d, expected=expected) if cache else None
    if reused and cached is None:
        raise FileNotFoundError(f'prepared inputs missing: {args.input_cache}/{identity}/{name}; refusing to regenerate')
    if cached:
        retained, entry = cached
        mirrored = reflected_source(name, config, args)
        entry = dict(entry, cache_hit=True, cache_identity=identity,
                     retained_bytes=sum(p.stat().st_size for p in retained), discarded_bytes=0)
        return tuple(retained), entry, mirrored

    if args.wheel:
        graph={'vertices':5,'ring':[1,2,3,4],'edges':[[0,1],[0,2],[0,3],[0,4],[1,2],[2,3],[3,4],[1,4]],'contract':[[0,1]]}
        witness=d/'input.witness';witness.write_text(replay.WHEEL)
    else:
        program,indices=config
        graph=module('draw-configuration').configuration(program,indices,with_map=args.semantic)
        closure=d/'closure'
        survey.command([sys.executable,HERE/'swap-cost-survey.py','--configuration',name,'--catalog',catalog_path,'--algorithm','segments-single','--seconds',args.seconds,'--memory-mib',args.memory_mib,'--output',closure],logs/'closure.log',args.seconds+10)
        info=json.loads((closure/'cost.json').read_text());info.pop('layers',None);(logs/'closure.log').write_text(json.dumps(info,indent=2)+'\n')
        prefix=d/'original';runner.timed([BASE/'swap-cost','--certificate-input',closure/'cost.tsv',prefix],logs/'extract',args.memory_mib,args.seconds)
        gt=d/'graph.txt';gt.write_text(f'{graph["vertices"]} {len(graph["ring"])} {len(graph["edges"])}\n'+' '.join(map(str,graph['ring']))+'\n'+''.join(f'{a} {b}\n' for a,b in graph['edges']))
        witness=d/'selected.witness'
        runner.timed([BASE/'family-blocks',gt,prefix.with_suffix('.witness'),closure/'cost.tsv',logs/'selection.json','--synthesize','--singleton-output','--short-flips','--target-bias','--reuse-bias','--exchange-cover','--dependency-weight',4,'--dag-passes',1,'--shared-evaluations','--evaluation-block-size',5,'--closing-cost',3,'--export-singletons',witness],logs/'selection',args.memory_mib,args.seconds)
    bundle,cnf=replay.inputs(graph,witness,d,broad=len(graph['ring'])>12,native=True)
    lrat=d/'problem.lrat'
    runner.timed([ROOT/'sat/cadical/build/cadical','--quiet','--lrat','--no-binary',cnf,lrat],
                 logs/'sat',args.memory_mib,args.seconds,expected=20)
    selected=d/'trimmed.witness';_,selection=replay.trim_witness(witness,cnf,lrat,graph,selected)
    prefix=d/'separate'
    command=[BASE/'flip-certificate',selected,prefix,'--diagram',bundle,'--lrat',lrat,'--edge-traces','--tail-sharing','--adaptive-blocks','--count-cache',65536]
    if args.raw:command+=['--raw']
    if args.semantic:
        structure=d/'structure';structural.write(structure,structural.witnesses(graph));command+=['--structure',structure]
    mirrored = reflected_source(name, config, args, graph)
    reflection=None
    if args.reflect:
        reflection=d/'reflection'
        pair=(structural.source_tuple(structural.witnesses(graph)),structural.source_tuple(structural.witnesses(module('quiz-input').reflect_graph(graph))))
        reflection.write_text('UM4CT-REFLECTION-1 1\n'+structural.encode(pair)+'\n')
    if args.shared_only:
        retained=(selected,bundle,lrat,structure)
        entry=dict(configuration=name,cache_identity=cache_key,inputs=inventory.files(
            dict(zip(('witness','diagram','lrat','structure'),retained))),
            cnf=inventory.files({'cnf':cnf})['cnf'],selection=selection)
        entry.update(inventory.retain(d,retained))
        if cache:cache.save(args.input_cache,cache_key,name,retained,entry)
        return retained, entry, mirrored
    usage=runner.timed(command,logs/'export',args.memory_mib,args.seconds,
                       env=dict(os.environ,MICROMATH_DIAGRAM_SEMANTIC=str(int(args.semantic)),MICROMATH_DIAGRAM_EXCLUSION=str(int(args.exclude)),MICROMATH_DIAGRAM_BOUND=str(args.bound) if args.bound else '',MICROMATH_DIAGRAM_REFLECTION=str(reflection) if reflection else ''))
    r=json.loads(prefix.with_suffix('.json').read_text());r['diagram']=json.loads(Path(str(prefix)+'.diagram.json').read_text())
    expected_admissions=0
    if r['global_admission_audit']!=expected_admissions:
        raise RuntimeError(f'global admission audit: expected {expected_admissions}, got {r["global_admission_audit"]}')
    r['retention']=json.loads(Path(str(prefix)+'.retention.json').read_text())
    if args.semantic:
        r['candidate']=json.loads(Path(str(prefix)+'.candidate.json').read_text())
        expected_combined=r['candidate']['bound_admissions']+r['candidate']['reflection_admissions']
        if r['combined_global_admissions']!=expected_combined:
            raise RuntimeError(f'combined admission audit: expected {expected_combined}, got {r["combined_global_admissions"]} (color {r["global_admission_audit"]})')
        r['structure']=json.loads(Path(str(prefix)+'.structure.json').read_text())
        if args.reflect:
            r['reflection']=json.loads(Path(str(prefix)+'.reflection.json').read_text())
            r['reflection_consumer']=json.loads(Path(str(prefix)+'.reflection.exclusions.json').read_text())
        if args.bound:
            r['bound']=json.loads(Path(str(prefix)+'.bound.json').read_text())
            r['bound_sources']=json.loads(Path(str(prefix)+'.bound.sources.json').read_text())
            r['exclusion_consumer']=json.loads(Path(str(prefix)+'.bound.exclusions.json').read_text())
    r.update(configuration=name,ring=len(graph['ring']),resources=usage,selection=selection,certificate_bytes=prefix.with_suffix('.ump').stat().st_size,
             inputs={key:runner.digest(path) for key,path in
                     [('witness',selected),('diagram',bundle),('cnf',cnf),('lrat',lrat)]})
    check(prefix,logs,runner,args.memory_mib,args.seconds)
    prefix.with_suffix('.ump').unlink()
    prefix.with_suffix('.umd').unlink()
    paths = (selected,bundle,lrat,structure) if args.shared_exclusions else (selected,bundle,lrat)
    inventory.retain(d, () if args.separate_only else paths)
    return paths, r, mirrored


def worker_signals():
    # The parent owns cancellation. Unwind a running command so its existing
    # process-group cleanup still runs before the worker exits.
    def terminate(signum, _frame):
        raise SystemExit(128 + signum)
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    signal.signal(signal.SIGTERM, terminate)


@contextmanager
def case_results(tasks, jobs):
    if jobs == 1:
        yield map(run_case, tasks)
        return
    pool = multiprocessing.get_context('spawn').Pool(jobs, initializer=worker_signals)
    try:
        # Keep configuration and journal order independent of worker timing.
        yield pool.imap(run_case, tasks)
    except BaseException:
        pool.terminate()
        raise
    else:
        pool.close()
    finally:
        pool.join()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--configurations',nargs='+',default=['cf003','cf004','cf006','cf007','cf009','cf010'])
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--seconds',type=int,default=120)
    ap.add_argument('--jobs',type=int,default=1,help='parallel independent proofs or shared-run input preparation')
    ap.add_argument('--memory-mib',type=int,default=2304)
    ap.add_argument('--wheel',action='store_true',help='two identical tiny fixtures for regression')
    ap.add_argument('--separate-only',action='store_true',help='check each graph once; omit the shared-recording comparison')
    ap.add_argument('--semantic',action='store_true',help='refute semantic coloring candidates using checked structures (catalog shapes, implies --separate-only)')
    ap.add_argument('--exclude',action='store_true',help='prove configurationExcluded from the checked occurrence theorem (implies --semantic)')
    ap.add_argument('--bound',type=Path,help='also close this guarded-bound certificate using the proved source exclusions (implies --exclude)')
    ap.add_argument('--reflect',action='store_true',help='prove the reflected configuration exclusion from checked permutation correspondence (implies --exclude)')
    ap.add_argument('--shared-exclusions',action='store_true',help='compare separate exclusions with a single shared semantic catalog recording')
    ap.add_argument('--shared-only',action='store_true',help='generate the shared recording without duplicate cold proofs for comparison')
    ap.add_argument('--presentation',type=Path,help='close this complete scoped presentation using the shared exclusions')
    ap.add_argument('--uniform-bound',type=Path,help='close this uniform source bound using the shared exclusions')
    ap.add_argument('--degree-cap',action='store_true',help='conclude the unbounded degree exclusion from --uniform-bound')
    ap.add_argument('--four-color',type=Path,nargs=7,metavar='PRESENTATION',
                    help='assemble the original challenge using roots 5..11 and --uniform-bound (experimental fixed mathematics)')
    ap.add_argument('--four-color-prefix',type=Path,nargs='+',metavar='PRESENTATION',
                    help='bounded integration: prove roots 5 upward, retaining missing degrees in the challenge')
    ap.add_argument('--reflect-configurations',nargs='+',default=[],help='add checked mirrored exclusions in the shared catalog')
    ap.add_argument('--raw',action='store_true',help='stream all generated steps without dependency pruning')
    ap.add_argument('--pipe',action='store_true',help='check the shared raw proof in both kernels without storing it (implies --shared-only --raw)')
    ap.add_argument('--prefix-only',action='store_true',help='prepare challenge.umd only; no computational facts are proved')
    ap.add_argument('--prepare-inputs-only',action='store_true',help='retain native witnesses and a cache manifest without opening a proof recording')
    ap.add_argument('--load-prefix',type=Path,help='restore this exact separately prepared experimental snapshot')
    ap.add_argument('--target',choices=('combinatorial','topological','geometric'))
    ap.add_argument('--challenge',type=Path,help='clean challenge for an ordinary target')
    ap.add_argument('--signed-bounds',action='store_true',help='use the explicit optimized signed-count profile for bound/presentation consumers')
    ap.add_argument('--proof-window-steps',type=int,help='prune bounded windows in raw/streamed export')
    ap.add_argument('--input-cache',type=Path,help='reuse hash-checked untrusted coloring inputs; never imports proofs')
    ap.add_argument('--reuse-inputs',type=Path,help='require exact inputs recorded by this prior run; skip search/SAT even when producer code changed')
    ap.add_argument('--checkpoint-dir',type=Path,help='durable compressed proof journal and stage checkpoints (requires --pipe)')
    ap.add_argument('--resume',action='store_true',help='resume generation from --checkpoint-dir; replay saved proof bytes in both checkers')
    ap.add_argument('--resume-stage2-provider-fix',action='store_true')
    args=ap.parse_args()
    if args.prepare_inputs_only:
        if not args.input_cache or any((args.target,args.load_prefix,args.prefix_only,args.pipe,args.raw,
                args.four_color,args.four_color_prefix,args.presentation,args.uniform_bound,args.bound,
                args.reflect,args.reflect_configurations,args.separate_only)):
            ap.error('--prepare-inputs-only requires --input-cache and no proof or reflection consumer')
        args.shared_only=True
    if args.four_color and not args.target:ap.error('select a four-color target profile')
    ordinary=args.target in ('combinatorial','topological')
    topological=args.target=='topological'
    if ordinary!=bool(args.challenge):ap.error('ordinary replay requires --challenge FILE')
    if ordinary:
        if not args.four_color or args.load_prefix or not args.reuse_inputs:
            ap.error('ordinary replay requires seven degrees, a clean challenge, and cached inputs')
        if not (args.prefix_only or ((args.pipe or args.raw) and args.proof_window_steps)):
            ap.error('ordinary replay requires a positive proof window')
        args.signed_bounds=True
        args.challenge=args.challenge.resolve()
    if args.resume and not args.checkpoint_dir:ap.error('--resume requires --checkpoint-dir')
    if args.resume_stage2_provider_fix and not (args.resume and args.target=='combinatorial'):
        ap.error('--resume-stage2-provider-fix requires a combinatorial checkpoint resume')
    if args.checkpoint_dir:
        if not args.pipe or not args.proof_window_steps:ap.error('checkpoints require --pipe and --proof-window-steps')
        os.environ['UM4CT_COLLECT_TEMPORARIES']='1'
    if args.proof_window_steps is not None:
        if args.proof_window_steps<=0:ap.error('positive proof window required')
        if not (args.pipe or args.raw or args.prefix_only):ap.error('proof windows require --pipe or --raw')
        os.environ['MICROMATH_PROOF_WINDOW_STEPS']=str(args.proof_window_steps)
    if args.signed_bounds:
        selected=module('bound-options').signed_environment(integrated=True,native_only=ordinary)
        os.environ.clear();os.environ.update(selected)
    if min(args.memory_mib,args.seconds,args.jobs)<=0:ap.error('memory, time and jobs must be positive')
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    if args.checkpoint_dir:
        (out/'checkpoint-location.json').write_text(json.dumps(dict(directory=str(args.checkpoint_dir.resolve())))+'\n')
    if args.prefix_only and (args.load_prefix or args.pipe):ap.error('--prefix-only cannot combine with --load-prefix or --pipe')
    if args.prefix_only or args.load_prefix:args.shared_only=True
    if args.load_prefix:args.load_prefix=args.load_prefix.resolve()
    prefix_count=7
    if args.four_color_prefix:
        if args.four_color or not 1<=len(args.four_color_prefix)<7:ap.error('prefix needs 1..6 presentations and excludes --four-color')
        args.four_color=args.four_color_prefix;prefix_count=len(args.four_color)
    if args.four_color:
        if args.presentation or not args.uniform_bound:ap.error('--four-color needs --uniform-bound, and replaces --presentation')
        args.four_color=[path.resolve() for path in args.four_color]
        args.degree_cap=True;args.shared_only=True;args.shared_exclusions=True
    if args.pipe:args.raw=True;args.shared_only=True
    if args.bound:args.bound=args.bound.resolve();args.exclude=True
    if args.reflect:args.exclude=True
    if args.presentation:args.presentation=args.presentation.resolve();args.shared_exclusions=True
    if args.uniform_bound:
        if args.presentation:ap.error('choose a presentation or uniform bound consumer')
        args.uniform_bound=args.uniform_bound.resolve();args.shared_exclusions=True
    if args.degree_cap and not args.uniform_bound:ap.error('--degree-cap requires --uniform-bound')
    if args.shared_only:args.shared_exclusions=True
    if args.input_cache and (not args.shared_only or args.wheel):ap.error('--input-cache requires a shared catalog run')
    if args.reuse_inputs and not args.input_cache:ap.error('--reuse-inputs requires --input-cache')
    if args.reflect_configurations:
        args.shared_exclusions=True
        if not set(args.reflect_configurations)<=set(args.configurations):ap.error('every mirrored source needs its original configuration')
    if args.shared_exclusions:
        if args.bound or args.reflect or args.separate_only:ap.error('--shared-exclusions cannot combine with --bound, --reflect or --separate-only')
        args.exclude=True
    if args.exclude:args.semantic=True
    if args.semantic:
        if args.wheel:ap.error('--semantic requires catalog shapes with structural witnesses')
        args.separate_only=not args.shared_exclusions
    if args.raw and not args.shared_exclusions:args.separate_only=True
    runner=module('flip-survey')
    catalog_path=BASE/'reference/configurations.v'
    catalog={} if args.wheel else {n:(p,i) for n,p,i in module('bulk-input').read_catalog(catalog_path)}
    if len(set(args.configurations)) != len(args.configurations):ap.error('duplicate configuration name')
    if not args.wheel and any(name not in catalog for name in args.configurations):
        ap.error('unknown configuration name')
    inventory=module('run-inventory')
    inventory.write(out,[sys.executable,*sys.argv],reference=not args.wheel)
    cache=module('input-cache') if args.input_cache else None
    cache_key=cache.key(out/'run-inventory.json') if cache else None
    reused=cache.reuse_manifest(args.reuse_inputs,out/'run-inventory.json',args.configurations) if args.reuse_inputs else None
    prepared=[]
    report={'scope':('Closed guarded bound from actual coloring exclusion; fixed mathematical interfaces only' if args.bound else 'Reflected configuration exclusion' if args.reflect else 'Configuration exclusion from finitary axioms' if args.exclude else 'Semantic candidate exclusion from finitary axioms' if args.semantic else 'Combined computational proof from finitary axioms')+'; no generated admissions',
            'jobs':args.jobs, 'raw':args.raw,'signed_bounds':args.signed_bounds,'proof_window_steps':args.proof_window_steps,
            'catalog_sha256':None if args.wheel else runner.digest(catalog_path),'binary_sha256':runner.digest(BASE/'flip-certificate'),'cases':[]}
    with tempfile.TemporaryDirectory(prefix='diagram-batch-',dir=BASE) as temp:
        tmp=Path(temp);manifest=[];reflections=[];cases=['wheel-a','wheel-b'] if args.wheel else args.configurations
        tasks = ((name, catalog.get(name), args, tmp, cache_key, reused[name] if reused else None) for name in cases)
        with case_results(tasks, min(args.jobs, len(cases))) as results:
            for name, (paths, entry, mirrored) in zip(cases, results):
                manifest.append(paths)
                if mirrored:
                    reflections.append(mirrored)
                if args.shared_only:
                    prepared.append(entry)
                    (out/'prepared-inputs.json').write_text(json.dumps(prepared,indent=2)+'\n')
                    message = 'cached inputs verified' if entry.get('cache_hit') else 'inputs prepared'
                    print(name, message, flush=True)
                else:
                    report['cases'].append(entry)
                    # Preserve results already checked if a later case fails.
                    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
                    print(name, entry['generated'], entry['exported'], flush=True)
        if prepared:
            report['input_storage']={key:sum(row[key] for row in prepared)
                                     for key in ('retained_bytes','discarded_bytes')}
        if args.prepare_inputs_only:
            report.update(proven=False,scope='Prepared native configuration inputs for proof replay')
            (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
            inventory.finish(out)
            return
        if args.separate_only:
            report['separate']={k:sum(c[k] for c in report['cases']) for k in ['generated','exported','certificate_bytes']}
            (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
            inventory.finish(out)
            print(json.dumps(report['separate'],indent=2))
            return
        mf=tmp/'manifest';mf.write_text(''.join(' '.join(map(str,row))+'\n' for row in manifest))
        command=[BASE/'flip-certificate','--batch-exclusions' if args.shared_exclusions else '--batch',mf,tmp/'batch']
        if args.presentation:command.append(args.presentation)
        if args.uniform_bound:command+=['--uniform-bound',args.uniform_bound]
        if args.degree_cap:command+=['--degree-cap']
        if args.four_color:command+=(['--four-color'] if prefix_count==7 else ['--four-color-prefix',str(prefix_count)])+args.four_color
        if reflections:
            rf=tmp/'reflections';rf.write_text(f'UM4CT-REFLECTION-1 {len(reflections)}\n'+'\n'.join(reflections)+'\n')
            command+=['--reflections',rf]
        if args.raw:command+=['--raw']
        if args.load_prefix:command+=['--load-prefix',args.load_prefix]
        if args.target:command+=['--target',args.target]
        if args.challenge:command+=['--challenge',args.challenge]
        prefix=tmp/'batch'
        if args.prefix_only:
            runner.timed(command+['--prefix-only'],out/'batch',args.memory_mib,args.seconds)
            shutil.copyfile(prefix.with_suffix('.umd'),out/'challenge.umd')
            if not ordinary:shutil.copyfile(Path(str(prefix)+'.fixed-assumptions'),out/'fixed.assumptions')
            report.update(scope=('Definitions-only ordinary one-universe topological challenge' if topological else
                          'Definitions-only finitary combinatorial challenge' if ordinary else
                                 'Experimental challenge and fixed mathematical assumptions'),
                          proven=False,challenge_sha256=runner.digest(out/'challenge.umd'),
                          challenge_bytes=(out/'challenge.umd').stat().st_size)
            (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
            inventory.finish(out)
            print('Prepared',out/'challenge.umd','(no proof)')
            return
        if args.pipe:
            identity=None
            stage2_predecessor=None
            if args.checkpoint_dir:
                identity=dict(inputs=[[runner.digest(path) for path in row] for row in manifest],
                              reflections=runner.digest(rf) if reflections else None,
                              uniform=runner.digest(args.uniform_bound) if args.uniform_bound else None,
                              presentations=[runner.digest(path) for path in (args.four_color or [])],
                              presentation=runner.digest(args.presentation) if args.presentation else None,
                              signed_bounds=args.signed_bounds,degree_cap=args.degree_cap,
                              window=args.proof_window_steps,facts=os.environ.get('MICROMATH_PROOF_WINDOW_FACTS','0'))
                if ordinary:
                    identity.update(target=args.target,fragment='universes:1' if topological else 'finitary',
                                    challenge_sha256=runner.digest(args.challenge),
                                    producer_sha256=runner.digest(BASE/'flip-certificate'))
                if args.resume_stage2_provider_fix:
                    journal=module('checkpoint-journal')
                    latest=json.loads((args.checkpoint_dir/'latest.json').read_text())
                    old=json.loads((args.reuse_inputs/'run-inventory.json').read_text())
                    current=json.loads((out/'run-inventory.json').read_text())
                    stage2_predecessor=journal.stage2_provider_predecessor(latest,old,current['sources'])
            measured=module('stream-check').run(command,prefix,out,args.memory_mib,args.seconds,
                checkpoint_dir=args.checkpoint_dir,resume=args.resume,identity=identity,stage2_predecessor=stage2_predecessor)
        else:
            usage=runner.timed(command,out/'batch',args.memory_mib,args.seconds)
            check(prefix,out,runner,args.memory_mib,args.seconds)
            measured=dict(resources=usage,certificate_bytes=prefix.with_suffix('.ump').stat().st_size,
                          certificate_sha256=runner.digest(prefix.with_suffix('.ump')),streamed=False)
        r=json.loads(prefix.with_suffix('.json').read_text());r.update(measured)
        r['generated_this_run']=r['generated']-r.get('resumed_generated_calls',0)
        r['challenge_sha256']=runner.digest(prefix.with_suffix('.umd'))
        if ordinary and (r['admissions'] or r['challenge_sha256']!=runner.digest(args.challenge)):
            raise RuntimeError('ordinary exporter changed the base or registered an admission')
        r['loaded_prefix']=str(args.load_prefix) if args.load_prefix else None
        if ordinary and Path(str(prefix)+'.fixed-assumptions').stat().st_size:
            raise RuntimeError('ordinary exporter reported fixed assumptions')
        shutil.copyfile(Path(str(prefix)+'.fixed-assumptions'),out/'fixed.assumptions')
        r['per_graph']=[json.loads(Path(str(prefix)+f'-{i}.json').read_text()) for i in range(len(cases))]
        def provider_calls(path):
            return {name:int(calls) for name,calls in
                    (line.split('\t') for line in path.read_text().splitlines()[1:])}
        for i,g in enumerate(r['per_graph']):
            g['diagram']=json.loads(Path(str(prefix)+f'-{i}.diagram.json').read_text())
            g['retention']=json.loads(Path(str(prefix)+f'-{i}.retention.json').read_text())
            if args.shared_exclusions:
                graph_prefix=Path(str(prefix)+f'-{i}')
                for field in ('candidate','structure'):
                    path=graph_prefix.with_suffix(f'.{field}.json')
                    if path.is_file():g[field]=json.loads(path.read_text())
                providers=graph_prefix.with_suffix('.structure.proved-laws.tsv')
                if providers.is_file():
                    g['proved_structural_schemas']=provider_calls(providers)
                if ordinary and (g['combined_global_admissions'] != 0 or g['assumptions'] or not providers.is_file()):
                    raise RuntimeError(f'{cases[i]}: incomplete admission-free provider report')
        report['shared']=r
        if args.shared_exclusions:r['assembly']=json.loads(Path(str(prefix)+'.assembly.json').read_text())
        if reflections:
            r['reflections']=json.loads(Path(str(prefix)+'.reflections.json').read_text())
            r['reflection_consumer']=json.loads(Path(str(prefix)+'.reflections.exclusions.json').read_text())
        if args.presentation:
            r['assembly']=json.loads(Path(str(prefix)+'.assembly.json').read_text())
            r['presentation']=json.loads(Path(str(prefix)+'.presentation.json').read_text())
            r['exclusion_consumer']=json.loads(Path(str(prefix)+'.presentation.exclusions.json').read_text())
            (out/'presentation.assumptions').write_bytes(Path(str(prefix)+'.presentation.assumptions').read_bytes())
            report['scope']='Complete degree exclusion from live configuration proofs and the supplied scoped presentation; fixed mathematical assumptions remain'
        if args.uniform_bound:
            r['uniform']=json.loads(Path(str(prefix)+'.uniform.json').read_text())
            r['exclusion_consumer']=json.loads(Path(str(prefix)+'.uniform.exclusions.json').read_text())
            (out/'uniform.assumptions').write_bytes(Path(str(prefix)+'.uniform.assumptions').read_bytes())
            report['scope']='Uniform outgoing-transfer bound from live configuration proofs and checked source-arity coverage; fixed mathematical assumptions remain'
            if args.degree_cap:report['scope']='Positive-charge degree range 5..11 from live configuration proofs, checked uniform bound and fixed mathematical charge cap'
        if args.four_color:
            r['degrees']=[json.loads(Path(str(prefix)+f'.degree{i}.json').read_text()) for i in range(5,5+prefix_count)]
            r['degree_exclusions']=[json.loads(Path(str(prefix)+f'.degree{i}.exclusions.json').read_text()) for i in range(5,5+prefix_count)]
            (out/'final.assumptions').write_bytes(Path(str(prefix)+'.final-assumptions').read_bytes())
            for i in range(5,5+prefix_count):
                (out/f'degree{i}.assumptions').write_bytes(Path(str(prefix)+f'.degree{i}.assumptions').read_bytes())
            report['scope']='Original four-color challenge from live computation, relative to the listed fixed mathematical assumptions'
            if topological:report['scope']='Public four-color challenge proved from ordinary one-universe axioms'
            elif ordinary:report['scope']='Combinatorial four-color challenge proved from ordinary finitary axioms'
            if ordinary:
                consumers=['uniform',*(f'degree{i}' for i in range(5,12))]
                if reflections:consumers.append('reflections')
                r['proved_consumer_schemas']={}
                for consumer in consumers:
                    name=Path(str(prefix)+'.'+consumer)
                    assumptions=Path(str(name)+'.assumptions')
                    providers=Path(str(name)+'.proved-laws.tsv')
                    if assumptions.stat().st_size or not providers.is_file():
                        raise RuntimeError(f'{consumer}: incomplete admission-free provider report')
                    r['proved_consumer_schemas'][consumer]=provider_calls(providers)
                if (out/'final.assumptions').stat().st_size:
                    raise RuntimeError('ordinary assembly reported an admission')
            if prefix_count<7:report['scope']=f'Conditional four-color assembly: degrees {5+prefix_count}..11 remain explicit hypotheses, not proved facts'
            r['remaining_degrees']=list(range(5+prefix_count,12))
            report['proven']=True
            shutil.copyfile(prefix.with_suffix('.umd'),out/'challenge.umd')
            r['challenge_sha256']=runner.digest(out/'challenge.umd')
        report['separate']=None if args.shared_only else {k:sum(c[k] for c in report['cases']) for k in ['generated','exported','certificate_bytes']}
        report['saved']=None if args.presentation or args.uniform_bound or reflections or args.shared_only else {k:report['separate'][k]-r[k] for k in report['separate']}
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    inventory.finish(out)
    print(json.dumps({k:report[k] for k in ['separate','saved']},indent=2))


def check(prefix,logs,runner,memory_mib,seconds):
    runner.timed([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')],logs/'kernel-check',memory_mib,seconds)
    assert 'challenge proven' in (logs/'kernel-check.log').read_text()
    link=prefix.parent/'challenge.umd';link.unlink(missing_ok=True);link.symlink_to(prefix.with_suffix('.umd'))
    with prefix.with_suffix('.ump').open('rb') as proof:
        runner.timed([BASE/'independent-check'],logs/'independent-check',memory_mib,seconds,cwd=prefix.parent,stdin=proof)
    assert 'challenge proven' in (logs/'independent-check.log').read_text()
    link.unlink()

if __name__=='__main__':
    def entry():
        if '-h' in sys.argv or '--help' in sys.argv:main()
        else:
            with module('run-inventory').workspace_guard():main()
    module('cli-errors').main(entry)
