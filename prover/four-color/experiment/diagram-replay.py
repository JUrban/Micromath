#!/usr/bin/env python3
"""Build and check a single experimental seed/Kempe/SAT certificate.

Generic semantic interfaces remain explicitly admitted. Concrete seed/target
facts are derived inside one recording. All temporary proofs are deleted.
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
def module(name):
    spec = importlib.util.spec_from_file_location(name, HERE / (name + '.py'))
    m = importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
assembly = module('assembly-survey')
runner = module('flip-survey')
merger = module('merge-exclusions')
ROOT, BASE = assembly.ROOT, assembly.BASE

WHEEL = '''MMFLIP1 4 4
0101 0 1 0 0 0
0102 0 1 0 0 0
0121 0 1 0 0 0
0123 1 1 2 2 2
3 108 0121
6 180 0102
'''

def inputs(graph, witness, directory, dag=False, broad=False, keep_covered=False, native=False):
    tokens = witness.read_text().split();assert tokens[0] == 'MMFLIP1'
    width, count = map(int, tokens[1:3]);at = 3;targets = []
    for _ in range(count):
        word, rank, target, direction, k, moves = tokens[at:at+6];at += 6 + 3 * int(moves)
        if int(target):targets.append(tuple(map(int, word)))
    assert at == len(tokens) and width == len(graph['ring'])
    images = sorted({image for w in targets for image in assembly.old.boundary_palette_images(w)})
    inside, families, _ = assembly.seed_families(graph)
    seed_classes, _ = assembly.audit_seeds(graph, inside, families)
    broad_rows = []
    if broad:
        assert not dag
        seen = set()
        for masks, original in sorted(families.items()):
            for palette in assembly.PALETTES:
                colors = tuple(palette[c] for c in original)
                if colors in seen:continue
                seen.add(colors)
                broad_rows.append(assembly.permute_masks(masks,palette))
        if not keep_covered:images = [w for w in images if assembly.canonical(w) not in seed_classes]
    formula, eq = assembly.old.diagram_formula(graph, 'onehot')
    for w in images:formula.add([-eq[v][c] for v,c in zip(graph['ring'],w)])
    for ms in broad_rows:
        formula.add([eq[v][c] for v,mask in zip(graph['ring'],ms) for c in range(4) if not mask>>c&1])
    nodes = []
    if dag:
        assembly.coverage.target_dag(formula, [eq[v] for v in graph['ring']], images, nodes)
        # The exclusion of the root must be derived, never supplied as an
        # unproved unit. Keep only the actual Boolean definition clauses.
        formula.cs.pop()
    bundle = directory / 'diagram.bundle'
    with bundle.open('w') as f:
        f.write(f'{"MMDIAGRAM5" if native else "MMDIAGRAM4" if broad else "MMDIAGRAM2"} {graph["vertices"]} {width} {len(graph["edges"])} {len(graph["contract"])} {len(families)} {len(images)}\n')
        f.write(' '.join(map(str, graph['ring']))+'\n')
        for a, b in graph['edges'] + graph['contract']:f.write(f'{a} {b}\n')
        for masks, w in sorted(families.items()):f.write(' '.join(map(str, w))+'\n')
        for w in images:f.write(''.join(map(str, w))+'\n')
        f.write(str(len(nodes))+'\n')
        for level, children in nodes:f.write(' '.join(map(str,(level,*children)))+'\n')
        if broad or native:f.write(str(len(broad_rows))+'\n'+' '.join(map(str,range(len(broad_rows))))+'\n')
    cnf = directory / 'diagram.cnf'
    with cnf.open('w') as f:
        f.write(f'p cnf {formula.n} {len(formula.cs)}\n')
        for row in formula.cs:f.write(' '.join(map(str,row))+' 0\n')
    return bundle,cnf

def trim_witness(source, cnf, lrat, graph, output):
    """Keep theory ancestors needed by SAT, including conservative unit roots.

    This is an untrusted selection only: missing theory premises make the
    exporter fail, and both checkers still validate the complete certificate.
    """
    rows=[]
    for line in cnf.read_text().splitlines():
        if line and line[0] not in 'cp%':rows.append(tuple(map(int,line.split()[:-1])))
    needed={i+1 for i,row in enumerate(rows) if len(row)<=1};steps=[];target=False
    for line in lrat.read_text().splitlines():
        row=line.split()
        if not row or row[0]=='c' or row[1]=='d':continue
        cut=row.index('0',1);id=int(row[0]);hints=tuple(map(int,row[cut+1:-1]));assert all(x>0 for x in hints)
        if not target and cut<=2:needed.add(id)
        if cut==1:target=True
        steps.append((id,hints))
    for id,hints in reversed(steps):
        if id in needed:needed.update(hints)
    positions={v:i for i,v in enumerate(graph['ring'])};roots=set()
    for id,row in enumerate(rows,1):
        if id not in needed or len(row)!=len(positions) or not all(x<0 for x in row):continue
        word=[-1]*len(positions)
        for x in row:
            v,c=divmod(-x-1,4)
            if v not in positions:break
            word[positions[v]]=c
        else:
            if all(c>=0 for c in word):roots.add(''.join(map(str,assembly.canonical(word))))
    tokens=source.read_text().split();width,count=map(int,tokens[1:3]);at=3;records={}
    for _ in range(count):
        n=int(tokens[at+5]);record=tokens[at:at+6+3*n];at+=6+3*n;records[record[0]]=record
    assert at==len(tokens)
    if not roots:return source,{'skipped':'no individual target clauses needed'}
    assert roots<=records.keys()
    selected=set(roots);todo=list(roots)
    while todo:
        word=todo.pop()
        for predecessor in records[word][8::3]:
            if predecessor not in selected:selected.add(predecessor);todo.append(predecessor)
    with output.open('w') as f:
        f.write(f'MMFLIP1 {width} {len(selected)}\n')
        for word,r in records.items():
            if word not in selected:continue
            r=r.copy();r[2]=str(int(word in roots));f.write(' '.join(r[:6])+'\n')
            for i in range(6,len(r),3):f.write(' '.join(r[i:i+3])+'\n')
    return output,{'original_boundaries':count,'retained_boundaries':len(selected),'required_targets':len(roots)}

def evaluation_caches(witness, setting):
    if setting != 'auto':
        capacity=int(setting)
        if not 0 <= capacity <= 1048576:raise ValueError('evaluation cache must be auto or 0..1048576')
        return capacity,capacity
    words=witness.read_text().split();width,count=map(int,words[1:3]);at=3;derived=flips=0
    for _ in range(count):
        moves=int(words[at+5]);derived+=bool(moves);flips+=moves;at+=6+3*moves
    assert at==len(words)
    # At most one evaluation per label and request. Bound each direct-mapped
    # table separately; keep the established large-case cap.
    def capacity(requests):
        bound=max(64,width*requests)
        return min(65536,1 << (bound-1).bit_length())
    return capacity(flips),capacity(derived)

def run(args):
    if not 128 <= getattr(args,'memory_mib',4096) <= 8192:raise ValueError('memory limit must be 128..8192 MiB')
    occupied = int(subprocess.check_output(['du', '-s', ROOT], text=True).split()[0]) * 1024
    if occupied > 4 * 1024**3 or shutil.disk_usage(ROOT).free < 1024**3:
        raise RuntimeError('prune generated artifacts first: this experiment needs 1 GiB headroom')
    output = args.output.resolve();output.mkdir(parents=True,exist_ok=False)
    with tempfile.TemporaryDirectory(prefix='diagram-',dir=BASE) as temp:
        d=Path(temp)
        if args.wheel:
            graph={'vertices':5,'ring':[1,2,3,4], 'edges':[[0,1],[0,2],[0,3],[0,4],[1,2],[2,3],[3,4],[1,4]],'contract':[[0,1]]}
            witness=d/'wheel.witness';witness.write_text(WHEEL)
        else:
            graph=json.loads(args.graph.read_text())['graph'];witness=args.witness.resolve()
        families=args.families if args.families is not None else (len(graph['ring'])>12 and not args.dag)
        if args.keep_covered and not families:raise ValueError('--keep-covered requires family clauses')
        started=time.monotonic()
        bundle,cnf=inputs(graph,witness,d,args.dag,families,args.keep_covered,args.native);lrat=d/'diagram.lrat'
        input_seconds=time.monotonic()-started
        solver_cnf=cnf;merge_report=None;prefix_steps=''
        if args.merge:
            solver_cnf=d/'augmented.cnf'
            prefix_steps,merge_inputs,merge_last,merge_report=merger.augment(cnf,graph,solver_cnf,args.merge=='reverse')
        sat=assembly.old.full.replay.measured([ROOT/'sat/cadical/build/cadical','--quiet','--lrat','--no-binary',solver_cnf,lrat],expected=20)
        if args.merge:lrat.write_text(prefix_steps+merger.remap_lrat(lrat.read_text(),merge_inputs,merge_last))
        checked_lrat=assembly.old.full.survey.check.check_lrat(cnf,lrat)
        selection=None
        if args.trim:witness,selection=trim_witness(witness,cnf,lrat,graph,d/'selected.witness')
        prefix=d/'proof'
        flip_cache,count_cache=evaluation_caches(witness,args.evaluation_cache)
        export_env = dict(os.environ)
        export_env['MICROMATH_DIAGRAM_ADMITTED_OBSERVATIONS'] = '1' if getattr(args,'admitted_observations',False) else '0'
        export_env['MICROMATH_DIAGRAM_ADMITTED_EXTENSION'] = '1' if getattr(args,'admitted_extension',False) else '0'
        export_env['MICROMATH_DIAGRAM_ADMITTED_SEEDS'] = '1' if getattr(args,'admitted_seeds',False) else '0'
        export_env.setdefault('MICROMATH_FILTER_LAZY_EXCHANGE', '1')
        export_env.setdefault('MICROMATH_DIAGRAM_BLOCKS', '1')
        usage=runner.timed([BASE/'flip-certificate',witness,prefix,'--edge-traces','--tail-sharing','--block-size',args.block_size,'--cache',flip_cache,'--count-cache',count_cache,*(['--adaptive-blocks'] if args.adaptive_blocks and not args.block_layout else []),*(['--block-layout',args.block_layout] if args.block_layout else []),
                            '--diagram',bundle,'--lrat',lrat,*(['--structure',args.structure.resolve()] if getattr(args,'structure',None) else []),*(['--admitted-counts'] if getattr(args,'admitted_counts',False) else []),*(['--admitted-flips'] if getattr(args,'admitted_flips',False) else []),*(['--admitted-rules'] if getattr(args,'admitted_rules',False) else []),*(['--admitted-covers'] if getattr(args,'admitted_covers',False) else []),*(['--admitted-native'] if getattr(args,'admitted_native',False) else []),*(['--admitted-compatibility'] if getattr(args,'admitted_compatibility',False) else []),*(['--raw'] if args.raw else [])],output/'export',getattr(args,'memory_mib',4096),180,env=export_env)
        report=json.loads(prefix.with_suffix('.json').read_text());report['diagram']=json.loads(Path(str(prefix)+'.diagram.json').read_text())
        if getattr(args,'structure',None):report['structure']=json.loads(Path(str(prefix)+'.structure.json').read_text())
        report.update(family_clauses=families,observer_blocks=export_env['MICROMATH_DIAGRAM_BLOCKS'],lazy_exchange=export_env['MICROMATH_FILTER_LAZY_EXCHANGE'],resources=usage,sat=sat,lrat=checked_lrat,merge=merge_report,theory_selection=selection,input_seconds=input_seconds,certificate_bytes=prefix.with_suffix('.ump').stat().st_size,
                      snapshot_bytes=prefix.with_suffix('.umd').stat().st_size,
                      snapshot_sha256=runner.digest(prefix.with_suffix('.umd')),certificate_sha256=runner.digest(prefix.with_suffix('.ump')))
        report['kernel_check']=runner.timed([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')],output/'kernel-check',1536,60)
        assert 'challenge proven' in (output/'kernel-check.log').read_text()
        (d/'challenge.umd').symlink_to(prefix.with_suffix('.umd'))
        with prefix.with_suffix('.ump').open('rb') as stream:
            report['independent_check']=runner.timed([BASE/'independent-check'],output/'independent-check',1536,60,cwd=d,stdin=stream)
        assert 'challenge proven' in (output/'independent-check.log').read_text()
        # Keep the complete generic-assumption list small and compressed.
        import gzip
        with gzip.open(output/'assumptions.txt.gz','wb') as f:f.write(prefix.with_suffix('.assumptions').read_bytes())
        if getattr(args,'structure',None):
            with gzip.open(output/'structure-assumptions.txt.gz','wb') as f:f.write(Path(str(prefix)+'.structure.assumptions').read_bytes())
        (output/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
        print(report['generated'],report['exported'],report['certificate_bytes'],'both checkers passed')
    return report

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--wheel',action='store_true')
    p.add_argument('--structure',type=Path,help='also certify structural data and its correspondence with this diagram')
    p.add_argument('--raw',action='store_true')
    p.add_argument('--memory-mib',type=int,default=4096,help='bounded exporter address space (default: 4096 MiB)')
    p.add_argument('--admitted-observations',action='store_true',help='comparison only: retain graph-specific observation admissions')
    p.add_argument('--admitted-extension',action='store_true',help='comparison only: retain the graph-specific extension admission')
    p.add_argument('--admitted-seeds',action='store_true',help='comparison only: retain one extension admission per interior witness')
    p.add_argument('--admitted-rules',action='store_true',help='comparison only: retain generated sufficient-flips admissions')
    p.add_argument('--admitted-covers',action='store_true',help='comparison only: omit checked Catalan cover premise')
    p.add_argument('--admitted-native',action='store_true',help='comparison only: retain per-state native observation admissions')
    p.add_argument('--admitted-compatibility',action='store_true',help='comparison only: retain per-state compatibility admissions')
    p.add_argument('--admitted-flips',action='store_true',help='comparison only: retain per-state flip admissions')
    p.add_argument('--admitted-counts',action='store_true',help='comparison only: retain old opaque constructors and admitted counters')
    p.add_argument('--evaluation-cache',default='auto',help='auto or slots per flip/count cache (default: auto)')
    p.add_argument('--block-size',type=int,choices=range(1,7),default=5,help='labels per proved transducer recipe (default: 5, used with --fixed-blocks)')
    p.add_argument('--adaptive-blocks',action='store_true',default=True,help='choose one shared positional layout from flip reuse (default)')
    p.add_argument('--fixed-blocks',action='store_false',dest='adaptive_blocks',help='use uniform block widths instead of planning a layout')
    p.add_argument('--block-layout',help='explicit label block lengths, e.g. 4,5,5')
    p.add_argument('--native',action='store_true',default=True,help='derive theory exclusions directly as counterexample-filter falsity (default)')
    p.add_argument('--clause-inputs',action='store_false',dest='native',help='comparison path: derive OR clauses and convert them to SAT filters')
    p.add_argument('--trim',action='store_true',default=True,help='generate only theory ancestors needed by SAT (default)')
    p.add_argument('--no-trim',action='store_false',dest='trim',help='retain the full supplied Kempe witness for comparison')
    p.add_argument('--merge',choices=('forward','reverse'),help='experimental RUP compression; larger certificates in the measured cf219 trials')
    p.add_argument('--keep-covered',action='store_true',help='also retain individual seed exclusions alongside family clauses')
    p.add_argument('--families',action='store_true',default=None,help='derive broad interior-family exclusions (default for rings larger than 12)')
    p.add_argument('--individuals',action='store_false',dest='families',help='use individual target exclusions (default for rings of at most 12)')
    p.add_argument('--dag',action='store_true',help='also give SAT the shared Boolean DAG definitions, without assuming its root false')
    p.add_argument('--graph',type=Path,default=ROOT/'prover/four-color/figures/cf219-exterior-argument.json')
    p.add_argument('--witness',type=Path,default=BASE/'flip-trial/cf219.witness')
    args=p.parse_args()
    if args.dag and args.families:p.error('--dag requires --individuals')
    if args.keep_covered and args.families is False:p.error('--keep-covered requires --families')
    run(args)
