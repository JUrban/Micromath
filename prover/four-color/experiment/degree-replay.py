#!/usr/bin/env python3
"""Check a complete degree presentation using live configuration exclusions.

Fixed global mathematics is still admitted. All coloring, correspondence and
presentation computations are proved in one recording. Large artifacts live
only in temporary directories; the output contains compact reports and logs.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
BASE=ROOT/'build/four-color'

def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'))
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    return value

def sources(value):
    result=set()
    if isinstance(value,dict):
        for key,item in value.items():
            if key=='source' and isinstance(item,str):result.add(item)
            elif key=='source_configs':result.update(item)
            else:result.update(sources(item))
    elif isinstance(value,list):
        for item in value:result.update(sources(item))
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--degree',type=int,choices=range(5,12),required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--memory-mib',type=int,default=1536)
    parser.add_argument('--seconds',type=int,default=120)
    parser.add_argument('--search-seconds',type=int,default=600,help='time limit for the host presentation proposal')
    parser.add_argument('--plan-only',action='store_true',help='inspect required sources without running coloring proofs')
    parser.add_argument('--from-plan',type=Path,help='replay a saved witness archive without repeating host search')
    parser.add_argument('--raw',action='store_true',help='stream proof steps with bounded export memory')
    parser.add_argument('--pipe',action='store_true',help='check a raw proof in both kernels without storing it')
    args=parser.parse_args()
    if args.memory_mib<=0 or args.seconds<=0:parser.error('memory and time limits must be positive')
    inventory=module('run-inventory')
    if inventory.workspace_usage(ROOT)>inventory.workspace_limit():
        raise RuntimeError('prune reproducible artifacts before running the degree proof')
    if args.from_plan and args.plan_only:parser.error('--from-plan and --plan-only are mutually exclusive')
    archive=module('proposal-archive')
    typed=module('typed-presentation-input') if not args.from_plan else None
    scope=module('presentation-scope-input') if not args.from_plan else None
    if args.search_seconds<=0:parser.error('--search-seconds must be positive')
    def expired(signum,frame):raise TimeoutError('presentation proposal exceeded --search-seconds; no proof produced')
    if args.from_plan:
        plan=json.loads((args.from_plan/'plan.json').read_text())
        search=plan['search'];selected=plan['configuration_sources']
    else:
        previous=signal.signal(signal.SIGALRM,expired);signal.alarm(args.search_seconds)
        try:
            root=typed.read_reference(BASE/f'reference/present{args.degree}.v')
            case,search=typed.build_case(root,typed.g.catalog_quizzes(BASE/'reference/configurations.v'),
                                       reference_base=True,flat_ranges=True,pivot_strategy='terminal')
        finally:
            signal.alarm(0);signal.signal(signal.SIGALRM,previous)
        selected=sorted(sources(search))
    if args.plan_only:
        plan=archive.save(args.output,args.degree,case,selected,search)
        print(json.dumps({key:plan[key] for key in ('degree','configuration_sources','input_bytes','compressed_bytes')},indent=2))
        return
    if not selected or any(re.fullmatch(r'cf\d{3}(?:/mirror)?(?:/rotation-\d+)?',name) is None for name in selected):
        raise RuntimeError(f'unrecognized catalog selection: {selected}')
    originals=sorted({name.split('/')[0] for name in selected})
    mirrors=sorted({name.split('/')[0] for name in selected if '/mirror' in name})
    with tempfile.TemporaryDirectory(prefix='degree-assembly-',dir=BASE) as temporary:
        presentation=Path(temporary)/'presentation'
        if args.from_plan:archive.load(args.from_plan,args.degree,presentation)
        else:scope.write(presentation,[case])
        command=[sys.executable,HERE/'diagram-batch.py','--shared-only','--presentation',presentation,
                 '--configurations',*originals,'--memory-mib',str(args.memory_mib),
                 '--seconds',str(args.seconds),'--output',args.output]
        if mirrors:command+=['--reflect-configurations',*mirrors]
        if args.raw:command+=['--raw']
        if args.pipe:command+=['--pipe']
        subprocess.run(command,check=True)
    report=args.output/'summary.json';value=json.loads(report.read_text())
    value.update(degree=args.degree,configuration_sources=selected,presentation_search=search)
    report.write_text(json.dumps(value,indent=2)+'\n')

if __name__=='__main__':main()
