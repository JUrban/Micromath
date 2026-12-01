#!/usr/bin/env python3
"""Replay a presentation subtree or saved full root with explicit exclusions.

Bound resources and remove generated artifacts. --pipe avoids storing the
certificate; it still checks every step with both independent implementations.
"""
import argparse
from contextlib import contextmanager
import fcntl
import gzip
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];BASE=ROOT/'build/four-color'
def module(name):
    spec=importlib.util.spec_from_file_location(name,HERE/(name+'.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
source=module('presentation-input');runner=module('flip-survey')
@contextmanager
def proof_slot():
    """Bound simultaneous large artifacts while host proposal searches overlap."""
    count=int(os.getenv('MM4CT_PROOF_SLOTS','0'))
    if count<0:raise ValueError('negative proof slot count')
    if not count:
        yield
        return
    streams=[(BASE/f'.presentation-slot-{i}.lock').open('a') for i in range(count)]
    try:
        while True:
            for stream in streams:
                try:fcntl.flock(stream,fcntl.LOCK_EX|fcntl.LOCK_NB)
                except BlockingIOError:continue
                try:yield
                finally:fcntl.flock(stream,fcntl.LOCK_UN)
                return
            time.sleep(.1)
    finally:
        for stream in streams:stream.close()

def check_cases(cases,search,out,a,*,reference_subtree=None,proposal_seconds=0):
    with proof_slot():
        return check_cases_locked(cases,search,out,a,reference_subtree=reference_subtree,proposal_seconds=proposal_seconds)

def check_cases_locked(cases,search,out,a,*,reference_subtree=None,proposal_seconds=0):
    """One bounded fresh recording; retain reports, remove dump/proof on exit."""
    memory=int(os.getenv('MM4CT_PROOF_MEMORY_MIB','1536'));seconds=int(os.getenv('MM4CT_PROOF_SECONDS','30'))
    if memory<=0 or seconds<=0:raise ValueError('positive proof resource limits required')
    with tempfile.TemporaryDirectory(prefix='presentation-',dir=BASE) as tmp:
        d=Path(tmp);prefix=d/'certificate'
        if getattr(a,'from_plan',None):
            plan=module('proposal-archive').load(a.from_plan,a.degree,d/'input')
            search=plan['search']
        else:(module('presentation-scope-input') if a.scoped else source).write(d/'input',cases)
        binary=getattr(a,'binary',BASE/'presentation-certificate')
        binary_hash=runner.digest(binary)
        command=[binary]+(['--legacy'] if a.legacy else ['--direct'])+(['--closed-root'] if getattr(a,'whole_presentation',False) else ['--scoped'] if a.scoped else [])+(['--keep-cache'] if a.keep_cache else [])+([] if a.optimized else ['--raw'])+[d/'input',prefix]
        streamed=getattr(a,'pipe',False)
        if streamed:
            measured=module('stream-check').run(command,prefix,out,memory,seconds)
            usage=measured['resources']
        else:
            usage=runner.timed(command,out/'export',memory,seconds)
            measured=dict(certificate_bytes=prefix.with_suffix('.ump').stat().st_size,
                          certificate_sha256=runner.digest(prefix.with_suffix('.ump')))
        r=json.loads(prefix.with_suffix('.json').read_text())
        r.update(pivot_strategy=getattr(a,'pivot','terminal'),proposal_seconds=proposal_seconds,typed_ranges=a.typed_ranges,direct=not a.legacy,reference_base=a.reference_base,scoped=a.scoped,raw_export=not a.optimized,reference_subtree=reference_subtree,search=search,resources=usage,certificate_bytes=measured['certificate_bytes'],snapshot_bytes=prefix.with_suffix('.umd').stat().st_size,certificate_sha256=measured['certificate_sha256'],snapshot_sha256=runner.digest(prefix.with_suffix('.umd')),input_sha256=runner.digest(d/'input'),binary_sha256=binary_hash,streamed=streamed)
        r['resource_limits']=dict(memory_mib=memory,seconds=seconds)
        r['signed_bounds']=getattr(a,'signed_bounds',False)
        r['native_only']=bool(os.getenv('MM4CT_STRICT_NATIVE'))
        r['proof_window_steps']=getattr(a,'proof_window_steps',None)
        r['native_options']={name:bool(os.getenv(name)) for name in (
            'MM4CT_PROFILE_DIRECT','MM4CT_VERIFY_LIST_RECIPES','MM4CT_BALANCED_BOXES',
            'MM4CT_INDEXED_BOXES','MM4CT_INDEXED_COUNTS','MM4CT_PREFIX_INDEX_COUNTS','MM4CT_SORTED_INDEX_COUNTS','MM4CT_INDEXED_MEETS','MM4CT_LEGACY_APPLICATIONS',
            'MM4CT_UNARY_NATURALS','MM4CT_GATED_BOOLEANS','MM4CT_SUBTRACT_LOOKUPS',
            'MM4CT_INDEXED_LIST_COUNTS','MM4CT_INDEXED_LIST_EQUALITY',
            'MM4CT_GENERAL_HEAD_EQUALITY','MM4CT_NUMERIC_LOOKUPS',
            'MM4CT_MIXED_TABLES','MM4CT_BALANCED_INTERVALS','MM4CT_DROP_INDEX_COUNTS',
            'MM4CT_COLLECT_TEMPORARIES','MM4CT_FULL_CACHE_TRIM','MM4CT_VERIFY_CACHE_TRIM')}
        for suffix,key in [('.sources.json','sources'),('.direct.json','recipes')]:
            if prefix.with_suffix(suffix).exists():r[key]=json.loads(prefix.with_suffix(suffix).read_text())
        if streamed:
            r['kernel_check']=measured['checks']['kernel-check']
            r['independent_check']=measured['checks']['independent-check']
        else:
            r['kernel_check']=runner.timed([ROOT/'check-solution',prefix.with_suffix('.umd'),prefix.with_suffix('.ump')],out/'kernel-check',memory,seconds)
            shutil.copyfile(prefix.with_suffix('.umd'),d/'challenge.umd')
            with prefix.with_suffix('.ump').open('rb') as proof:r['independent_check']=runner.timed([BASE/'independent-check'],out/'independent-check',memory,seconds,cwd=d,stdin=proof)
            if r['signed_bounds']:
                r['native_imports']=module('certificate-imports').audit(prefix)
        for label in ['kernel-check','independent-check']:assert 'challenge proven' in (out/(label+'.log')).read_text()
        assumptions=prefix.with_suffix('.assumptions').read_bytes()
        with gzip.open(out/'assumptions.txt.gz','wb') as f:f.write(assumptions)
        shutil.copyfile(prefix.with_suffix('.costs.tsv'),out/'costs.tsv')
        for suffix in ('components.tsv','native-costs.tsv','consumers.tsv','cache-trim.tsv'):
            report=prefix.with_suffix('.'+suffix)
            if report.exists():shutil.copyfile(report,out/suffix)
        r['scope']=('Configuration exclusions imply no positive-charge hub of the checked degree.' if getattr(a,'whole_presentation',False) else 'The scoped subtree proves success under source exclusions and the root forcing hypothesis.' if a.scoped else 'The subtree proves nonpositive map charge under its root part and configuration exclusions.')
        if r['admissions']:
            r['scope']+=' See the native import audit and prefix inventory for the fixed assumptions.'
        (out/'summary.json').write_text(json.dumps(r,indent=2)+'\n')
        if r['native_only'] and (r['admissions'] or assumptions.strip() or
                any(r.get('native_imports',{}).values())):
            raise RuntimeError('signed presentation has a fixed schema in its prefix or proof')
    return r

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,required=True)
    modes=p.add_mutually_exclusive_group()
    modes.add_argument('--fan-line',type=int,help='Close the typed reference subtree starting at this source line')
    modes.add_argument('--whole-presentation',action='store_true',help='Check all commands of the selected degree (may be expensive)')
    modes.add_argument('--from-plan',type=Path,help='Check the complete saved proposal for --degree; source exclusions remain hypotheses')
    p.add_argument('--pipe',action='store_true',help='check raw output in both kernels without retaining the certificate')
    p.add_argument('--binary',type=Path,default=BASE/'presentation-certificate',help='exporter binary for controlled comparisons')
    p.add_argument('--degree',type=int,choices=range(5,12),default=7,help='Reference presentation degree for --fan-line or --whole-presentation')
    modes.add_argument('--first-similar',action='store_true',help='Check the first actual Similar to *L6_1[4], including its three-hubcap prerequisite')
    modes.add_argument('--sample',action='store_true',help='Small offline integration fixture, not the reference subtree')
    modes.add_argument('--three-hubcaps',action='store_true',help='Include the enclosing s[4]>7 split and first reference hubcap')
    p.add_argument('--pivot',choices=['terminal','first'],default='terminal',help='Local-bound rule selection with --fan-line (first is the comparison baseline)')
    p.add_argument('--typed-ranges',action='store_true',help='Comparison: use typed rules even for plain interval refinements')
    p.add_argument('--reference-base',action='store_true',help='With --fan-line, retain the reference forced(base,current) hypothesis')
    p.add_argument('--scoped',action='store_true',help='Check forced-base invariants and sibling label scopes')
    p.add_argument('--optimized',action='store_true',help='Retain the optimizing export graph instead of streaming raw calls')
    p.add_argument('--keep-cache',action='store_true',help='Comparison baseline: retain all temporary evaluations between terminals')
    backend=p.add_mutually_exclusive_group();backend.add_argument('--legacy',action='store_true');backend.add_argument('--direct',action='store_true',help='Default native component proofs')
    p.add_argument('--signed-bounds',action='store_true',help='select the optimized signed-count profile for all local bounds')
    p.add_argument('--proof-window-steps',type=int,help='bounded pruning in streaming export')
    p.add_argument('--catalog',type=Path,default=BASE/'reference/configurations.v');a=p.parse_args()
    if a.proof_window_steps is not None:
        if a.proof_window_steps<=0 or a.optimized:p.error('positive window, without --optimized')
        os.environ['MICROMATH_PROOF_WINDOW_STEPS']=str(a.proof_window_steps)
    if a.signed_bounds:
        selected=module('bound-options').signed_environment(integrated=True,native_only=not a.legacy)
        os.environ.clear();os.environ.update(selected)
    a.binary=a.binary.resolve()
    if a.from_plan:a.whole_presentation=True
    if a.pipe and a.optimized:p.error('--pipe requires raw export, not --optimized')
    if a.from_plan and (a.typed_ranges or a.pivot!='terminal'):
        p.error('saved proposal construction cannot be changed by --typed-ranges or --pivot')
    if a.reference_base and not a.fan_line:p.error("--reference-base requires --fan-line")
    if a.pivot!='terminal' and not (a.fan_line or a.whole_presentation):p.error("--pivot first requires --fan-line or --whole-presentation")
    if a.degree!=7 and not (a.fan_line or a.whole_presentation):p.error("--degree requires --fan-line or --whole-presentation")
    if a.first_similar or a.fan_line or a.whole_presentation:a.scoped=True
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
    inventory=module('run-inventory')
    if inventory.workspace_usage(ROOT)>inventory.workspace_limit():raise RuntimeError('prune workspace before replay')
    proposal_start=time.monotonic()
    if a.from_plan:case=None;search=[]
    elif a.whole_presentation:
        typed=module('typed-presentation-input')
        root=typed.read_reference(BASE/f'reference/present{a.degree}.v')
        case,search=typed.build_case(root,typed.g.catalog_quizzes(a.catalog),reference_base=True,flat_ranges=not a.typed_ranges,pivot_strategy=a.pivot)
    elif a.fan_line:case,search=module('typed-presentation-input').fan_case(a.catalog,BASE/f'reference/present{a.degree}.v',a.fan_line,reference_base=a.reference_base,flat_ranges=not a.typed_ranges,pivot_strategy=a.pivot)
    elif a.first_similar:case,search=module('presentation-scope-input').first_similar(a.catalog)
    elif a.sample:case=source.sample_case();search=[]
    else:case,search=source.three_hubcaps(a.catalog) if a.three_hubcaps else source.reference_case(a.catalog)
    if a.scoped:
        scope=module('presentation-scope-input')
        if not (a.first_similar or a.fan_line or a.whole_presentation):case=scope.scoped(case,high_first=True)
    proposal_seconds=time.monotonic()-proposal_start
    label=f'present{a.degree}:whole' if a.whole_presentation else f'present{a.degree}:{a.fan_line}' if a.fan_line else 'Similar *L6_1[4]' if a.first_similar else None if a.sample else 's4>7' if a.three_hubcaps else 's6>5'
    r=check_cases([] if a.from_plan else [case],search,out,a,reference_subtree=label,proposal_seconds=proposal_seconds)
    print(f'Presentation subtree: {r["generated"]:,} generated / {r["exported"]:,} exported / {r["certificate_bytes"]:,} bytes; both checkers passed; {r["admissions"]} fixed schemas')
if __name__=='__main__':module('cli-errors').main(main)
