#!/usr/bin/env python3
"""Inspect an integration contract DAG; this tool never supplies proof facts.

Builder availability comes from the current binary's --list, not source regexes.
Optional proof-dev reports supply historical verification observations only.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
FAMILIES=runpy.run_path(str(ROOT/'tools/proof-dev.py'))['FAMILIES']


def validate(plan):
    if set(plan)!={'family','target','nodes'} or plan['family'] not in FAMILIES:
        raise ValueError('expected family, target and nodes; family must be supported')
    nodes=plan['nodes']
    if not isinstance(nodes,dict) or plan['target'] not in nodes:
        raise ValueError('target must name an obligation')
    for name,node in nodes.items():
        if not isinstance(node,dict) or not {'contract','requires'}<=set(node) or set(node)-{'contract','requires','theorem'}:
            raise ValueError(f'{name}: expected contract, requires and optional theorem; no manual proof status')
        if not isinstance(node['requires'],list) or any(x not in nodes for x in node['requires']):
            raise ValueError(f'{name}: unknown dependency')
        if 'theorem' in node and not isinstance(node['theorem'],str):
            raise ValueError(f'{name}: theorem must be a name')
        contract=node['contract']
        if not isinstance(contract,str):raise ValueError(f'{name}: contract must be a path')
        path,_,anchor=contract.partition('#')
        source=(ROOT/path).resolve()
        if not source.is_relative_to(ROOT) or not source.is_file():raise ValueError(f'{name}: contract file missing or outside repository')
        if anchor:
            headings=re.findall(r'^#+ (.+)$',source.read_text(),re.M)
            anchors={re.sub(r'[^\w\- ]','',h.lower()).replace(' ','-') for h in headings}
            if anchor not in anchors:raise ValueError(f'{name}: contract heading missing: {anchor}')
    active,seen=set(),set()
    def visit(name):
        if name in active:raise ValueError(f'cyclic obligations at {name}')
        if name in seen:return
        active.add(name)
        for child in nodes[name]['requires']:visit(child)
        active.remove(name);seen.add(name)
    visit(plan['target'])
    if seen!=set(nodes):raise ValueError('orphan obligations: '+', '.join(sorted(set(nodes)-seen)))


def observations(paths,family,binary):
    evidence={}
    for path in paths:
        if path.is_dir():path=path/'report.json'
        report=json.loads(path.read_text())
        if report.get('status')!='passed' or report.get('family')!=family:
            raise ValueError(f'{path}: expected a passed {family} proof-dev report')
        current=report.get('binaries',{}).get(binary.relative_to(ROOT).as_posix())==hashlib.sha256(binary.read_bytes()).hexdigest()
        for row in report.get('results',[]):
            modes=[mode for mode in ('continuation','fresh','reuse') if row.get(mode,{}).get('independently_checked')]
            if modes:evidence.setdefault(row['challenge'],[]).append({'report':str(path),'modes':modes,'current_prover_binary':current})
    return evidence


def focus_nodes(plan, target):
    """Dependency closure, preserving plan order; never changes the plan."""
    if target not in plan['nodes']:
        raise ValueError(f'unknown obligation: {target}')
    seen=set()
    def visit(name):
        if name in seen:return
        seen.add(name)
        for child in plan['nodes'][name]['requires']:visit(child)
    visit(target)
    return {name:node for name,node in plan['nodes'].items() if name in seen}


def contract_text(reference):
    """Read precisely the linked Markdown section, including its subheadings."""
    path,_,anchor=reference.partition('#')
    lines=(ROOT/path).read_text().splitlines()
    if not anchor:return '\n'.join(lines)
    start=None;level=0
    for i,line in enumerate(lines):
        match=re.match(r'^(#+) (.+)$',line)
        if not match:continue
        slug=re.sub(r'[^\w\- ]','',match[2].lower()).replace(' ','-')
        if start is None:
            if slug==anchor:start=i;level=len(match[1])
        elif len(match[1])<=level:return '\n'.join(lines[start:i]).rstrip()
    if start is None:raise ValueError(f'missing contract heading: {reference}')
    return '\n'.join(lines[start:]).rstrip()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plan',type=Path)
    parser.add_argument('--report',type=Path,action='append',default=[],help='passed proof-dev report or directory; repeatable')
    parser.add_argument('--json',action='store_true')
    parser.add_argument('--focus',help='show only this obligation and its prerequisites')
    parser.add_argument('--contract',action='store_true',help='include the selected obligation\'s exact Markdown contract section')
    parser.add_argument('--source-only',action='store_true',help='inspect contracts without a prover binary; builder status remains unchecked')
    args=parser.parse_args()
    try:
        plan=json.loads(args.plan.read_text());validate(plan)
        target=args.focus or plan['target']
        selected=focus_nodes(plan,target)
        binary=ROOT/'prover'/('prove-'+FAMILIES[plan['family']][1])
        if args.source_only and args.report:raise ValueError('--source-only cannot validate binary/report observations')
        rows=[] if args.source_only else subprocess.run([str(binary),'--list'],cwd=ROOT,check=True,capture_output=True,text=True).stdout.splitlines()
        available={r.split(maxsplit=1)[0]:r.split(maxsplit=1)[1]=='implemented' for r in rows}
        evidence=observations(args.report,plan['family'],binary)
        nodes={}
        for name,node in selected.items():
            theorem=node.get('theorem')
            if theorem and not args.source_only and theorem not in available:raise ValueError(f'unknown theorem in current binary: {theorem}; rebuild if needed')
            nodes[name]={**node,'builder':'unchecked' if args.source_only and theorem else 'implemented' if theorem and available[theorem] else 'unavailable' if theorem else 'contract only',
                         'observations':evidence.get(theorem,[])}
        pending=[name for name,node in nodes.items() if node['builder']!='implemented']
        result={'target':target,'pending':pending,'nodes':nodes,
                'note':'Availability and reported checks are development status, not proof certificates; no facts are admitted.'}
        if args.contract:result['contract_text']=contract_text(nodes[target]['contract'])
    except (OSError,ValueError,TypeError,subprocess.CalledProcessError) as error:
        parser.error(str(error))
    if args.json:print(json.dumps(result,indent=2));return
    print(f"{target}: {'SOURCE VIEW; BUILDERS UNCHECKED' if args.source_only else 'BLOCKED' if pending else 'BUILDERS AVAILABLE; VERIFY TARGET'}")
    seen=set()
    def show(name,depth):
        node=nodes[name];suffix=' (see above)' if name in seen else ''
        checks='; report: '+','.join(node['observations'][-1]['modes']) if node['observations'] else ''
        if node['observations'] and not node['observations'][-1]['current_prover_binary']:checks+=' [different prover binary]'
        print('  '*depth+f"{name}: {node['builder']}{checks}{suffix}")
        if name in seen:return
        seen.add(name)
        for child in node['requires']:show(child,depth+1)
    show(target,0)
    print('Contract: '+nodes[target]['contract'])
    if args.contract:print('\n'+result['contract_text'])
    print(result['note'])


if __name__=='__main__':main()
