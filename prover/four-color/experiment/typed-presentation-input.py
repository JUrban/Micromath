#!/usr/bin/env python3
"""Untrusted reference syntax/typed split proposals. Every proposal is rechecked.

Transcribes part.v:good_split/split_part and present.v:succeed_by_split;
Microsoft/Inria, CeCILL-B, see NOTICE.md. Parsing is not proof evidence.
"""
import copy
import json
import importlib.util
from pathlib import Path
import re
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('scoped',HERE/'presentation-scope-input.py');s=importlib.util.module_from_spec(spec);spec.loader.exec_module(s)
p=s.p;g=p.g;d=g.lb.d;f=s.f;tup=s.tup
hubcap=g.qm.module('hubcap-input')

def good(part,j,loc,cut,high=0):
    if not 0<=j<len(part) or not 0<=loc<5 or not 5<=cut<=8 or high not in (0,1):return False
    tag,fs=part[j]
    if loc==0 and tag:return False
    if loc>=2:
        if tag==0:
            a,b=fs[0]
            if a not in (6,7,8) or b!=a+1:return False
            tag=a-5
        if loc>=tag+2:return False
    lo,hi=fs[loc]
    return lo<=cut and (not hi or cut+1<hi)

def split(part,j,loc,cut,high):
    if not good(part,j,loc,cut,high):return copy.deepcopy(part)
    result=copy.deepcopy(part);tag,fs=result[j]
    if loc>=2 and tag==0:tag=fs[0][0]-5
    fs[loc]=g.p.meet(fs[loc],(cut+1,0) if high else (5,cut+1))
    result[j]=(tag,fs)
    return result

def read_reference(path):
    text=path.read_text();text=re.sub(r'\(\*.*?\*\)',lambda m:'\n'*m[0].count('\n'),text,flags=re.S)
    header=re.search(r'Lemma exclude(\d+)\s*:\s*excluded_arity (\d+)\.',text)
    if not header or header[1]!=header[2]:raise ValueError('missing or inconsistent excluded_arity header')
    hub=int(header[1])
    if not 5<=hub<=11:raise ValueError('unsupported presentation degree')
    begin=text.index('Presentation red.')+len('Presentation red.');end=text.index('Qed.',begin)
    tokens=[];pos=begin
    for m in re.finditer(r'\b(Pcase|Hubcap|Reducible|Similar)\b[^.]*\.',text[begin:end],re.S):
        start=begin+m.start();stop=begin+m.end()
        if text[pos:start].strip():raise ValueError('unparsed reference text')
        tokens.append((text.count('\n',0,start)+1,' '.join(m[0].split())));pos=stop
    if text[pos:end].strip():raise ValueError('unparsed reference suffix')
    at=0
    def visit(part,base,labels):
        nonlocal at
        if at>=len(tokens):raise ValueError('truncated reference proof')
        line,cmd=tokens[at];at+=1
        node=dict(line=line,command=cmd,part=part,base=base,labels=dict(labels))
        if cmd.startswith('Pcase'):
            m=re.fullmatch(r'Pcase(?: (\w+))?: (s|h|f1|f2|f3)\[(\d+)\] (<=|>) (\d+)\.',cmd)
            if not m:raise ValueError(cmd)
            label,kind,j,sign,cut=m.groups();j=int(j)-1;loc={'s':0,'h':1,'f1':2,'f2':3,'f3':4}[kind];cut=int(cut);high=int(sign=='>')
            if not good(part,j,loc,cut):raise ValueError(f'invalid reference split at {line}: {cmd}')
            first=split(part,j,loc,cut,high);second=split(part,j,loc,cut,1-high)
            fallback=not good(base,j,loc,cut)
            fb=first if fallback else split(base,j,loc,cut,high)
            node.update(kind='split',spec=(j,loc,cut,high),fallback=fallback,label=label)
            node['left']=visit(first,fb,labels)
            nextlabels=dict(labels)
            if label:nextlabels[label]=node['left']
            node['right']=visit(second,base,nextlabels)
        elif cmd=='Reducible.':node['kind']='match'
        elif cmd.startswith('Hubcap'):
            rows=re.findall(r'\$\[([\d,]+)\]<=([\d-]+|\(-\d+\))',cmd)
            rest=re.sub(r'\$\[([\d,]+)\]<=([\d-]+|\(-\d+\))','',cmd)
            if ' '.join(rest.split())!='Hubcap $.':raise ValueError(cmd)
            parsed=[([int(x)-1 for x in sites.split(',')],int(b.strip('()'))) for sites,b in rows]
            if not parsed or any(not 1<=len(sites)<=2 or any(not 0<=j<hub for j in sites) for sites,_ in parsed):
                raise ValueError(f'invalid hubcap sites at {line}')
            node.update(kind='hubcap',rows=parsed)
        else:
            m=re.fullmatch(r'Similar to (\*?)(\w+)\[(\d+)\]\.',cmd)
            if not m or m[2] not in labels:raise ValueError(f'unknown similarity at {line}: {cmd}')
            if int(m[3])>hub:raise ValueError(f'invalid Similar rotation at {line}')
            node.update(kind='similar',label=m[2],mirror=bool(m[1]),shift=int(m[3]))
        return node
    part=[d.sector() for _ in range(hub)];root=visit(part,copy.deepcopy(part),{})
    if at!=len(tokens):raise ValueError('unconsumed reference proof')
    return root

def walk(node):
    yield node
    if node['kind']=='split':
        yield from walk(node['left']);yield from walk(node['right'])

def subtree(root,line):
    return next(n for n in walk(root) if n['line']==line)

class RangeMatchSearch:
    """Plan exact-match/complementary-split proofs before emitting kernel work.

    Bounded lookahead prefers two immediately closed children; this avoids
    multiplying irrelevant degree alternatives. Only finite, legal typed
    ranges are split. Host memo entries are proposals, never proof evidence.
    """
    def __init__(self,quizzes,node_limit=4096):
        self.quizzes=quizzes;self.node_limit=node_limit
        self.matches={};self.plans={};self.probes=0
    def exact(self,part):
        box=g.lb.box(part);key=tuple(box)
        if key not in self.matches:
            if len(self.matches)>=self.node_limit:
                raise g.lb.OpenBranch('reducible range-search budget',box=box)
            self.probes+=1;self.matches[key]=g.propose_match(self.quizzes,box,len(part))
        return self.matches[key]
    def plan(self,part):
        key=tuple((tag,tuple(fields)) for tag,fields in part)
        if key in self.plans:return self.plans[key]
        found=self.exact(part)
        if found is not None:result=('match',*found)
        else:
            candidates=[]
            for j,(_,fields) in enumerate(part):
                for loc,(lo,hi) in enumerate(fields):
                    if not hi:continue
                    for cut in range(max(lo,5),min(hi-1,9)):
                        if good(part,j,loc,cut):candidates.append((hi-lo,j,loc,cut))
            if not candidates:raise g.lb.OpenBranch('no exact match or bounded typed split',box=g.lb.box(part))
            candidates.sort();ranked=[]
            for width,j,loc,cut in candidates:
                a=split(part,j,loc,cut,1);b=split(part,j,loc,cut,0)
                score=int(self.exact(a) is not None)+int(self.exact(b) is not None)
                ranked.append((-score,width,j,loc,cut,a,b))
                if score==2:break  # Three nodes is optimal for a non-match.
            _,_,j,loc,cut,a,b=min(ranked,key=lambda v:v[:5])
            result=('split',j,loc,cut,1,self.plan(a),self.plan(b))
        self.plans[key]=result;return result

def range_plan_size(plan):
    return 1 if plan[0]=='match' else 1+range_plan_size(plan[5])+range_plan_size(plan[6])

def range_plan_sources(plan):
    """Every exclusion consumed by a split plan, not just an unsplit root."""
    if plan[0]=='match':return {plan[1]}
    return range_plan_sources(plan[5]) | range_plan_sources(plan[6])

def fan_case(catalog,reference,line,*,reference_base=False,quizzes=None,flat_ranges=True,pivot_strategy="terminal"):
    """Close a selected real subtree, starting with reflexive forced(part,part).

    With reference_base, keep the original forced(base,part) hypothesis.
    This does not claim its ancestors or external labels have been proved.
    Similar leaves referring outside the selected subtree fail explicitly.
    """
    root=subtree(read_reference(reference),line)
    if quizzes is None:quizzes=g.catalog_quizzes(catalog)
    return build_case(root,quizzes,reference_base=reference_base,flat_ranges=flat_ranges,pivot_strategy=pivot_strategy)

def build_case(root,quizzes,*,reference_base=False,flat_ranges=True,ranges=None,pivot_strategy="terminal"):
    """Assemble a parsed node with reusable host search, no assumed leaves."""
    if ranges is None:ranges=RangeMatchSearch(quizzes)
    full=None;rule_tables=None;aligned_tables={}
    nodes=[];caps=[];matches=[];stats=[]
    def emit_match(plan,part,base,labels):
        if plan[0]=='match':
            _,name,m=plan;pivot=len(matches);matches.append(m);k=2;left=right=0
        else:
            _,j,loc,cut,high,first,second=plan
            a=split(part,j,loc,cut,high);b=split(part,j,loc,cut,1-high)
            fb=split(base,j,loc,cut,high) if good(base,j,loc,cut) else a
            left=emit_match(first,a,fb,labels)
            right=emit_match(second,b,base,[left]+labels)
            pivot=tup(j,loc,cut,high,part,base);k=8
            if flat_ranges:
                lo,hi=s.split_box(g.lb.box(part),5*j+loc,cut)
                blo,bhi=s.split_box(g.lb.box(base),5*j+loc,cut)
                firstbox,secondbox=(hi,lo) if high else (lo,hi)
                firstbase,otherbase=(bhi,blo) if high else (blo,bhi)
                # Select the existing flat rule only when all three computed
                # endpoints coincide. The kernel independently checks them.
                if g.lb.box(a)==firstbox and g.lb.box(b)==secondbox and g.lb.box(fb)==firstbase:
                    pivot=tup(5*j+loc,cut,high,otherbase);k=1
        i=len(nodes);nodes.append(tup(g.lb.box(part),k,pivot,left,right,g.lb.box(base),labels));return i
    def visit(n,base,labels,bindings):
        nonlocal full,rule_tables
        part=n['part'];kind=n['kind'];box=g.lb.box(part)
        if kind=='split':
            j,loc,cut,high=n['spec'];fb=split(base,j,loc,cut,high) if good(base,j,loc,cut) else n['left']['part']
            left=visit(n['left'],fb,labels,bindings)
            nextbindings=dict(bindings)
            if n['label']:nextbindings[n['label']]=left
            right=visit(n['right'],base,[left]+labels,nextbindings)
            pivot=tup(j,loc,cut,high,part,base);k=8
        elif kind=='match':
            before=ranges.probes
            try:plan=ranges.plan(part)
            except g.lb.OpenBranch as e:
                raise ValueError(f'open reducible leaf at reference line {n["line"]}: {e}; box={e.box}') from e
            stats.append(dict(line=n['line'],kind=kind,source=plan[1] if plan[0]=='match' else None,
                              source_configs=sorted(range_plan_sources(plan)),
                              proof_nodes=range_plan_size(plan),match_probes=ranges.probes-before))
            return emit_match(plan,part,base,labels)
        elif kind=='hubcap':
            if full is None:
                rules,names=d.load_catalog(p.ROOT/'definitions/four-color/discharge-catalog.c')
                full=d.symmetrize([rules[name] for name in names])
                hub=len(part)
                rule_tables=d.target(full,hub),d.source(full,hub)
            rows=hubcap.weighted_rows(n['rows']);bounds=[];bs=[]
            for sites,b in n['rows']:
                key=tuple(sites)
                if key not in aligned_tables:
                    aligned_tables[key]=tuple(g.lb.aligned(rs,len(part),sites) for rs in rule_tables)
                try:c,info=g.search(part,sites,b,full,quizzes,split_ranges=True,pivot_strategy=pivot_strategy,tables=aligned_tables[key])
                except g.lb.OpenBranch as e:
                    detail=dict(line=n['line'],sites=[x+1 for x in sites],bound=b,box=e.box,excluded=e.excluded)
                    raise ValueError('open reference hubcap bound: '+json.dumps(detail,separators=(',',':'))) from e
                bounds.append(c);bs.append(info)
            pivot=len(caps);caps.append(((len(part),rows),(part,bounds)));left=right=0;k=0
            stats.append(dict(line=n['line'],kind=kind,bounds=bs))
        else:
            if n['label'] not in bindings:raise ValueError('external label needs its proof: '+n['label'])
            offset=labels.index(bindings[n['label']]);transformed=d.rotate(d.mirror(part) if n['mirror'] else part,n['shift'])
            pivot=tup(offset,g.lb.box(transformed),n['shift'],part);k=5 if n['mirror'] else 4;left=right=0
        i=len(nodes);nodes.append(tup(box,k,pivot,left,right,g.lb.box(base),labels));return i
    base=root['base'] if reference_base else root['part']
    visit(root,base,[],{})
    return tup(len(root['part']),root['part'],nodes,caps,matches,g.lb.box(base)),stats
