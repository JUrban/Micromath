#!/usr/bin/env python3
"""Propose complete bound DAGs and explicit quiz matches. Not proof evidence."""
import argparse
import importlib.util
import json
import os
from collections import OrderedDict
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('qm',HERE/'quiz-match-input.py');qm=importlib.util.module_from_spec(spec);spec.loader.exec_module(qm)
lb=qm.lb;p=lb.p;ROOT=qm.q.ROOT
class QuizCatalog(list):
    """Untrusted search index; every selected witness still goes through QM_CHECK.
    Index root arities once, and preserve catalog/root order for stable output.
    """
    def __init__(self,entries,cache_size=65536):
        if cache_size<0:raise ValueError('negative quiz cache size')
        super().__init__(entries);self.by_arities={}
        self.prepared=[qm.prepare_match(c) for _,c in entries]
        self.root_arities=[]
        self.cached_navigation=not os.getenv("UM4CT_LEGACY_MATCH_SEARCH")
        native=qm.module('quiz-search')
        self.native = (native.QuizSearch(self.prepared) if self.cached_navigation and
                       not os.getenv('UM4CT_PYTHON_MATCH_SEARCH') and native.BINARY.is_file() else None)
        self.cache_size=cache_size;self.cache=OrderedDict();self.hits=0;self.probes=0
        for i,(_,c) in enumerate(entries):
            _,rows,l,r=qm.fields(c)
            key=qm.fields(rows[l])[1],qm.fields(rows[r])[1]
            self.root_arities.append(key)
            self.by_arities.setdefault(key,[]).append(i)
    def match(self,box,n):
        key=n,tuple(box)
        if key in self.cache:
            self.hits+=1;self.cache.move_to_end(key);return self.cache[key]
        self.probes+=1;result=self.uncached_match(box,n)
        if self.cache_size:
            self.cache[key]=result
            if len(self.cache)>self.cache_size:self.cache.popitem(last=False)
        return result
    def uncached_match(self,box,n):
        if self.native is not None:
            found = self.native.match(box,n)
            if found is None:return None
            i, roots = found
            name, c = self[i]
            # Reconstruct the ordinary witness only for the selected candidate.
            return name, qm.propose(c,box,n,roots=[roots],prepared=self.prepared[i])
        navigation=qm.match_navigation(box,n) if self.cached_navigation else None
        for roots in root_passes(box,n):
            by_arities={}
            for pair in roots:
                key=tuple(qm.degree(box,n,z) for z in pair)
                if all(key):by_arities.setdefault(key,[]).append(pair)
            candidates=sorted(i for key in by_arities for i in self.by_arities.get(key,[]))
            for i in candidates:
                name,c=self[i];key=self.root_arities[i]
                try:return name,qm.propose(c,box,n,roots=by_arities[key],
                    prepared=self.prepared[i] if self.cached_navigation else None,navigation=navigation)
                except ValueError:pass
        return None

def root_passes(box,n):
    # Prefer supported old roots throughout the catalog before adding source
    # objects for inner edges. This preserves source sharing in earlier bounds.
    roots=list(qm.root_pairs(box,n))
    return roots[:4*n],roots[4*n:]

def propose_match(quizzes,box,n):
    if isinstance(quizzes,QuizCatalog):return quizzes.match(box,n)
    for roots in root_passes(box,n):
        for name,c in quizzes:
            try:return name,qm.propose(c,box,n,roots=roots)
            except ValueError:pass
    return None

def search(part,sites,bound,full,quizzes,node_limit=2048,*,split_ranges=False,pivot_strategy="terminal",tables=None):
    matches=[];memo={};proposals=OrderedDict();n=len(part)
    # Lookahead is read-only with respect to the certificate's match table.
    # Publishing discarded candidates would waste structural proofs and make
    # the final exclusion assumption unnecessarily stronger.
    def propose(box):
        key=tuple(box)
        if key not in proposals:
            proposals[key]=propose_match(quizzes,box,n)
            if len(proposals)>max(1,4*node_limit):proposals.popitem(last=False)
        else:proposals.move_to_end(key)
        return proposals[key]
    def match(box):
        key=tuple(box)
        if key in memo:return memo[key]
        found=propose(box)
        if found is not None:
            _,m=found;i=len(matches);matches.append(m);memo[key]=i;return i
        memo[key]=None;return None
    def split(box):
        candidates=[(hi-lo,j,lo) for j,(lo,hi) in enumerate(box) if hi and hi>lo+1]
        if not candidates:return None
        _,j,lo=min(candidates);return j,lo
    local,stats=lb.search(part,sites,bound,full,node_limit,match=match,split=split if split_ranges else None,probe_match=lambda b:propose(b) is not None,pivot_strategy=pivot_strategy,tables=tables)
    selected={qm.fields(node)[3] for node in qm.fields(local)[5] if qm.fields(node)[2]==3}
    if selected!=set(range(len(matches))):raise ValueError('unused proposed match in certificate')
    used=[]
    for m in matches:
        source=qm.fields(m)[0]
        name=next(name for name,c in quizzes if c==source)
        if name not in used:used.append(name)
    stats.update(matches=len(matches),source_configs=used,range_splits=sum(qm.fields(n)[2]==4 for n in qm.fields(local)[5]),
                 match_box_slots=sum(len(qm.fields(m)[2]) for m in matches),
                 match_constraints=sum(r!=(0,0) for m in matches for r in qm.fields(m)[2]))
    return (local,matches),stats
def fixture(name,*,mirror=False):
    words=(ROOT/f'prover/four-color/data/{name}.config').read_text().split();k=int(words[2]);c,_=qm.q.prepare(words[3+k:-1],list(map(int,words[3:3+k])),mirror=mirror);return name+('/mirror' if mirror else ''),c
def first_case():
    rules,names=lb.d.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c');full=lb.d.symmetrize([rules[n] for n in names])
    return search(lb.first_part(),[1],5,full,[fixture('cf001')])
def first_four_cases():
    """Four small premises of present7-first.hubcap, without the fifth."""
    rules,names=lb.d.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c');full=lb.d.symmetrize([rules[n] for n in names]);quizzes=[fixture('cf001')]
    results=[search(lb.first_part(),sites,b,full,quizzes) for sites,b in [([1],5),([3],-2),([4],0),([0,2],7)]]
    return [c for c,stats in results],[stats for c,stats in results]
def range_case():
    """A covered subpart of the fifth bound, not the whole bound.
    The hat-1 alternatives 5/6 match cf024/cf119 respectively."""
    part=lb.first_part()
    part[0][1][1]=(5,7)
    part[5][1][0]=(5,6)
    part[6]=lb.d.sector(2,(7,8),(5,6),(5,6),(5,6))
    box=lb.box(part);lo=list(box);hi=list(box);lo[1]=(5,6);hi[1]=(6,7)
    matches=[qm.propose(fixture('cf024')[1],lo,7),qm.propose(fixture('cf119')[1],hi,7)]
    nodes=[p.tup(lo,[],3,0,0,0),p.tup(hi,[],3,1,0,0),p.tup(box,[],4,(1,5),0,1)]
    local=p.tup(7,part,[5,6],0,0,nodes)
    return (local,matches),{'nodes':3,'matches':2,'range_splits':1,'sites':[5,6],'bound':0,'source_configs':['cf024','cf119'],'scope':'covered subpart, not the full fifth bound'}
def reflection_case():
    """The formerly open branch, covered by reflected cf111 alone.
    This is an offline regression fixture, not the full fifth-bound DAG."""
    part=lb.first_part();part[0][1][1]=(6,0);part[5][1][0]=(5,6)
    part[6]=lb.d.sector(2,(7,8),(5,6),(5,6),(5,0))
    box=lb.box(part);match=qm.propose(fixture('cf111',mirror=True)[1],box,7)
    local=p.tup(7,part,[5,6],0,0,[p.tup(box,[],3,0,0,0)])
    return local,[match]
def catalog_quizzes(catalog):
    quizzes=[]
    for name,program,indices in qm.q.s.source.inputs.read_catalog(catalog):
        for mirror in (False,True):
            c,_=qm.q.prepare(program,indices,mirror=mirror)
            quizzes.append((name+('/mirror' if mirror else ''),c))
    # Append alternatives only after the entire original catalog. No extra
    # proof cost is paid unless a consumer actually selects an alternative.
    alternatives=[]
    for name,c in quizzes:
        alternatives.extend((name+f'/rotation-{i}',v) for i,v in enumerate(qm.q.rotated_quizzes(c)))
    return QuizCatalog(quizzes+alternatives)
def last_case(catalog):
    quizzes=catalog_quizzes(catalog)
    rules,names=lb.d.load_catalog(ROOT/'definitions/four-color/discharge-catalog.c');full=lb.d.symmetrize([rules[n] for n in names])
    return search(lb.first_part(),[5,6],0,full,quizzes,split_ranges=True)
def write(path,cases):path.write_text('UM4CT-GUARDED-BOUND-1 '+str(len(cases))+'\n'+'\n'.join(p.encode(c) for c in cases)+'\n')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('output',type=Path)
    ap.add_argument('--last-bound',action='store_true',help='Attempt the remaining sites-6+7 bound; fail with an open-branch diagnostic if incomplete')
    ap.add_argument('--catalog',type=Path,default=ROOT/'build/four-color/reference/configurations.v')
    a=ap.parse_args();a.output.parent.mkdir(parents=True,exist_ok=True)
    try:c,stats=last_case(a.catalog) if a.last_bound else first_case()
    except lb.OpenBranch as e:
        diag=a.output.with_suffix('.open.json')
        diag.write_text(json.dumps({'scope':'untrusted open-branch diagnostic, not a certificate','box':e.box,'excluded':e.excluded,'message':str(e)},indent=2)+'\n')
        raise SystemExit(f'{e}; diagnostic: {diag}')
    write(a.output,[c]);print(stats)
