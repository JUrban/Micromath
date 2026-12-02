#!/usr/bin/env python3
"""Bounded, untrusted diagnostic for cancelling signed box indicators.

An edge i -> j means that, inside the current box, fitting target i implies
fitting source j. A matching therefore cancels distinct summands, preserving
multiplicities. This script proposes witnesses only; it supplies no theorem.
"""
import argparse
import gzip
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('guarded_bound', HERE / 'guarded-bound-input.py')
gb = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gb)
lb = gb.lb


def analyze(case, root_only=False):
    data, matches = case
    hub, part, sites, positive, negative, nodes = gb.qm.fields(data)
    rules, names = lb.d.load_catalog(gb.ROOT / 'definitions/four-color/discharge-catalog.c')
    full = lb.d.symmetrize([rules[n] for n in names])
    targets = lb.aligned(lb.d.target(full, hub), hub, sites)
    sources = lb.aligned(lb.d.source(full, hub), hub, sites)
    banned = [gb.qm.fields(m)[2] for m in matches]

    def count(box, excluded, group=False):
        active, dropped = [], 0
        for i, target in enumerate(targets):
            if i in excluded or lb.disjoint(box, target):
                continue
            intersection = lb.p.intersection(box, target)
            if any(lb.subset(intersection, b) for b in banned):
                dropped += 1
                continue
            active.append((i, intersection))
        edges = {i: [j for j, source in enumerate(sources) if lb.subset(t, source)]
                 for i, t in active}
        assigned = {}

        def assign(i, seen):
            for j in edges[i]:
                if j in seen:
                    continue
                seen.add(j)
                if j not in assigned or assign(assigned[j], seen):
                    assigned[j] = i
                    return True
            return False

        for i, _ in active:
            assign(i, set())
        forced_unused = sum(j not in assigned and lb.subset(box, source)
                            for j, source in enumerate(sources))
        deficit = len(active) - len(assigned) - forced_unused
        result=dict(active=len(active), excluded_by_match=dropped,
                    cancelled=len(assigned), forced_unused=forced_unused,
                    deficit=deficit, closes=deficit + negative <= positive)
        if group:
            # Color the coexistence graph: within each color class, at most
            # one target can fit. A missing edge always has an explicit box
            # disjointness or configuration-exclusion witness.
            edges={i:set() for i,_ in active}
            for k,(i,a) in enumerate(active):
                for j,b in active[k+1:]:
                    if lb.disjoint(a,b):continue
                    overlap=lb.p.intersection(a,b)
                    if any(lb.subset(overlap,e) for e in banned):continue
                    edges[i].add(j);edges[j].add(i)
            colors={}
            while len(colors)<len(active):
                i=max((i for i in edges if i not in colors),
                      key=lambda i:(len({colors[j] for j in edges[i] if j in colors}),len(edges[i]),-i))
                used={colors[j] for j in edges[i] if j in colors}
                color=next(c for c in range(len(active)+1) if c not in used)
                colors[i]=color
            groups=[[i for i in colors if colors[i]==c] for c in range(max(colors.values(),default=-1)+1)]
            result['exclusive_groups']=groups
            result['group_bound']=len(groups)
            result['group_closes']=len(groups)+negative<=positive
            result['within_group_pairs']=sum(len(g)*(len(g)-1)//2 for g in groups)
        return result

    root = count(lb.box(part), set(), group=True)
    # These are proposed positive witnesses only. In particular, a short
    # sparse description is not a proof that the aligned source has no
    # other constraints; the kernel compiler must certify that interface.
    root['forced_source_constraints']=[dict(source=i,
        constraints=[(j,lo,hi) for j,(lo,hi) in enumerate(source) if lo or hi])
        for i,source in enumerate(sources) if lb.subset(lb.box(part),source)]
    kinds = {}
    samples = []
    for node in ([] if root_only else nodes):
        box, excluded, kind, *_ = gb.qm.fields(node)
        result = count(box, set(excluded))
        stats = kinds.setdefault(kind, dict(nodes=0, closes=0, cancellations=0))
        stats['nodes'] += 1
        stats['closes'] += result['closes']
        stats['cancellations'] += result['cancelled']
        if result['cancelled'] and len(samples) < 3:
            samples.append(dict(kind=kind, **result))
    return dict(nodes=len(nodes), targets=len(targets), sources=len(sources),allowance=positive-negative,
                root=root, by_kind=kinds, examples=samples)


class ArchiveReader:
    """Bounded streaming reader for an untrusted experiment input, not .umd."""
    def __init__(self, stream, byte_limit=16*1024*1024):
        def words():
            rest='';total=0
            while True:
                chunk=stream.read(65536)
                if not chunk:
                    if rest:yield rest
                    return
                total+=len(chunk)
                if total>byte_limit:raise ValueError('diagnostic input exceeds byte limit')
                fields=(rest+chunk).split();rest=''
                if not chunk[-1].isspace():rest=fields.pop()
                yield from fields
        self.words=iter(words())
    def token(self):return next(self.words)
    def expect(self, word):
        actual=self.token()
        if actual!=word:raise ValueError((word,actual))
    def value(self, keep=True):
        tag=self.token()
        if tag=='n':
            n=int(self.token());return n if keep else None
        if tag=='p':
            a=self.value(keep);b=self.value(keep);return (a,b) if keep else None
        if tag=='l':
            n=int(self.token())
            if not 0<=n<=1000000:raise ValueError('list length limit')
            if keep:return [self.value() for _ in range(n)]
            for _ in range(n):self.value(False)
            return None
        if tag=='s':
            value=self.value(keep)
            if not keep:return None
            # Preserve the source-table layout marker when extracting a
            # bounded fixture. Dropping it changes the native list encoding.
            return CanonicalTables(value)
        raise ValueError(('unsupported input tag',tag))


class CanonicalTables(tuple):
    _canonical_tables=True


def archive_hubcap(path, cap):
    with gzip.open(path,'rt') as stream:
        r=ArchiveReader(stream);r.expect('UM4CT-SCOPED-PRESENTATION-1');r.expect('1')
        for _ in range(3):r.expect('p');r.value(False)  # hub, part, node table
        r.expect('p');r.expect('l');n=int(r.token())
        if not 0<=cap<n:raise ValueError('hubcap index')
        for _ in range(cap):r.value(False)
        return r.value()


def archive_bounds(path, cap):
    return archive_hubcap(path,cap)[1][1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', choices=('first', 'last'), default='last')
    parser.add_argument('--archive',type=Path,help='inspect one archived hubcap without proof replay')
    parser.add_argument('--cap',type=int,default=0)
    parser.add_argument('--source-root-summary',type=int,metavar='CAPS',
                        help='host-only census of forced sources in the first CAPS hubcaps')
    parser.add_argument('--source-branch-summary',type=int,metavar='CAPS',
                        help='bounded host-only search for source credit gained below splits')
    args = parser.parse_args()
    if args.source_branch_summary is not None:
        if not args.archive or not 1<=args.source_branch_summary<=8:
            parser.error('--source-branch-summary requires --archive and 1..8 caps')
        rules,names=lb.d.load_catalog(gb.ROOT/'definitions/four-color/discharge-catalog.c')
        full=lb.d.symmetrize([rules[n] for n in names])
        rows=[]
        for cap in range(args.source_branch_summary):
            for bound,(data,matches) in enumerate(archive_bounds(args.archive,cap)):
                hub,part,sites,positive,negative,nodes=gb.qm.fields(data)
                sources=lb.aligned(lb.d.source(full,hub),hub,sites)
                root={i for i,s in enumerate(sources) if lb.subset(lb.box(part),s)}
                gained=[]
                for at,node in enumerate(nodes):
                    box,excluded,kind,*_=gb.qm.fields(node)
                    extra=[i for i,s in enumerate(sources) if i not in root and lb.subset(box,s)]
                    if extra:gained.append(dict(node=at,kind=kind,extra=extra))
                if gained:rows.append(dict(cap=cap,bound=bound,nodes=len(nodes),sources=len(sources),
                    root_credit=len(root),allowance=positive-negative,branches=gained))
        print(json.dumps(dict(scope='host witness proposals only, no proof or cost claim',cases=rows),indent=2))
        return
    if args.source_root_summary is not None:
        if not args.archive or not 1<=args.source_root_summary<=32:
            parser.error('--source-root-summary requires --archive and 1..32 caps')
        rows=[]
        for cap in range(args.source_root_summary):
            for bound,case in enumerate(archive_bounds(args.archive,cap)):
                r=analyze(case,root_only=True);root=r['root']
                if root['forced_unused']:
                    rows.append(dict(cap=cap,bound=bound,allowance=r['allowance'],
                        active=root['active'],forced=root['forced_unused'],
                        sources=[v['source'] for v in root['forced_source_constraints']]))
        print(json.dumps(dict(scope='host witnesses only, no proof or cost estimate',roots=rows),indent=2))
        return
    if args.archive:
        print(json.dumps([analyze(case,root_only=True) for case in archive_bounds(args.archive,args.cap)],indent=2))
        return
    case, _ = (gb.first_case() if args.case == 'first' else
               gb.last_case(gb.ROOT / 'build/four-color/reference/configurations.v'))
    print(json.dumps(analyze(case), indent=2))


if __name__ == '__main__':
    main()
