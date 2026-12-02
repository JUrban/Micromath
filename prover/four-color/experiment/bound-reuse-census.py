#!/usr/bin/env python3
"""Bounded host-only census of exact/rotated charge problems; no proof evidence.

Stream one hubcap at a time. Do not generate matches, SAT proofs or kernel steps.
Counts ignore the chosen search program but keep every forbidden box. A rotated
match still needs its own checked geometric transport; this census supplies none.
"""
import argparse
from collections import Counter
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import resource

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('analysis', HERE/'analyze-charge-cancellation.py')
analysis=importlib.util.module_from_spec(spec)
spec.loader.exec_module(analysis)

def key(value):
    return hashlib.sha256(repr(value).encode()).digest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('--max-mib',type=int,default=80)
    args=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(20,20))
    counts={name:Counter() for name in ('source','quiz','match','exact','rotated','rotated_root','model')}
    bounds=nodes=matches=0
    with gzip.open(args.archive,'rt') as stream:
        reader=analysis.ArchiveReader(stream,args.max_mib*1024**2)
        reader.expect('UM4CT-SCOPED-PRESENTATION-1');reader.expect('1')
        for _ in range(3):reader.expect('p');reader.value(False)
        reader.expect('p');reader.expect('l');caps=int(reader.token())
        for _ in range(caps):
            cap=reader.value()
            for data,exclusions in cap[1][1]:
                hub,part,sites,positive,negative,search=analysis.gb.qm.fields(data)
                root=tuple(analysis.lb.box(part))
                forbidden=[]
                for match in exclusions:
                    quiz,n,box,locations=analysis.gb.qm.fields(match)
                    source=analysis.gb.qm.fields(quiz)[0]
                    counts['source'][key(source)]+=1
                    counts['quiz'][key(quiz)]+=1
                    counts['match'][key(match)]+=1
                    forbidden.append(tuple(box))
                forbidden=tuple(sorted(set(forbidden)))
                sites=tuple(sorted(sites)) # retains multiplicity
                counts['model'][key((hub,sites))]+=1
                counts['exact'][key((hub,sites,root,forbidden,positive-negative))]+=1
                # Normalize the first site to zero: rotate all degree cells
                # and site positions together, never just the search program.
                shift=sites[0] if sites else 0
                def rotate(box):
                    box=tuple(box)+((0,0),)*(5*hub-len(box))
                    return box[5*shift:]+box[:5*shift]
                normalized_sites=tuple(sorted((s-shift)%hub for s in sites))
                rotated=(hub,normalized_sites,rotate(root),positive-negative)
                counts['rotated_root'][key(rotated)]+=1
                counts['rotated'][key((rotated,tuple(sorted(rotate(b) for b in forbidden))))]+=1
                bounds+=1;nodes+=len(search);matches+=len(exclusions)
    report=dict(scope='Untrusted census, not a certificate or cost lower bound',
                hubcaps=caps,bounds=bounds,search_nodes=nodes,matches=matches,
                counts={name:dict(occurrences=sum(c.values()),distinct=len(c),
                                 multiplicity_histogram=dict(sorted(Counter(c.values()).items())))
                        for name,c in counts.items()})
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
