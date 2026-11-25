#!/usr/bin/env python3
"""Untrusted contraction-program translation of cfctr (cfcontract.v).
(c) 2006–2018 Microsoft Corporation and Inria, CeCILL-B; see ../data/NOTICE.md. Does not check contract
sparseness/triads: those remain separate mathematical/certificate obligations.
"""
import argparse
from pathlib import Path
import re

def contraction(program,indices):
    ring=2+program.count('Y')
    count=3*program.count('H')+program.count('Y')-1
    assert len(set(indices))==len(indices) and all(0<=x<count for x in indices)
    def nsp(control,a,b):return (a or b) if control else (a and b)
    def go(cp,mr,mc):
        assert cp
        head,*tail=cp
        if head not in ('H','Y'):
            i=int(head);cut=max(0,len(mr)-i);rot=mr[cut:]+mr[:cut]
            return [str(sum(not b for b in rot[:i]))]+go(tail,rot,mc)
        if cp==['Y']:
            assert len(mr)==3 and not mc
            b1,b2,b3=mr;assert not nsp(b1,b2,b3)
            return [] if any(mr) else ['Y']
        b1,b2,*rest=mr
        if head=='Y':
            b3,*mc=mc;assert not nsp(b1,b2,b3)
            result=go(tail,[b3]+rest,mc)
            return result if b1 or b2 else [('U' if b3 else 'Y')]+result
        b3,b4,b5,*mc=mc
        assert not nsp(b3,b1,b4) and not nsp(b3,b2,b5)
        assert not (b1 and b2 and all(rest))
        result=go(tail,[b4,b5]+rest,mc)
        if b3:return result
        if b1:op='A' if b2 else None if b5 else 'K'
        elif b2:op=None if b4 else 'K'
        elif b4:op='U' if b5 else 'Y'
        elif b5:op='Y'
        else:op='H'
        return ([op] if op else [])+result
    return go(program,[False]*ring,[i in indices for i in range(count)])
def read_catalog(path):
    data=re.findall(r'Definition (cf\d+) := Config\*?\s+([\d\s]+)(H[^.]+)\.',path.read_text())
    assert len(data)==633
    return [(n,p.split(),list(map(int,ix.split()))) for n,ix,p in data]
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('catalog',type=Path);args=parser.parse_args()
    for name,program,indices in read_catalog(args.catalog):print(name,*program,'|',*contraction(program,indices))
