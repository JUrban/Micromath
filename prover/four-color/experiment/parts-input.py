#!/usr/bin/env python3
"""Untrusted proposals for exact finite degree-box certificates (no proof facts).

Ranges are (lower, upper-exclusive); upper=0 is infinity, NOT a large number.
A sector has five cells: spoke, hat, fan1, fan2, fan3. Missing fans use (0,0).
"""
from itertools import product

ANY=(0,0)
REFERENCE_RANGES=[(a,0 if b==9 else b+1) for a in range(5,10) for b in range(a,10)]
def interval(lo,hi):
    """Reference closed bounds; printed 9 means infinity even for [9,9]."""
    if not 5<=lo<=hi<=9:raise ValueError('reference interval')
    return lo,0 if hi==9 else hi+1

def sector(spoke,hat=(5,0),fans=()):
    if len(fans)>3:raise ValueError('at most three fan constraints')
    if fans and spoke!=(len(fans)+5,len(fans)+6):
        raise ValueError('explicit fans fix spoke arity to 5 + fan count')
    return [spoke,hat,*fans,*([ANY]*(3-len(fans)))]

def meet(a,b):
    upper=b[1] if a[1]==0 else a[1] if b[1]==0 else min(a[1],b[1])
    return max(a[0],b[0]),upper

def empty(a):return a[1]!=0 and a[1]<=a[0]
def subset(a,b):
    return empty(a) or (a[0]>=b[0] and (b[1]==0 or (a[1]!=0 and a[1]<=b[1])))
def disjoint(a,b):return empty(meet(a,b))
def tup(*xs):
    v=0
    for x in reversed(xs):v=(x,v)
    return v

def case(kind,p,q=(),r=(),index=0,cut=0):return tup(kind,list(p),list(q),list(r),index,cut)
def intersection(p,q):
    return [meet(p[i] if i<len(p) else ANY,q[i] if i<len(q) else ANY) for i in range(max(len(p),len(q)))]
def split(p,index,cut):
    q=list(p);r=list(p)
    q[index]=meet(p[index],(0,cut+1));r[index]=meet(p[index],(cut+1,0))
    return case(3,p,q,r,index,cut)
def rotate(p,cut):return case(4,p,p[cut:]+p[:cut],cut=cut)
def encode(v):
    if getattr(v,'_canonical_tables',False):return 's '+encode(tuple(v))
    if isinstance(v,int):
        if not 0<=v<=65536:raise ValueError('input numeral out of bounds')
        return f'n {v}'
    if isinstance(v,list):return f'l {len(v)} '+' '.join(map(encode,v))
    if isinstance(v,tuple) and len(v)==2:return 'p '+encode(v[0])+' '+encode(v[1])
    raise ValueError(f'bad constructor data: {v!r}')
def write(path,cases):
    path.write_text(f'UM4CT-PARTS-1 {len(cases)}\n'+'\n'.join(map(encode,cases))+'\n')

def reference_cases():
    """Every reference interval pair; plus empty/padded and multi-sector cases.

    This exercises the algebra used by Pcase/Similar. It is NOT a traversal
    of present7's proof tree or a certificate for the discharge rule catalog.
    """
    cases=[]
    for a,b in product(REFERENCE_RANGES,repeat=2):
        cases.append(case(2,[a],[b],[meet(a,b)]))
        if subset(a,b):cases.append(case(0,[a],[b]))
        if disjoint(a,b):cases.append(case(1,[a],[b]))
    for a in REFERENCE_RANGES:
        for k in range(4,11):cases.append(split([a],0,k))
    p=sector(interval(6,6),interval(5,7),[interval(5,6)])
    p+=sector(interval(7,7),interval(5,9),[interval(6,8),interval(5,9)])
    p+=sector(interval(8,8),interval(6,9),[interval(5,5),interval(5,8),interval(7,9)])
    p+=sector(interval(9,9))
    for k in range(0,len(p)+1,5):cases.append(rotate(p,k))
    for i in range(len(p)):
        for k in (5,6,8):cases.append(split(p,i,k))
    q=sector(interval(5,9));cases.append(case(0,p,q))
    cases.append(case(2,p,q,intersection(p,q)))
    cases.extend([case(0,[],[]),case(2,[],p,p),rotate([],0),split([(9,6)],0,7)])
    return cases


def parse_range(text):
    import re
    if text=='*':return interval(5,9)
    if re.fullmatch('[5-8]',text):return interval(int(text),int(text))
    if re.fullmatch(r'[6-9]\+',text):return interval(int(text[0]),9)
    if re.fullmatch('[6-8]-',text):return interval(5,int(text[0]))
    if text in ('6?7','6?8','7?8'):return interval(int(text[0]),int(text[2]))
    raise ValueError('unsupported range syntax: '+text)

def parse_part(text):
    import re
    text=text.strip()
    if not text.startswith('$') or not text.endswith('$'):raise ValueError('part delimiters')
    result=[]
    for cell in text[1:-1].split('$'):
        m=re.fullmatch(r'\s*(?:\[([^]]+)\])?\s*(\S+)\s*',cell)
        if not m:raise ValueError('unsupported sector syntax: '+cell)
        entries=[parse_range(x) for x in m[1].split()] if m[1] else []
        result.extend(sector(parse_range(m[2]),entries[0] if entries else (5,0),entries[1:]))
    return result

def discharge_parts(path):
    """Parse literal rule definitions only; this does not certify multiplicity,
    symmetrization or the final the_drules list (these belong to U3)."""
    import re
    text=re.sub(r'\(\*.*?\*\)','',path.read_text(),flags=re.S)
    entries=re.findall(r"Definition\s+(drule[0-9]+'?)\s*:=\s*Part\s+(.*?)\.",text,re.S)
    if len(entries)!=len(re.findall(r"Definition\s+drule[0-9]+'?\s*:=",text)):
        raise ValueError('unsupported discharge rule definition')
    if not entries or len({name for name,_ in entries})!=len(entries):raise ValueError('no rules / duplicate names')
    return [(name,parse_part(body)) for name,body in entries]

def discharge_cases(path):
    result=[]
    for _,p in discharge_parts(path):
        free=sector((5,0))*(len(p)//5)
        result.extend([case(0,p,free),case(2,p,free,intersection(p,free)),split(p,0,6),rotate(p,5)])
    return result
