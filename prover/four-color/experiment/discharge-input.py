#!/usr/bin/env python3
"""Untrusted translation of reference discharging computations, preserving order.
Sector=(constructor tag, [spoke,hat,fan1,fan2,fan3]); inactive fans are Pr59.
"""
import importlib.util
from pathlib import Path
import re
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('parts_input',HERE/'parts-input.py')
p=importlib.util.module_from_spec(spec);spec.loader.exec_module(p)
FREE=(5,0)
def sector(tag=0,s=FREE,h=FREE,*fans):
    if tag:s=(tag+5,tag+6)
    return (tag,[s,h,*fans,*([FREE]*(3-len(fans)))])
def load(path):
    text=re.sub(r'\(\*.*?\*\)','',path.read_text(),flags=re.S)
    entries=re.findall(r"Definition\s+(drule[0-9]+'?)\s*:=\s*Part\s+(.*?)\.",text,re.S)
    if len(entries)!=len(re.findall(r"Definition\s+drule[0-9]+'?\s*:=",text)):raise ValueError('unknown rule syntax')
    rules={}
    for name,body in entries:
        if name in rules:raise ValueError('duplicate rule definition')
        # Reuse strict fan validation from the interval importer.
        p.parse_part(body);part=[]
        for cell in body.strip()[1:-1].split('$'):
            m=re.fullmatch(r'\s*(?:\[([^]]+)\])?\s*(\S+)\s*',cell)
            hs=[p.parse_range(x) for x in m[1].split()] if m[1] else []
            part.append(sector(max(0,len(hs)-1),p.parse_range(m[2]),hs[0] if hs else FREE,*hs[1:]))
        rules[name]=part
    m=re.search(r'Definition base_drules\s*:.*?@seqn part\s+(\d+)\s+(.*?)\.',text,re.S)
    if not m:raise ValueError('missing base_drules')
    names=m[2].split()
    if len(names)!=int(m[1]) or any(n not in rules for n in names):raise ValueError('base_drules members/count')
    return rules,names

def mirror(part):
    result=[]
    for i,(t,fields) in enumerate(part):
        s,h,*fans=fields;h=part[(i+1)%len(part)][1][1]
        result.append(sector(t,s,h,*reversed(fans[:t])))
    return result[::-1]
def rotate(part,k):return part[k:]+part[:k]
def reflect(part):
    for _ in range(5):part=rotate(part,max(0,len(part)-1))
    return part

def cmp_range(a,b):return 0 if p.disjoint(a,b) else 2 if p.subset(a,b) else 1
def compare(a,b):
    result=2
    for i,(tb,fb) in enumerate(b):
        if i>=len(a):return min(result,1)
        ta,fa=a[i]
        if ta and tb and ta!=tb:return 0
        c=min(cmp_range(fa[0],fb[0]),cmp_range(fa[1],fb[1]))
        if ta==0 and tb:c=min(c,1)
        elif ta==tb:
            for j in range(tb):c=min(c,cmp_range(fa[j+2],fb[j+2]))
        result=min(result,c)
    return result

def converse(part):
    # Direct constructor-by-constructor transcription of part.v:641-708.
    def get(i):return part[i] if i<len(part) else sector()
    t0,a=get(0);t1,b=get(1);t2,c=get(2);t3,d=get(3);t4,e=get(4)
    # conv_part4: returns h45 and a possibly failing prefix constructor.
    h45=FREE;q4=None
    if len(part)>=2 and t0==0:
        if t1==0:
            if b[1]==FREE:q4=sector(0,b[0],a[0])
            elif b[0]==(5,6):h45=b[1];q4=sector(0,(5,6),a[0])
            elif b[0]==(6,7):q4=sector(1,FREE,a[0],b[1])
            elif b[0]==(7,8):q4=sector(2,FREE,a[0],b[1],FREE)
        elif t1==1:h45=b[2];q4=sector(1,FREE,a[0],b[1])
        elif t1==2:h45=b[3];q4=sector(2,FREE,a[0],b[1],b[2])
    # conv_part5
    u=FREE;q=[]
    if len(part)>=3:
        if t2==0:u=c[0];q=[sector(0,c[1],h45)]
        elif t2==2:u=(7,8);q=[sector(0,c[1],h45),sector(0,c[2]),sector(0,c[3])]
    q=[] if q4 is None else [q4]+q
    # conv_part12's h23 (needed by conv_part3) and prefix.
    h23=FREE;q12=None
    if len(part)>=5 and t4==0:
        if t3==0:
            if e[1]==FREE:q12=[sector(0,d[1]),sector(0,d[0])]
            elif d[0]==(5,6):q12=[sector(0,d[1]),sector(0,(5,6),e[1])]
            elif d[0]==(6,7):q12=[sector(0,d[1]),sector(1,FREE,FREE,e[1])]
            elif d[0]==(7,8):q12=[sector(0,d[1]),sector(2,FREE,FREE,FREE,e[1])]
        elif t3==1:q12=[sector(0,d[1]),sector(1,FREE,d[2],e[1])]
        elif t3==2:q12=[sector(0,d[1]),sector(2,FREE,d[2],d[3],e[1])]
        if q12 is not None:h23=e[0]
    # conv_part3: only plain remaining sectors are consumed.
    tail=part[5:]
    if not tail:q=[sector(0,(5,6),h23)]+q
    elif len(tail)==1 and tail[0][0]==0:q=[sector(0,(6,7),h23)]+q
    elif len(tail)==2 and all(t==0 for t,_ in tail):
        f1,f2=(fields[0] for _,fields in tail)
        q=[sector(0,(7,8),h23) if f1==f2==FREE else sector(2,FREE,h23,f1,f2)]+q
    elif len(tail)==3 and all(t==0 for t,_ in tail):q=[sector(3,FREE,h23,*(fields[0] for _,fields in tail))]+q
    else:q=[]
    return (u,[] if q12 is None else q12+q)

def symmetrize(rules):
    out=[]
    for part in rules:
        mirrored=reflect(mirror(part))
        if compare(part,mirrored)!=2:out.append(mirrored)
        out.append(part)
    return out

def source(rules,n):return [r for r in rules if len(r)==n]
def target(rules,n):return [c for u,c in map(converse,rules) if n>=u[0] and (not u[1] or n<u[1])]
def classify(part,rules):
    forced=0;remaining=[]
    for r in rules:
        c=compare(part,r)
        if c==2:forced+=1
        elif c==1:remaining.insert(0,r)
    return forced,remaining

def case(kind,part=(),rules=(),expected=(),hub=0):return p.tup(kind,list(part),list(rules),expected,hub)
def cases(path):
    definitions,names=load(path);base=[definitions[n] for n in names];full=symmetrize(base)
    out=[case(6,rules=base,expected=base),case(2,expected=full)]
    for part in definitions.values():out.extend([case(0,part,expected=mirror(part)),case(1,part,expected=converse(part))])
    for n in range(5,13):out.extend([case(3,expected=source(full,n),hub=n),case(4,expected=target(full,n),hub=n)])
    for n in range(5,9):
        local=[sector() for _ in range(n)]
        for rs in (source(full,n),target(full,n)):
            out.append(case(5,local,rs,classify(local,rs)))
            for r in rs[:3]:out.append(case(5,r,rs,classify(r,rs)))
    return out

def write(path,cases):path.write_text('UM4CT-DISCHARGE-1 '+str(len(cases))+'\n'+'\n'.join(p.encode(c) for c in cases)+'\n')


def load_catalog(path):
    """Offline fixture reader for the checked-in literal C table; untrusted.
    Return the same (definitions, member names) interface as load(discharge.v).
    This does not regenerate or edit the authoritative definition source."""
    text=path.read_text();rules={}
    for line in text.splitlines():
        m=re.search(r"/\* (drule\d+'?) \*/",line)
        if not m:continue
        rows=[]
        for values in re.findall(r'\{([\d,]+)\}',line):
            tag,*codes=map(int,values.split(','))
            rows.append((tag,[(v//10,0 if v%10==9 else v%10+1) for v in codes]))
        rules[m[1]]=rows
    members=list(map(int,re.search(r'members\[\]=\{([\d,]+)\}',text)[1].split(',')))
    return rules,[list(rules)[i] for i in members]
