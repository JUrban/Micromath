#!/usr/bin/env python3
"""Compose conflict minimization with coverage LRAT on the ORIGINAL cut CNF.
Shortened clauses are derived RUP lemmas, never extra CNF assumptions.
"""
import importlib.util
from pathlib import Path
s=importlib.util.spec_from_file_location('symbolic_check',Path(__file__).with_name('symbolic-check.py'))
check=importlib.util.module_from_spec(s);s.loader.exec_module(check)

def groups(witness):
    rows=Path(witness).read_text().splitlines();h=rows[0].split();assert h[:2]==['FC-SYMBOLIC','2']
    r=int(h[3]);fixed=int(h[5]);source=list(map(int,h[6]));trace=[source[r-1-i]^source[(r-2-i)%r] for i in range(r)]
    active=[i for i,t in enumerate(trace) if t!=fixed]
    chords=[(a,b) for i,a in enumerate(active) for j,b in enumerate(active) if i<j and (j-i)%2]
    out=[];at=1
    while at<len(rows):
        row=rows[at].split();at+=1;assert row[0]=='cover';mask=int(row[1])
        cut=[i+1 for i,(a,b) in enumerate(chords) if (mask>>a&1)!=(mask>>b&1)]
        blocks=[]
        while rows[at]!='end':
            w=rows[at].split();at+=1;assert w[0]=='block' and w[-1]=='0';blocks.append(list(map(int,w[1:-1])))
        at+=1;out.append((cut,blocks))
    return out

def rup_hints(clauses,goal):
    # clauses is [(actual proof ID, literals)]. Extract only causal unit hints.
    values={abs(l):l<0 for l in goal};reason={};trail=[]
    while True:
        changed=False
        for ident,c in clauses:
            if any(values[abs(l)]==(l>0) for l in c if abs(l) in values):continue
            unset=set(l for l in c if abs(l) not in values)
            if len(unset)>1:continue
            if not unset:
                needed={ident};pending=list(c)
                while pending:
                    lit=pending.pop();v=abs(lit)
                    if v in reason:
                        j,body=reason[v]
                        if j not in needed:
                            needed.add(j);pending.extend(l for l in body if abs(l)!=v)
                return [j for j in trail if j in needed]+[ident]
            lit=unset.pop();v=abs(lit);values[v]=lit>0;reason[v]=(ident,c);trail.append(ident);changed=True
        if not changed:return None

def compose(prefix,output):
    prefix=str(prefix);output=str(output)
    nv,structural=check.read_cnf(prefix+'.matching.cnf');items=groups(prefix+'.witness')
    original=structural+[cut for cut,_ in items]
    _,short=check.read_cnf(prefix+'.coverage.cnf')
    assert short==structural+[c for _,blocks in items for c in blocks]
    nbase=len(structural);noriginal=len(original);nshort=len(short)
    Path(output+'.cnf').write_text(f'p cnf {nv} {noriginal}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in original))
    lines=[];renaming={i:i for i in range(1,nbase+1)};proof_id=noriginal;input_id=nbase;hints_count=0
    for j,(cut,blocks) in enumerate(items,1):
        available=list(enumerate(structural,1))+[(nbase+j,cut)]
        for c in blocks:
            hints=rup_hints(available,c)
            if hints is None:raise ValueError('minimized clause needs non-RUP derivation')
            proof_id+=1;input_id+=1;renaming[input_id]=proof_id;hints_count+=len(hints)
            lines.append(f'{proof_id} '+ ' '.join(map(str,c))+' 0 '+' '.join(map(str,hints))+' 0\n')
    initial_derivations=len(lines);offset=proof_id-nshort
    def mapped(i):return renaming[i] if i<=nshort else i+offset
    for line in Path(prefix+'.lrat').read_text().splitlines():
        w=line.split()
        if w[1]=='d':
            lines.append(f'{mapped(int(w[0]))} d '+' '.join(str(mapped(int(i))) for i in w[2:-1])+' 0\n')
        else:
            a=list(map(int,w));end=a.index(0,1);assert all(h>0 for h in a[end+1:-1])
            lines.append(f'{mapped(a[0])} '+' '.join(map(str,a[1:end]))+' 0 '+' '.join(str(mapped(h)) for h in a[end+1:-1])+' 0\n')
    Path(output+'.lrat').write_text(''.join(lines))
    checked=check.check_lrat(output+'.cnf',output+'.lrat')
    return {'minimization_rup_additions':initial_derivations,'minimization_unit_hints':hints_count,**checked}
