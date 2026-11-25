#!/usr/bin/env python3
"""Audit a RUP LRAT and extract a sufficient input-clause dependency core.

This is dependency analysis, not minimum-unsat-core extraction. Generalized
boundary blocks do not encode individual flips or shortest switch sequences.
"""
import argparse
from collections import Counter
import csv
import hashlib
import importlib.util
import json
from pathlib import Path
import time


def module(name):
    spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+'.py'))
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m


checker=module('symbolic-check')
blocks=module('boundary-blocks')


def rup_reasons(clause,hints,db):
    """Validate every reference, and backward-slice the actual UP conflict.

    Reasons point only to earlier assignments. Assumed negations of the new
    clause are leaves, not input-clause dependencies. Satisfied hints, trailing
    hints and propagations unrelated to the final conflict need not be kept.
    """
    values={};reasons={};conflict=None
    for lit in clause:
        v=abs(lit);value=lit<0
        if v in values and values[v]!=value:conflict=(None,[])
        values[v]=value;reasons[v]=None
    for hint in hints:
        assert hint>0 and hint in db,'unsupported RAT or inactive/forward reference'
        if conflict is not None:continue
        body=db[hint]
        if any(values.get(abs(lit))==(lit>0) for lit in body if abs(lit) in values):continue
        missing={lit for lit in body if abs(lit) not in values}
        antecedents={abs(lit) for lit in body if abs(lit) in values}
        assert len(missing)<=1,'non-unit hint'
        if not missing:conflict=(hint,antecedents)
        else:
            lit=missing.pop();v=abs(lit)
            values[v]=lit>0;reasons[v]=(hint,antecedents)
    assert conflict is not None,'not RUP'
    used=set();seen=set();stack=[conflict]
    while stack:
        hint,variables=stack.pop()
        if hint is not None:used.add(hint)
        for v in variables:
            if v in seen:continue
            seen.add(v)
            if reasons[v] is not None:stack.append(reasons[v])
    # Preserve the original order, which was validated above.
    return [h for h in hints if h in used]


def dependencies(initial,path):
    db={i+1:c for i,c in enumerate(initial)};rows={};order=[];last=len(initial)
    goal=next((i for i,c in db.items() if not c),None)
    for line in Path(path).read_text().splitlines():
        words=line.split()
        if not words or words[0]=='c':continue
        if words[1]=='d':
            assert words[-1]=='0'
            for ident in map(int,words[2:-1]):db.pop(ident,None)
            continue
        data=list(map(int,words));ident=data[0]
        assert ident>last and data[-1]==0
        zero=data.index(0,1);clause=data[1:zero];hints=data[zero+1:-1]
        assert all(h>0 for h in hints),'RAT is unsupported'
        used=rup_reasons(clause,hints,db)
        rows[ident]={'clause':clause,'hints':hints,'used':used};order.append(ident)
        db[ident]=clause;last=ident
        if not clause and goal is None:goal=ident
    assert goal is not None,'no empty-clause target'
    def closure(field):
        needed=set();todo=[goal]
        while todo:
            ident=todo.pop()
            if ident in needed:continue
            needed.add(ident)
            if ident in rows:todo.extend(rows[ident][field])
        return needed
    return rows,order,closure('hints'),closure('used'),goal


def cycle_count(width,cube):
    """Count proper four-colorings of a cycle extending the fixed positions."""
    assert width>=3
    fixed=dict(cube);assert len(fixed)==len(cube)
    total=0
    for first in range(4):
        if fixed.get(0,first)!=first:continue
        dp=[int(c==first) for c in range(4)]
        for i in range(1,width):
            size=sum(dp)
            dp=[size-dp[c] if fixed.get(i,c)==c else 0 for c in range(4)]
        total+=sum(dp[c] for c in range(4) if c!=first)
    return total


def write_core(nvars,initial,rows,order,needed,prefix):
    inputs=sorted(i for i in needed if i<=len(initial));mapping={old:i+1 for i,old in enumerate(inputs)}
    cnf=Path(str(prefix)+'.coverage.cnf');lrat=Path(str(prefix)+'.lrat')
    with cnf.open('w') as out:
        out.write(f'p cnf {nvars} {len(inputs)}\n')
        for i in inputs:out.write(' '.join(map(str,initial[i]))+' 0\n')
    next_id=len(inputs)
    with lrat.open('w') as out:
        for old in order:
            if old not in needed:continue
            next_id+=1;mapping[old]=next_id;row=rows[old]
            out.write(' '.join(map(str,[next_id,*row['clause'],0,
                        *(mapping[h] for h in row['used']),0]))+'\n')
    return cnf,lrat


def analyze(cnf,lrat,metadata,output):
    start=time.perf_counter();output=Path(output);output.mkdir(parents=True,exist_ok=True)
    nvars,initial=checker.read_cnf(cnf)
    rows,order,raw,needed,goal=dependencies(initial,lrat)
    core_cnf,core_lrat=write_core(nvars,{i+1:c for i,c in enumerate(initial)},rows,order,needed,output/'core')
    checked=checker.check_lrat(core_cnf,core_lrat)
    report={'scope':'Sufficient dependency core of this LRAT, not a minimum unsatisfiable core or a Kempe flip certificate',
            'goal_clause':goal,'initial_clauses':len(initial),'learned_clauses':len(rows),
            'raw_ancestor_inputs':sum(i<=len(initial) for i in raw),
            'raw_ancestor_additions':sum(i>len(initial) for i in raw),
            'needed_inputs':sum(i<=len(initial) for i in needed),
            'needed_additions':sum(i>len(initial) for i in needed),
            'all_hint_occurrences':sum(len(r['hints']) for r in rows.values()),
            'core_hint_occurrences':sum(len(rows[i]['used']) for i in needed if i in rows),
            'cnf_sha256':hashlib.sha256(Path(cnf).read_bytes()).hexdigest(),
            'lrat_sha256':hashlib.sha256(Path(lrat).read_bytes()).hexdigest(),
            'core_lrat_check':checked}
    if metadata is not None:
        ring=metadata['ring'];base=metadata['base_clauses'];width=len(ring);positions={v:i for i,v in enumerate(ring)}
        assert metadata['color_encoding']=='onehot' and metadata['block_mode']=='minimized'
        # Verify the ring-cycle assumption used by cycle_count.
        edges={tuple(sorted(e)) for e in metadata['edges']}
        assert all(tuple(sorted((ring[i],ring[(i+1)%width]))) in edges for i in range(width))
        direct=blocks.palette_closure(map(tuple,metadata['initial_boundary']))
        assert all(all(w[i]!=w[(i+1)%width] for i in range(width)) for w in direct)
        index=blocks.index_words(direct,width);universe=(1<<len(direct))-1
        stats={key:{'count':0,'literals':0,'widths':Counter(),'types':Counter(),'colors':Counter()}
               for key in ('all','raw_ancestors','needed')}
        pattern_keys=set();summed_direct=summed_kempe=0
        with (output/'blocks.csv').open('w') as stream:
            writer=csv.writer(stream)
            writer.writerow(['clause_id','raw_ancestor','needed','type','width','distinct_colors',
                             'direct_completions','kempe_completions','vertex_colors'])
            for ident in range(base+1,len(initial)+1):
                clause=initial[ident-1];assert all(l<0 for l in clause)
                vc=[((-l-1)//4,(-l-1)%4) for l in clause]
                cube=[(positions[v],c) for v,c in vc]
                total=cycle_count(width,cube);n_direct=blocks.matching(index,universe,cube).bit_count()
                assert 0<=n_direct<=total and total>0
                # The producer already audited disjointness from the FULL
                # survivor set. Every remaining proper completion is therefore
                # Kempe-eliminated, not merely absent from the contracted set.
                n_kempe=total-n_direct
                kind='direct-only' if not n_kempe else 'Kempe-only' if not n_direct else 'mixed'
                colors=len({c for _,c in cube})
                for name,include in (('all',True),('raw_ancestors',ident in raw),('needed',ident in needed)):
                    if include:
                        s=stats[name];s['count']+=1;s['literals']+=len(cube)
                        s['widths'][len(cube)]+=1;s['types'][kind]+=1;s['colors'][colors]+=1
                if ident in needed:
                    renaming={};pattern_keys.add(tuple((v,renaming.setdefault(c,len(renaming))) for v,c in vc))
                    summed_direct+=n_direct;summed_kempe+=n_kempe
                writer.writerow([ident,int(ident in raw),int(ident in needed),kind,len(cube),colors,
                                 n_direct,n_kempe,' '.join(f'v{v}={c}' for v,c in vc)])
        report.update(blocks=stats,needed_base_clauses=sum(i<=base for i in needed),
                      needed_palette_patterns=len(pattern_keys),
                      needed_summed_completions={'direct':summed_direct,'Kempe':summed_kempe,
                                                'note':'Counts overlap between blocks; not a flip count.'},
                      type_meaning='All proper boundary completions of a cube: direct-only extend to the original interior; Kempe-only are all pruning-eliminated; mixed contains both. Classification relies on the producer audit excluding every full-survivor palette image; LRAT itself does not prove this. Flip count and minimal chain length are not encoded in LRAT.')
    report['seconds']=time.perf_counter()-start
    (output/'analysis.json').write_text(json.dumps(report,indent=2)+'\n')
    return report


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('cnf',type=Path);p.add_argument('lrat',type=Path)
    p.add_argument('--metadata',type=Path);p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();metadata=json.loads(a.metadata.read_text()) if a.metadata else None
    print(json.dumps(analyze(a.cnf,a.lrat,metadata,a.output),indent=2))
