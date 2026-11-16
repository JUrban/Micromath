#!/usr/bin/env python3
"""Compare balanced/right-associated proof inputs against the same balanced challenge.

Requires built Micromath tools; no Vampire or Isinglass installation is needed.
Reports preparation, input alignment, subsequent replay, independent checking,
wall time and RSS separately. Results are written under --output.
"""
import argparse
from pathlib import Path
import importlib.util,json,os,re,shutil
ROOT = Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('audit',ROOT/'tptp/audit-pipeline.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
spec=importlib.util.spec_from_file_location('forms',ROOT/'tptp/test-proof-forms.py');f=importlib.util.module_from_spec(spec);spec.loader.exec_module(f)
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output',type=Path,default=Path('build/tptp/association'))
parser.add_argument('--widths',type=int,nargs='+',default=[8,32,128,512])
parser.add_argument('--position',choices=['first','middle','last'],default='first')
args=parser.parse_args()
if any(n<2 for n in args.widths):parser.error('widths must be at least two')
os.chdir(Path(__file__).resolve().parent.parent)
out=args.output.resolve();out.mkdir(parents=True,exist_ok=True)
exe=(out/'prove-ir').resolve();shutil.copyfile('tptp/prove-ir',exe);exe.chmod(0o755)
f.run('./build-axioms','--fragment','quantifiers',out/'axioms.umd')
results=[]
def tree(leaves,balanced):
 if len(leaves)==1:return leaves[0]
 k=len(leaves)//2 if balanced else 1
 return tree(leaves[:k],balanced),tree(leaves[k:],balanced)
def render(t):return t if isinstance(t,str) else "'&'(%s,%s)"%(render(t[0]),render(t[1]))
def contains(t,leaf):
 return t==leaf if isinstance(t,str) else contains(t[0],leaf) or contains(t[1],leaf)
def derive(t,h,counter,leaf):
 if isinstance(t,str):return f.app('no',[f.app(h,terms=['a'])])
 l,r=t;h1=f'h({counter})';h2=f'h({counter+1})'
 first=contains(l,leaf)
 return f.app("'$and'",[h,f.lam(h1,render(l),f.lam(h2,render(r),derive(l if first else r,h1 if first else h2,counter+2,leaf)))])
for n in args.widths:
 d=out/str(n);d.mkdir(exist_ok=True)
 selected={'first':0,'middle':n//2,'last':n-1}[args.position]
 source=' & '.join(f'(![X]:p{i}(X))' for i in range(n))
 (d/'input.p').write_text('fof(source,axiom,('+source+f')).\nfof(no,axiom,~p{selected}(a)).\n')
 r=m.run(['./tptp/build-challenge',out/'axioms.umd',d/'input.p',d/'challenge.umd'],d/'import',300,os.environ.copy(),16384)
 if r['exit']:print(n,'import',r,flush=True);continue
 leaves=[f.all_("p%d('$BOUND'(0))"%i) for i in range(n)]
 for mode in ['balanced','right']:
  t=tree(leaves,mode=='balanced');ir='micromath_ir(1).\nsignature(a,[],[],\'$i\').\n'
  ir+=''.join(f"signature(p{i},[],['$i'],'$o').\n" for i in range(n))
  ir+=f'ir_step(source,formula({render(t)}),input(axiom,source)).\nir_step(no,formula(~(p{selected}(a))),input(axiom,no)).\n'
  ir+=f'ir_step(done,clause([],[]),proof({derive(t,f.app("source"),0,leaves[selected])})).\nend(done).\n'
  (d/(mode+'.mir')).write_text(ir)
  r=m.run([exe,d/'challenge.umd',d/(mode+'.mir'),d/(mode+'.ump'),'--costs'],d/mode,300,os.environ.copy(),16384)
  row=dict(n=n,mode=mode,position=args.position,replay=r)
  if r['exit']==0:
   row['check']=m.run(['./check-solution',d/'challenge.umd',d/(mode+'.ump')],d/(mode+'-check'),60,os.environ.copy(),16384)
   row['phase_steps']={k:int(v) for k,v in re.findall(r'  (source|no|done): (\d+) kernel steps',(d/(mode+'.err')).read_text())}
   row['costs']={k:int(v) for k,v in re.findall(r'(Preparation|Replay|Certificate): (\d+)',(d/(mode+'.err')).read_text())}
  results.append(row);(out/'report.json').write_text(json.dumps(results,indent=2)+'\n');print(n,mode,r['exit'],r['seconds'],row.get('costs'),flush=True)
