"""Definitions-only rational challenges and finite checks of the new formulas.

The evaluator interprets the established integer library with Python arithmetic
and ranges witnesses over a finite test domain. It checks implementations and
binder scopes, not proofs or a model of the entire axiom system.
"""
from functools import cache
from fractions import Fraction
from pathlib import Path
import struct
import subprocess
import tempfile

BUILDER='./definitions/build-rational-challenge'
def run(*args,data=None,ok=True):
    p=subprocess.run(list(map(str,args)),input=data,capture_output=True)
    assert (p.returncode==0)==ok,(args,p.stdout,p.stderr)
    return p

class Snapshot:
    def __init__(self,path):
        data=path.read_bytes();assert data[:8]==b'MiMATH\0\4'
        self.last,count=struct.unpack_from('<QQ',data,8)
        self.bodies=[struct.unpack_from('<4Q',data,24+32*i) for i in range(count)]
        self.defs={}
        for s,f,x,y in self.bodies:
            if s>max(f,x,y) and s not in self.defs: self.defs[s]=(f,x,y)
        offset=24+32*count
        roles=struct.unpack_from('<3Q',data,offset);offset+=32
        self.names={name:s for name,s in zip(('true','false','challenge'),roles) if s}
        def table():
            nonlocal offset
            count,=struct.unpack_from('<Q',data,offset);offset+=8
            result={}
            for _ in range(count):
                value,size=struct.unpack_from('<QQ',data,offset);offset+=16
                result[data[offset:offset+size].decode()]=value;offset+=size
            return result
        self.names.update(table());table();table()
        count,=struct.unpack_from('<Q',data,offset);offset+=8+10*count
        self.ids=table()

F=frozenset()
T=frozenset({F})
@cache
def nat(n): return frozenset(nat(i) for i in range(n))
@cache
def integer(n): return nat(n) if n>=0 else frozenset({nat(-n)})
@cache
def natural_value(v):
    if not isinstance(v,frozenset): return None
    n=len(v)
    return n if v==nat(n) else None
@cache
def integer_value(v):
    n=natural_value(v)
    if n is not None: return n
    if isinstance(v,frozenset) and len(v)==1:
        n=natural_value(next(iter(v)))
        if n is not None and n>0: return -n
    return None

def pair(a,b): return ('pair',a,b)
def kur(a,b): return frozenset({frozenset({a}),frozenset({a,b})})
def code(n,d): return integer(n) if d==1 else kur(integer(n),nat(d))
def canonical(q): return code(q.numerator,q.denominator)
def truth(b): return T if b else F

class Evaluator:
    def __init__(self,s,check_unpair=False):
        self.s=s
        names=('false','true','p0','p1','pair','bvar0','ctxLift','ctxId','ctxComp',
               'not','and','or','implies','eq','in','upair','singleton','ite','exists','choice',
               'membershipMinimum','natural','integer','toNat','toInt','intAbs','intNeg',
               'intAdd','intSub','intMul','intMin','intMax','succ')
        self.primitives={s.names[n]:n for n in names if n in s.names}
        ints=[integer(0)]+[integer(j) for i in range(1,41) for j in (i,-i)]
        # Check the actual choice-based decoder separately on a domain of
        # logical coordinate pairs. For rational arithmetic, use its set
        # inverse directly; integer witnesses suffice for normalization.
        # Density tests add rational-pair witnesses below.
        if check_unpair:
            small=[integer(i) for i in range(-4,5)]
            self.domain=ints+[pair(a,b) for a in small for b in small]
        else:
            self.primitives[s.names['kuratowskiUnpair']]='kuratowskiUnpair'
            self.domain=ints
        self.closures=[];self.index={};self.values={};self.scoping=False
        self.pointwise={v for name,v in s.names.items() if name.startswith(('rat','kuratowski')) or name in ('toRat','positiveNatural')}
    def closure(self,node,x=None,y=None):
        key=(node,x,y)
        if node==0:return x
        if node==1:return y
        if key not in self.index:
            self.index[key]=len(self.closures);self.closures.append(key)
        return self.index[key]
    def constant(self,value): return self.closure(None,value)
    def expand(self,node,x,y):
        f,a,b=self.s.defs[node]
        return self.closure(f,self.closure(a,x,y),self.closure(b,x,y))
    def project(self,c,i,env):
        node,x,y=self.closures[c]
        while node is not None and not callable(node) and node not in self.primitives:
            c=self.expand(node,x,y);node,x,y=self.closures[c]
        if self.primitives.get(node)=='pair':return self.eval(x if i==1 else y,env)
        v=self.eval(c,env)
        return v[i] if isinstance(v,tuple) and len(v)==3 and v[0]=='pair' else F
    def eval(self,c,env):
        key=(c,env)
        if key in self.values:return self.values[key]
        node,x,y=self.closures[c]
        def a():return self.eval(x,env)
        def b():return self.eval(y,env)
        op=self.primitives.get(node)
        if node in self.pointwise and not self.scoping:
            target=self.closure(node,self.constant(a()),self.constant(b()))
            if target!=c or env!=F:
                v=self.eval(target,F);self.values[key]=v;return v
        if node is None:v=x
        elif callable(node):v=node(env)
        elif op=='false':v=F
        elif op=='true':v=T
        elif op=='bvar0':v=env[1]
        elif op=='ctxLift':v=self.eval(x,env[2])
        elif op=='ctxId':v=env
        elif op=='ctxComp':v=self.eval(x,b())
        elif op=='pair':v=pair(a(),b())
        elif op in ('p0','p1'):v=self.project(x,1 if op=='p0' else 2,env)
        elif op=='kuratowskiUnpair':
            encoded=a()
            candidates=frozenset().union(*encoded) if isinstance(encoded,frozenset) and all(isinstance(z,frozenset) for z in encoded) else F
            v=next((pair(n,d) for n in candidates for d in candidates if kur(n,d)==encoded),pair(F,F))
        elif op=='ite':v=self.project(y,1 if a()==T else 2,env)
        elif op=='not':v=truth(a()!=T)
        elif op=='and':v=truth(a()==T and b()==T)
        elif op=='or':v=truth(a()==T or b()==T)
        elif op=='implies':v=truth(a()!=T or b()==T)
        elif op=='eq':v=truth(a()==b())
        elif op=='in':v=truth(isinstance(b(),frozenset) and a() in b())
        elif op=='upair':v=frozenset({a(),b()})
        elif op=='singleton':v=frozenset({a()})
        elif op=='succ':v=a() | frozenset({a()})
        elif op in ('exists','choice','membershipMinimum'):
            def qualifies(w):
                if self.eval(x,pair(w,env))!=T:return False
                return op!='membershipMinimum' or (isinstance(w,frozenset) and all(self.eval(x,pair(z,env))!=T for z in w))
            witness=next((w for w in self.domain if qualifies(w)),None)
            v=truth(witness is not None) if op=='exists' else F if witness is None else witness
        elif op in ('natural','integer'):v=truth((natural_value if op=='natural' else integer_value)(a()) is not None)
        elif op in ('toNat','toInt'):v=a() if (natural_value if op=='toNat' else integer_value)(a()) is not None else F
        elif op in ('intAbs','intNeg'):v=integer((abs if op=='intAbs' else lambda n:-n)(integer_value(a()) or 0))
        elif op in ('intAdd','intSub','intMul','intMin','intMax'):
            n,m=integer_value(a()) or 0,integer_value(b()) or 0
            v=integer({'intAdd':lambda:n+m,'intSub':lambda:n-m,'intMul':lambda:n*m,'intMin':lambda:min(n,m),'intMax':lambda:max(n,m)}[op]())
        else:v=self.eval(self.expand(node,x,y),env)
        self.values[key]=v
        return v
    def value(self,name,a=F,b=F):
        return self.eval(self.closure(self.s.names[name],self.constant(a),self.constant(b)),F)
    def scoped(self,name,x,y,env):
        self.scoping=True
        try:return self.eval(self.closure(self.s.names[name],self.closure(x),self.closure(y)),env)
        finally:self.scoping=False

with tempfile.TemporaryDirectory(prefix='rationals-') as directory:
    root=Path(directory);base=root/'base.umd'
    run('./build-axioms','--fragment','finitary',base)
    original=Snapshot(base)
    assert b'Usage:' in run(BUILDER,'-h').stdout
    assert b'Usage:' in run(BUILDER,'--help').stdout
    names=[line.split()[0] for line in run(BUILDER,'--list').stdout.decode().splitlines()]
    previous=base;printed={}
    for name in names:
        path=root/(name+'.umd')
        # Accumulate all definitions to exercise on-demand loading from dumps.
        before=Snapshot(previous)
        run(BUILDER,name,previous,path)
        snap=Snapshot(path)
        assert snap.bodies[:len(before.bodies)]==before.bodies
        extra=snap.bodies[len(before.bodies):]
        assert len(extra)==snap.last-before.last
        for i,(out,f,x,y) in enumerate(extra,before.last+1):assert out==i and max(f,x,y)<out
        repeated=root/'repeat.umd';run(BUILDER,name,path,repeated)
        assert path.read_bytes()==repeated.read_bytes()
        assert b'rawUniv' not in path.read_bytes()
        standalone=root/'standalone.umd';run(BUILDER,name,base,standalone)
        shown=run('./print-dump',standalone)
        assert not shown.stderr,(name,shown.stderr)
        printed[name]=shown.stdout.decode().splitlines()[-1]
        previous=path
    assert run(BUILDER,names[-1],'-','-',data=previous.read_bytes()).stdout==previous.read_bytes()
    run(BUILDER,'missing',base,root/'no.umd',ok=False)
    text=run('./print-dump',previous).stdout.decode()
    assert 'membershipMinimum (b0. (positiveNatural b0) && (exists (b1. (integer b1) && ((intMul b1 (ratDenominator X)) = (intMul (ratNumerator X) b0)))))' in text
    assert 'def (ratPair X Y) = ite (Y = 1) (X, (kuratowskiPair X Y))' in text
    assert 'def (ratAdd X Y) = ratNormalize (ratPairAdd (toRat X) (toRat Y))' in text
    assert 'def (ratMul X Y) = ratNormalize (ratPairMul (toRat X) (toRat Y))' in text
    assert 'def (ratMin X Y) = ratSub (toRat X) (ratPos (ratSub (toRat X) (toRat Y)))' in text
    s=Snapshot(previous)
    assert "buildRat" not in s.names
    assert not any("buildRat" in key or "build-rat-" in key for key in s.ids)
    e=Evaluator(s,check_unpair=True)
    # Representation disjointness and actual choice-based projections.
    codes={}
    for n in range(-2,3):
        for d in range(1,5):
            value=e.value('ratPair',integer(n),nat(d))
            assert value==code(n,d)
            assert value not in codes
            codes[value]=(n,d)
            assert e.value('ratUnpair',value)==pair(integer(n),nat(d))
            if d>1:assert integer_value(value) is None
    for a in range(-1,2):
        for b in range(-1,2):
            assert e.value('kuratowskiUnpair',kur(integer(a),integer(b)))==pair(integer(a),integer(b))
    ambient=pair('outer','tail')
    x=lambda env:kur(integer(-1),nat(3)) if env==ambient else kur(T,nat(2))
    assert e.scoped('kuratowskiUnpair',x,lambda env:F,ambient)==pair(integer(-1),nat(3))
    e=Evaluator(s)
    # Minimize denominators using the actual quantified definition, not gcd.
    for (n,d) in [(-2,4),(0,3),(2,2),(3,3),(-3,2),(1,3)]:
        q=Fraction(n,d);raw=code(n,d)
        assert e.value('ratNormalize',raw)==canonical(q)
        assert e.value('ratLeastDenominator',raw)==nat(q.denominator)
        assert e.value('ratDiv',integer(n),nat(d))==canonical(q)
        assert e.value('toRat',raw)==(raw if raw==canonical(q) else F)
        assert e.value('ratNormalize',e.value('ratPairNeg',raw))==canonical(-q)
        assert e.value('ratNormalize',e.value('ratPairInv',raw))==canonical(1/q if q else Fraction(0))
        assert e.value('ratNormalize',e.value('ratPairPos',raw))==canonical(max(q,0))
    assert e.value('ratDiv',T,F)==F
    assert e.value('ratDiv',T,integer(-1))==integer(-1)
    # Changing the ambient context must not change captured n,d. These inputs
    # deliberately return different objects in a newly extended context.
    ambient=pair('outer','tail')
    x=lambda env:code(2,4) if env==ambient else code(1,3)
    y=lambda env:F
    assert e.scoped('ratNormalize',x,y,ambient)==code(1,2)
    assert e.scoped('ratLeastDenominator',x,y,ambient)==nat(2)
    samples=[Fraction(-2),Fraction(-1,2),Fraction(0),Fraction(1,3),Fraction(1,2),Fraction(2)]
    for q in samples:
        e=Evaluator(s);a=canonical(q)
        assert e.value('rational',a)==T
        assert e.value('ratNeg',a)==canonical(-q)
        assert e.value('ratInv',a)==canonical(1/q if q else Fraction(0))
        assert e.value('ratPos',a)==canonical(max(q,0))
        for r in samples:
            b=canonical(r)
            for op,expected in [('ratAdd',q+r),('ratSub',q-r),('ratMul',q*r),('ratDiv',q/r if r else Fraction(0)),('ratMin',min(q,r)),('ratMax',max(q,r))]:
                assert e.value(op,a,b)==canonical(expected),(op,q,r)
    # Exercise the catalog formulas as well as the operations. Include scalar,
    # packed three/four-variable, and unreduced-fraction assignments, so these
    # checks do not merely make all typed implications vacuous.
    e=Evaluator(s)
    assignments=[(integer(-2),nat(3)),(F,F),(T,T),
                 (code(1,2),code(2,4)),(code(2,6),code(1,3)),
                 (code(0,3),F),(code(-2,4),code(-1,2)),
                 (pair(integer(-2),nat(3)),nat(2)),
                 (pair(T,T),code(1,8)),
                 (pair(integer(-2),nat(3)),pair(integer(-2),nat(3))),
                 (pair(integer(-2),nat(3)),pair(T,nat(2))),
                 (pair(code(1,2),code(2,4)),code(3,6)),
                 (pair(code(-1,2),code(1,3)),integer(2)),
                 (pair(code(1,2),code(2,4)),pair(code(-1,3),code(-2,6)))]
    # Density binds a pair of rationals, unlike the integer witnesses used
    # for normalization. Keep its finite witness domain separate.
    density=Evaluator(s)
    witnesses=[canonical(Fraction(q)) for q in
               ('-5/2','-1','-1/2','-1/8','0','1/8','1/4','1/2','1','5/2','11/4')]
    density.domain += [pair(a,b) for a in witnesses for b in witnesses]
    for name in names:
        evaluator=density if name in ('rat-add-dense','rat-product-dense') else e
        node=next(v for k,v in s.ids.items() if k.startswith('challenge.rational.'+name+'.v'))
        for a,b in assignments:
            assert evaluator.eval(evaluator.closure(node,evaluator.constant(a),evaluator.constant(b)),F)==T,name
    invalid=code(2,4)
    assert Evaluator(s).value('ratAdd',invalid,T)==T
print(f'Rationals: {len(names)} definitions-only challenges, encoding, scopes, normalization and arithmetic checks passed; kernel proofs tested separately.')
