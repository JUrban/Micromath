"""Checkpoint pruning, resumed allocation, normalization and independent replay."""
from pathlib import Path
import os
import struct
import subprocess
import tempfile


def run(*args, ok=True):
    p=subprocess.run(list(map(str,args)),capture_output=True)
    assert (p.returncode==0)==ok, (args,p.stdout,p.stderr)
    return p


def read(path):
    data=path.read_bytes()
    assert data[:8]==b'MiMATH\0\4'
    last,count=struct.unpack_from('<QQ',data,8)
    bodies=[struct.unpack_from('<4Q',data,24+32*i) for i in range(count)]
    offset=24+32*count
    roles=struct.unpack_from('<3Q',data,offset)
    offset+=32
    tables=[]
    for j in range(6):
        n,=struct.unpack_from('<Q',data,offset); offset+=8
        rows=[]
        for _ in range(n):
            if j==3:
                rows.append(struct.unpack_from('<QBB',data,offset)); offset+=10
            else:
                value,length=struct.unpack_from('<QQ',data,offset); offset+=16
                rows.append((value,data[offset:offset+length])); offset+=length
        tables.append(rows)
    assert offset==len(data)
    return last,bodies,roles,tables


def write(path,last,bodies,roles,tables):
    extension=b''
    for j,rows in enumerate(tables):
        extension+=struct.pack('<Q',len(rows))
        for row in rows:
            extension+=(struct.pack('<QBB',*row) if j==3 else
                        struct.pack('<QQ',row[0],len(row[1]))+row[1])
    path.write_bytes(b'MiMATH\0\4'+struct.pack('<QQ',last,len(bodies))+
                     b''.join(struct.pack('<4Q',*h) for h in bodies)+
                     struct.pack('<4Q',*roles,len(extension))+extension)


with tempfile.TemporaryDirectory(prefix='theory-state-') as directory:
    root=Path(directory)
    base,state,continued,proof=[root/n for n in ('base.umd','state.umd','continued.umd','proof.ump')]
    run('./build-axioms','--boolean',base)
    for mode,source,dest in [('save',base,state),('load',state,continued),('load',continued,state)]:
        result=run('./build/tests/test-state',mode,source,dest,proof)
        expected=result.stdout.split(b', last ')[1].strip()+b'\n'
        assert run('./build/tests/test-state','replay',source,proof,'-').stdout==expected
        print(result.stdout.decode().strip())
    last,bodies,roles,tables=read(state)
    ids={key:value for value,key in tables[5]}
    assert bodies[ids[b'test.state.dummy']]==(0,0,0,0)
    symbols={key:value for value,key in tables[4]}
    unary=symbols[b'test.state.unary']
    chosen=ids[f'state.definition.v1/{unary}'.encode()]
    earlier=next(i for i,h in enumerate(bodies) if h[0]==unary and unary>max(h[1:]))
    assert earlier<chosen and bodies[earlier]!=bodies[chosen]
    assert any(key.startswith(b'state.unary.v1/') for key in ids)
    assert any(key.startswith(b'state.constant.v1/') for key in ids)
    assert len(bodies)<2000, 'discarded 4096-slot tail must be trimmed'
    assert sum(h==(0,0,0,0) for h in bodies)>64, 'interior holes stay visible'
    # Exact mathematical statements, not presentation arity, authorize restored laws.
    invalid=root/'invalid.umd'
    bad=[list(rows) for rows in tables]
    key=next(k for k in ids if k.startswith(b'state.unary.v1/'))
    bad[5]=[(ids[b'test.state.or_commutative'] if k==key else v,k) for v,k in bad[5]]
    write(invalid,last,bodies,roles,bad)
    assert b'unary registration' in run('./build/tests/test-state','load',invalid,continued,proof,ok=False).stderr
    bad=[list(rows) for rows in tables]
    key=f'state.definition.v1/{unary}'.encode()
    bad[5]=[(ids[b'test.state.or_commutative'] if k==key else v,k) for v,k in bad[5]]
    write(invalid,last,bodies,roles,bad)
    assert b'saved definition handles' in run('./build/tests/test-state','load',invalid,continued,proof,ok=False).stderr
    for mode,message in [('recording' ,b'finish proof recording'),('scratch',b'reset scratch frames')]:
        assert message in run('./build/tests/test-state',mode,state,continued,proof,ok=False).stderr

    # Public example: save, independently check, resume and save again.
    goal,checkpoint,next_state,first_proof,second_proof=[root/n for n in
        ('goal.umd','cb-state.umd','cb-next.umd','first.ump','second.ump')]
    run('./build-axioms','--fragment','finitary',base)
    run('./definitions/build-cantor-bernstein-challenge',base,goal)
    first=run('./prover/prove-cantor-bernstein',goal,first_proof,'--save-state',checkpoint)
    assert run('./check-solution',goal,first_proof).stdout==b'challenge proven\n'
    second=run('./prover/prove-cantor-bernstein',checkpoint,second_proof,'--save-state',next_state)
    assert b'0 shared derivations' in second.stderr and b'Exported 4 of 6 kernel steps' in second.stderr
    assert run('./check-solution',checkpoint,second_proof).stdout==b'challenge proven\n'
    # Saving a fetched theorem does not accumulate stale proof tails or metadata.
    assert checkpoint.read_bytes()==next_state.read_bytes()
    run('./definitions/build-cantor-bernstein-challenge',checkpoint,next_state)
    assert checkpoint.read_bytes()==next_state.read_bytes()
    print(first.stderr.decode().splitlines()[-1])
    print(second.stderr.decode().strip())
    for flag in ('-h','--help'):
        assert b'--save-state' in run('./prover/prove-cantor-bernstein',flag).stdout
    run('./prover/prove-cantor-bernstein',goal,first_proof,'--save-state',ok=False)
    original=goal.read_bytes()
    alias=root/'alias.umd'; os.link(goal,alias)
    for destination in (goal,alias,first_proof):
        assert b'must differ' in run('./prover/prove-cantor-bernstein',goal,first_proof,'--save-state',destination,ok=False).stderr
    assert goal.read_bytes()==original
    missing=root/'missing'/'state.umd'
    p=run('./prover/prove-cantor-bernstein',checkpoint,second_proof,'--save-state',missing,ok=False)
    assert b'Could not open for writing' in p.stderr and str(missing).encode() in p.stderr

print('Theory checkpoints: pruning, reusable holes, saved normalization, named dummy and proof replay passed.')
