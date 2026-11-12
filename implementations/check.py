import sys
import struct

last_const = 1
last_thm = None
thms = []

def load_dump(bin_stream):
    prefix = b"MiMATH\x00\x04"
    assert bin_stream.read(len(prefix)) == prefix, "Invalid dump prefix"
    last_const, thm_count = struct.unpack('<QQ', bin_stream.read(16))
    assert last_const >= 1, "Kernel constants must be reserved"
    thms = [
        struct.unpack('<QQQQ', bin_stream.read(32))
        for _ in range(thm_count)
    ]
    challenge_consts = struct.unpack('<QQQ', bin_stream.read(24))
    assert all(x <= last_const for x in challenge_consts), "Challenge constant not defined yet"
    return last_const, thms, challenge_consts

def load_leb128(bin_stream):
    mul = 1
    res = 0
    while True:
        x = ord(bin_stream.read(1))
        res += (x & 127) * mul
        if x < 128: break
        mul *= 128
    return res

def load_leb128s(bin_stream, n):
    for _ in range(n): yield load_leb128(bin_stream)

def get_thm(i):
    if i < len(thms): return thms[i]
    else: return (0,0,0,0)

def store_thm(thm, dest):
    global last_thm
    global thms
    if dest >= len(thms): thms += [(0,0,0,0)]*(dest - len(thms) + 1)
    thms[dest] = thm
    last_thm = thm

def conser_ext(d, items): # conservatively extend a dictionary, or error
    for k,v in items:
        assert d.setdefault(k,v) == v, "compatibility check failed"

def replay_proof(bin_stream):
    global last_const
    prefix = b"MiPROOF\x01"
    assert bin_stream.read(len(prefix)) == prefix, "Invalid proof prefix"
    while True:
        opcode = ord(bin_stream.read(1))
        #print(opcode)
        if opcode == 0: # DEFINE
            break
        elif opcode == 1: # OPAQUE
            expected_symbol = load_leb128(bin_stream)
            last_const += 1
            assert last_const == expected_symbol
        elif opcode == 2: # DEFINE
            expected_symbol, f,x,y, dest = load_leb128s(bin_stream, 5)
            last_const += 1
            assert last_const == expected_symbol
            store_thm((last_const, f,x,y), dest)
        elif opcode == 3: # PROJ1
            a,b, dest = load_leb128s(bin_stream, 3)
            #print(a,b,dest)
            store_thm((a, 0,a,b), dest)
        elif opcode == 4: # PROJ2
            a,b, dest = load_leb128s(bin_stream, 3)
            store_thm((b, 1,a,b), dest)
        elif opcode == 5: # REFL
            a, dest = load_leb128s(bin_stream, 2)
            #print(a,dest)
            store_thm((a, a,0,1), dest)
        elif opcode in (6,7): # SUB1, SUB2
            main, subst_u, subst_v, subst_x, dest = load_leb128s(bin_stream, 5)
            #print(main, get_thm(main))
            #print(subst_u, get_thm(subst_u))
            #print(subst_v, get_thm(subst_v))
            #print(subst_x, get_thm(subst_x))
            d = dict(zip(['x','t','u','v'], get_thm(main)))
            conser_ext(d, zip(['u1','u','a','b'], get_thm(subst_u)))
            conser_ext(d, zip(['v1','v','a','b'], get_thm(subst_v)))
            side1 = ['x1','x','a','b']
            side2 = ['x1','t','u1','v1']
            if opcode == 7: side1, side2 = side2, side1
            conser_ext(d, zip(side1, get_thm(subst_x)))
            store_thm(tuple(d[name] for name in side2), dest)
        else:
            raise Exception(f"invalid opcode: {opcode}")

if __name__ == "__main__":
    # Load the challenge from `challenge.umd`
    with open("challenge.umd", "rb") as f:
        last_const, thms, (true, false, challenge) = load_dump(f)
    last_thm = (0,0,0,0)
    # Load the proof from `stdin`
    replay_proof(sys.stdin.buffer)

    if last_thm == (0,1,0,1): print("Inconsistency proven!")
    elif true and challenge and last_thm == (true, challenge, 0, 1): print("challenge proven")
    elif true and challenge and last_thm[:2] == (false, challenge): print("challenge disproven")
    else: print("Proof didn't establish a challenge-relevant result")
