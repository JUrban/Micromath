#!/usr/bin/env python3
"""Local H/Y/R construction pilot, NOT a Micromath certificate.

The existing producer scans whole permutations at each extension. This version
uses N^-1 = F E and F^-1 = E N to identify the modified cells directly.
Snapshots are kept only in the comparison test, not in the trace.

H/Y/R formulas originate in cfmap.v; see ../data/NOTICE.md.
"""
from dataclasses import dataclass, field


@dataclass
class Trace:
    edge: list = field(default_factory=lambda: [1, 0])
    node: list = field(default_factory=lambda: [1, 0])
    face: list = field(default_factory=lambda: [0, 1])
    root: int = 1
    refs: list = field(default_factory=list)
    steps: list = field(default_factory=list)
    reads: int = 0
    # One table view per permutation: padded power-of-two pair tree. Each
    # extension batches all writes before rebuilding the affected paths.
    paths: int = 0
    writes: int = 0
    capacities: int = 2

    def read(self, table, index):
        self.reads += 1
        return table[index]

    def extend(self, up):
        e, n, f = self.edge, self.node, self.face
        x, a = self.root, len(e)
        b = a + 1
        nx = self.read(n, x)
        if up:
            nnx = self.read(n, nx)
            # The sole predecessor of nx in F is E(N(nx)).
            fnx = self.read(e, nnx)
            nw, fw = {nx: a}, {fnx: b}
            na, fa = [b, nnx], [a, nx]
            long_ring = None
        else:
            ex = self.read(e, x)
            fex = self.read(f, ex)
            efex = self.read(e, fex)
            # N^-2(x) = F(E(F(E(x)))).
            nn_inverse_x = self.read(f, efex)
            enx = self.read(e, nx)
            # Dictionary overwrite order implements the producer's conditional
            # priority when the two proposed update addresses coincide.
            nw, fw = {nn_inverse_x: a, x: b}, {enx: a, efex: b}
            long_ring = fex != nx
            na = [nx if long_ring else a, fex]
            fa = [x, nn_inverse_x if long_ring else a]
        old_capacity = self.capacities
        while self.capacities < a+2:
            self.capacities *= 2
        for old, changes, tail in ((e, {}, [b, a]), (n, nw, na), (f, fw, fa)):
            # Exclude no-op writes. This is a host complexity count, not a
            # license for the proof compiler to skip an equality obligation.
            actual = {i: v for i, v in changes.items() if old[i] != v}
            touched = {*actual, a, b}
            ancestors = set()
            for i in touched:
                address = self.capacities+i
                while address > 1:
                    address //= 2
                    ancestors.add(address)
            self.paths += len(ancestors)
            self.writes += len(touched)
            for i, v in changes.items():
                old[i] = v
            old.extend(tail)
        self.steps.append(dict(kind='up' if up else 'down', root=x, size=a,
                               node_updates=nw, face_updates=fw,
                               node_tail=na, face_tail=fa,
                               long_ring=long_ring,
                               capacity_growth=self.capacities != old_capacity))
        self.root = a

    def rotate(self, k):
        # The catalog operation is N^(degree-k), with identity when k>degree.
        # Walk backwards at most k steps. Returning early to the root detects
        # k>degree without scanning an arbitrarily large orbit.
        old = self.root
        at = old
        for j in range(k):
            at = self.read(self.face, self.read(self.edge, at))
            if at == old:
                break
        self.root = old if at == old else at
        self.steps.append(dict(kind='rotate', count=k, root=old, result=self.root))

    def run(self, program, callback=None):
        for i in range(len(program)-1, -1, -1):
            op = program[i]
            x = self.root
            nx = self.read(self.node, x)
            if op not in ('H', 'Y'):
                self.rotate(int(op))
            else:
                self.extend(True)
                if callback: callback(self)
                self.extend(False)
                if callback: callback(self)
                if op == 'H':
                    self.extend(False)
                    if callback: callback(self)
                    self.refs = [self.face[self.root], nx, x] + self.refs
                elif i != len(program)-1:
                    self.refs = [nx] + self.refs
            if callback: callback(self)
        return self

    def map(self, indices):
        start = self.node[self.node[self.root]]
        ring, at = [start], self.node[start]
        while at != start:
            if at in ring:
                raise ValueError('node table does not close the ring')
            ring.append(at)
            at = self.node[at]
        return dict(edge=self.edge, node=self.node, face=self.face, ring=ring,
                    contract=[self.refs[k] for k in indices])

    def cost(self):
        return dict(darts=len(self.edge), extensions=sum(s['kind']!='rotate' for s in self.steps),
                    rotations=sum(s['kind']=='rotate' for s in self.steps),
                    table_reads=self.reads, changed_or_appended_cells=self.writes,
                    batched_pair_path_nodes=self.paths,
                    scope='host operation counts; no kernel-step estimate')
