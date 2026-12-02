"""Exact straight-line examples for the oriented ear insertion contract."""

from fractions import Fraction
from functools import cmp_to_key
from itertools import product


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def delta(a, b):
    return a[0] - b[0], a[1] - b[1]


def angle_order(a, b):
    lower_a = a[1] < 0 or (a[1] == 0 and a[0] < 0)
    lower_b = b[1] < 0 or (b[1] == 0 and b[0] < 0)
    if lower_a != lower_b:
        return 1 if lower_a else -1
    turn = cross(a, b)
    return (turn < 0) - (turn > 0)


def darts(path):
    return tuple(zip(path, path[1:]))


def reverse(walk):
    return tuple((v, u) for u, v in reversed(walk))


def graph_map(edges):
    outgoing = {}
    for u, v in edges:
        outgoing.setdefault(u, []).append(v)
        outgoing.setdefault(v, []).append(u)
    e, n, f = {}, {}, {}
    for vertex, neighbors in outgoing.items():
        neighbors.sort(key=cmp_to_key(lambda a, b: angle_order(delta(a, vertex), delta(b, vertex))))
        for i, head in enumerate(neighbors):
            e[vertex, head] = head, vertex
            n[vertex, head] = vertex, neighbors[(i + 1) % len(neighbors)]
            f[head, vertex] = vertex, neighbors[i - 1]
    return e, n, f


def orbit(successor, root):
    walk = [root]
    dart = successor[root]
    while dart != root:
        assert dart not in walk
        walk.append(dart)
        dart = successor[dart]
    return tuple(walk)


def family(successor):
    return {frozenset(orbit(successor, dart)) for dart in successor}


def contains(oriented_face, point):
    """The component lies to the left of its boundary orientation."""
    x, y = point
    ray_hits = 0
    area2 = 0
    for a, b in oriented_face:
        area2 += cross(a, b)
        if (a[1] > y) != (b[1] > y):
            crossing = a[0] + Fraction(y - a[1], b[1] - a[1]) * (b[0] - a[0])
            ray_hits += crossing > x
    assert area2
    return bool(ray_hits % 2) == (area2 > 0)


def validate(edges, path, sample):
    e, n, f = graph_map(edges)
    old_faces = family(f)
    selected, = (face for face in old_faces if contains(face, sample))
    start, stop = path[0], path[-1]
    arrival_a, = (dart for dart in selected if dart[1] == start)
    arrival_b, = (dart for dart in selected if dart[1] == stop)
    walk = orbit(f, f[arrival_a])
    cut = walk.index(arrival_b) + 1
    ab, ba = walk[:cut], walk[cut:]

    forward = darts(path)
    backward = reverse(forward)
    e_ear, n_ear, f_ear = graph_map(forward)
    joined_e, joined_n, joined_f = e | e_ear, n | n_ear, f | f_ear
    for old, ear in ((arrival_a, backward[-1]), (arrival_b, forward[-1])):
        x, y = joined_f[old], joined_f[ear]
        joined_f[old], joined_f[ear] = y, x
        joined_n[x], joined_n[y] = joined_n[y], joined_n[x]

    expanded = (*edges, *forward)
    new_e, new_n, new_f = graph_map(expanded)
    assert (joined_e, joined_n, joined_f) == (new_e, new_n, new_f)
    assert orbit(new_f, ab[0]) == ab + backward
    assert orbit(new_f, ba[0]) == ba + forward
    new_faces = family(new_f)
    assert new_faces == (old_faces - {selected}) | {frozenset(ab + backward), frozenset(ba + forward)}
    assert all(len({u for u, _ in face}) == len(face) for face in new_faces)
    assert all(set(orbit(new_n, (u, v))) == {dart for dart in new_n if dart[0] == u} for u, v in new_n)
    assert len({u for u, _ in new_e}) - len({u for u, _ in e}) == len(path) - 2
    assert len(expanded) - len(edges) == len(path) - 1
    assert len(new_faces) - len(old_faces) == 1
    return expanded, (frozenset(ab + backward), frozenset(ba + forward))


a, b, c, d = (0, 0), (6, 0), (6, 6), (0, 6)
cycle = darts((a, b, c, d, a))
_, _, initial = graph_map(cycle)
bounded, exterior = sorted(family(initial), key=lambda face: not contains(face, (3, 3)))
assert bounded != exterior
assert {frozenset(edge) for edge in bounded} == {frozenset(edge) for edge in exterior}
assert contains(bounded, (3, 3)) and contains(exterior, (-1, 3))

with_chord, chord_faces = validate(cycle, (a, c), (3, 3))
assert contains(chord_faces[0], (4, 2)) and contains(chord_faces[1], (2, 4))
_, path_faces = validate(with_chord, (a, (4, 1), b), (2, Fraction(1, 2)))
assert contains(path_faces[0], (3, Fraction(1, 4)))
assert contains(path_faces[1], (4, 2))

# The opposite orientation is selected when the ear crosses the exterior.
with_outside_ear, outer_faces = validate(cycle, (a, (-2, 3), d), (-2, 3))
assert contains(outer_faces[0], (-1, 3))
assert contains(outer_faces[1], (-4, 3))
assert bounded in family(graph_map(with_outside_ear)[2])


def map_components(m):
    components = set()
    unseen = set(m[0])
    while unseen:
        component = set()
        pending = [next(iter(unseen))]
        while pending:
            dart = pending.pop()
            if dart not in component:
                component.add(dart)
                pending.extend(step[dart] for step in m)
        unseen.difference_update(component)
        components.add(frozenset(component))
    return components


def check_cone(m, vertices, edges, components):
    e, n, f = m
    inverse_f = {end: start for start, end in f.items()}
    de, dn, df = {}, {}, {}
    for dart in e:
        z, s, t = ((dart, tag) for tag in range(3))
        de[z], de[s], de[t] = (e[dart], 0), (f[dart], 2), (inverse_f[dart], 1)
        dn[z], dn[s], dn[t] = t, z, s
        df[z], df[s], df[t] = (e[dart], 1), (f[dart], 0), (inverse_f[dart], 2)
    assert all(de[de[z]] == dn[df[de[z]]] == z and de[z] != z for z in de)
    assert all(set(orbit(dn, (d, 0))) == {(d, tag) for tag in range(3)} for d in e)
    for d in e:
        node = orbit(n, d)
        assert set(orbit(df, (d, 0))) == {(x, 0) for x in node} | {(e[x], 1) for x in node}
        assert set(orbit(df, (d, 2))) == {(x, 2) for x in orbit(f, d)}
    assert map_components((de, dn, df)) == {
        frozenset((d, tag) for d in block for tag in range(3)) for block in components
    }
    counts = tuple(len(family(step)) for step in (de, dn, df))
    assert counts == (len(family(e)) + len(e), len(e), len(family(n)) + len(family(f)))
    assert sum(counts) == len(de) + 2 * len(components)

    face_index = {z: i for i, block in enumerate(family(df)) for z in block}
    adjacent = {(face_index[z], face_index[de[z]]) for z in de}
    assert all(i != j for i, j in adjacent)
    face_colors = next(values for values in product(range(4), repeat=counts[2])
                       if all(values[i] != values[j] for i, j in adjacent))
    representatives = {u: (u, v) for u, v in e}
    assignment = {u: face_colors[face_index[representatives[u], 0]] if u in representatives else 0
                  for u in vertices}
    assert set(assignment) == set(vertices)
    assert all(assignment[u] != assignment[v] for u, v in edges)


def check_primal_map(m, vertices, edges, counts):
    e, n, f = m
    expected = {(u, v) for u, v in edges} | {(v, u) for u, v in edges}
    assert set(e) == set(n) == set(f) == expected
    assert {u for u, _ in e} <= set(vertices)
    for u, v in e:
        dart = u, v
        assert e[dart] == (v, u)
        assert f[dart][0] == v
        assert n[f[e[dart]]] == dart
        assert set(orbit(n, dart)) == {out for out in e if out[0] == u}
        assert e[dart] not in orbit(n, dart)
    components = map_components(m)
    for component in components:
        restricted = tuple({d: step[d] for d in component} for step in (e, n, f))
        assert sum(len(family(step)) for step in restricted) == len(component) + 2
    observed = tuple(len(family(step)) for step in (e, n, f)) + (len(components), len(e))
    assert observed == counts
    assert sum(observed[:3]) == observed[4] + 2 * observed[3]
    check_cone(m, vertices, edges, components)


# Two triangles meet at a cut vertex. The chosen corners are consecutive
# across the block boundary in the original counterclockwise rotation.
o, east, north, west, south = (0, 0), (2, 0), (0, 2), (-2, 0), (0, -2)
block_a = darts((o, east, north, o))
block_b = darts((o, west, south, o))
e, n, f = tuple(left | right for left, right in zip(graph_map(block_a), graph_map(block_b)))
p, q = (east, o), (west, o)
out_p, out_q = f[p], f[q]
f[p], f[q] = f[q], f[p]
n[out_p], n[out_q] = n[out_q], n[out_p]
assert (e, n, f) == graph_map(block_a + block_b)
check_primal_map((e, n, f), (o, east, north, west, south), block_a + block_b, (6, 5, 3, 1, 12))

bridge = ((o, east),)
check_primal_map(graph_map(bridge), (o, east), bridge, (1, 2, 1, 1, 2))
check_primal_map(graph_map(bridge), (o, east, north), bridge, (1, 2, 1, 1, 2))
disjoint_bridge = ((west, south),)
separate = tuple(left | right for left, right in zip(graph_map(bridge), graph_map(disjoint_bridge)))
check_primal_map(separate, (o, east, west, south), bridge + disjoint_bridge, (2, 4, 2, 2, 4))
check_primal_map(graph_map(()), (north,), (), (0, 0, 0, 0, 0))
check_primal_map(graph_map(()), (), (), (0, 0, 0, 0, 0))
