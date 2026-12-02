"""Dart orientation regression for F = inverse(N) E on a theta graph."""

def face_lengths(nodes):
    face = {
        (v, w): (w, nodes[w][nodes[w].index(v) - 1])
        for v, neighbors in enumerate(nodes) for w in neighbors
    }
    unseen, lengths = set(face), []
    while unseen:
        dart = next(iter(unseen))
        size = 0
        while dart in unseen:
            unseen.remove(dart)
            size += 1
            dart = face[dart]
        lengths.append(size)
    return sorted(lengths)


# Opposite orders at two hubs of the planar theta give the three face cycles.
nodes = [[2, 3, 4], [4, 3, 2], [0, 1], [0, 1], [0, 1]]
assert face_lengths(nodes) == [4, 4, 4]
nodes[0].reverse()
assert face_lengths(nodes) == [12]
print("Theta dart orientation regression passed")
