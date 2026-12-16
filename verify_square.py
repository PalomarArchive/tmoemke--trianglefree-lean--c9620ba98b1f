# SPDX-License-Identifier: Apache-2.0
"""Finite frontier check for an indecomposable split across a red square.

Run with Python 3 and the standard library, e.g. python3 -B -S verify_square.py.
The proof of the reduction and meaning of each state are in SQUARE.md.
"""

from collections import Counter
from itertools import chain, groupby, permutations, product

RED, BLUE, BOTH = 1, 2, 3
PATH = 4  # any two-edge path, including a mixed one


def pair(i, j):
    return min(i, j), max(i, j)


def signature(degrees, edges, paths):
    return tuple(degrees), tuple(sorted(edges.items())), tuple(sorted(paths.items()))


def project(sig, order):
    """Keep only the ordered list of boundary vertices. Shadows already include all interiors."""
    degrees, edges, paths = sig
    label = {v: i for i, v in enumerate(order)}

    def kept(entries):
        return {pair(label[u], label[v]): c for (u, v), c in entries
                if u in label and v in label}

    return signature([degrees[v] for v in order], kept(edges), kept(paths))


def rename(state):
    """Choose one representative by an explicit simultaneous permutation."""
    blocked, actual, counts = state
    degrees, edges, paths = actual

    def neighbors(v, entries):
        return sorted((c, degrees[u]) for e, c in entries if v in e for u in e if u != v)

    def key(v):
        return degrees[v], neighbors(v, edges), neighbors(v, paths), v in blocked

    classes = [tuple(g) for _, g in groupby(sorted(range(len(degrees)), key=key), key=key)]

    def candidates():
        for ordering in product(*(permutations(block) for block in classes)):
            p = tuple(chain.from_iterable(ordering))
            ban = tuple(sorted(p.index(i) for i in blocked))
            options = tuple(sorted((project(sig, p), c) for sig, c in counts))
            yield ban, project(actual, p), options

    return min(candidates())


def finish(blocked, actual, fillings):
    degrees = actual[0]
    keep = [i for i, (red, blue) in enumerate(degrees) if red + blue < 4]
    assert len(keep) <= 8
    block = tuple(sorted(keep.index(i) for i in blocked if i in keep))
    start = project(actual, keep)
    counts = Counter()
    for sig, c in fillings.items():
        counts[project(sig, keep)] += c
    assert counts[start] >= 1
    return rename((block, start, tuple((sig, min(3, c)) for sig, c in counts.items())))


def extend(sig, additions):
    """Insert edges in order. All new two-edge paths use the newly inserted edge."""
    degrees, edges, paths = sig
    degrees = list(degrees)
    edges = dict(edges)
    paths = dict(paths)
    for (i, j), color in additions:
        if j == len(degrees):
            degrees.append((0, 0))
        assert i < j and (i, j) not in edges
        if paths.get((i, j), 0) & color:
            return None  # monochromatic triangle
        for x, y in ((i, j), (j, i)):
            red, blue = degrees[x]
            red += bool(color & RED)
            blue += bool(color & BLUE)
            if max(red, blue) > 2:
                return None
            degrees[x] = red, blue
            for z in range(len(degrees)):
                if z == x or z == y:
                    continue
                other = edges.get(pair(x, z), 0)
                if other:
                    yz = pair(y, z)
                    paths[yz] = paths.get(yz, 0) | PATH | (other & color)
        edges[(i, j)] = color
    return signature(degrees, edges, paths)


def recolorings(colors):
    return product(*[(BOTH,) if c == BOTH else (RED, BLUE) for c in colors])


def initial(common):
    # u = 0, A = 1, B = 2, v = 3, i = 4.  The edge uv is forbidden.
    empty = signature([(0, 0)], {}, {})
    shape = ((0, 1), (0, 2), (1, 3), (2, 3), (0, 4), (3, 4))
    colors = (RED, RED, BOTH if common else RED, RED, BLUE, BLUE)
    initial_words = Counter()
    for choice in recolorings(colors):
        sig = extend(empty, zip(shape, choice))
        if sig is not None:
            initial_words[sig] += 1
    return finish((0, 3), extend(empty, zip(shape, colors)), initial_words)


def extensions(state):
    blocked, actual, counts = state
    degrees, entries, paths = actual
    n = len(degrees)
    old = set(dict(entries))
    # One missing side, even when the middle vertex has been forgotten.
    choices = {(e,) for e, _ in paths if e not in old}
    # Two missing sides, attached either to a boundary vertex or a fresh vertex.
    for i, j in old:
        for tip in range(n + 1):
            if tip in (i, j):
                continue
            missing = tuple(sorted({pair(i, tip), pair(j, tip)} - old))
            if missing:
                choices.add(missing)
    for shape in choices:
        if blocked in shape:
            continue
        for colors in product((RED, BLUE, BOTH), repeat=len(shape)):
            nxt = extend(actual, zip(shape, colors))
            if nxt is None:
                continue
            fillings = Counter()
            for choice in recolorings(colors):
                for sig, multiplicity in counts:
                    row = extend(sig, zip(shape, choice))
                    if row is not None:
                        fillings[row] += multiplicity
            yield finish(blocked, nxt, fillings)


def test_closed(state):
    """Suppose growth has stopped here. Try every pairing of the signed deficits."""
    _, actual, counts = state
    degrees, _, _ = actual
    red = tuple(r for r, b in degrees)
    blue = tuple(b for r, b in degrees)
    options = Counter()
    for (new_degrees, _, _), multiplicity in counts:
        options[tuple(r for r, b in new_degrees)] += multiplicity
    assert options[red] > 0
    if options[red] > 1 + int(red == blue):
        return 'internal'
    stubs = [i for i, (r, b) in enumerate(degrees) for _ in range(abs(r - b))]
    assert len(stubs) <= 8 and len(stubs) % 2 == 0
    step = [int(r < b) - int(r > b) for r, b in degrees]

    def survives(unmatched, totals):
        if not unmatched:
            return True
        i = unmatched[0]
        for h, j in enumerate(unmatched[1:], 1):
            if h > 1 and unmatched[h - 1] == j:
                continue  # indistinguishable signed units at j
            extra = set()
            for vector in totals:
                target = list(vector)
                target[i] += step[i]
                target[j] += step[j]
                q = tuple(target)
                if q != blue and options[q] > 0:
                    break  # a nonempty proper subset admits a completion
                extra.add(q)
            else:
                rest = unmatched[1:h] + unmatched[h + 1:]
                if survives(rest, totals | extra):
                    return True
        return False

    if survives(stubs, {red}):
        raise AssertionError(('unexcluded square', state))
    return 'exterior'


def verify(common):
    frontier = {initial(common)}
    visited = frontier.copy()
    excluded = Counter()
    while frontier:
        new = set()
        for state in frontier:
            excluded[test_closed(state)] += 1
            # A contradiction at closure never prunes the nonclosed case.
            for child in extensions(state):
                if child not in visited:
                    new.add(child)
        visited.update(new)
        frontier = new
    result = len(visited), excluded['internal'], excluded['exterior']
    print('vA common' if common else 'no common square edge', result, flush=True)
    return result


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    assert verify(False) == (1210, 1167, 43)
    assert verify(True) == (120, 99, 21)
    print('PASS')
