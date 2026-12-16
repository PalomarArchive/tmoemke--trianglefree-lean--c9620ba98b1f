# SPDX-License-Identifier: Apache-2.0
"""Enumerate the induced-core cases of SQUARE_SHORT.md using only Python 3.

    python3 -B -S verify_short_square.py

The proof of exterior pairing and of the reduction to these cores is mathematical.
The checker independently searches over all core recolorings.
"""
from collections import defaultdict
from itertools import combinations, product

RED, BLUE, BOTH = 1, 2, 3
# (vA common, AB present, six vertices) -> (distinct link patterns, deferred
# endpoint partitions). These counts are regression checks, never filters.
EXPECTED = {
    (False, False, False): (149, 0),
    (False, True,  False): (51, 0),
    (True,  False, False): (8, 20),
    (True,  True,  False): (6, 0),
    (True,  False, True): (2, 0),
}


def partitions(units, pairs_only=False):
    """Every set partition, optionally with every block of size two."""
    if not units:
        yield ()
        return
    first, rest = units[0], units[1:]
    sizes = [1] if pairs_only else range(1 + len(rest))
    for k in sizes:
        for companions in combinations(rest, k):
            remaining = tuple(i for i in rest if i not in companions)
            for other in partitions(remaining, pairs_only):
                yield ((first,) + companions,) + other


def edge(x, y):
    return ''.join(sorted((x, y)))


def core(common, diagonal, sixth):
    if sixth:
        assert common and not diagonal
    coloring = {'uA': RED, 'uB': RED, 'vA': BOTH if common else RED,
                'vB': RED, 'ui': BLUE, 'vi': BLUE}
    if diagonal:
        coloring['AB'] = BLUE
    if sixth:
        coloring.update({'ux': BLUE, 'Bx': BLUE, 'ix': RED})
    return {edge(*e): color for e, color in coloring.items()}


def degree(coloring, v, color):
    return sum(bool(c & color) for e, c in coloring.items() if v in e)


def admissible(vertices, coloring):
    for v in vertices:
        if max(degree(coloring, v, RED), degree(coloring, v, BLUE)) > 2:
            return False
    for x, y, z in combinations(vertices, 3):
        if (coloring.get(edge(x, y), 0) & coloring.get(edge(y, z), 0)
                & coloring.get(edge(z, x), 0)):
            return False
    return True


def options(vertices, original):
    """Group all admissible core colorings by their red degree vector."""
    candidates = defaultdict(list)
    palettes = [(BOTH,) if c == BOTH else (RED, BLUE) for c in original.values()]
    for values in product(*palettes):
        coloring = dict(zip(original, values))
        if admissible(vertices, coloring):
            red = tuple(degree(coloring, v, RED) for v in vertices)
            candidates[red].append(coloring)
    return candidates


def patterns(units, owner, initial, original, expand):
    """Partition actual ordinary units by outside endpoint. Others are singletons.

    Every possible exterior induces one partition. Simple edges, degree bounds
    and avoidance of monochromatic triangles are the only filters used.
    """
    for groups in partitions(units):
        linked = []
        for g in groups:
            if len({owner[j] for j in g}) < len(g):
                break
            if any(sum(initial[j] == c for j in g) > 2 for c in (RED, BLUE)):
                break
            for j, k in combinations(g, 2):
                e = edge(owner[j], owner[k])
                if e in original:
                    linked.append((j, k, e))
        else:
            if any(initial[j] & initial[k] & original[e] for j, k, e in linked):
                continue
            if expand and any(set('uBi') <= {owner[j] for j in g} for g in groups):
                # The mandatory edges ux, Bx, ix force exactly the six-vertex
                # induced core. Check that core with ALL new pairings instead.
                yield None
            else:
                yield tuple(sorted(linked))


def test(common=False, diagonal=False, sixth=False):
    original = core(common, diagonal, sixth)
    vertices = sorted(set(''.join(original)))
    assert admissible(vertices, original)
    owner, initial = [], []
    for v in vertices:
        slack = []
        for c in (RED, BLUE):
            slack.extend([c] * (2 - degree(original, v, c)))
        assert len(set(slack)) <= 1
        owner.extend([v] * len(slack))
        initial.extend(slack)
    units = tuple(range(len(owner)))
    assert len(units) in (4, 6, 8)
    candidates = options(vertices, original)
    expand = common and not diagonal and not sixth
    raw = list(patterns(units, owner, initial, original, expand))
    deferred = raw.count(None)
    assert bool(deferred) == expand
    constraints = set(raw) - {None}
    assert (len(constraints), deferred) == EXPECTED[common, diagonal, sixth]

    def completions(switched):
        assert 0 < len(switched) < len(units)
        final = tuple(3 - c if j in switched else c for j, c in enumerate(initial))
        target = tuple(2 - sum(final[j] == RED for j in units if owner[j] == v)
                       for v in vertices)
        rows = []
        for coloring in candidates[target]:
            # Independently check the other color and ensure that the ordinary
            # core itself excludes the original and the reversed splitting.
            for v in vertices:
                exterior_blue = sum(final[j] == BLUE for j in units if owner[j] == v)
                assert degree(coloring, v, BLUE) + exterior_blue == 2
            assert coloring != original
            assert any(coloring[e] == c != BOTH for e, c in original.items())
            rows.append((final, coloring))
        return rows

    def safe(linked, final, coloring):
        return all(not (final[j] & final[k] & coloring[e]) for j, k, e in linked)

    count = 0
    all_pairs = set(partitions(units, pairs_only=True))
    assert len(all_pairs) == {4: 3, 6: 15, 8: 105}[len(units)]
    for pairs in all_pairs:
        assert all(len(p) == 2 for p in pairs)
        assert tuple(sorted(sum(pairs, ()))) == units
        choices = []
        for k in range(1, len(pairs)):
            for chosen in combinations(pairs, k):
                choices.extend(completions(set(sum(chosen, ()))))
        for linked in constraints:
            count += 1
            if not any(safe(linked, final, coloring) for final, coloring in choices):
                raise AssertionError((original, owner, pairs, linked))
    print('vA common=%d AB=%d sixth=%d' % (common, diagonal, sixth),
          'patterns=%d deferred=%d cases=%d' % (len(constraints), deferred, count))
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    total = test(common=True, sixth=True)
    total += sum(test(common, diagonal) for common, diagonal in product((False, True), repeat=2))
    assert total == 16554
    print('PASS', total, 'pairing and link patterns')
