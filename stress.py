#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent exact tests for the batched face reduction. Run with python3 stress.py.

Finite families are enumerated, with ties broken by list order. All weights
are integers after clearing a common denominator. Integer division on absolute
values computes exactly the truncation produced by the Lean sign queries.
"""

from collections import Counter
from itertools import product
from math import factorial
from random import Random


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def face(xs, p):
    scores = [dot(p, x) for x in xs]
    best = max(scores, default=None)
    return {x for x, s in zip(xs, scores) if s == best}


def det(rows):
    """Independent Laplace check on the small pivot submatrix."""
    if not rows:
        return 1
    return sum((-1)**j * a * det([r[:j] + r[j+1:] for r in rows[1:]])
               for j, a in enumerate(rows[0]) if a)


def pivot(D, cols, j, d):
    """Replace row j by d. The adjugate is stored by columns."""
    u = [dot(d, v) for v in cols]
    assert u[j] != 0
    new = []
    for k, v in enumerate(cols):
        correction = (D if k == j else 0) - u[k]
        column = []
        for x, y in zip(v, cols[j]):
            q, rem = divmod(u[j] * x + correction * y, D)
            assert rem == 0
            column.append(q)
        new.append(tuple(column))
    return u[j], new


def check(xs, w, stats):
    m = len(w)
    indices = range(m)
    goal = face(xs, w)
    b = (0,) * m
    if max(xs, key=lambda x: dot(b, x), default=None) is None:
        assert not goal
        stats["empty"] += 1
        return

    C = 2 ** ((m + 2)**2)
    L = C ** (6*m + 4)
    R = C ** (6*m + 7)
    S = m*R + 1
    limit = (C*C*R)**m
    eye = [tuple(int(i == j) for j in indices) for i in indices]
    active, c, current = set(indices), w, set(xs)
    factor, calls, passes = 1, 0, 0

    def pack(r):
        assert all(abs(t) <= R for t in r)
        price = tuple(S*x + y for x, y in zip(b, r))
        assert all(abs(t) <= limit for t in price)
        return price

    def ask(r):
        nonlocal calls
        calls += 1
        price = pack(r)
        y = max(xs, key=lambda x: dot(price, x))
        assert y in current
        return y

    while any(c):
        passes += 1
        assert passes <= m
        H = max(map(abs, c))
        p = tuple((-1 if t < 0 else 1) * (L*abs(t)//H) for t in c)
        assert max(map(abs, p)) == L
        assert all(abs(L*x - H*y) < H for x, y in zip(c, p))
        x0 = ask(p)
        assert all(dot(p, x0) - dot(p, x) <= m for x in goal)
        rows, cols, D, chosen = eye.copy(), eye.copy(), 1, []
        while True:
            T = C ** (6*len(chosen) + 1)
            B = C**4 * T
            assert set(chosen) < active
            assert all(abs(dot(rows[j], p)) <= T for j in chosen)
            # Charge every signed probe, even after finding a violation.
            violation = None
            for j, v in enumerate(cols):
                for sign in (-1, 1):
                    r = tuple(a + sign*B*t for a, t in zip(p, v))
                    y = ask(r)
                    if violation is None and j in active and j not in chosen:
                        if dot(r, y) > dot(r, x0):
                            violation = j, tuple(a - b0 for a, b0 in zip(y, x0))
            if violation is None:
                break
            j, d = violation
            stats["pivots"] += 1
            stats["nonunit divisions"] += int(abs(D) > 1)
            D, cols = pivot(D, cols, j, d)
            rows[j] = d
            chosen.append(j)
            assert D == det([[rows[i][a] for a in chosen] for i in chosen])
            assert all(dot(row, v) == (D if i == k else 0)
                       for i, row in enumerate(rows) for k, v in enumerate(cols))
            assert all(abs(x) <= factorial(m) for v in cols for x in v)

        def project(z):
            products = [(cols[i], dot(rows[i], z)) for i in chosen]
            return tuple((1 if D > 0 else -1) * sum(v[k]*a for v, a in products)
                         for k in indices)

        # Compare the exposed family with the intersection of all free
        # normal equalities, independently of the packed objective.
        free = active.difference(chosen)
        survivors = {x for x in current if all(dot(cols[j], x) == dot(cols[j], x0)
                                                for j in free)}
        b = pack(tuple(abs(D)*a - t for a, t in zip(p, project(p))))
        c, active, factor = project(c), set(chosen), factor*abs(D)
        assert all(c[j] == 0 for j in indices if j not in active)
        current = face(xs, b)
        assert goal <= current == survivors and x0 in current
        assert all(dot(c, x) - dot(c, x0) == factor*(dot(w, x) - dot(w, x0))
                   for x in current)

    assert calls <= (1 + 2*m*(m+1))*m
    assert current == goal
    stats["passes"] += passes
    stats["tied optima"] += int(len(goal) > 1)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all checks are enabled.")
    rng, stats = Random(51317), Counter()
    for m in range(4):
        cube = list(product((0, 1), repeat=m))
        for mask in range(1 << len(cube)):
            xs = [x for i, x in enumerate(cube) if mask >> i & 1]
            for w in product((-1, 0, 1), repeat=m):
                rng.shuffle(xs)
                check(xs, w, stats)
                stats["exhaustive"] += 1

    # A determinant of magnitude two is followed by another pivot.
    before = stats["nonunit divisions"]
    check([(0, 0, 0, 0, 0), (1, 1, 0, 0, 0), (0, 1, 1, 0, 0),
           (1, 0, 1, 0, 0), (0, 0, 0, 1, 0)], (0, 0, 0, 0, 1), stats)
    assert stats["nonunit divisions"] > before
    for _ in range(400):
        m = rng.randrange(1, 8)
        cube = list(product((0, 1), repeat=m))
        xs = rng.sample(cube, rng.randrange(len(cube) + 1))
        # The scale ratio exceeds L by more than 2^1024 in every dimension.
        gap = 2 ** ((m+2)**2 * (6*m+4) + 1025)
        w = tuple(sum(rng.randrange(-1, 2) * q for q in (1, gap, gap**2))
                  for _ in range(m))
        check(xs, w, stats)
        stats["random"] += 1

    assert stats["exhaustive"] == 7070
    print("All checks passed for 7,070 exhaustive cases, one determinant test"
          " and 400 random cases.")
    for key in ("empty", "tied optima", "passes", "pivots", "nonunit divisions"):
        print(f"{key} = {stats[key]}")


if __name__ == "__main__":
    main()
