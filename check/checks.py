"""Exact low-dimensional tests for the walk and section counts. No packages needed."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import gcd


@lru_cache(None)
def span(*rows):
    """Canonical integer rows spanning the rational row space."""
    basis = {}
    for row in rows:
        for p in sorted(basis):
            if row[p]:
                row = cancel(row, basis[p], p)
        if any(row):
            p = next(i for i, x in enumerate(row) if x)
            row = normalize(row)
            for q in basis:
                if basis[q][p]:
                    basis[q] = cancel(basis[q], row, p)
            basis[p] = row
    return tuple(basis[p] for p in sorted(basis))


def normalize(row):
    g = gcd(*row)
    if not g:
        return row
    if next(v for v in row if v) < 0:
        g = -g
    return tuple(v // g for v in row)


def cancel(row, pivot, p):
    return normalize(tuple(pivot[p]*x - row[p]*y for x, y in zip(row, pivot)))


def simplex(d):
    return [tuple(int(i == j) for j in range(d)) for i in range(d+1)]


def faces(n):
    # A convex n-gon on a parabola times a four-simplex.
    P = [(t, t*t) for t in range(n)]
    Q = simplex(4)
    interval = [(P[i-1], P[i]) for i in range(n)]
    out = [[], [], []]
    for i, parts in enumerate(([(p,) for p in P], interval, [P])):
        for j in range(3-i):
            for X, Y in product(parts, combinations(Q, j+1)):
                out[i+j].append(frozenset((1,)+p+q for p, q in product(X, Y)))
    return out[1], out[2]


def test(n, partial):
    edges, polygons = faces(n)
    L = {x: span(*sorted(x)) for x in edges+polygons}
    assert all(len(L[x]) == 2 for x in edges)
    assert all(len(L[x]) == 3 for x in polygons)
    sides = {x: [a for a in edges if a <= x] for x in polygons}
    if partial:
        for i, x in enumerate(polygons):
            if len(x) >= 4:
                sides[x].pop(i % len(x))
    star = defaultdict(set)
    for x, selected in sides.items():
        assert 4*len(selected) >= 3*len(x)
        for a in selected:
            star[a].add(x)

    paths = Counter()
    for y in polygons:
        for a, b in product(sides[y], repeat=2):
            if a == b:
                continue
            for x in star[a] - {y}:
                old = span(*L[x], *L[y])
                assert len(old) == 4
                for z in star[b]:
                    if len(span(*old, *L[z])) > 4:
                        assert len(span(*L[x], *L[z])) == 5
                        paths[x, z] += 1
    assert max(paths.values()) <= 4

    # Each entry is a full five-space W=a+Y. Verify the local and repeated
    # section charges before peeling, using all polygons in this test family.
    sections = rich = 0
    for a in star:
        groups = defaultdict(list)
        for y in polygons:
            w = span(*L[a], *L[y])
            if len(w) == 5:
                groups[w].append(y)
        charge = Counter()
        for w, ys in groups.items():
            sections += 1
            U = {c for y in ys for c in sides[y]}
            assert sum(len(y) for y in ys) <= 12*len(U)
            X = [x for x in star[a] if span(*w, *L[x]) == w]
            if len(X) < 3:
                continue
            rich += 1
            for c in U:
                h = span(*L[a], *L[c])
                assert len(h) == 4
                fixed = [x for x in X if span(*h, *L[x]) == h]
                assert len(fixed) <= 2
                assert all(span(*L[x], *L[c]) == w for x in X if x not in fixed)
                charge[c] += len(X)
        assert all(k <= 3*len(star[a]) for k in charge.values())
    print(n, 'partial' if partial else 'full', len(star), len(polygons),
          sum(paths.values()), max(paths.values()), sections, rich)
    span.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    print("n selection edges polygons walks max_per_pair sections rich_sections")
    for n in (4, 7):
        for partial in (False, True):
            test(n, partial)
    assert 64*292*4**4 == 4784128 >= 16**5
    assert 600*599//2 + 1 == 179701
    assert 2*432*4*3 == 10368
    print("All checks passed.")
