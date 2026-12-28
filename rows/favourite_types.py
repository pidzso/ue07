"""Favourite maps on n agents up to isomorphism (module of path_types_full.py).

A favourite map f sends every agent to its favourite; it has no fixed point.
The maps are built from rooted trees, cyclic sequences of trees (the connected
components) and multisets of components. Self-check: the sum of n!/|Aut| over
the types must be (n-1)^n, the number of all maps without fixed points.

usage: python favourite_types.py N [N ...] [skip=FILE]
  with skip=FILE (one map per line) the types of the file are compared with the
  types in which no cycle of the map is longer than 2
"""
import sys
from functools import lru_cache
from math import factorial


def favourite_types(n):
    """one map (a tuple) for each isomorphism type"""
    trees = []                          # (size, indices of the subtrees)

    @lru_cache(None)
    def forests(m, top):                # multisets of trees with m nodes, indices <= top
        if m == 0:
            return [()]
        out = []
        for k in range(min(top, len(trees) - 1), -1, -1):
            if trees[k][0] <= m:
                out += [(k,) + g for g in forests(m - trees[k][0], k)]
        return out

    for s in range(1, n):
        forests.cache_clear()
        trees += [(s, g) for g in forests(s - 1, len(trees) - 1)]

    def aut_tree(k):
        r, g = 1, trees[k][1]
        for x in set(g):
            r *= aut_tree(x) ** g.count(x) * factorial(g.count(x))
        return r

    def sequences(total, length):
        if length == 0:
            if total == 0:
                yield ()
            return
        for k, (s, _) in enumerate(trees):
            if s <= total - (length - 1):
                for r in sequences(total - s, length - 1):
                    yield (k,) + r

    comps = []                          # (size, trees along the cycle, |Aut|)
    for s in range(2, n + 1):
        for length in range(2, s + 1):
            for w in sequences(s, length):
                rot = [w[i:] + w[:i] for i in range(length)]
                if w == min(rot):
                    a = rot.count(w)
                    for x in w:
                        a *= aut_tree(x)
                    comps.append((s, w, a))

    def multisets(m, top):
        if m == 0:
            yield ()
            return
        for k in range(top, -1, -1):
            if comps[k][0] <= m:
                for r in multisets(m - comps[k][0], k):
                    yield (k,) + r

    maps, orbit_sum = [], 0
    for M in multisets(n, len(comps) - 1):
        f, aut = [], 1

        def put(k, parent):
            me = len(f)
            f.append(parent)
            for c in trees[k][1]:
                put(c, me)
            return me

        for x in set(M):
            aut *= comps[x][2] ** M.count(x) * factorial(M.count(x))
        for x in M:
            roots = [put(k, -1) for k in comps[x][1]]
            for i, v in enumerate(roots):
                f[v] = roots[(i + 1) % len(roots)]
        assert len(f) == n and all(0 <= y < n and y != i for i, y in enumerate(f))
        assert factorial(n) % aut == 0
        orbit_sum += factorial(n) // aut
        maps.append(tuple(f))
    assert orbit_sum == (n - 1) ** n
    return maps


def longest_cycle(f):
    best = 0
    for x in range(len(f)):
        y, k = f[x], 1
        while y != x and k <= len(f):
            y, k = f[y], k + 1
        if y == x:
            best = max(best, k)
    return best


def read_types(name):
    with open(name) as h:
        return [tuple(map(int, line.split(','))) for line in h if line.strip()]


if __name__ == '__main__':
    skip = [a[5:] for a in sys.argv[1:] if a.startswith('skip=')]
    for n in [int(a) for a in sys.argv[1:] if not a.startswith('skip=')]:
        maps = favourite_types(n)
        short = [f for f in maps if longest_cycle(f) <= 2]
        print(f'n {n} types {len(maps)}, orbit sum = (n-1)^n; types without a cycle longer than 2: {len(short)}')
        for name in skip:
            left = read_types(name)
            if len(left[0]) != n:
                continue
            assert set(left) <= set(maps) and len(set(left)) == len(left)
            print(f'  left out by {name}: {len(left)}, other types: {len(maps) - len(left)}; '
                  f'left out without a cycle longer than 2: {len(set(left) & set(short))}')
