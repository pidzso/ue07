"""Proposition 5.5, second program: nine agents, arbitrary rankings, three triangles (FG).

Shares no code with nine_agents_two_favourites.py. Only the first favourite of
each agent is prescribed: one case for each map of nine agents to themselves
without fixed points, up to isomorphism. That no triple is 2-closed (each member
has one of its two favourites in the triple) is part of the formula; if there is
such a triple, a stable partition exists by hand (Section 5.3). Each case is
split by the second favourites of the two agents that are the first favourite of
most agents: 49 formulas. UNSAT for all of them: every profile has a stable
partition into three triangles. SAT: a profile without one; it is tested directly.

usage: python nine_agents_first_favourites.py [part=I/K] [partitions=K]
  part=I/K       only the maps with the places I, I+K, I+2K, ... in the list
  partitions=K   control: only the first K of the 280 partitions must have a block;
                 the program must find a profile, and stops at the first one
"""
import sys
import time
from collections import Counter
from itertools import combinations, product
from math import factorial

from pysat.solvers import Solver

N = 9
SOLVER = 'glucose4'


# ---------- maps without fixed points, up to isomorphism ----------
def code(f):
    """a name of the isomorphism type of the map f, and the number of its automorphisms"""
    n = len(f)
    cyclic = set(range(n))
    for _ in range(n):
        cyclic = {f[x] for x in cyclic}
    children = [[] for _ in f]
    for x in range(n):
        if x not in cyclic:
            children[f[x]].append(x)
    automorphisms = 1

    def tree(x):
        nonlocal automorphisms
        below = sorted(tree(y) for y in children[x])
        for m in Counter(below).values():
            automorphisms *= factorial(m)
        return '(' + ''.join(below) + ')'

    components, seen = [], set()
    for x in sorted(cyclic):
        if x in seen:
            continue
        cycle = [x]
        while f[cycle[-1]] != x:
            cycle.append(f[cycle[-1]])
        seen |= set(cycle)
        trees = [tree(y) for y in cycle]
        turns = [tuple(trees[i:] + trees[:i]) for i in range(len(trees))]
        automorphisms *= turns.count(turns[0])
        components.append(min(turns))
    for m in Counter(components).values():
        automorphisms *= factorial(m)
    return tuple(sorted(components)), automorphisms


def cycle_lengths(n, least=2):
    if n == 0:
        yield []
    for k in range(least, n + 1):
        for rest in cycle_lengths(n - k, k):
            yield [k] + rest


def favourite_maps(n):
    """one map for each type; a map with a vertex outside the image arises from one with fewer vertices"""
    level = {}
    for m in range(2, n + 1):
        new = {}
        for f in level.values():
            for z in range(m - 1):
                new.setdefault(code(f + (z,))[0], f + (z,))
        for lengths in cycle_lengths(m):
            f, s = [], 0
            for k in lengths:
                f += [s + (i + 1) % k for i in range(k)]
                s += k
            new.setdefault(code(tuple(f))[0], tuple(f))
        level = new
        # the numbers of labelled copies must add up to the number (m-1)^m of all maps
        assert sum(factorial(m) // code(f)[1] for f in level.values()) == (m - 1) ** m
    return [level[k] for k in sorted(level)]


# ---------- the formula ----------
def triples(agents):
    if not agents:
        yield []
        return
    for p in combinations(agents[1:], 2):
        for r in triples([a for a in agents[1:] if a not in p]):
            yield [(agents[0],) + p] + r


class Variables(dict):
    def __missing__(self, key):
        self[key] = len(self) + 1
        return self[key]


V = Variables()


def o(x, a, b):
    """literal: x prefers a to b"""
    return V[x, a, b] if a < b else -V[x, b, a]


def formula(partitions):
    clauses = []
    for x in range(N):
        for a, b, c in combinations([y for y in range(N) if y != x], 3):
            clauses.append([-o(x, a, b), -o(x, b, c), o(x, a, c)])
            clauses.append([o(x, a, b), o(x, b, c), -o(x, a, c)])
    done = set()

    def gain(x, new, old):
        key = ('gain', x, new, old)
        if key not in done:
            done.add(key)
            for b in new:
                for a in old:
                    clauses.append([-V[key], o(x, b, a)])
        return V[key]

    for number, S in enumerate(partitions):
        swaps = []
        for X, Y in combinations(S, 2):
            for x in X:
                for y in Y:
                    old_x, old_y = tuple(z for z in X if z != x), tuple(z for z in Y if z != y)
                    t = V['swap', number, x, y]
                    clauses.append([-t, gain(x, old_y, old_x)])
                    clauses.append([-t, gain(y, old_x, old_y)])
                    swaps.append(t)
        clauses.append(swaps)
    for x in range(N):                                  # V['top', x, y]: y is one of the two favourites of x
        others = [y for y in range(N) if y != x]
        for c in combinations(others, 3):               # at most two
            clauses.append([-V['top', x, y] for y in c])
        for c in combinations(others, N - 2):           # at least two
            clauses.append([V['top', x, y] for y in c])
        for y in others:
            for z in others:
                if y != z:
                    clauses.append([-V['top', x, y], V['top', x, z], o(x, y, z)])
    for a, b, c in combinations(range(N), 3):           # no triple is 2-closed
        for p, q, r in product((b, c), (a, c), (a, b)):
            clauses.append([-V['top', a, p], -V['top', b, q], -V['top', c, r]])
    return clauses


# ---------- the direct test ----------
def blocked(R, S):
    """from the definition: does the partition S have a block for the rankings R?"""
    for X, Y in combinations(S, 2):
        for x in X:
            for y in Y:
                old_x, old_y = [z for z in X if z != x], [z for z in Y if z != y]
                if all(R[x].index(b) < R[x].index(a) and R[y].index(a) < R[y].index(b) for a in old_x for b in old_y):
                    return True
    return False


def main():
    part, parts, used = 1, 1, None
    for a in sys.argv[1:]:
        if a.startswith('part='):
            part, parts = map(int, a[5:].split('/'))
        elif a.startswith('partitions='):
            used = int(a[11:])
        else:
            sys.exit('unknown argument ' + a)
    start = time.time()
    maps = favourite_maps(N)
    partitions = list(triples(list(range(N))))
    clauses = formula(partitions[:used])
    places = range(part - 1, len(maps), parts)
    print('maps without fixed points, up to isomorphism: %d, in this run %d; partitions in the formula: %d of %d'
          % (len(maps), len(places), len(partitions[:used]), len(partitions)), flush=True)
    unsat, shown = 0, time.time()
    for i in places:
        f = maps[i]
        first = [o(x, f[x], z) for x in range(N) for z in range(N) if z not in (x, f[x])]
        popular = sorted(range(N), key=lambda x: -f.count(x))[:2]
        with Solver(name=SOLVER, bootstrap_with=clauses) as solver:
            for second in product(*[[y for y in range(N) if y not in (x, f[x])] for x in popular]):
                if not solver.solve(assumptions=first + [V['top', x, y] for x, y in zip(popular, second)]):
                    continue
                true = set(v for v in solver.get_model() if v > 0)
                holds = lambda l: l in true if l > 0 else -l not in true
                R = [sorted([y for y in range(N) if y != x],
                            key=lambda a: sum(holds(o(x, b, a)) for b in range(N) if b not in (a, x))) for x in range(N)]
                print('SAT for the map %s, after %d maps without a solution; a profile:' % (f, unsat))
                for x, r in enumerate(R):
                    print('  %d: %s' % (x, ' '.join(map(str, r))))
                stable = [j for j, S in enumerate(partitions) if not blocked(R, S)]
                print('direct test: stable partitions %d of %d, among those of the formula %d'
                      % (len(stable), len(partitions), sum(j < len(partitions[:used]) for j in stable)))
                return
        unsat += 1
        if time.time() - shown > 60:
            shown = time.time()
            print('  %d maps done, %.0f s' % (unsat, shown - start), flush=True)
    print('part %d of %d, %s: UNSAT for %d of %d maps; %.0f s'
          % (part, parts, SOLVER, unsat, len(places), time.time() - start))


if __name__ == '__main__':
    main()
