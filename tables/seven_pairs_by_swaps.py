"""Proposition 4.6, second program: three triangles from four early pairs and one late agent (RS).

Shares no code with seven_pairs_by_triangles.py. M pairs {0,1}, {2,3}, ... in the
pair order; a choice is four of the first M-1 pairs and one member of the last
pair. The formula has a variable for each single swap and none for pairs of
triangles: the clause of a partition lists the 27 swaps between its triangles.
UNSAT: in every IMB profile some choice has an RS-stable partition. SAT: a
profile without such a choice; it is then tested directly from the definition.

Agent 0 is assumed to prefer the first member of each other pair to the second
one, since the names inside a pair can be exchanged. The option nonames drops
this assumption.

usage: python seven_pairs_by_swaps.py M [solver=NAME] [nonames]      (default solver cadical153)
"""
import functools
import itertools
import sys
import time

from pysat.solvers import Solver


def split_in_threes(agents):
    agents = list(agents)
    if not agents:
        yield []
        return
    a = agents[0]
    for c in itertools.combinations(agents[1:], 2):
        for p in split_in_threes([z for z in agents[1:] if z not in c]):
            yield [(a,) + c] + p


def build(M, names):
    """clauses, the comparison literal o(i, a, b), the list of choices, the number of partitions"""
    n = 2 * M
    clauses, count, order, gain, swap = [], itertools.count(1), {}, {}, {}
    for i in range(n):
        for a, b in itertools.combinations([z for z in range(n) if z != i], 2):
            order[i, a, b] = next(count)

    def o(i, a, b):                                     # i prefers a to b
        return order[i, a, b] if a < b else -order[i, b, a]

    for i in range(n):
        for a, b, c in itertools.combinations([z for z in range(n) if z != i], 3):
            clauses.append([-o(i, a, b), -o(i, b, c), o(i, a, c)])
            clauses.append([o(i, a, b), o(i, b, c), -o(i, a, c)])
        for z in range(2 * (i // 2) + 2, n):
            clauses.append([o(i, i ^ 1, z)])

    def g(i, new, old):                                 # implies: i gains by new for old
        if (i, new, old) not in gain:
            v = gain[i, new, old] = next(count)
            for q in old:
                clauses.append([-v] + [o(i, w, q) for w in new])
            for w in new:
                clauses.append([-v] + [o(i, w, q) for q in old])
        return gain[i, new, old]

    def s(i, old, j, new):                              # implies: i and j gain when they swap
        key = (i, old, j, new) if i < j else (j, new, i, old)
        if key not in swap:
            v = swap[key] = next(count)
            clauses.append([-v, g(i, new, old)])
            clauses.append([-v, g(j, old, new)])
        return swap[key]

    chosen = [[z for t in c for z in (2 * t, 2 * t + 1)] + [n - 2 + h]
              for c in itertools.combinations(range(M - 1), 4) for h in (0, 1)]
    partitions = 0
    for A in chosen:
        for p in split_in_threes(A):
            partitions += 1
            clauses.append([s(i, tuple(z for z in X if z != i), j, tuple(z for z in Y if z != j))
                            for X, Y in itertools.combinations(p, 2) for i in X for j in Y])
    if names:
        for t in range(1, M):
            clauses.append([o(0, 2 * t, 2 * t + 1)])
    return clauses, o, chosen, partitions, next(count) - 1


def decode(n, o, model):
    true = set(l for l in model if l > 0)
    holds = lambda l: l in true if l > 0 else -l not in true
    return [sorted([z for z in range(n) if z != i],
                   key=functools.cmp_to_key(lambda a, b: -1 if holds(o(i, a, b)) else 1)) for i in range(n)]


def recount(profile, chosen):
    """from the definition: checks the pair order and counts the RS-stable partitions of all choices"""
    n = len(profile)
    rank = [{a: t for t, a in enumerate(p)} for p in profile]
    assert all(rank[i][i ^ 1] < rank[i][z] for i in range(n) for z in range(2 * (i // 2) + 2, n))

    def gains(i, new, old):
        a, b = sorted(rank[i][z] for z in new), sorted(rank[i][z] for z in old)
        return all(x < y for x, y in zip(a, b))

    def has_block(p):
        for X, Y in itertools.combinations(p, 2):
            for i in X:
                for j in Y:
                    x, y = [z for z in X if z != i], [z for z in Y if z != j]
                    if gains(i, y, x) and gains(j, x, y):
                        return True
        return False

    return sum(not has_block(p) for A in chosen for p in split_in_threes(A))


def main():
    M, name, names = int(sys.argv[1]), 'cadical153', True
    for a in sys.argv[2:]:
        if a.startswith('solver='):
            name = a[7:]
        elif a == 'nonames':
            names = False
        else:
            sys.exit('unknown argument ' + a)
    start = time.time()
    clauses, o, chosen, partitions, variables = build(M, names)
    print('%d pairs%s: choices %d, partitions %d, variables %d, clauses %d'
          % (M, '' if names else ', nonames', len(chosen), partitions, variables, len(clauses)), flush=True)
    with Solver(name=name, bootstrap_with=clauses) as solver:
        if solver.solve():
            print('%d pairs, %s: SAT, a profile without a stable choice; %.0f s' % (M, name, time.time() - start))
            profile = decode(2 * M, o, solver.get_model())
            for i, p in enumerate(profile):
                print('  %d: %s' % (i, ' '.join(map(str, p))))
            print('recount from the definition: RS-stable partitions %d of %d' % (recount(profile, chosen), partitions))
        else:
            print('%d pairs, %s: UNSAT, some choice always has a stable partition; %.0f s'
                  % (M, name, time.time() - start))


if __name__ == '__main__':
    main()
