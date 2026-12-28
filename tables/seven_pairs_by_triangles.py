"""Proposition 4.6, first program: three triangles from four early pairs and one late agent (RS).

The agents are the pairs {0,1}, {2,3}, ..., M of them, in the pair order. A choice
consists of four of the first M-1 pairs and one member of the last pair: nine
agents. The formula describes all IMB profiles in which every partition of every
choice into three triangles has a block. Its variables say
  P[x,a,b]   agent x prefers a to b (with clauses for transitivity),
  a gain     x prefers one pair of agents to another one under RS,
  a swap     both agents of a swap gain,
  a block    two given triangles block, that is, one of their nine swaps does.
There is one clause for each partition: two of its triangles block. UNSAT: in
every IMB profile some choice has an RS-stable partition. SAT: a profile without
such a choice; it is then tested directly from the definition.

The two members of the last pair are never chosen together. So their rankings of
each other play no role and are left out of the formula. Exchanging their names
is a symmetry, so agent 0 is assumed to prefer the first one.

usage: python seven_pairs_by_triangles.py M
"""
import itertools
import sys
import time

from pysat.solvers import Solver

SOLVER = 'cadical195'


def triangle_partitions(agents):
    if not agents:
        yield ()
        return
    first, others = agents[0], agents[1:]
    for two in itertools.combinations(others, 2):
        for rest in triangle_partitions([a for a in others if a not in two]):
            yield ((first,) + two,) + rest


def choices(M):
    for four in itertools.combinations(range(M - 1), 4):
        for late in (2 * M - 2, 2 * M - 1):
            yield [a for p in four for a in (2 * p, 2 * p + 1)] + [late]


class Formula:
    def __init__(self, M):
        self.n = n = 2 * M
        self.nv, self.clauses, self.P = 0, [], {}
        self.gain_var, self.block_var = {}, {}
        P, C = self.P, self.clauses
        self.others = [[a for a in range(n) if a != x and not (x >= n - 2 and a >= n - 2)] for x in range(n)]
        for x in range(n):
            for a, b in itertools.combinations(self.others[x], 2):
                P[x, a, b] = self.new()
                P[x, b, a] = -P[x, a, b]
            for a, b, c in itertools.combinations(self.others[x], 3):
                C.append([-P[x, a, b], -P[x, b, c], P[x, a, c]])
                C.append([P[x, a, b], P[x, b, c], -P[x, a, c]])
            if x < n - 2:                               # the partner is better than all later agents
                for a in self.others[x]:
                    if a // 2 > x // 2:
                        C.append([P[x, x ^ 1, a]])
        C.append([P[0, n - 2, n - 1]])                  # the names in the last pair
        self.partitions = 0
        for chosen in choices(M):
            for S, T, U in triangle_partitions(chosen):
                C.append([self.block(S, T), self.block(S, U), self.block(T, U)])
                self.partitions += 1

    def new(self):
        self.nv += 1
        return self.nv

    def gain(self, x, old, new):
        """variable that implies: x prefers the pair new to the pair old under RS"""
        key = (x, old, new)
        if key not in self.gain_var:
            g = self.gain_var[key] = self.new()
            P = self.P
            for a in old:                               # some new neighbour is better than a
                self.clauses.append([-g] + [P[x, b, a] for b in new])
            for b in new:                               # b is better than some old neighbour
                self.clauses.append([-g] + [P[x, b, a] for a in old])
        return self.gain_var[key]

    def block(self, S, T):
        """variable that implies: the triangles S and T block"""
        if S > T:
            S, T = T, S
        if (S, T) not in self.block_var:
            v = self.block_var[S, T] = self.new()
            swaps = []
            for x in S:
                for y in T:
                    X = tuple(a for a in S if a != x)
                    Y = tuple(b for b in T if b != y)
                    w = self.new()
                    self.clauses.append([-w, self.gain(x, X, Y)])
                    self.clauses.append([-w, self.gain(y, Y, X)])
                    swaps.append(w)
            self.clauses.append([-v] + swaps)
        return self.block_var[S, T]

    def rankings(self, model):
        true = set(v for v in model if v > 0)
        better = lambda x, a, b: (self.P[x, a, b] in true) if a < b else (self.P[x, b, a] not in true)
        out = []
        for x in range(self.n):
            o = self.others[x]
            order = sorted(o, key=lambda a: sum(better(x, b, a) for b in o if b != a))
            out.append(order + ([x ^ 1] if x >= self.n - 2 else []))
        return out


def direct_test(rankings, M):
    """from the definitions, without the formula: (IMB holds, partitions, RS-stable ones)"""
    n = len(rankings)
    assert all(sorted(r + [x]) == list(range(n)) for x, r in enumerate(rankings))
    imb = all(rankings[x].index(x ^ 1) < rankings[x].index(z) for x in range(n) for z in range(x // 2 * 2 + 2, n))

    def prefers(x, new, old):
        a, b = sorted(rankings[x].index(z) for z in new), sorted(rankings[x].index(z) for z in old)
        return a[0] < b[0] and a[1] < b[1]

    def blocks(S, T):
        return any(prefers(x, T - {y}, S - {x}) and prefers(y, S - {x}, T - {y}) for x in S for y in T)

    total = stable = 0
    for chosen in choices(M):
        for p in triangle_partitions(chosen):
            total += 1
            stable += not any(blocks(set(S), set(T)) for S, T in itertools.combinations(p, 2))
    return imb, total, stable


def main():
    M = int(sys.argv[1])
    start = time.time()
    F = Formula(M)
    print('%d pairs: choices %d, partitions %d, variables %d, clauses %d'
          % (M, len(list(choices(M))), F.partitions, F.nv, len(F.clauses)), flush=True)
    with Solver(name=SOLVER, bootstrap_with=F.clauses) as solver:
        sat = solver.solve()
        rankings = F.rankings(solver.get_model()) if sat else None
    if not sat:
        print('%d pairs, %s: UNSAT, some choice always has a stable partition; %.0f s' % (M, SOLVER, time.time() - start))
        return
    print('%d pairs, %s: SAT, a profile without such a choice; %.0f s' % (M, SOLVER, time.time() - start))
    for x, r in enumerate(rankings):
        print('  %d: %s' % (x, ' '.join(map(str, r))))
    print('direct test: IMB %s, partitions %d, RS-stable among them %d' % direct_test(rankings, M))


if __name__ == '__main__':
    main()
