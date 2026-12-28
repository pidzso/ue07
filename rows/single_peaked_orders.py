"""Path, single-peaked profiles on the axis 0, 1, ..., N-1: is some RS-stable order always there?

A refinement loop. The formula says "the profile is single-peaked, and every order
of the list has a pair that blocks". Its solution is a profile; a depth-first
search looks for stable orders of this profile and adds them to the list. The loop
ends when there is no solution (every single-peaked profile has a stable order in
the list) or when a profile has no stable order (all orders are searched).
Single-peakedness is written as: of three agents on the axis the middle one is
never the worst.

usage: python single_peaked_orders.py N [N ...] [control]
  control   only the orders from agent 0 to agent N-1 (the ends of the axis at the two
            ends of the path): this must fail
"""
import itertools
import random
import sys
import time

from pysat.solvers import Solver


class Search:
    def __init__(self, n, control):
        self.n, self.control = n, control
        self.S, self.nv = Solver('cadical153'), 0
        self.P, self.G, self.B = {}, {}, {}
        for i in range(n):
            others = [j for j in range(n) if j != i]
            for a, b in itertools.combinations(others, 2):
                self.P[i, a, b] = self.new()            # i prefers a to b
                self.P[i, b, a] = -self.P[i, a, b]
            for a, b, c in itertools.permutations(others, 3):
                self.S.add_clause([-self.P[i, a, b], -self.P[i, b, c], self.P[i, a, c]])
            for a, b, c in itertools.combinations(others, 3):
                self.S.add_clause([self.P[i, b, a], self.P[i, b, c]])

    def new(self):
        self.nv += 1
        return self.nv

    def neighbours(self, a, k):
        return [a[j] for j in (k - 1, k + 1) if 0 <= j < self.n]

    # ---------- clauses ----------
    def gain(self, i, old, new):
        """literal that implies: i gains when old is replaced by new; None if impossible"""
        old, new = tuple(sorted(old)), tuple(sorted(new))
        key = (i, old, new)
        if key not in self.G:
            P, common = self.P, set(old) & set(new)
            X, Y = sorted(set(old) - common), sorted(set(new) - common)
            if not X:
                self.G[key] = None
            elif len(X) == 1:
                self.G[key] = P[i, Y[0], X[0]]
            else:                                       # m says which new one replaces which old one
                r = self.G[key] = self.new()
                m = self.new()
                for lit, x, y in ((-m, X[0], Y[0]), (-m, X[1], Y[1]), (m, X[1], Y[0]), (m, X[0], Y[1])):
                    self.S.add_clause([-r, lit, P[i, y, x]])
        return self.G[key]

    def forbid(self, a):
        """clause: some two agents of the order a block"""
        clause = []
        for p, q in itertools.combinations(range(self.n), 2):
            x, y, X, Y = a[p], a[q], self.neighbours(a, p), self.neighbours(a, q)
            if len(X) != len(Y):
                continue
            g = self.gain(x, X, [y if t == x else t for t in Y])
            h = self.gain(y, Y, [x if t == y else t for t in X])
            if g is None or h is None:
                continue
            key = (min(g, h), max(g, h))
            if key not in self.B:
                v = self.B[key] = self.new()
                self.S.add_clause([-v, g])
                self.S.add_clause([-v, h])
            clause.append(self.B[key])
        self.S.add_clause(clause)

    # ---------- a given profile ----------
    def ranks(self):
        true, n = set(self.S.get_model()), self.n
        return [[sum(self.P[i, b, a] in true for b in range(n) if b not in (i, a)) if a != i else -1
                 for a in range(n)] for i in range(n)]

    def blocks(self, R, a, p, q):
        def gains(r, old, new):
            if len(old) != len(new):
                return False
            old, new = sorted(r[t] for t in old), sorted(r[t] for t in new)
            return old != new and all(x <= y for x, y in zip(new, old))
        x, y, X, Y = a[p], a[q], self.neighbours(a, p), self.neighbours(a, q)
        return (gains(R[x], X, [y if t == x else t for t in Y]) and
                gains(R[y], Y, [x if t == y else t for t in X]))

    def stable_orders(self, R, want, limit):
        """up to `want` stable orders; at most `limit` nodes; the search is complete if the limit is not met"""
        n, out, count = self.n, [], 0

        def rec(a, rest):
            nonlocal count
            if len(out) >= want or count > limit:
                return
            count += 1
            q = len(a) - 2                              # the last agent with both neighbours known
            if q >= 2:
                y, Y = a[q], (a[q - 1], a[q + 1])
                for p in range(1, q):
                    x, X = a[p], (a[p - 1], a[p + 1])
                    new_x = sorted(R[x][y if t == x else t] for t in Y)
                    new_y = sorted(R[y][x if t == y else t] for t in X)
                    old_x, old_y = sorted(R[x][t] for t in X), sorted(R[y][t] for t in Y)
                    if (new_x != old_x and new_x[0] <= old_x[0] and new_x[1] <= old_x[1] and
                            new_y != old_y and new_y[0] <= old_y[0] and new_y[1] <= old_y[1]):
                        return
            if not rest:
                if not any(self.blocks(R, a, i, j) for i, j in itertools.combinations(range(n), 2)):
                    out.append(tuple(a))
                return
            L = list(rest)
            random.shuffle(L)
            if random.random() < .7:
                L.sort(key=lambda y: R[a[-1]][y])
            for y in L:
                if not (self.control and y == n - 1 and len(L) > 1):
                    rec(a + [y], rest - {y})
        for f in [0] if self.control else random.sample(range(n), n):
            rec([f], frozenset(range(n)) - {f})
        return out, count <= limit

    def run(self):
        rounds, orders = 0, 0
        while self.S.solve():
            rounds += 1
            R, found = self.ranks(), set()
            for _ in range(8):
                found |= set(self.stable_orders(R, 1, 1500)[0])
            if not found:
                more, complete = self.stable_orders(R, 3, 10 ** 8)
                found = set(more)
                if not found:
                    assert complete
                    return R, rounds, orders
            for a in found:
                self.forbid(a)
            orders += len(found)
        return None, rounds, orders


if __name__ == '__main__':
    control = 'control' in sys.argv
    for n in [int(a) for a in sys.argv[1:] if a.isdigit()]:
        random.seed(1)
        t0 = time.time()
        s = Search(n, control)
        R, rounds, orders = s.run()
        kind = 'orders from agent 0 to agent n-1' if control else 'all orders'
        print(f'n {n} single-peaked, {kind}:', 'FAILS' if R else 'UNSAT, a stable order always exists',
              f'; rounds {rounds} orders in the list {orders} time {time.time() - t0:.0f} s', flush=True)
        if R:
            alls = [a for a in itertools.permutations(range(n)) if not control or (a[0], a[-1]) == (0, n - 1)]
            good = sum(not any(s.blocks(R, a, p, q) for p, q in itertools.combinations(range(n), 2)) for a in alls)
            print('  profile (best first)', [sorted((j for j in range(n) if j != i), key=lambda j: R[i][j])
                                             for i in range(n)], f'; stable among these {len(alls)} orders: {good}')
