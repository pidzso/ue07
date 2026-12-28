"""Cycle, narcissistic single-peaked profiles on the axis 1 < ... < N: is one of the
cyclic orders that consist of layers of sizes 1, 2, 3 always RS-stable?

The orders correspond to the compositions of N into parts 1, 2, 3; a layer of size
k is b+k-1, ..., b+1, b, where b is the lowest agent that is not seated yet. The
formula has a variable for each agent x and all a < x < b, "x prefers a to b",
the clauses that say that on each side of x the nearer agent is better, and for
each order the condition that some two agents block. UNSAT: every profile has a
stable order of this kind. SAT: a profile; each order is then tested directly on it.

usage: python cycle_layers_sat.py N0 N1 [solver=NAME] [sizes=1,2]
  every N from N0 to N1; sizes=1,2 (control): only layers of sizes 1 and 2
"""
import itertools
import sys
import time

from pysat.solvers import Solver

# formulas: TRUE, FALSE, ('v', x, a, b), ('n', x, a, b) for the negation, ('&', ...), ('|', ...)
TRUE, FALSE = ('T',), ('F',)


def join(op, neutral, absorbing, parts):
    parts = [f for f in parts if f != neutral]
    if absorbing in parts:
        return absorbing
    if not parts:
        return neutral
    return parts[0] if len(parts) == 1 else (op,) + tuple(parts)


def both(*parts):
    return join('&', TRUE, FALSE, parts)


def some(*parts):
    return join('|', FALSE, TRUE, parts)


def prefers(x, u, v):
    """x prefers u to v"""
    if u == v:
        return FALSE
    if (u < x) == (v < x):                              # the same side: the nearer one is better
        return TRUE if abs(u - x) < abs(v - x) else FALSE
    return ('v', x, u, v) if u < x else ('n', x, v, u)


def gain(x, new, old):
    """x gains when its neighbours change from old to new (two lists of length 2)"""
    a = [u for u in new if u not in old]
    c = [u for u in old if u not in new]
    if not a:
        return FALSE
    if len(a) == 1:
        return prefers(x, a[0], c[0])
    return some(both(prefers(x, a[0], c[0]), prefers(x, a[1], c[1])),
                both(prefers(x, a[0], c[1]), prefers(x, a[1], c[0])))


def block(o, i, j):
    """the agents at the places i and j of the cyclic order o block"""
    n, x, y = len(o), o[i], o[j]
    if n == 3:                                          # every trade keeps all neighbourhoods
        return FALSE
    X, Y = [o[i - 1], o[(i + 1) % n]], [o[j - 1], o[(j + 1) % n]]
    return both(gain(x, [y if u == x else u for u in Y], X),
                gain(y, [x if u == y else u for u in X], Y))


class Formula:
    def __init__(self, n, solver):
        self.S, self.n, self.nv, self.var, self.name = Solver(name=solver), n, 0, {}, {}
        for x in range(1, n + 1):
            for a in range(1, x):
                for b in range(x + 1, n + 1):
                    self.var[x, a, b] = self.new()
            for a in range(1, x):
                for b in range(x + 1, n + 1):
                    v = self.var[x, a, b]
                    if a + 1 < x:
                        self.S.add_clause([-v, self.var[x, a + 1, b]])
                    if b < n:
                        self.S.add_clause([-v, self.var[x, a, b + 1]])

    def new(self):
        self.nv += 1
        return self.nv

    def literal(self, f):
        """a literal that implies f"""
        if f[0] == 'v':
            return self.var[f[1:]]
        if f[0] == 'n':
            return -self.var[f[1:]]
        if f not in self.name:
            z = self.name[f] = self.new()
            if f == FALSE:
                self.S.add_clause([-z])
            elif f[0] == '&':
                for g in f[1:]:
                    self.S.add_clause([-z, self.literal(g)])
            elif f[0] == '|':
                self.S.add_clause([-z] + [self.literal(g) for g in f[1:]])
        return self.name[f]

    def require(self, f):
        self.S.add_clause([self.literal(g) for g in f[1:]] if f[0] == '|' else [self.literal(f)])

    def profile(self):
        true, P = set(self.S.get_model()), {}
        for x in range(1, self.n + 1):
            left, right, P[x] = list(range(x - 1, 0, -1)), list(range(x + 1, self.n + 1)), []
            while left and right:
                P[x].append((left if self.var[x, left[0], right[0]] in true else right).pop(0))
            P[x] += left + right
        return P


def is_stable(P, o):
    """direct test of a profile given by lists: every pair trades places"""
    n, rank = len(o), {x: {u: i for i, u in enumerate(P[x])} for x in P}

    def gains(p, x, q, y, new):
        old = sorted(rank[x][u] for u in (o[p - 1], o[(p + 1) % n]))
        now = sorted(rank[x][u] for u in (new[q - 1], new[(q + 1) % n]))
        return old != now and all(a <= b for a, b in zip(now, old))
    for i, j in itertools.combinations(range(n), 2):
        new = list(o)
        new[i], new[j] = o[j], o[i]
        if gains(i, o[i], j, o[j], new) and gains(j, o[j], i, o[i], new):
            return False
    return True


def layered_orders(n, sizes, start=1):
    if start > n:
        yield []
    for k in sizes:
        if start + k - 1 <= n:
            for rest in layered_orders(n, sizes, start + k):
                yield list(range(start + k - 1, start - 1, -1)) + rest


if __name__ == '__main__':
    opt = dict(a.split('=') for a in sys.argv[3:])
    solver = opt.get('solver', 'glucose4')
    sizes = tuple(map(int, opt.get('sizes', '1,2,3').split(',')))
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        t0, F, orders = time.time(), Formula(n, solver), list(layered_orders(n, sizes))
        for o in orders:
            F.require(some(*[block(o, i, j) for i, j in itertools.combinations(range(n), 2)]))
        r = F.S.solve()
        print(f'n {n} layers {sizes} cyclic orders {len(orders)} {solver}',
              'SAT, a profile without such a stable order' if r else 'UNSAT, one of them is always stable',
              f'; time {time.time() - t0:.0f} s', flush=True)
        if r:
            P = F.profile()
            print('  profile', P, '; direct test: stable orders of this kind:', sum(is_stable(P, o) for o in orders))
