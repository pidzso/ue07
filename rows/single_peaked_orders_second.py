"""Path, single-peaked profiles on the axis 0, 1, ..., N-1, second program.

Again a refinement loop, with another encoding and another search. For an agent x
and two places i < j among the other agents, the variable R(x,i,j) says that the
one at place j is better. Single-peaked means that R is monotone: R(x,i,j) implies
R(x,i-1,j) and R(x,i,j-1). These clauses have two literals, and transitivity
follows; for one agent the number of solutions, 2^(N-2), and the single-peakedness
of each solution are checked at the start. Stable orders of a profile are found by
trades of blocking pairs from random orders; if that fails, all orders are tried.

At the end a second solver (Glucose) decides the formula with the final list of
orders again, from the clauses. Control in the same run: with only the first 60
percent of the list the formula must have a solution (N >= 5), and all these orders
must be blocked in the profile that it gives.

usage: python single_peaked_orders_second.py N
"""
import itertools
import random
import sys
import time

from pysat.solvers import Solver

n = int(sys.argv[1])
random.seed(5)
nv, base = 0, []


def new():
    global nv
    nv += 1
    return nv


R = {}


def better(x, u, v):
    """literal: x prefers u to v"""
    return R[x, v, u] if v < u else -R[x, u, v]


for x in range(n):
    ot = [v for v in range(n) if v != x]
    for i, j in itertools.combinations(ot, 2):
        R[x, i, j] = new()
    for i in range(n - 1):
        for j in range(i + 1, n - 1):
            if i > 0:
                base.append([-R[x, ot[i], ot[j]], R[x, ot[i - 1], ot[j]]])
            if j - 1 > i:
                base.append([-R[x, ot[i], ot[j]], R[x, ot[i], ot[j - 1]]])


def rankings_of_one_agent():
    """number of solutions for agent 0; each must be a single-peaked ranking"""
    own = [R[0, i, j] for i, j in itertools.combinations(range(1, n), 2)]
    s = Solver('g4', bootstrap_with=[c for c in base if all(abs(v) <= len(own) for v in c)])
    k = 0
    while s.solve():
        M = set(s.get_model())
        k += 1
        rank = {v: sum((R[0, min(u, v), max(u, v)] in M) == (v > u) for u in range(1, n) if u != v)
                for v in range(1, n)}
        assert sorted(rank.values()) == list(range(n - 1))
        assert all(not rank[a] > rank[b] < rank[c] for a, b, c in itertools.combinations(range(1, n), 3))
        s.add_clause([-v if v in M else v for v in own])
    return k


class Formula:
    def __init__(self, solver):
        self.S, self.g, self.b = Solver(solver, bootstrap_with=base), {}, {}

    def gain(self, x, Y, X):
        """variable that implies: x gains when X is replaced by Y (disjoint, same size)"""
        key = (x, tuple(sorted(Y)), tuple(sorted(X)))
        if key not in self.g:
            g = self.g[key] = new()
            for a in X:
                self.S.add_clause([-g] + [better(x, b, a) for b in Y])
            for b in Y:
                self.S.add_clause([-g] + [better(x, b, a) for a in X])
        return self.g[key]

    def add(self, o):
        """clause: some pair blocks in the order o"""
        clause = []
        for x, y, Y, X, _, _ in trades(o):
            k = (x, y, tuple(sorted(Y)), tuple(sorted(X)))
            if k not in self.b:
                b = self.b[k] = new()
                self.S.add_clause([-b, self.gain(x, Y, X)])
                self.S.add_clause([-b, self.gain(y, X, Y)])
            clause.append(self.b[k])
        self.S.add_clause(clause)

    def rank(self):
        """rank[x][v]: the larger the better"""
        M = set(v for v in self.S.get_model() if v > 0)

        def true(v):
            return v in M if v > 0 else -v not in M
        return [[-1 if v == x else sum(true(better(x, v, u)) for u in range(n) if u not in (x, v))
                 for v in range(n)] for x in range(n)]


def trades(o):
    """trades that change two neighbourhoods of the same size: x, y, new and old neighbours of x"""
    for i in range(n):
        for j in range(i + 1, n):
            x, y = o[i], o[j]
            X = {o[k] for k in (i - 1, i + 1) if 0 <= k < n} - {y}
            Y = {o[k] for k in (j - 1, j + 1) if 0 <= k < n} - {x}
            if len(X) == len(Y) and X != Y:
                yield x, y, Y - X, X - Y, i, j


def first_block(rank, o):
    """a blocking pair of places, by numbers and not by clauses; None if the order is stable"""
    tr = list(trades(o))
    random.shuffle(tr)
    for x, y, Y, X, i, j in tr:
        a, b = sorted(rank[x][v] for v in Y), sorted(rank[x][v] for v in X)
        c, d = sorted(rank[y][v] for v in X), sorted(rank[y][v] for v in Y)
        if a[-1] > b[-1] and c[-1] > d[-1] and a[0] > b[0] and c[0] > d[0]:
            return i, j
    return None


def stable_orders(rank, want):
    out, agents = set(), list(range(n))
    for t in range(3000):
        random.shuffle(agents)
        o = agents[:]
        for _ in range(80):
            b = first_block(rank, o)
            if b is None:
                out.add(tuple(o))
                break
            o[b[0]], o[b[1]] = o[b[1]], o[b[0]]
        if len(out) >= want or (t > 60 and out):
            return list(out)
    for q in itertools.permutations(range(n)):
        if first_block(rank, q) is None:
            return [q]
    return []


assert rankings_of_one_agent() == 2 ** (n - 2)
F, used, rounds, t0 = Formula('cadical153'), [], 0, time.time()
failing = None
while F.S.solve():
    rounds += 1
    rank = F.rank()
    found = stable_orders(rank, 20)
    if not found:
        failing = [sorted((v for v in range(n) if v != x), key=lambda v: -rank[x][v]) for x in range(n)]
        break
    for o in found:
        used.append(o)
        F.add(o)
print(f'n {n} single-peaked:', f'FAILS, profile (best first) {failing}' if failing else
      'UNSAT, a stable order always exists', f'; rounds {rounds} orders in the list {len(used)} '
      f'time {time.time() - t0:.0f} s', flush=True)
if not failing:
    for part, name in ((len(used), 'whole list'), (int(len(used) * 0.6), 'control, 60 percent of the list')):
        t0, F = time.time(), Formula('g4')
        for o in used[:part]:
            F.add(o)
        r = F.S.solve()
        text = 'UNSAT'
        if r:
            rank = F.rank()
            text = f'SAT, orders of this part that are stable in its profile: ' \
                   f'{sum(first_block(rank, o) is None for o in used[:part])}'
        print(f'  Glucose, {name}, {part} orders: {text} ; time {time.time() - t0:.0f} s', flush=True)
