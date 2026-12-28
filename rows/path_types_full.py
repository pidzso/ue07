"""Path, all profiles on N agents: is some RS-stable order always there?

One case for each type of favourite map (favourite_types.py). The formula has a
variable for each comparison "agent i prefers a to b", clauses for
transitivity, and for EACH of the N!/2 orders the condition that some pair of
agents blocks. The favourites are assumptions, so one solver treats all types.
Agents that are nobody's favourite and have the same favourite x are
interchangeable; so x ranks them by number. UNSAT: every profile of the type
has a stable order. SAT: a profile without one; all orders are then tried
directly.

usage: python path_types_full.py N [N ...] [solver=NAME] [part=I/K] [skip=X] [type=F] [near=S] [control]
  part=I/K  only the I-th of K consecutive parts of the list of types
  skip=X    leaves types out: X is a file with one map per line, or a map 1,2,0,...
  type=F    only this map
  near=S    only the orders in which at least S agents sit next to their favourite,
            with a fresh solver for each type (UNSAT with a part of the orders is
            a proof for the type; SAT is not a statement on all orders)
  control   only the orders in which both end agents sit next to their favourite:
            this must fail for some types
"""
import itertools
import os
import sys
import time

from pysat.solvers import Solver

from favourite_types import favourite_types, read_types


class Formula:
    def __init__(self, n, orders):
        self.n, self.nv, self.clauses, self.P = n, 0, [], {}
        self.gain_var, self.block_var = {}, {}
        P, C = self.P, self.clauses
        for i in range(n):
            others = [j for j in range(n) if j != i]
            for a, b in itertools.combinations(others, 2):
                P[i, a, b] = self.new()                 # i prefers a to b
                P[i, b, a] = -P[i, a, b]
            for a, b, c in itertools.combinations(others, 3):
                C.append([-P[i, a, b], -P[i, b, c], P[i, a, c]])
                C.append([P[i, a, b], P[i, b, c], -P[i, a, c]])
        for a in orders:
            C.append(self.some_block(a))

    def new(self):
        self.nv += 1
        return self.nv

    def gain(self, i, old, new):
        """literal that implies: i gains when its neighbours change from old to new"""
        X, Y = sorted(set(new) - set(old)), sorted(set(old) - set(new))
        key = (i, tuple(X), tuple(Y))
        if key not in self.gain_var:
            P = self.P
            if len(X) == 1:
                self.gain_var[key] = P[i, X[0], Y[0]]
            else:
                r = self.gain_var[key] = self.new()
                for y in Y:                             # each old one is beaten by a new one
                    self.clauses.append([-r] + [P[i, x, y] for x in X])
                for x in X:                             # each new one beats an old one
                    self.clauses.append([-r] + [P[i, x, y] for y in Y])
        return self.gain_var[key]

    def some_block(self, a):
        """clause: some two agents of the order a block"""
        n, clause = self.n, []
        for p, q in itertools.combinations(range(n), 2):
            A = [a[t] for t in (p - 1, p + 1) if 0 <= t < n]
            B = [a[t] for t in (q - 1, q + 1) if 0 <= t < n]
            if len(A) != len(B):                        # an end agent and an inner one
                continue
            i, j = a[p], a[q]
            new_i = [j if x == i else x for x in B]
            new_j = [i if x == j else x for x in A]
            if set(new_i) == set(A):
                continue
            x, y = self.gain(i, A, new_i), self.gain(j, B, new_j)
            key = (min(x, y), max(x, y))
            if key not in self.block_var:
                v = self.block_var[key] = self.new()
                self.clauses += [[-v, x], [-v, y]]
            clause.append(self.block_var[key])
        return clause

    def facts(self, f):
        """the favourites, and the order of interchangeable agents"""
        n, P, leaves = self.n, self.P, {}
        out = [P[i, x, o] for i, x in enumerate(f) for o in range(n) if o not in (i, x)]
        for i, x in enumerate(f):
            if i not in f:
                leaves.setdefault(x, []).append(i)
        for x, L in leaves.items():
            out += [P[x, a, b] for a, b in zip(L, L[1:])]
        return out

    def profile(self, model):
        true, n = set(model), self.n
        return [sorted((j for j in range(n) if j != i),
                       key=lambda a: sum(self.P[i, b, a] in true for b in range(n) if b not in (i, a)))
                for i in range(n)]


def is_stable(R, a):
    """direct test from the definition: every pair trades places"""
    n = len(a)

    def gains(i, b):
        p, q = a.index(i), b.index(i)
        old = [a[t] for t in (p - 1, p + 1) if 0 <= t < n]
        new = [b[t] for t in (q - 1, q + 1) if 0 <= t < n]
        return (set(old) != set(new) and len(new) >= len(old) and
                all(x <= y for x, y in zip(sorted(R[i].index(x) for x in new),
                                           sorted(R[i].index(x) for x in old))))
    for p, q in itertools.combinations(range(n), 2):
        b = list(a)
        b[p], b[q] = b[q], b[p]
        if gains(a[p], b) and gains(a[q], b):
            return False
    return True


def beside(f, a):
    """number of agents that sit next to their favourite"""
    return sum(f[x] in a[max(k - 1, 0):k + 2] for k, x in enumerate(a))


def ends_beside(f, a):
    return f[a[0]] == a[1] and f[a[-1]] == a[-2]


def decide(n):
    opt = dict(a.split('=', 1) for a in sys.argv[2:] if '=' in a and not a.startswith('skip='))
    solver = opt.get('solver', 'cadical153')
    near = int(opt['near']) if 'near' in opt else None
    control = 'control' in sys.argv
    types = favourite_types(n)
    total = len(types)
    if 'type' in opt:
        types = [f for f in types if f == tuple(map(int, opt['type'].split(',')))]
    for a in sys.argv[2:]:
        if a.startswith('skip='):
            drop = read_types(a[5:]) if os.path.exists(a[5:]) else [tuple(map(int, a[5:].split(',')))]
            assert set(drop) <= set(types)
            types = [f for f in types if f not in drop]
    asked = len(types)
    if 'part' in opt:
        i, k = map(int, opt['part'].split('/'))
        types = types[(i - 1) * asked // k:i * asked // k]
    t0 = time.time()
    orders = [a for a in itertools.permutations(range(n)) if a[0] < a[-1]]
    S = None
    if near is None and not control:
        F = Formula(n, orders)
        S = Solver(name=solver, bootstrap_with=F.clauses)
        print(f'n {n} types {total}, asked for {asked}, in this run {len(types)}; orders {len(orders)} '
              f'variables {F.nv} clauses {len(F.clauses)}', flush=True)
    unsat, slowest, failing = 0, 0, []
    for f in types:
        t, used = time.time(), orders
        if S is not None:
            T, r = S, S.solve(assumptions=F.facts(f))
        else:
            used = [a for a in orders if (ends_beside(f, a) if control else beside(f, a) >= near)]
            F = Formula(n, used)
            T = Solver(name=solver, bootstrap_with=F.clauses + [[x] for x in F.facts(f)])
            r = T.solve()
            if near is not None:
                print(f'n {n} type {",".join(map(str, f))} orders used {len(used)} of {len(orders)} '
                      f'{"SAT" if r else "UNSAT"}', flush=True)
        slowest = max(slowest, time.time() - t)
        if r:
            failing.append(f)
            if len(failing) == 1:
                R = F.profile(T.get_model())
                assert all(R[i][0] == f[i] for i in range(n))
                print('PROFILE (best first)', R, '; direct enumeration: stable among the orders used:',
                      sum(is_stable(R, a) for a in used), 'of', len(used), flush=True)
        else:
            unsat += 1
        if T is not S:
            T.delete()
    print(f'n {n} {solver}: UNSAT for {unsat} of {len(types)} types, SAT for {len(failing)}; '
          f'slowest type {slowest:.1f} s, all {time.time() - t0:.0f} s')


if __name__ == '__main__':
    for size in [int(a) for a in sys.argv[1:] if a.isdigit()]:
        decide(size)
