"""Path, all profiles on N agents, second program: a refinement loop.

One case for each type of favourite map, with an own generator of the types. The
formula starts with few orders, those with the fewest pairs that can block. Its
solution is a profile in which all these orders are blocked. The program tests ALL
N!/2 orders on this profile, adds stable ones, and repeats until there is no
solution (UNSAT: every profile of the type has a stable order) or no order is
stable (SAT: the profile is printed and all orders are tried from the definition).

A type that needs more than LIMIT seconds is split by the second favourites of its
agents (agents on cycles first), up to the automorphisms of the map that fix the
choices made so far; a case that again needs more than SPLIT seconds is split further.

usage: python path_types_lazy.py N [N ...] [solver=NAME] [limit=LIMIT] [split=SPLIT]
           [part=I/K] [skip=FILE] [control]
  part=I/K  only the types number I, I+K, I+2K, ...
  skip=FILE leaves out the types of the maps in FILE (one map per line)
  control   only the orders in which both end agents sit next to their favourite
            (this must fail for some types); each type (for N >= 6 only the types with
            at least 4 automorphisms) is decided a second time with splitting
"""
import itertools
import math
import sys
import time
from collections import Counter
from threading import Timer

import numpy as np
from pysat.solvers import Solver


# ---------- types of favourite maps ----------
TREES = {1: [()]}


def trees(n):
    """rooted trees with n nodes as sorted tuples of subtrees"""
    if n not in TREES:
        TREES[n] = [tuple(sorted(f)) for f in forests(n - 1)]
    return TREES[n]


def forests(n, top=None):
    """multisets of rooted trees with n nodes in all"""
    if n == 0:
        yield []
        return
    for s in range(1, n + 1):
        for i, t in enumerate(trees(s)):
            if top is None or (s, i) <= top:
                for rest in forests(n - s, (s, i)):
                    yield [t] + rest


def aut_tree(t):
    r = 1
    for c, m in Counter(t).items():
        r *= aut_tree(c) ** m * math.factorial(m)
    return r


def necklace(ts):
    return min(tuple(ts[i:] + ts[:i]) for i in range(len(ts)))


def components(n):
    """cycles of length >= 2 whose nodes are the roots of trees, n nodes in all"""
    out = set()
    for k in range(2, n + 1):
        for sizes in itertools.product(range(1, n - k + 2), repeat=k):
            if sum(sizes) == n:
                for ts in itertools.product(*[trees(s) for s in sizes]):
                    out.add(necklace(ts))
    return sorted(out)


def aut_comp(c):
    r = sum(1 for i in range(len(c)) if c[i:] + c[:i] == c)
    for t in c:
        r *= aut_tree(t)
    return r


def aut_type(T):
    r = 1
    for c, m in Counter(T).items():
        r *= aut_comp(c) ** m * math.factorial(m)
    return r


def all_types(n):
    comps, out = {s: components(s) for s in range(2, n + 1)}, []

    def rec(left, top, acc):
        if left == 0:
            out.append(tuple(sorted(acc)))
            return
        for s in range(2, left + 1):
            for i, c in enumerate(comps[s]):
                if top is None or (s, i) <= top:
                    rec(left - s, (s, i), acc + [c])
    rec(n, None, [])
    assert len(set(out)) == len(out)
    assert sum(math.factorial(n) // aut_type(T) for T in out) == (n - 1) ** n
    return sorted(out)


def label(T):
    """a map f of the type T, and symmetry facts (x, u, v): x may rank u above v"""
    f, sym = [], []

    def put(t, parent):
        v = len(f)
        f.append(parent)
        kids = [(c, put(c, v)) for c in t]
        for (c, u), (d, w) in itertools.combinations(kids, 2):
            if c == d:
                sym.append((v, u, w))
        return v
    for c in T:
        roots = [put(t, None) for t in c]
        for i, r in enumerate(roots):
            f[r] = roots[(i + 1) % len(roots)]
    return f, sym


def on_cycle(f, v):
    u = f[v]
    for _ in f:
        if u == v:
            return True
        u = f[u]
    return False


def canon(f):
    """the type of the map f"""
    n = len(f)
    cyc = {v for v in range(n) if on_cycle(f, v)}

    def tree(v):
        return tuple(sorted(tree(u) for u in range(n) if f[u] == v and u not in cyc))
    seen, comps = set(), []
    for v in sorted(cyc):
        c, u = [], v
        while u not in seen:
            seen.add(u)
            c.append(tree(u))
            u = f[u]
        if c:
            comps.append(necklace(c))
    return tuple(sorted(comps))


# ---------- orders and possible blocks ----------
class Table:
    """for every order the list of its possible blocks, as indices into self.keys;
    ('W',x,y,a,b): x prefers b to a and y prefers a to b (distance 1, 2, and the two ends)
    ('F',x,y,A,B): x gains from the pair A to B, y gains from B to A (distance >= 3)"""

    def __init__(self, n, orders=None):
        self.n, self.index, self.keys, rows = n, {}, [], []
        self.orders = orders or [o for o in itertools.permutations(range(n)) if o[0] < o[-1]]
        for o in self.orders:
            r = [self.key('W', o[0], o[-1], o[1], o[-2])]
            for i in range(1, n - 1):
                for j in range(i + 1, n - 1):
                    if j - i <= 2:
                        r.append(self.key('W', o[i], o[j], o[i - 1], o[j + 1]))
                    else:
                        r.append(self.key('F', o[i], o[j], frozenset((o[i - 1], o[i + 1])),
                                          frozenset((o[j - 1], o[j + 1]))))
            rows.append(r)
        self.M = np.array(rows, dtype=np.int32)

    def key(self, kind, x, y, a, b):
        k = (kind, x, y, a, b) if x < y else (kind, y, x, b, a)
        if k not in self.index:
            self.index[k] = len(self.keys)
            self.keys.append(k)
        return self.index[k]

    def stable(self, rank):
        """indices of the orders without a block; rank[z][s] = place of s in the list of z"""
        def gain(z, A, B):
            a, b = sorted(rank[z][s] for s in A), sorted(rank[z][s] for s in B)
            return b[0] < a[0] and b[1] < a[1]
        t = np.zeros(len(self.keys), dtype=bool)
        for i, (kind, x, y, a, b) in enumerate(self.keys):
            if kind == 'W':
                t[i] = rank[x][b] < rank[x][a] and rank[y][a] < rank[y][b]
            else:
                t[i] = gain(x, a, b) and gain(y, b, a)
        return np.nonzero(~t[self.M].any(axis=1))[0]


def is_stable(pref, o):
    """from the definition only: trade, then compare the neighbourhoods by injections"""
    n, pos = len(o), [{s: i for i, s in enumerate(p)} for p in pref]

    def nb(o, i):
        return [o[j] for j in (i - 1, i + 1) if 0 <= j < n]

    def better(z, X, Y):
        if set(X) == set(Y) or len(X) < len(Y):
            return False
        return any(all(pos[z][x] <= pos[z][y] for x, y in zip(P, Y))
                   for P in itertools.permutations(X, len(Y)))
    for i, j in itertools.combinations(range(n), 2):
        q = list(o)
        q[i], q[j] = q[j], q[i]
        if better(o[i], nb(q, j), nb(o, i)) and better(o[j], nb(q, i), nb(o, j)):
            return False
    return True


# ---------- one type ----------
class Case:
    def __init__(self, tab, solver, f, sym):
        self.tab, self.n, self.f = tab, tab.n, f
        self.nv, self.p, self.aux, self.g = 0, {}, {}, {}
        self.S = Solver(name=solver)
        self.can_interrupt = not solver.startswith('cadical')
        self.rounds = self.leaves = 0
        n = self.n
        for z in range(n):
            o = [s for s in range(n) if s != z]
            for s, t in itertools.combinations(o, 2):
                self.nv += 1
                self.p[z, s, t], self.p[z, t, s] = self.nv, -self.nv
            for a, b, c in itertools.permutations(o, 3):
                if a < b and a < c:                     # no cycle a > b > c > a
                    self.S.add_clause([-self.p[z, a, b], -self.p[z, b, c], -self.p[z, c, a]])
        self.fixed = set(sym) | {(z, f[z], s) for z in range(n) for s in range(n) if s not in (z, f[z])}
        for c in self.fixed:
            self.S.add_clause([self.p[c]])
        self.dead = np.array([self.impossible(k) for k in tab.keys])
        self.alive = (~self.dead)[tab.M].sum(axis=1)    # number of possible blocks of each order
        self.used = np.zeros(len(tab.M), dtype=bool)

    def impossible(self, k):
        """the favourites and the symmetry facts alone exclude this block"""
        kind, x, y, a, b = k
        fx = self.fixed
        if kind == 'W':
            return (x, a, b) in fx or (y, b, a) in fx

        def no(z, A, B):
            return (any(all((z, a, b) in fx for b in B) for a in A) or
                    any(all((z, a, b) in fx for a in A) for b in B))
        return no(x, a, b) or no(y, b, a)

    def gain(self, z, A, B):
        if (z, A, B) not in self.g:
            self.nv += 1
            v = self.g[z, A, B] = self.nv
            for a in A:
                self.S.add_clause([-v] + [self.p[z, b, a] for b in B])
            for b in B:
                self.S.add_clause([-v] + [self.p[z, b, a] for a in A])
        return self.g[z, A, B]

    def block(self, i):
        if i not in self.aux:
            kind, x, y, a, b = self.tab.keys[i]
            self.nv += 1
            v = self.aux[i] = self.nv
            if kind == 'W':
                two = self.p[x, b, a], self.p[y, a, b]
            else:
                two = self.gain(x, a, b), self.gain(y, b, a)
            for u in two:
                self.S.add_clause([-v, u])
        return self.aux[i]

    def add(self, r):
        self.used[r] = True
        c = [self.block(i) for i in self.tab.M[r] if not self.dead[i]]
        if not c:                                       # stable for every profile of the type
            self.nv += 1
            self.S.add_clause([self.nv])
            c = [-self.nv]
        self.S.add_clause(c)

    def start(self, first):
        for r in np.argsort(self.alive, kind='stable')[:first]:
            self.add(int(r))

    def profile(self):
        true, n, pref = set(self.S.get_model()), self.n, []
        for z in range(n):
            o = [t for t in range(n) if t != z]
            wins = {a: sum(self.p[z, a, b] in true for b in o if b != a) for a in o}
            assert sorted(wins.values()) == list(range(n - 1))
            pref.append(sorted(o, key=lambda a: -wins[a]))
        return pref

    def solve(self, assumptions, limit, batch):
        """'UNSAT', 'TIME', or a profile in which no order of the table is stable"""
        end = time.time() + limit
        while True:
            if self.can_interrupt and limit < math.inf:
                left = end - time.time()
                if left <= 0:
                    return 'TIME'
                timer = Timer(left, self.S.interrupt)
                timer.start()
                r = self.S.solve_limited(assumptions=assumptions, expect_interrupt=True)
                timer.cancel()
                self.S.clear_interrupt()
                if r is None:
                    return 'TIME'
            else:
                r = self.S.solve(assumptions=assumptions)
            self.rounds += 1
            if not r:
                return 'UNSAT'
            pref = self.profile()
            w = self.tab.stable([{s: i for i, s in enumerate(q)} for q in pref])
            if len(w) == 0:
                return pref
            assert not self.used[w].any()
            for r in w[np.argsort(self.alive[w], kind='stable')][:batch]:
                self.add(int(r))


def automorphisms(f):
    n, out = len(f), []

    def rec(g):
        if len(g) == n:
            out.append(tuple(g))
            return
        for v in range(n):
            h = g + [v]
            if v not in g and all(h[f[z]] == f[h[z]] for z in range(len(h)) if f[z] < len(h)):
                rec(h)
    rec([])
    return out


def split(C, order, chosen, G, limit):
    """all profiles in which the agents of chosen have the given second favourites"""
    n, f = C.n, C.f
    if chosen:
        A = [C.p[v, s, x] for v, s in chosen for x in range(n) if x not in (v, f[v], s)]
        r = C.solve(A, limit if len(chosen) < n else math.inf, 300)
        if r != 'TIME':
            C.leaves += 1
            return r
    v = order[len(chosen)]
    Gv, seen = [g for g in G if g[v] == v], set()
    for s in range(n):
        if s not in (v, f[v]) and s not in seen:
            seen |= {g[s] for g in Gv}                  # the images of s are equivalent choices
            r = split(C, order, chosen + [(v, s)], [g for g in Gv if g[s] == s], limit)
            if r != 'UNSAT':
                return r
    return 'UNSAT'


def split_type(tab, solver, T, limit, first):
    f, _ = label(T)
    G = automorphisms(f)
    assert len(G) == aut_type(T)
    C = Case(tab, solver, f, ())                        # the automorphisms replace the symmetry facts
    C.start(first)
    return split(C, sorted(range(C.n), key=lambda v: (not on_cycle(f, v), v)), [], G, limit), C


def ends_beside(f, o):
    return f[o[0]] == o[1] and f[o[-1]] == o[-2]


def control(n, types, solver):
    fail = both = agree = leaves = 0
    for T in types:
        f, sym = label(T)
        orders = [o for o in itertools.permutations(range(n)) if o[0] < o[-1] and ends_beside(f, o)]
        if not orders:                                  # no order of this kind, nothing to decide
            fail += 1
            continue
        tab = Table(n, orders)
        C = Case(tab, solver, f, sym)
        C.start(20)
        verdicts = [C.solve([], math.inf, 20)]
        if n <= 5 or aut_type(T) >= 4:                  # splitting down to the last agent is slow
            r, D = split_type(tab, solver, T, 0, 20)    # limit 0: every case is split
            verdicts.append(r)
            leaves += D.leaves
            both += 1
            agree += (verdicts[0] == 'UNSAT') == (r == 'UNSAT')
        for r in verdicts:
            if r != 'UNSAT':
                assert not any(is_stable(r, o) for o in orders)
        fail += verdicts[0] != 'UNSAT'
    print(f'n {n} control, only orders with both ends next to their favourite: types {len(types)}, '
          f'SAT for {fail} (each profile checked from the definition); '
          f'with splitting: types {both}, cases {leaves}, same verdict for {agree}', flush=True)


def decide(n, opt, flags):
    solver, t0 = opt.get('solver', 'glucose4'), time.time()
    types = all_types(n)
    total = len(types)
    if 'control' in flags:
        control(n, types, solver)
        return
    if 'skip' in opt:
        with open(opt['skip']) as h:
            drop = {canon(tuple(map(int, line.split(',')))) for line in h if line.strip()}
        assert drop <= set(types)
        types = [T for T in types if T not in drop]
    asked = len(types)
    if 'part' in opt:
        i, k = map(int, opt['part'].split('/'))
        types = types[i - 1::k]
    tab = Table(n)
    print(f'n {n} types {total}, asked for {asked}, in this run {len(types)}; orders {len(tab.M)} '
          f'possible blocks {len(tab.keys)}', flush=True)
    unsat, divided, most = 0, 0, 0
    for T in types:
        t = time.time()
        f, sym = label(T)
        C = Case(tab, solver, f, sym)
        C.start(400)
        r = C.solve([], float(opt.get('limit', 40)), 150)
        if r == 'TIME':
            divided += 1
            C.S.delete()
            r, C = split_type(tab, solver, T, float(opt.get('split', 200)), 4000)
            print(f'  type {"".join(map(str, f))} split into {C.leaves} cases, {time.time() - t:.0f} s', flush=True)
        most = max(most, int(C.used.sum()))
        C.S.delete()
        if r == 'UNSAT':
            unsat += 1
        else:
            print('PROFILE (best first)', r, '; from the definition: stable orders:',
                  sum(is_stable(r, o) for o in tab.orders), flush=True)
    print(f'n {n} {solver}: UNSAT for {unsat} of {len(types)} types; split types {divided}, '
          f'most orders used {most}, all {time.time() - t0:.0f} s', flush=True)


if __name__ == '__main__':
    options = dict(a.split('=', 1) for a in sys.argv[1:] if '=' in a)
    for size in [int(a) for a in sys.argv[1:] if a.isdigit()]:
        decide(size, options, sys.argv)
