"""Proposition 5.5, first program: nine agents, arbitrary rankings, three triangles (FG).

A triple is 2-closed if each member has one of its two favourites in the triple.
If there is a 2-closed triple, a stable partition exists by hand (Section 5.3).
So the program first lists the digraphs "agent -> its two favourites" on nine
agents without a 2-closed triple, up to isomorphism. Then it looks, for each of
them, for rankings with these favourites for which each of the 280 partitions
into three triangles has a block. The favourites are assumptions, so one solver
treats all digraphs. UNSAT for a digraph: every profile with these favourites has
a stable partition. SAT: a profile without one; it is then tested directly.

usage: python nine_agents_two_favourites.py [solver=NAME] [partitions=K]
  solver=NAME    a solver of python-sat (default cadical153)
  partitions=K   control: only the first K of the 280 partitions must have a block;
                 the program must find a profile, and stops at the first one
"""
import functools
import itertools
import sys
import time

from pysat.solvers import Solver

N = 9


# ---------- the digraphs ----------
def canonical_form(out):
    """smallest relabelled copy over all labellings that refine the degrees (colour refinement and branching)"""
    n = len(out)
    into = [[x for x in range(n) if y in out[x]] for y in range(n)]
    best = None

    def refine(colour):
        while True:
            sign = [(colour[x], tuple(sorted(colour[y] for y in out[x])), tuple(sorted(colour[y] for y in into[x])))
                    for x in range(n)]
            values = sorted(set(sign))
            if len(values) == len(set(colour)):
                number = {v: i for i, v in enumerate(values)}
                return [number[s] for s in sign]
            number = {v: i for i, v in enumerate(values)}
            colour = [number[s] for s in sign]

    def branch(colour):
        nonlocal best
        colour = refine(colour)
        classes = {}
        for x in range(n):
            classes.setdefault(colour[x], []).append(x)
        large = [c for c in sorted(classes) if len(classes[c]) > 1]
        if not large:
            order = sorted(range(n), key=lambda x: colour[x])
            place = {x: i for i, x in enumerate(order)}
            form = tuple(tuple(sorted(place[y] for y in out[x])) for x in order)
            if best is None or form < best:
                best = form
            return
        for x in classes[large[0]]:
            c = [2 * v for v in colour]
            c[x] -= 1
            branch(c)

    branch([0] * n)
    return best


def digraphs(n):
    """all digraphs with two arrows from each vertex and without a 2-closed triple, up to isomorphism

    A triple is 2-closed if and only if it is a directed 3-cycle, or two of its
    vertices are joined in both directions and the third one has an arrow to one
    of them. The vertices are treated in the order 0, 1, ...; a vertex that
    appears for the first time gets the next free number.
    """
    out, found = [None] * n, set()

    def allowed(x):                                     # the triples that the arrows of x complete
        for y in out[x]:
            if out[y] is None:
                continue
            if x in out[y]:
                for z in range(n):
                    if z not in (x, y) and out[z] is not None and (x in out[z] or y in out[z]):
                        return False
            for z in out[y]:
                if z != x and out[z] is not None and (x in out[z] or y in out[z]):
                    return False
        return True

    def extend(x, used):
        if x == n:
            found.add(canonical_form(out))
            return
        if x == used:
            used += 1
        for fresh in range(3):
            if used + fresh > n:
                break
            new = tuple(range(used, used + fresh))
            for old in itertools.combinations([y for y in range(used) if y != x], 2 - fresh):
                out[x] = set(old + new)
                if allowed(x):
                    extend(x + 1, used + fresh)
                out[x] = None

    extend(0, 1)
    return sorted(found)


def two_closed(top, triple):
    """from the definition; top[x] = the two favourites of x"""
    return all(any(y in triple for y in top[x]) for x in triple)


# ---------- the formula ----------
def triangle_partitions(agents):
    if not agents:
        yield ()
        return
    for two in itertools.combinations(agents[1:], 2):
        T = (agents[0],) + two
        for rest in triangle_partitions([a for a in agents if a not in T]):
            yield (T,) + rest


class Formula:
    def __init__(self, solver_name, partitions):
        self.solver = Solver(name=solver_name)
        self.nv, self.P, self.T, self.gain_var, self.block_var = 0, {}, {}, {}, {}
        P, T, add = self.P, self.T, self.solver.add_clause
        for x in range(N):
            others = [a for a in range(N) if a != x]
            for a, b in itertools.combinations(others, 2):
                P[x, a, b] = self.new()                 # x prefers a to b
                P[x, b, a] = -P[x, a, b]
            for a, b, c in itertools.permutations(others, 3):
                add([-P[x, a, b], -P[x, b, c], P[x, a, c]])
        for x in range(N):                              # T[x, y] holds if and only if y is one of the two favourites of x
            others = [a for a in range(N) if a != x]
            for y in others:
                T[x, y] = self.new()
            for y in others:
                for a in others:
                    if a != y:
                        add([T[x, y]] + [-P[x, y, b] for b in others if b not in (a, y)])
                for a, b in itertools.combinations([z for z in others if z != y], 2):
                    add([-T[x, y], P[x, y, a], P[x, y, b]])
        for p in partitions:
            add([self.block(A, B) for A, B in itertools.combinations(p, 2)])

    def new(self):
        self.nv += 1
        return self.nv

    def gain(self, x, old, new):
        """variable that implies: x prefers both members of new to both members of old"""
        key = (x, old, new)
        if key not in self.gain_var:
            g = self.gain_var[key] = self.new()
            for a in new:
                for b in old:
                    self.solver.add_clause([-g, self.P[x, a, b]])
        return self.gain_var[key]

    def block(self, A, B):
        """variable that implies: the triangles A and B block"""
        if (A, B) not in self.block_var:
            v = self.block_var[A, B] = self.new()
            swaps = []
            for x in A:
                for y in B:
                    X, Y = tuple(a for a in A if a != x), tuple(b for b in B if b != y)
                    w = self.new()
                    self.solver.add_clause([-w, self.gain(x, X, Y)])
                    self.solver.add_clause([-w, self.gain(y, Y, X)])
                    swaps.append(w)
            self.solver.add_clause([-v] + swaps)
        return self.block_var[A, B]

    def rankings(self):
        true = set(v for v in self.solver.get_model() if v > 0)
        holds = lambda l: l in true if l > 0 else -l not in true
        return [sorted([a for a in range(N) if a != x],
                       key=functools.cmp_to_key(lambda a, b: -1 if holds(self.P[x, a, b]) else 1)) for x in range(N)]


# ---------- the direct test ----------
def stable_places(rankings, partitions):
    """from the definition: the places in the list of the partitions that have no block"""
    rank = [{a: i for i, a in enumerate(r)} for r in rankings]

    def gains(x, new, old):
        return max(rank[x][a] for a in new) < min(rank[x][a] for a in old)

    def blocks(A, B):
        return any(gains(x, B - {y}, A - {x}) and gains(y, A - {x}, B - {y}) for x in A for y in B)

    return [i for i, p in enumerate(partitions)
            if not any(blocks(set(A), set(B)) for A, B in itertools.combinations(p, 2))]


def main():
    name, used = 'cadical153', None
    for a in sys.argv[1:]:
        if a.startswith('solver='):
            name = a[7:]
        elif a.startswith('partitions='):
            used = int(a[11:])
        else:
            sys.exit('unknown argument ' + a)
    start = time.time()
    graphs = digraphs(N)
    assert not any(two_closed(g, t) for g in graphs for t in itertools.combinations(range(N), 3))
    print('digraphs of the two favourites without a 2-closed triple, up to isomorphism: %d; %.0f s'
          % (len(graphs), time.time() - start), flush=True)
    partitions = list(triangle_partitions(list(range(N))))
    F = Formula(name, partitions[:used])
    print('partitions in the formula: %d of %d' % (len(partitions[:used]), len(partitions)), flush=True)
    unsat = 0
    for g in graphs:
        if not F.solver.solve(assumptions=[F.T[x, y] for x in range(N) for y in g[x]]):
            unsat += 1
            continue
        rankings = F.rankings()
        assert all(set(rankings[x][:2]) == set(g[x]) for x in range(N))
        print('%s: SAT after %d digraphs without a solution; a profile:' % (name, unsat))
        for x, r in enumerate(rankings):
            print('  %d: %s' % (x, ' '.join(map(str, r))))
        stable = stable_places(rankings, partitions)
        print('direct test: stable partitions %d of %d, among those of the formula %d'
              % (len(stable), len(partitions), sum(i < len(partitions[:used]) for i in stable)))
        return
    print('%s: UNSAT for %d of %d digraphs; %.0f s' % (name, unsat, len(graphs), time.time() - start))


if __name__ == '__main__':
    main()
