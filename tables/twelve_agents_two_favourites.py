"""Proposition 5.9, first program: five pairs and two further agents, four triangles (FG).

The pairs are {0,1}, {2,3}, ..., {8,9} in the pair order; nothing is assumed about
the agents 10 and 11 and about their places in the other rankings. After the
reduction in the proof of the proposition, agent 0 is the favourite of an agent v
in {2,4,6,8} among 0, ..., 9, no triple is 2-closed (each member has one of its
two favourites in the triple), and the two favourites of some u in {0,1,v} are 10
and 11. The program splits by v, u, the two favourites of 10 and the two
favourites of 11. Of the cases that differ by an exchange of 10 and 11, or by
exchanges of partners in the three pairs other than {0,1} and the pair of v, one
is kept. Cases that contradict the conditions are removed; 1676 are left. In each
of them it looks for rankings for which each of the 15400 partitions into four
triangles has a block. A case that is not decided within LIMIT seconds is split
by the two favourites of a further agent, and so on; so the way to a verdict, but
not the verdict, depends on the speed of the machine. UNSAT for a case: every such
profile has a stable partition. SAT: a profile without one; it is then tested
directly.

usage: python twelve_agents_two_favourites.py [part=I/K] [partitions=K]
  part=I/K       only the cases with the numbers I-1, I-1+K, I-1+2K, ... (counted from 0)
  partitions=K   control: only the first K of the 15400 partitions must have a block;
                 the program must find a profile, and stops at the first one
"""
import functools
import itertools
import sys
import threading
import time

from pysat.solvers import Solver

N = 12
LIMIT = 600                                             # seconds for one call of the solver


def triangle_partitions(agents):
    if not agents:
        yield ()
        return
    for two in itertools.combinations(agents[1:], 2):
        T = (agents[0],) + two
        for rest in triangle_partitions([a for a in agents if a not in T]):
            yield (T,) + rest


class Formula:
    def __init__(self):
        self.solver = Solver(name='glucose4')
        self.nv, self.P, self.T, self.gain_var, self.block_var = 0, {}, {}, {}, {}
        P, T, add = self.P, self.T, self.solver.add_clause
        for x in range(N):
            others = [a for a in range(N) if a != x]
            for a, b in itertools.combinations(others, 2):
                P[x, a, b] = self.new()                 # x prefers a to b
                P[x, b, a] = -P[x, a, b]
            for a, b, c in itertools.permutations(others, 3):
                add([-P[x, a, b], -P[x, b, c], P[x, a, c]])
        for x in range(10):                             # the partner is better than the members of later pairs
            for a in range(2 * (x // 2) + 2, 10):
                add([P[x, x ^ 1, a]])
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
        for t in itertools.combinations(range(N), 3):   # no triple is 2-closed
            for f in itertools.product(*[[b for b in t if b != a] for a in t]):
                add([-T[a, b] for a, b in zip(t, f)])
        self.first = {}                                 # first[v]: 0 is the favourite of v among 0, ..., 9
        for v in (2, 4, 6, 8):
            self.first[v] = self.new()
            for a in range(1, 10):
                if a != v:
                    add([-self.first[v], P[v, 0, a]])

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
            v = self.new()
            swaps = [-v]
            for x in A:
                for y in B:
                    X, Y = tuple(a for a in A if a != x), tuple(b for b in B if b != y)
                    w = self.new()
                    self.solver.add_clause([-w, self.gain(x, X, Y)])
                    self.solver.add_clause([-w, self.gain(y, Y, X)])
                    swaps.append(w)
            self.solver.add_clause(swaps)
            self.block_var[A, B] = v
        return self.block_var[A, B]

    def add_partition(self, p):
        self.solver.add_clause([self.block(A, B) for A, B in itertools.combinations(p, 2)])

    def solve(self, assumptions):
        """True, False, or None after LIMIT seconds"""
        timer = threading.Timer(LIMIT, self.solver.interrupt)
        timer.start()
        result = self.solver.solve_limited(assumptions=assumptions, expect_interrupt=True)
        timer.cancel()
        self.solver.clear_interrupt()
        return result

    def rankings(self):
        true = set(v for v in self.solver.get_model() if v > 0)
        holds = lambda l: l in true if l > 0 else -l not in true
        return [sorted([a for a in range(N) if a != x],
                       key=functools.cmp_to_key(lambda a, b: -1 if holds(self.P[x, a, b]) else 1)) for x in range(N)]


def list_cases(F):
    """the cases (v, u, two favourites of 10, two favourites of 11, assumptions); called before the partitions are added"""
    exchange = lambda t: tuple(sorted({10: 11, 11: 10}.get(y, y) for y in t))
    cases, listed = [], 0
    for v in (2, 4, 6, 8):
        for u in (0, 1, v):
            for a in itertools.combinations([y for y in range(N) if y != 10], 2):
                for b in itertools.combinations([y for y in range(N) if y != 11], 2):
                    if (a, b) > (exchange(b), exchange(a)):
                        continue
                    kept = True                         # of two partners the even one is mentioned first
                    for i in range(2, 10, 2):
                        mentioned = [y for y in a + b if y in (i, i + 1)]
                        if i != v and mentioned and mentioned[0] == i + 1:
                            kept = False
                    if not kept:
                        continue
                    listed += 1
                    assumptions = ([F.first[v], F.T[u, 10], F.T[u, 11]]
                                   + [F.T[10, y] for y in a] + [F.T[11, y] for y in b])
                    if F.solver.solve(assumptions=assumptions):
                        cases.append((v, u, a, b, assumptions))
    return cases, listed


def decide(F, assumptions, done, order, calls):
    """is there a solution? Splits by the two favourites of the next agent of order when the limit is reached"""
    calls[0] += 1
    result = F.solve(assumptions)
    if result is not None:
        return result
    x = next(y for y in order if y not in done)
    for y, z in itertools.combinations([y for y in range(N) if y != x], 2):
        more = assumptions + [F.T[x, y], F.T[x, z]]
        if not F.solver.propagate(assumptions=more)[0]:
            continue
        head = order[:len(done) + 1]
        head += [w for w in (y, z) if w not in head]
        if decide(F, more, done | {x}, head + [w for w in order if w not in head], calls):
            return True
    return False


def direct_test(rankings, partitions):
    """from the definitions: (pair order, no 2-closed triple, the places of the stable partitions in the list)"""
    rank = [{a: i for i, a in enumerate(r)} for r in rankings]
    order = all(rank[x][x ^ 1] < rank[x][a] for x in range(10) for a in range(2 * (x // 2) + 2, 10))
    none_closed = not any(all(set(rankings[x][:2]) & set(t) for x in t) for t in itertools.combinations(range(N), 3))

    def gains(x, new, old):
        return max(rank[x][a] for a in new) < min(rank[x][a] for a in old)

    @functools.lru_cache(None)
    def blocks(A, B):
        A, B = set(A), set(B)
        return any(gains(x, B - {y}, A - {x}) and gains(y, A - {x}, B - {y}) for x in A for y in B)

    return order, none_closed, [i for i, p in enumerate(partitions)
                                if not any(blocks(A, B) for A, B in itertools.combinations(p, 2))]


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
    F = Formula()
    cases, listed = list_cases(F)
    print('cases up to equivalence %d, of these without a contradiction %d' % (listed, len(cases)), flush=True)
    partitions = list(triangle_partitions(list(range(N))))
    for p in partitions[:used]:
        F.add_partition(p)
    print('partitions in the formula: %d of %d, variables %d; %.0f s'
          % (len(partitions[:used]), len(partitions), F.nv, time.time() - start), flush=True)
    chosen = range(part - 1, len(cases), parts)
    unsat = 0
    for i in chosen:
        v, u, a, b, assumptions = cases[i]
        since, calls = time.time(), [0]
        order = [10, 11, u] + [w for w in (0, 1, v) if w != u]
        order += [w for w in dict.fromkeys(a + b) if w not in order]
        order += [w for w in range(10) if w not in order]
        if decide(F, assumptions, {u, 10, 11}, order, calls):
            rankings = F.rankings()
            print('SAT in case %d: v=%d u=%d, favourites of 10 %s, of 11 %s; a profile:' % (i, v, u, a, b))
            for x, r in enumerate(rankings):
                print('  %d: %s' % (x, ' '.join(map(str, r))))
            pair_order, none_closed, stable = direct_test(rankings, partitions)
            print('direct test: pair order %s, no 2-closed triple %s, stable partitions %d of %d, among those of the formula %d'
                  % (pair_order, none_closed, len(stable), len(partitions),
                     sum(j < len(partitions[:used]) for j in stable)))
            return
        unsat += 1
        if time.time() - since > 10 or unsat % 50 == 0:
            print('  case %d: v=%d u=%d, favourites of 10 %s, of 11 %s: UNSAT, calls %d, %.0f s; %d cases done, %.0f s'
                  % (i, v, u, a, b, calls[0], time.time() - since, unsat, time.time() - start), flush=True)
    print('part %d of %d: UNSAT for %d of %d cases; %.0f s' % (part, parts, unsat, len(chosen), time.time() - start))


if __name__ == '__main__':
    main()
