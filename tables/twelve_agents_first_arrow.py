"""Proposition 5.9, second program: five pairs and two further agents, four triangles (FG).

Shares no code with twelve_agents_two_favourites.py and uses a sharper reduction
(Section 7). The pairs are {0,1}, ..., {8,9} in the pair order, 10 and 11 are the
two further agents. Let the pair of v, v in {2,4,6,8}, be the first pair that is
not mutually favourite among 0, ..., 9, and let 0 be the favourite of v among
these ten agents; all earlier pairs are mutually favourite, and {0,1} is put
first. No triple is 2-closed (each member has one of its two favourites in the
triple). u is the first one of 0, 1, v whose two favourites are 10 and 11, and it
prefers 10 to 11. Neither 10 nor 11 has one of its two favourites in a pair before
the pair of v.

The program splits each of the twelve cases (v, u) by the two favourites of 10 and
the two favourites of 11: the subcases. Partners in a pair that was not yet
mentioned can be exchanged, so the even one is mentioned first. A subcase that is
not decided within CONFLICTS conflicts is split by the favourite of 10, then by
that of 11, and so on. The even one can be mentioned first in these splits too: the
pairs other than {0,1} and that of v are treated from the last to the first, the
odd member before the even one, and the favourite of a member of a pair lies in its
own pair, in an earlier pair or in {10,11}. So an exchange in one pair does not
change the mentions of later pairs, and the exchanges can be made from the last
pair to the first. If a pair is first mentioned by its own members, then after an
exchange, if necessary, the even one is the favourite of the odd one. UNSAT:
every such profile has a stable partition into four triangles. SAT: a profile
without one; it is then tested directly.

usage: python twelve_agents_first_arrow.py [root=V:U,V:U,...] [part=I/K] [partitions=K]
  root=V:U,...   only these cases (default: all twelve)
  part=I/K       of each case only the subcases with the places I, I+K, I+2K, ...
  partitions=K   control: only the first K of the 15400 partitions must have a block;
                 the program must find a profile, and stops at the first one
"""
import itertools as it
import sys
import time

from pysat.solvers import Solver

ALL = range(12)
CONFLICTS = 150000                                      # limit for one call of the solver
ROOTS = [(v, u) for v in (2, 4, 6, 8) for u in (0, 1, v)]


class Model:
    """variables: o(x,a,b): x prefers a to b; above(x,A,b): b is better than both of A; gain(x,A,B): x gains by B for A;
    one for each swap: both gain; block(i,j): the triangles i and j block. Of the last four only one direction is needed."""

    def __init__(self):
        self.variables, self.clauses, self.o = 0, [], {}
        for x in ALL:
            for a, b in it.combinations([z for z in ALL if z != x], 2):
                self.o[x, a, b] = self.new()
        for x in ALL:
            for a, b, c in it.combinations([z for z in ALL if z != x], 3):
                p, q, r = self.prefers(x, a, b), self.prefers(x, b, c), self.prefers(x, a, c)
                self.clauses += [[-p, -q, r], [p, q, -r]]
        self.above_var, self.gain_var, self.block_var = {}, {}, {}
        self.triangles = list(it.combinations(ALL, 3))
        self.partitions = self.list_partitions()

    def new(self):
        self.variables += 1
        return self.variables

    def prefers(self, x, a, b):
        return self.o[x, a, b] if a < b else -self.o[x, b, a]

    def list_partitions(self):
        number, out = {t: i for i, t in enumerate(self.triangles)}, []

        def extend(left, chosen):
            if not left:
                out.append(tuple(chosen))
                return
            for b, c in it.combinations(left[1:], 2):
                extend([z for z in left[1:] if z not in (b, c)], chosen + [number[left[0], b, c]])

        extend(list(ALL), [])
        return out

    def above(self, x, A, b):
        key = (x, A, b)
        if key not in self.above_var:
            w = self.above_var[key] = self.new()
            self.clauses += [[-w, self.prefers(x, b, A[0])], [-w, self.prefers(x, b, A[1])]]
        return self.above_var[key]

    def gain(self, x, A, B):
        key = (x, A, B)
        if key not in self.gain_var:
            w = self.gain_var[key] = self.new()
            self.clauses += [[-w, self.above(x, A, B[0])], [-w, self.above(x, A, B[1])]]
        return self.gain_var[key]

    def block(self, i, j):
        if i > j:
            i, j = j, i
        if (i, j) not in self.block_var:
            w = self.new()
            S, T = self.triangles[i], self.triangles[j]
            swaps = [-w]
            for x in S:
                A = tuple(z for z in S if z != x)
                for y in T:
                    B = tuple(z for z in T if z != y)
                    t = self.new()
                    swaps.append(t)
                    self.clauses += [[-t, self.gain(x, A, B)], [-t, self.gain(y, B, A)]]
            self.clauses.append(swaps)
            self.block_var[i, j] = w
        return self.block_var[i, j]


def build(v, u, used):
    """the formula of the case (v, u); F, S, D: the first favourite, the second one, one of the two"""
    M, F, S, D = Model(), {}, {}, {}
    C = M.clauses
    for a in range(0, 10, 2):
        b = a + 1
        for z in range(b + 1, 10):
            C += [[M.prefers(a, b, z)], [M.prefers(b, a, z)]]
        if a < v:                                       # the pairs before that of v are mutually favourite
            for z in range(10):
                if z not in (a, b):
                    C += [[M.prefers(a, b, z)], [M.prefers(b, a, z)]]
    for z in range(1, 10):
        if z != v:
            C.append([M.prefers(v, 0, z)])
    for y in ALL:
        others = [z for z in ALL if z != y]
        for a in others:
            F[y, a], S[y, a], D[y, a] = M.new(), M.new(), M.new()
        C.append([F[y, a] for a in others])
        C.append([S[y, a] for a in others])
        for a in others:
            C += [[-F[y, a], -S[y, a]], [-F[y, a], D[y, a]], [-S[y, a], D[y, a]], [-D[y, a], F[y, a], S[y, a]]]
            for b in others:
                if a != b:
                    C += [[-F[y, a], M.prefers(y, a, b)], [-S[y, a], F[y, b], M.prefers(y, a, b)]]
    C += [[F[u, 10]], [S[u, 11]]]
    for y in (0, 1, v):
        if y == u:
            break
        C.append([-D[y, 10], -D[y, 11]])
    for t in M.triangles:                               # no triple is 2-closed: some member has no favourite in it
        members = [M.new() for _ in t]
        C.append(members)
        for y, w in zip(t, members):
            for z in t:
                if z != y:
                    C.append([-w, -D[y, z]])
    for w in (10, 11):
        for a in range(v):
            C.append([-D[w, a]])
    for p in M.partitions[:used]:
        C.append([M.block(i, j) for i, j in it.combinations(p, 2)])
    return M, F, S


def even_first(values, path, v):
    """is the first mention of each pair other than {0,1} and that of v its even member?"""
    mentioned = {a // 2 for a in path if a < 10} | {0, v // 2}
    for a in values:
        if a < 10:
            if a // 2 not in mentioned and a % 2:
                return False
            mentioned.add(a // 2)
    return True


def subcases(v):
    """the lists: two favourites of 10, two favourites of 11"""
    for A in it.combinations([z for z in ALL if z != 10], 2):
        if even_first(A, [], v):
            for B in it.combinations([z for z in ALL if z != 11], 2):
                if even_first(B, A, v):
                    yield list(A + B)


def stable_partitions(rankings, M):
    """from the definition: the places of the partitions that have no block"""
    place = [[r.index(z) if z != x else None for z in ALL] for x, r in enumerate(rankings)]
    free = {}
    for i, X in enumerate(M.triangles):
        for j, Y in enumerate(M.triangles):
            if i < j and not set(X) & set(Y):
                free[i, j] = True
                for x in X:
                    for y in Y:
                        old_x, old_y = [z for z in X if z != x], [z for z in Y if z != y]
                        if all(place[x][b] < place[x][a] and place[y][a] < place[y][b] for a in old_x for b in old_y):
                            free[i, j] = False
    return [k for k, p in enumerate(M.partitions) if all(free[min(e), max(e)] for e in it.combinations(p, 2))]


def run(v, u, part, parts, used):
    """decides the subcases of this part; returns False if a profile was found"""
    start = time.time()
    M, F, S = build(v, u, used)
    propagator = Solver(name='glucose4', bootstrap_with=M.clauses)
    todo = list(subcases(v))
    mine = todo[part - 1::parts]
    print('case %d:%d: subcases %d, in this run %d; partitions in the formula: %d of %d, variables %d; %.0f s'
          % (v, u, len(todo), len(mine), len(M.partitions[:used]), len(M.partitions), M.variables, time.time() - start),
          flush=True)
    further = [10, 11, v + 1, 1 if u == 0 else 0, v] + [z for z in range(9, 1, -1) if z not in (v, v + 1)]
    count = {'propagation': 0, 'solver': 0, 'split': 0}

    def two_favourites(y, pair):
        return [-W[y, z] for W in (F, S) for z in ALL if z != y and z not in pair]

    def decide(solver, depth, assumptions, path):
        """True if there is no solution"""
        if not propagator.propagate(assumptions)[0]:
            count['propagation'] += 1
            return True
        if solver is None:                              # a fresh solver for each subcase
            with Solver(name='glucose4', bootstrap_with=M.clauses + [[l] for l in assumptions]) as solver:
                return decide(solver, depth, assumptions, path)
        solver.conf_budget(CONFLICTS if depth < len(further) else -1)
        result = solver.solve_limited(assumptions=assumptions)
        if result is False:
            count['solver'] += 1
            return True
        if result is True:
            true = set(l for l in solver.get_model() if l > 0)
            holds = lambda l: l in true if l > 0 else -l not in true
            rankings = [sorted([z for z in ALL if z != x],
                               key=lambda a: sum(holds(M.prefers(x, b, a)) for b in ALL if b not in (a, x))) for x in ALL]
            print('SAT in case %d:%d, favourites %s; a profile:' % (v, u, path))
            for x, r in enumerate(rankings):
                print('  %d: %s' % (x, ' '.join(map(str, r))))
            stable = stable_partitions(rankings, M)
            print('direct test: stable partitions %d of %d, among those of the formula %d'
                  % (len(stable), len(M.partitions), sum(k < len(M.partitions[:used]) for k in stable)))
            return False
        count['split'] += 1
        y = further[depth]
        return all(decide(solver, depth + 1, assumptions + [F[y, a]], path + [a])
                   for a in ALL if a != y and even_first([a], path, v))

    for path in mine:
        since = time.time()
        if not decide(None, 0, two_favourites(10, path[:2]) + two_favourites(11, path[2:]), path):
            return False
        if time.time() - since > 10:
            print('  %d:%d favourites of 10 %s, of 11 %s: UNSAT, %.0f s'
                  % (v, u, tuple(path[:2]), tuple(path[2:]), time.time() - since), flush=True)
    print('case %d:%d part %d of %d: UNSAT for %d of %d subcases; by unit propagation %d, by the solver %d, splits %d; %.0f s'
          % (v, u, part, parts, len(mine), len(mine), count['propagation'], count['solver'], count['split'],
             time.time() - start), flush=True)
    propagator.delete()
    return True


def main():
    roots, part, parts, used = ROOTS, 1, 1, None
    for a in sys.argv[1:]:
        if a.startswith('root='):
            roots = [tuple(map(int, r.split(':'))) for r in a[5:].split(',')]
        elif a.startswith('part='):
            part, parts = map(int, a[5:].split('/'))
        elif a.startswith('partitions='):
            used = int(a[11:])
        else:
            sys.exit('unknown argument ' + a)
    assert all(r in ROOTS for r in roots)
    for v, u in roots:
        if not run(v, u, part, parts, used):
            return


if __name__ == '__main__':
    main()
