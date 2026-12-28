"""Theorem B and Proposition 4.1: the profile (4) and its extensions have no RS-stable partition into triangles.

The agents 0, ..., 8 are A, A', B, B', C, C', x, y, z; the further agents u_1, ..., u_m
are 9, ..., 8 + m, with m = 3(k - 3). The program builds the profile for k triangles
from the rows (4) and the order (5), checks that it is iteratively mutually best,
and searches all partitions into k triangles. A branch of the search is cut only
when two chosen triangles block.

usage: python triangles_profile.py K [K ...]     the profiles for these k
       python triangles_profile.py twins T       k = 3, with the two twins of each foreign letter in random order, T times
       python triangles_profile.py control       changed profiles, which must have stable partitions
"""
import itertools
import random
import sys

ROWS = {'A': 'A y z x C B', 'B': 'A B z x C y', 'C': 'B C z A x y',
        'x': 'y C z B A', 'y': 'C x B z A', 'z': 'y B x A C'}
FURTHER = 'z x B C A y'                                  # how the further agents rank the nine: the order (5)
AGENTS = {'A': [0, 1], 'B': [2, 3], 'C': [4, 5], 'x': [6], 'y': [7], 'z': [8]}


def profile(k, rows=ROWS, further=FURTHER, rng=None):
    """the rankings, best first; with rng the twins of a letter come in random order"""
    def agents(row):
        out = []
        for letter in row.split():
            twins = list(AGENTS[letter])
            if rng:
                rng.shuffle(twins)
            out += twins
        return out

    u = list(range(9, 3 * k))
    R = []
    for letter in 'AABBCCxyz':
        i = len(R)
        R.append([a for a in agents(rows[letter]) if a != i] + u[::-1])
    for i in u:
        R.append([a for a in u if a != i] + agents(further))
    assert all(sorted(r + [i]) == list(range(3 * k)) for i, r in enumerate(R))
    return R


def pair_order(R):
    """repeatedly removes two agents that are each other's favourites; None if that stops too early"""
    left, pairs = set(range(len(R))), []
    while len(left) > 1:
        favourite = {i: next(a for a in R[i] if a in left) for i in left}
        mutual = [i for i in sorted(left) if favourite[favourite[i]] == i]
        if not mutual:
            return None
        pairs.append((mutual[0], favourite[mutual[0]]))
        left -= set(pairs[-1])
    return pairs


def stable_partitions(R):
    n = len(R)
    rank = [{a: i for i, a in enumerate(r)} for r in R]
    known = {}

    def prefers(i, new, old):                           # RS for two pairs of agents
        a, b = sorted(rank[i][z] for z in new)
        c, d = sorted(rank[i][z] for z in old)
        return a < c and b < d

    def block(S, T):
        if (S, T) not in known:
            known[S, T] = any(prefers(i, [a for a in T if a != j], [a for a in S if a != i])
                              and prefers(j, [a for a in S if a != i], [a for a in T if a != j])
                              for i in S for j in T)
        return known[S, T]

    found = []

    def extend(free, chosen):
        if not free:
            found.append(chosen)
            return
        for two in itertools.combinations(free[1:], 2):
            T = (free[0],) + two
            if not any(block(S, T) for S in chosen):
                extend([a for a in free if a not in T], chosen + [T])

    extend(list(range(n)), [])
    return found


def number_of_partitions(k):
    return 1 if k == 0 else number_of_partitions(k - 1) * (3 * k - 1) * (3 * k - 2) // 2


def report(name, R):
    pairs, k = pair_order(R), len(R) // 3
    print('%s: agents %d, pair order %s, partitions %d, RS-stable %d'
          % (name, len(R), pairs, number_of_partitions(k), len(stable_partitions(R))), flush=True)


def main():
    if sys.argv[1] == 'control':
        report('k = 3, z ranks A first', profile(3, dict(ROWS, z='A y B x C')))
        report('k = 3, x exchanges z and B', profile(3, dict(ROWS, x='y C B z A')))
        report('k = 4, the further agents rank the nine in the order A B C x y z', profile(4, further='A B C x y z'))
        report('twelve agents with a common ranking', [[a for a in range(12) if a != i] for i in range(12)])
    elif sys.argv[1] == 'twins':
        rng, tests = random.Random(1), int(sys.argv[2])
        bad = 0
        for _ in range(tests):
            R = profile(3, rng=rng)
            assert pair_order(R)
            bad += bool(stable_partitions(R))
        print('k = 3, twins in random order: profiles %d, with an RS-stable partition %d' % (tests, bad))
    else:
        R = profile(3)
        for i, r in enumerate(R):
            print('  %s: %s' % ("A A' B B' C C' x y z".split()[i], ' '.join("A A' B B' C C' x y z".split()[a] for a in r)))
        for k in map(int, sys.argv[1:]):
            report('k = %d' % k, profile(k))


if __name__ == '__main__':
    main()
