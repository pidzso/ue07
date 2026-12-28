"""Theorem A(b): the profile V_n has a best-only-stable partition for a list if and only if t >= q - 2.

Builds V_n from Definition 3.2, checks that it is iteratively mutually best, and
searches the partitions for every list of clique sizes with sum n until one
without a block is found. A branch of the search is cut only when two chosen
cliques block. t is the number of cliques of size one, q the number of cliques of
odd size at least three.

usage: python best_only_threshold.py LO HI [control]     all lists with LO <= n <= HI
  control   in place of V_n a profile in which partners are each other's favourites:
            it has stable partitions for all lists, so the lists with t < q - 2 must be reported
"""
import itertools
import sys
import time


def profile(n, control=False):
    """rank[x][y] = place of y in the ranking of x"""
    rank = []
    for x in range(n):
        k = x // 2
        lower = list(range(2 * k - 1, -1, -1))
        higher = list(range(n - 1, 2 * k + 1, -1))
        partner = [x ^ 1] if x ^ 1 < n else []
        order = lower + partner + higher if x % 2 == 0 and not control else partner + lower + higher
        assert sorted(order + [x]) == list(range(n))
        rank.append({y: i for i, y in enumerate(order)})
    return rank


def iteratively_mutually_best(rank):
    left = set(range(len(rank)))
    while len(left) > 1:
        favourite = {x: min(left - {x}, key=lambda y: rank[x][y]) for x in left}
        mutual = [x for x in left if favourite[favourite[x]] == x]
        if not mutual:
            return False
        left -= {mutual[0], favourite[mutual[0]]}
    return True


def block(rank, A, B):
    """best-only: does a swap between the cliques A and B make the best neighbour of both agents better?"""
    if len(A) == 1 or len(B) == 1:
        return False
    for x in A:
        for y in B:
            old_x, old_y = [z for z in A if z != x], [z for z in B if z != y]
            if (min(rank[x][z] for z in old_y) < min(rank[x][z] for z in old_x)
                    and min(rank[y][z] for z in old_x) < min(rank[y][z] for z in old_y)):
                return True
    return False


def stable_partition(rank, sizes, known):
    """a stable partition into cliques of these sizes, or None; known keeps the tested pairs of cliques"""
    def extend(free, sizes, chosen):
        if not free:
            return chosen
        for s in sorted(set(sizes)):                    # the size of the clique of the smallest free agent
            others = list(sizes)
            others.remove(s)
            for c in itertools.combinations(free[1:], s - 1):
                A = (free[0],) + c
                for B in chosen:
                    if (B, A) not in known:
                        known[B, A] = block(rank, B, A)
                    if known[B, A]:
                        break
                else:
                    found = extend([z for z in free[1:] if z not in c], others, chosen + [A])
                    if found:
                        return found
        return None

    return extend(list(range(len(rank))), sizes, [])


def lists(n, largest=None):
    if n == 0:
        yield []
    for s in range(min(n, largest or n), 0, -1):
        for rest in lists(n - s, s):
            yield [s] + rest


def main():
    lo, hi, control = int(sys.argv[1]), int(sys.argv[2]), 'control' in sys.argv[3:]
    start = time.time()
    rank = profile(10)
    figure = [(0, 1, 2), (3,), (4, 5, 6), (7, 8, 9)]
    print('Figure 1: V_10 with the partition %s: blocking pairs of cliques %d'
          % (figure, sum(block(rank, A, B) for A, B in itertools.combinations(figure, 2))))
    for n in range(lo, hi + 1):
        rank, known = profile(n, control), {}
        assert iteratively_mutually_best(rank)
        with_stable = without = 0
        wrong = []
        for sizes in lists(n):
            q, t = sum(s % 2 == 1 and s >= 3 for s in sizes), sizes.count(1)
            stable = stable_partition(rank, sizes, known) is not None
            with_stable += stable
            without += not stable
            if stable != (t >= q - 2):
                wrong.append(sizes)
        print('n = %d: lists %d, with a stable partition %d, without %d, lists that contradict t >= q - 2: %d%s; %.0f s'
              % (n, with_stable + without, with_stable, without, len(wrong), ' ' + str(wrong[:3]) if wrong else '',
                 time.time() - start), flush=True)


if __name__ == '__main__':
    main()
