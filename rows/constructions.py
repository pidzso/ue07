"""The orders of Sections 3 and 4 for narcissistic single-peaked profiles on the axis
1 < ... < n, built from the rules as they are worded in the paper and tested pair by
pair from the definition of a blocking pair.

usage: python constructions.py figure          the example of Figure 1
       python constructions.py all N           the path, all profiles on N agents
       python constructions.py random COUNT N0 N1 [nostart | notail | norule2]
                                               the path and the cycle (N0 >= 15), random
                                               profiles; with a last argument (control) a
                                               part of the construction is switched off
"""
import itertools
import random
import sys


def ranks(P):
    return {x: {v: i for i, v in enumerate(L)} for x, L in P.items()}


# ---------- direct test ----------
def gains(rank, new, old):
    a, b = sorted(rank[v] for v in new), sorted(rank[v] for v in old)
    return len(a) == len(b) and a != b and all(p <= q for p, q in zip(a, b))


def blocking_pairs(rk, seq, cyclic):
    n, nb = len(seq), {}
    for i, a in enumerate(seq):
        nb[a] = {seq[j % n] for j in (i - 1, i + 1) if cyclic or 0 <= j < n}
    out = []
    for x, y in itertools.combinations(seq, 2):
        new_x = {y if v == x else v for v in nb[y]}
        new_y = {x if v == y else v for v in nb[x]}
        if gains(rk[x], new_x, nb[x]) and gains(rk[y], new_y, nb[y]):
            out.append((x, y))
    return out


# ---------- Section 3 ----------
def layer(rk, l, r, off=''):
    """size of the next layer and the rule; l is the last seated agent, r the remaining ones"""
    h = len(r)

    def anchored(j):
        return j == h or rk[r[j - 1]][l] < rk[r[j - 1]][r[j]]
    for j in range(1, min(3, h) + 1):
        if anchored(j):
            return j, '0'
    t = [None] + [max(k for k in range(j + 1, h + 1) if rk[r[j - 1]][r[k - 1]] < rk[r[j - 1]][l])
                  for j in (1, 2, 3)]
    if t[1] <= 4 and t[1] <= t[2]:
        return 1, 'I'
    if off != 'norule2' and (t[3] >= t[2] or t[3] >= 6 or (t[3] == 5 and anchored(4))):
        return 2, 'II'
    return 3, 'III'


def add_layers(rk, seq, n, off=''):
    seq, layers = list(seq), []                         # layers: (agent seated before, size, rule)
    while len(seq) < n:
        top = len(seq)                                  # the seated agents are 1, ..., top
        k, rule = layer(rk, seq[-1], list(range(top + 1, n + 1)), off)
        layers.append((seq[-1], k, rule))
        seq += range(top + k, top, -1)
    return seq, layers


def path_order(rk, off=''):
    n = len(rk)
    start = min(x for x in rk if x > 1 and rk[x][x - 1] == 0)   # lowest agent with its favourite on the left
    return add_layers(rk, range(start, 0, -1), n, off)


# ---------- Section 4 ----------
def cycle_order(rk, off=''):
    n = len(rk)

    def prefers(x, u, v):
        return rk[x][u] < rk[x][v]
    k, _ = layer(rk, 1, list(range(3, n + 1)), off)
    start = [2, 1]
    if k == 2 and prefers(4, n - 2, 3) and off != 'nostart':    # case A
        start = [4, 5, 6, 3, 2, 1] if prefers(6, 3, 9) else [1, 2, 3]
    seq, layers = add_layers(rk, start, n, off)
    v, sizes, rules = start[0], [q[1] for q in layers], [q[2] for q in layers]
    name = ','.join(map(str, start))
    if off == 'notail':
        return seq, name + ' no tail'
    R = 0
    if len(sizes) >= 3 and sizes[-1] == 1 and sizes[-2] >= 2 and rules[-3] == 'I':          # (*)
        R, before, star = sizes[-2] + 2, len(layers) - 4, '(*)'
        if not prefers(n - R + 1, v, n - 1):
            R = 0
    elif len(sizes) >= 2 and start == [2, 1] and sizes[-1] == 3 and rules[-2] == 'I':       # (**)
        R, star = 4, '(**)'
        if not prefers(n - 3, 1, n):
            R = 0
    if not R:
        return seq, name + ' no tail'
    l, r = seq[n - R - 1], [None] + list(range(n - R + 1, n + 1))
    if R == 4:
        o = [1, 2, 4, 3] if prefers(r[2], r[4], r[1]) and prefers(r[3], r[1], r[4]) else [1, 2, 3, 4]
    elif prefers(r[2], l, r[4]):
        o = [2, 1, 4, 3, 5]
    elif prefers(r[2], r[1], r[5]):
        o = [1, 2, 4, 3, 5]
    elif not (before >= 0 and rules[before] == 'I'):
        o = [3, 4, 2, 1, 5]
    else:
        R, r, o = 6, [None, l] + r[1:], [2, 1, 6, 3, 4, 5]
    return seq[:n - R] + [r[i] for i in o], f'{name} tail {star} ' + ''.join(map(str, o))


# ---------- profiles ----------
def random_profile(n, mode):
    P = {}
    for x in range(1, n + 1):
        left, right, P[x] = list(range(x - 1, 0, -1)), list(range(x + 1, n + 1)), []
        p = random.choice([.1, .3, .5, .7, .9]) if mode else .5
        while left or right:
            P[x].append((left if left and (not right or random.random() < p) else right).pop(0))
            if mode == 2 and random.random() < .15:
                p = 1 - p
    return P


def all_profiles(n):
    lists = []
    for x in range(1, n + 1):
        lists.append([])
        for places in itertools.combinations(range(n - 1), x - 1):
            left, right = iter(range(x - 1, 0, -1)), iter(range(x + 1, n + 1))
            lists[-1].append({next(left) if i in places else next(right): i for i in range(n - 1)})
    for t in itertools.product(*lists):
        yield dict(enumerate(t, 1))


# ---------- runs ----------
def figure():
    points = [0, 6, 7, 9, 15, 17, 26, 31, 33, 38, 39, 41]
    P = {}
    for i, p in enumerate(points, 1):
        dist = {j: abs(p - q) for j, q in enumerate(points, 1) if j != i}
        assert len(set(dist.values())) == len(points) - 1       # no ties
        P[i] = sorted(dist, key=dist.get)
    rk = ranks(P)
    seq, layers = path_order(rk)
    print('order', seq, 'layers (size, rule)', [q[1:] for q in layers], 'blocking pairs', blocking_pairs(rk, seq, False))


def every(n):
    count = bad = 0
    for rk in all_profiles(n):
        count += 1
        bad += bool(blocking_pairs(rk, path_order(rk)[0], False))
    print(f'path, n {n}: all {count} profiles, orders with a blocking pair {bad}')


def many(count, n0, n1, off):
    random.seed(7)
    bad, kinds = {'path': 0, 'cycle': 0}, {}
    example = None
    for _ in range(count):
        n = random.randint(n0, n1)
        P = random_profile(n, random.randint(0, 2))
        if random.random() < .3:                        # case A: 3, 4, 5 like all agents on the right first
            for x in (3, 4, 5):
                P[x] = list(range(x + 1, n + 1)) + list(range(x - 1, 0, -1))
        for _ in range(60):                             # steer towards profiles with a tail
            if 'no tail' not in cycle_order(ranks(P))[1] or random.random() < .005:
                break
            Q = random_profile(n, random.randint(1, 2))
            for x in random.sample(range(n - 8, n + 1), 4):
                P[x] = Q[x]
        rk = ranks(P)
        seq, kind = cycle_order(rk, off)
        kinds[kind] = kinds.get(kind, 0) + 1
        for what, o in (('path', path_order(rk, off)[0]), ('cycle', seq)):
            assert sorted(o) == list(range(1, n + 1))
            b = blocking_pairs(rk, o, what == 'cycle')
            bad[what] += bool(b)
            if b and example is None:
                example = f'{what} {o} blocking pairs {b}'
    print(f'{off or "as stated"}: random profiles {count}, n = {n0} to {n1}; orders with a blocking pair:',
          f'path {bad["path"]}, cycle {bad["cycle"]}')
    if example:
        print('  first one:', example)
    for k in sorted(kinds):
        print(f'  start {k}: {kinds[k]}')


if __name__ == '__main__':
    if sys.argv[1] == 'figure':
        figure()
    elif sys.argv[1] == 'all':
        every(int(sys.argv[2]))
    else:
        many(*map(int, sys.argv[2:5]), sys.argv[5] if len(sys.argv) > 5 else '')
