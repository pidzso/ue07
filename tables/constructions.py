"""The constructions in the proofs of Theorems A(a), C, D and 5.2, for random IMB profiles and random lists.

Each run draws a list that satisfies the assumption of the theorem and an
iteratively mutually best profile, builds the partition as the proof says, and
tests all swaps between all cliques from the definition of the rule. The agents
are numbered in the pair order: the pairs are {0,1}, {2,3}, ..., and the last
agent is n-1 if n is odd.

usage: python constructions.py THEOREM RUNS [CONTROL]
  THEOREM   A (rule: best-only), C (RS), D (FG) or 5.2 (FG)
  CONTROL   changes the construction; then there must be partitions with a block:
    unclosed   for A, C and D: every cut takes any pairs and any further agent, without Lemma 2.4
    late       for D: the late pairs are given to the cliques in the reverse order (one profile with
               nine agents and cliques of sizes 4 and 5; RUNS must be 1)
    strong     for 5.2: strong arrows among the cores are kept
"""
import itertools
import random
import sys

rng = random.Random(5)
control = None
steps = {'cuts': 0, 'mutual': 0}


# ---------- profiles and blocks ----------
def random_profile(n):
    """rank[x][y] = place of y in the ranking of x; only agents of earlier pairs may come before the partner"""
    share = rng.choice((0, 0.03, 0.2, 0.5, 0.9, 1))      # how many earlier agents come before the partner
    shape = rng.randrange(3)
    popular = {rng.randrange(n) for _ in range(5)}
    rank = []
    for x in range(n):
        earlier = list(range(x // 2 * 2))
        later = [y for y in range(x // 2 * 2, n) if y not in (x, x ^ 1)]
        rng.shuffle(earlier)
        rng.shuffle(later)
        if shape == 1:                                  # mostly the latest ones first
            earlier.sort(key=lambda y: -y + rng.uniform(0, 4))
        if shape == 2:
            earlier.sort(key=lambda y: y not in popular)
        before = [y for y in earlier if rng.random() < share]
        after = [y for y in earlier if y not in before] + later
        rng.shuffle(after)
        order = before + [x ^ 1] * (x ^ 1 < n) + after
        rank.append({y: i for i, y in enumerate(order)})
    return rank


def is_imb(rank):
    n = len(rank)
    return all(sorted(r) == [y for y in range(n) if y != x] for x, r in enumerate(rank)) and all(
        rank[x][x ^ 1] < rank[x][y] for x in range(n) if x ^ 1 < n for y in range(x // 2 * 2 + 2, n))


def gains(rank, x, new, old, rule):
    a, b = sorted(rank[x][z] for z in new), sorted(rank[x][z] for z in old)
    if rule == 'best-only':
        return a[0] < b[0]
    if rule == 'RS':
        return len(a) >= len(b) and all(p < q for p, q in zip(a, b))
    return a[-1] < b[0]                                 # FG


def number_of_blocks(rank, cliques, rule):
    """the number of pairs of cliques that block; cliques of size one take no part"""
    large = [set(c) for c in cliques if len(c) > 1]
    return sum(any(gains(rank, x, Y - {y}, X - {x}, rule) and gains(rank, y, X - {x}, Y - {y}, rule) for x in X for y in Y)
               for X, Y in itertools.combinations(large, 2))


# ---------- the tools of Section 2 ----------
def links(rank, pairs):
    """for each pair of the list the set of the pairs that contain the favourites of its members"""
    R = [a for p in pairs for a in p]
    home = {a: p for p in pairs for a in p}
    favourite = {x: min((y for y in R if y != x), key=lambda y: rank[x][y]) for x in R}
    return {p: {home[favourite[a]] for a in p} for p in pairs}, {x: home[favourite[x]] for x in R}


def all_mutual(rank, pairs):
    return all(targets == {p} for p, targets in links(rank, pairs)[0].items())


def cut(rank, pairs, k):
    """Lemma 2.4: k pairs that are closed, an agent v outside with its favourite in them, the exile, the pairs that are left"""
    steps['cuts'] += 1
    if control == 'unclosed':
        T = rng.sample(pairs, k)
        v = rng.choice([a for p in pairs if p not in T for a in p])
    else:
        to, favourite = links(rank, pairs)
        first, rest = pairs[:k], pairs[k:]
        found = []
        for T in [first] + [[p for p in first if p != P] + [Q] for P in first for Q in rest]:   # the sets of the proof
            if all(to[p] <= set(T) for p in T):
                found += [(T, a) for p in pairs if p not in T for a in p if favourite[a] in T]
        T, v = rng.choice(found)
    own = next(p for p in pairs if v in p)
    exile = own[0] if own[1] == v else own[1]
    return [a for p in T for a in p] + [v], exile, [p for p in pairs if p not in T and p != own]


def serial_choice(rank, cores, sizes, choosers):
    """the choosers take their seats one after the other (Lemma 2.2); returns the cliques and those who found no seat"""
    cliques, alone = [list(c) for c in cores], []
    for w in choosers:
        free = [i for i in range(len(cores)) if len(cliques[i]) < sizes[i]]
        if free:
            cliques[min(free, key=lambda i: min(rank[w][a] for a in cores[i]))].append(w)
        else:
            alone.append(w)
    return cliques, alone


def shuffled(items):
    items = list(items)
    rng.shuffle(items)
    return items


# ---------- Theorem A(a) ----------
def two_odd_cliques(rank, Z, pairs, a, b):
    """Lemma 3.1: the first (a-1)/2 pairs with one more agent, and the rest"""
    S = {x for p in pairs[:(a - 1) // 2] for x in p}
    for u in sorted(set(Z) - S):
        X, Y = S | {u}, set(Z) - S - {u}
        assert (len(X), len(Y)) == (a, b)
        if not number_of_blocks(rank, [X, Y], 'best-only'):
            return [X, Y]
    raise AssertionError('Lemma 3.1 fails')


def odd_cliques(rank, pairs, sizes):
    """splits the pairs into q odd cliques of these sizes and q-2 single agents, as in the proof of Theorem A(a)"""
    q = len(sizes)
    assert 2 * len(pairs) == sum(sizes) + q - 2
    if q == 2:
        return two_odd_cliques(rank, [a for p in pairs for a in p], pairs, *sizes), []
    if all_mutual(rank, pairs):
        steps['mutual'] += 1
        given, start = [], 0
        for s in sizes:
            given.append([a for p in pairs[start:start + s // 2] for a in p])
            start += s // 2
        return serial_choice(rank, given, sizes, shuffled(a for p in pairs[start:] for a in p))
    i = rng.randrange(q)
    clique, exile, left = cut(rank, pairs, sizes[i] // 2)
    cliques, alone = odd_cliques(rank, left, sizes[:i] + sizes[i + 1:])
    return cliques + [clique], alone + [exile]


def random_list_A():
    odd = [rng.choice((3, 3, 5, 7)) for _ in range(rng.randint(0, 6))]
    return odd, [rng.choice((2, 2, 4, 6)) for _ in range(rng.randint(0, 3))], max(0, len(odd) - 2) + rng.choice((0, 0, 1, 2))


def construct_A(rank, sizes):
    odd, even, t = sizes
    agents, cliques = list(range(len(rank))), []
    for s in even:
        cliques.append(agents[:s])
        agents = agents[s:]
    if len(odd) <= 1:
        rng.shuffle(agents)
        for s in odd:
            cliques.append(agents[:s])
            agents = agents[s:]
        return cliques + [[a] for a in agents]
    m = sum(odd) + len(odd) - 2
    placed, alone = odd_cliques(rank, [tuple(agents[i:i + 2]) for i in range(0, m, 2)], odd)
    return cliques + placed + [[a] for a in alone + agents[m:]]


# ---------- Theorem C ----------
def random_list_C():
    """multiplicities m_s and an order of the critical sizes that satisfies (2)"""
    while True:
        m = {s: rng.choice((1, 2, 3, 3, 4, 5)) for s in rng.sample((1, 2, 3, 4, 5, 6, 7), rng.randint(1, 4))}
        critical = shuffled(s for s in m if s % 2 and s >= 3 and m[s] >= 3)
        h = (m.get(1, 0) + sum(s for s in m if s % 2 == 0) + sum(s for s in m if s % 2 and s >= 3 and m[s] == 1)
             + sum(s - 1 for s in m if s % 2 and s >= 3 and m[s] == 2))
        if all(sum(m[c] - 2 for c in critical[:j]) <= h + 2 * (j - 1) for j in range(1, len(critical) + 1)):
            return m, critical, h


def construct_C(rank, sizes):
    m, critical, h = sizes
    n, r = len(rank), len(critical)
    numbers = [(s, (m[s] - 1) * s // 2) for s in m if s % 2 == 0]
    numbers += [(s, (s + 1) // 2) for s in m if s % 2 and s >= 3 and m[s] == 2]
    numbers += [(s, (m[s] * (s + 1) - 2) // 2 - (j < r - 1)) for j, s in enumerate(critical)]
    pairs, start = {}, 0
    for s, number in numbers:                           # the pairs are given out in the pair order
        pairs[s] = [(2 * i, 2 * i + 1) for i in range(start, start + number)]
        start += number
    pool = shuffled(range(2 * start, n))
    cliques = []
    for j in range(r - 1, -1, -1):                      # the last critical size is filled first
        s = critical[j]
        if j < r - 1:
            pairs[s].append((pool.pop(), pool.pop()))
        placed, alone = odd_cliques(rank, pairs[s], [s] * m[s])
        cliques += placed
        pool = shuffled(pool + alone)
    assert len(pool) == h
    for s in m:
        if s % 2 == 0:
            agents = [a for p in pairs[s] for a in p] + [pool.pop() for _ in range(s)]
            cliques += [agents[i:i + s] for i in range(0, len(agents), s)]
        elif s >= 3 and m[s] == 2:
            Z = [a for p in pairs[s] for a in p] + [pool.pop() for _ in range(s - 1)]
            cliques += two_odd_cliques(rank, Z, pairs[s], s, s)
        elif s >= 3 and m[s] == 1:
            cliques.append([pool.pop() for _ in range(s)])
    return cliques + [[a] for a in pool]


# ---------- Theorem D ----------
def random_list_D():
    """numbers of cliques of size two, of triangles, of singletons, and the sizes that are at least four, with (3)"""
    big = [rng.choice((4, 4, 5, 5, 6, 7, 8)) for _ in range(rng.randint(0, 4))]
    t = rng.randint(0, 4)
    return rng.randint(0, 2), rng.randint(0, t + sum(s - 4 for s in big)), t, big


def construct_D(rank, sizes):
    two, p, t, big = sizes
    agents, r = list(range(len(rank))), len(big)
    cliques = [agents[2 * i:2 * i + 2] for i in range(two)]
    agents = agents[2 * two:]
    while t > p:
        cliques.append([agents.pop()])
        t -= 1
    W = [agents.pop()] if len(agents) % 2 else []
    R = [tuple(agents[i:i + 2]) for i in range(0, len(agents), 2)]
    while p:
        assert len(R) >= 2 * p + 2 * r
        if all_mutual(rank, R):                         # Case 1
            steps['mutual'] += 1
            cores = R[:p + r]
            rest = shuffled([a for q in R[p + r:] for a in q] + W)
            placed, alone = serial_choice(rank, cores, [3] * p + big, rest)
            return cliques + placed + [[a] for a in alone]
        clique, exile, R = cut(rank, R, 1)
        cliques.append(clique)
        p -= 1
        if t:
            cliques.append([exile])
            t -= 1
        else:
            W.append(exile)
    assert t == 0 and len(R) >= 2 * r                   # Case 2
    early, late = R[:r], R[len(R) - r:]
    choosers = shuffled(W + [a for q in R[r:len(R) - r] for a in q])
    placed = [list(q) for q in early]
    full = [i for i in range(r) if big[i] == 4]
    for w in choosers:
        free = [i for i in range(r) if len(placed[i]) < big[i] - 2]
        i = min(free, key=lambda i: min(rank[w][a] for a in early[i]))
        placed[i].append(w)
        if len(placed[i]) == big[i] - 2:
            full.append(i)
    if control == 'late':
        full.reverse()
    for i, L in zip(full, late):
        placed[i] += L
    return cliques + placed


def test_late_pairs():
    """a profile for which the order of the late pairs matters"""
    global control
    rows = ['12345678', '02345678', '30145678', '20145678', '50123678', '40123678', '23450178', '23450168', '01674523']
    rank = [{int(c): i for i, c in enumerate(row)} for row in rows]
    assert is_imb(rank)
    for control, text in ((None, 'as in the proof'), ('late', 'control late')):
        cliques = construct_D(rank, (0, 0, 0, [4, 5]))
        print('Theorem D, one profile, %s: cliques %s; partitions with a block %d'
              % (text, [sorted(c) for c in cliques], number_of_blocks(rank, cliques, 'FG') > 0))


# ---------- Theorem 5.2 ----------
def random_list_S():
    big = [rng.choice((3, 3, 3, 4, 5, 6)) for _ in range(rng.randint(1, 7))]
    return rng.randint(0, 2), big, rng.randint(0, 3)


def remove_strong_arrows(rank, cores):
    for D, E in itertools.permutations(cores, 2):
        for x in D:
            if all(rank[x][a] < rank[x][x ^ 1] for a in E):
                order = sorted(rank[x], key=rank[x].get)
                a = rng.choice(E)
                order.remove(a)
                order.insert(rng.randint(order.index(x ^ 1) + 1, len(order)), a)
                rank[x] = {y: i for i, y in enumerate(order)}


def construct_S(rank, sizes):
    two, big, t = sizes
    pairs = [(2 * i, 2 * i + 1) for i in range(two + len(big))]
    placed, alone = serial_choice(rank, pairs[two:], big, shuffled(range(2 * len(pairs), len(rank))))
    return [list(p) for p in pairs[:two]] + placed + [[a] for a in alone]


# ---------- the runs ----------
def main():
    global control
    theorem, runs = sys.argv[1], int(sys.argv[2])
    control = sys.argv[3] if len(sys.argv) > 3 else None
    assert control in {'A': (None, 'unclosed'), 'C': (None, 'unclosed'), 'D': (None, 'unclosed', 'late'),
                       '5.2': (None, 'strong')}[theorem]
    if control == 'late':
        assert runs == 1
        return test_late_pairs()
    seen, built, bad, skipped, largest = set(), 0, 0, 0, 0
    while built + skipped < runs:
        if theorem == 'A':
            sizes = odd, even, t = random_list_A()
            wanted, construct, rules = odd + even + [1] * t, construct_A, ['best-only', 'RS', 'FG']
        elif theorem == 'C':
            sizes = random_list_C()
            wanted, construct, rules = [s for s in sizes[0] for _ in range(sizes[0][s])], construct_C, ['RS']
        elif theorem == 'D':
            sizes = two, p, t, big = random_list_D()
            wanted, construct, rules = [2] * two + [3] * p + [1] * t + big, construct_D, ['FG']
        else:
            sizes = two, big, t = random_list_S()
            wanted, construct, rules = [2] * two + big + [1] * t, construct_S, ['FG']
        n = sum(wanted)
        if n < 2:
            continue
        rank = random_profile(n)
        if theorem == '5.2' and control != 'strong':
            remove_strong_arrows(rank, [(2 * i, 2 * i + 1) for i in range(two, two + len(big))])
        assert is_imb(rank)
        try:
            cliques = construct(rank, sizes)
        except AssertionError:                          # without Lemma 2.4 Lemma 3.1 need not apply
            if control != 'unclosed':
                raise
            skipped += 1
            continue
        assert sorted(a for c in cliques for a in c) == list(range(n)) and sorted(map(len, cliques)) == sorted(wanted)
        built += 1
        seen.add(tuple(sorted(wanted)))
        largest = max(largest, n)
        bad += any(number_of_blocks(rank, cliques, rule) for rule in rules)
    print('Theorem %s, %s: partitions built %d, different lists %d, largest n %d; cuts %d, all pairs mutually favourite %d%s; '
          'partitions with a block %d'
          % (theorem, 'control ' + control if control else 'as in the proof', built, len(seen), largest,
             steps['cuts'], steps['mutual'], ', not built %d' % skipped if skipped else '', bad))


if __name__ == '__main__':
    main()
