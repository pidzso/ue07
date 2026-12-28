"""The six rankings (7) in the proof of Theorem B(b), and their cycles of trades.

Checked from the definitions: the condition (M+); that every trade is improving for
both agents; that after the trades every agent has the neighbours of the beginning;
that after two rounds every agent is on its old vertex.

usage: python trade_cycles.py [control]
  control: one ranking is changed, and the order of the trades on the hexagon is
  changed; both must fail
"""
import itertools
import random
import sys

SIX = {1: [2, 3, 4, 6, 5], 2: [3, 1, 4, 6, 5], 3: [1, 6, 4, 5, 2],
       4: [3, 1, 6, 5, 2], 5: [6, 3, 1, 4, 2], 6: [4, 5, 3, 2, 1]}
FULL = {1: '123465', 2: '312465', 3: '316452', 4: '316452', 5: '631452', 6: '645321'}   # with i inserted
HEXAGON = [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1)]
TRIANGLES = [(1, 2), (2, 6), (6, 1), (3, 4), (4, 5), (5, 3)]


def m_plus(P):
    """for x < y and r < p, all different: if x prefers p to r, then y does"""
    rank = {x: {v: i for i, v in enumerate(P[x])} for x in P}
    for x, y in itertools.combinations(sorted(P), 2):
        for r, p in itertools.combinations([v for v in sorted(P) if v not in (x, y)], 2):
            if rank[x][p] < rank[x][r] and not rank[y][p] < rank[y][r]:
                return False
    return True


def neighbours(edges, x):
    return {v for e in edges for v in e if x in e and v != x}


def beats(ranking, new, old):
    """an injection from old into new sends every agent to an equal or better one"""
    return new != old and any(all(ranking.index(w) <= ranking.index(o) for o, w in zip(old, im))
                              for im in itertools.permutations(new, len(old)))


def trade(P, edges, x, y):
    """the arrangement after the trade, or None if it is not improving for both"""
    swap = {x: y, y: x}
    new = [(swap.get(u, u), swap.get(v, v)) for u, v in edges]
    ok = all(beats(P[z], neighbours(new, z), neighbours(edges, z)) for z in (x, y))
    return new if ok else None


def run(P, edges, trades, rounds=2):
    """'returns' if all trades are improving and the arrangement comes back"""
    now, graph = edges, []
    for _ in range(rounds):
        for x, y in trades:
            now = trade(P, now, x, y)
            if now is None:
                return f'trade of {x} and {y} is not improving'
        graph.append({frozenset(e) for e in now} == {frozenset(e) for e in edges})
    return ('returns' if now == edges else 'does not return',
            'same neighbours after each round' if all(graph) else 'same neighbours after the last round' if graph[-1]
            else 'other neighbours')


def main():
    assert all([int(c) for c in FULL[i] if int(c) != i] == SIX[i] for i in SIX)
    print('six agents: (M+)', m_plus(SIX))
    print('  hexagon, trades 3-6, 2-5, 1-4:', run(SIX, HEXAGON, [(3, 6), (2, 5), (1, 4)]))
    print('  two triangles 1 2 6 and 3 4 5, trades 2-5, 3-6, 1-4:', run(SIX, TRIANGLES, [(2, 5), (3, 6), (1, 4)]))
    rng = random.Random(1)
    for n in range(7, 13):
        P = {i: SIX[i] + list(range(n, 6, -1)) if i < 7 else [v for v in range(n, 0, -1) if v != i]
             for i in range(1, n + 1)}
        rest = [e for e in itertools.combinations(range(7, n + 1), 2) if rng.random() < .5]
        print(f'n {n}, with a random graph on the agents above 6: (M+)', m_plus(P),
              'hexagon', run(P, HEXAGON + rest, [(3, 6), (2, 5), (1, 4)])[0],
              ', triangles', run(P, TRIANGLES + rest, [(2, 5), (3, 6), (1, 4)])[0])
    for k in range(1, 5):
        def number(i, j):
            return (i - 1) * k + j
        P = {number(i, j): [number(int(c), t) for c in FULL[i] for t in range(1, k + 1) if (int(c), t) != (i, j)]
             for i in SIX for j in range(1, k + 1)}
        o = [number(i, j) for j in range(1, k + 1) for i in range(1, 7)]
        edges = [(o[t], o[(t + 1) % len(o)]) for t in range(len(o))]
        trades = [(number(x, j), number(y, j)) for x, y in ((3, 6), (2, 5), (1, 4)) for j in range(1, k + 1)]
        print(f'cycle C_{6 * k}: (M+)', m_plus(P), f'{2 * len(trades)} trades:', *run(P, edges, trades))


def control():
    P = dict(SIX)
    P[3] = [6, 1, 4, 5, 2]
    print('ranking of 3 changed to 6 1 4 5 2: (M+)', m_plus(P))
    P = dict(SIX)
    P[6] = [5, 4, 3, 2, 1]
    print('ranking of 6 changed to 5 4 3 2 1, hexagon:', run(P, HEXAGON, [(3, 6), (2, 5), (1, 4)]))
    print('hexagon, trades 2-5, 3-6, 1-4:', run(SIX, HEXAGON, [(2, 5), (3, 6), (1, 4)]))


if __name__ == '__main__':
    control() if 'control' in sys.argv else main()
