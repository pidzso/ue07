"""Example 5.4 and Proposition 5.7: two small profiles under the rule FG, all partitions and all swaps from the definition.

usage: python small_profiles.py [control]
  control   in each profile one ranking is changed; then the statements must fail
"""
import itertools
import sys

FIVE = {0: '2134', 1: '4320', 2: '1403', 3: '0241', 4: '3012'}
FIVE_BLOCKS = {'012|34': '13', '013|24': '04', '014|23': '42', '023|14': '24', '024|13': '23',      # as in Example 5.4
               '034|12': '01', '234|01': '31', '134|02': '32', '124|03': '40', '123|04': '10'}
SIX = {0: '13542', 1: '35042', 2: '50143', 3: '24015', 4: '02153', 5: '32410'}


def blocks(ranking, A, B):
    """the pairs x in A, y in B that both prefer every new neighbour to every old one"""
    place = {x: {int(c): i for i, c in enumerate(r)} for x, r in ranking.items()}
    gains = lambda x, new, old: max(place[x][z] for z in new) < min(place[x][z] for z in old)
    return [(x, y) for x in sorted(A) for y in sorted(B) if gains(x, B - {y}, A - {x}) and gains(y, A - {x}, B - {y})]


def name(A, B):
    return '|'.join(''.join(map(str, sorted(c))) for c in (A, B))


def five(ranking):
    assert all(sorted(r + str(x)) == list('01234') for x, r in ranking.items())
    found = {}
    for c in itertools.combinations(range(5), 3):
        A, B = set(c), set(range(5)) - set(c)
        found[name(A, B)] = blocks(ranking, A, B)
    listed = sum((int(FIVE_BLOCKS[p][0]), int(FIVE_BLOCKS[p][1])) in b for p, b in found.items())
    print('Example 5.4: partitions into sizes 3 and 2: %d, FG-stable %d %s, blocks of the example confirmed %d of %d'
          % (len(found), sum(not b for b in found.values()), [p for p, b in found.items() if not b], listed, len(FIVE_BLOCKS)))


def six(ranking):
    assert all(sorted(r + str(x)) == list('012345') for x, r in ranking.items())
    moves = {}
    for c in itertools.combinations(range(1, 6), 2):
        A = {0} | set(c)
        B = set(range(6)) - A
        moves[name(A, B)] = {}
        for x, y in blocks(ranking, A, B):
            new = sorted([A - {x} | {y}, B - {y} | {x}], key=min)
            moves[name(A, B)][x, y] = name(*new)
    stable = [p for p in moves if not moves[p]]

    def reached(p):
        seen, todo = {p}, [p]
        while todo:
            for q in moves[todo.pop()].values():
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
        return seen

    on_cycle = [p for p in moves if any(p in reached(q) for q in moves[p].values())]
    never = [p for p in moves if not reached(p) & set(stable)]
    print('Proposition 5.7: partitions into two triangles: %d, FG-stable %d: %s' % (len(moves), len(stable), ' '.join(stable)))
    for p in moves:
        for (x, y), q in moves[p].items():
            print('  %s, swap of %d and %d: %s' % (p, x, y, q))
    print('Proposition 5.7: partitions with exactly one block %d, on a cycle %d, from which no stable one is reached %d'
          % (sum(len(m) == 1 for m in moves.values()), len(on_cycle), len(never)))


if __name__ == '__main__':
    if sys.argv[1:] == ['control']:
        print('control: agent 0 ranks 1 2 3 4 in the first profile and 2 4 1 3 5 in the second one')
        five(FIVE | {0: '1234'})
        six(SIX | {0: '24135'})
    else:
        five(FIVE)
        six(SIX)
