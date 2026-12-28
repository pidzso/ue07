"""Checks the table in the proof of Lemma 4.2 (Table 2), read from ue07-rows.tex.

An entry names a pair, the agent x that does not gain, and relations "old > new"
between its exchanged neighbours. It is accepted if
  (1) every relation follows from the facts listed before the lemma, the facts of the
      case, "on each side of x the nearer agent is better", and transitivity;
  (2) the relations show that x does not gain, by (F2): the old neighbours can be
      matched with the new ones such that each old one is better, or one old
      neighbour is better than all new ones, or one new one is worse than all old ones.
All pairs of agents of a tail, and all pairs with l where the table treats l, must
occur. The parts (i), (ii), (iii), (v), (vi) of the lemma are checked from the same facts.

usage: python tail_table.py [nocase]
  nocase (control): the facts of the cases are left out; entries must fail then
"""
import itertools
import re
import sys

# places on the axis; "1" stands for the agent 1 when the start is 2,1 (then v = 2)
AXIS = {'1': 1, 'v': 2, "l'": 3, 'l': 4, **{f'{c}{i}': 4 + i for c in 'rq' for i in range(1, 7)}}


def facts(text):
    """'r1: r2>l>v>r3; r2: ...' -> {agent: [chain, ...]}"""
    out = {}
    for part in filter(None, text.replace(' ', '').split(';')):
        x, chain = part.split(':')
        out.setdefault(x, []).append(chain.split('>'))
    return out


STAR4 = 'r1: r2>l>v>r3; r2: r3>r1; r3: r4>l; l: l\'>r4;'          # (*), R = 4
STAR5 = 'r1: r2>l>v>r4; r2: r3>r1; r3: r4>r1; r4: r1>r5; l: l\'>r4;'  # (*), R = 5
TWO4 = 'r1: r2>l>1>r4; r2: r3>r1; r3: r4>r1; l: l\'>r4;'          # (**)
SIX = 'q1: q2>l>q5; q2: q3>q1>v>q5; q3: q4>q2; q4: q5>q2; q5: q2>q6; l: l\'>q4;'
TAILS = {                                                       # tail: [(facts, facts of the case), ...]
    'r1r2r3r4': [(STAR4, 'r2: r1>r4'), (STAR4, 'r3: r4>r1'), (TWO4, '')],
    'r1r2r4r3': [(STAR4, 'r2: r4>r1; r3: r1>r4')],
    'r2r1r4r3r5': [(STAR5, 'r2: l>r4')],
    'r1r2r4r3r5': [(STAR5, 'r2: r4>l; r2: r1>r5')],
    'r3r4r2r1r5': [(STAR5, 'r2: r4>l; r2: r5>r1')],
    'q2q1q6q3q4q5': [(SIX, 'q3: q6>q2')],
}


def order_of(x, agents, F):
    """all pairs (p, q) such that x certainly prefers p to q"""
    a = AXIS
    R = {(p, q) for p in agents for q in agents if x not in (p, q)
         and (a[x] < a[p] < a[q] or a[q] < a[p] < a[x])}
    for chain in F.get(x, []):
        R |= set(zip(chain, chain[1:]))
    for k, p, q in itertools.product(agents, repeat=3):
        if (p, k) in R and (k, q) in R:
            R.add((p, q))
    assert not any((q, p) in R for p, q in R)
    return R


def names(tex):
    return re.findall(r"l'|[rq]\d|[lv]", tex.replace(r'\ell', 'l').replace('_', ''))


def read_table():
    with open('ue07-rows.tex', encoding='utf-8') as h:
        tex = h.read()
    tex = tex[:tex.index(r'\label{tab:tails}')]
    tex = tex[tex.rindex(r'\begin{table}'):tex.rindex(r'\caption')]
    for part in tex.split(r'\textbf{Tail}')[1:]:
        tail = ''.join(names(part[:part.index('$', part.index('$') + 1)]))
        entries = []
        for item in part[part.index(r'[2pt]'):].replace(r'With $\ell$:', ';').split(';'):
            m = re.search(r'\$([^$]*)\$:(.*)$', item, re.S)             # $pair$: the reason
            if m:
                pair, reason, relations = names(m[1]), m[2], []
                if 'excluded by the case' in reason:
                    entries.append((pair, None, []))
                    continue
                groups = re.findall(r'\$([^$]*)\$', reason)
                x, first = groups[0].split(r'\colon')
                for g in [first] + groups[1:]:
                    old, new = g.split(r'\pr')
                    relations += itertools.product(names(old), names(new))
                entries.append((pair, names(x)[0], relations))
        yield tail, entries


def check(tail, entries, F, withl):
    """number of entries that are not accepted"""
    order = names(tail)
    seats = ["l'", 'l'] + order + ['v', '1']            # v and 1 follow the last agent on the cycle

    def nb(x):
        return {seats[seats.index(x) - 1], seats[seats.index(x) + 1]}
    agents = seats if tail[0] == 'q' else [a for a in AXIS if a[0] != 'q' and a != 'r6']
    bad = 0
    for (a, b), x, relations in entries:
        if x is None:                                   # r2 and r3 block exactly in the other case
            assert tail == 'r1r2r3r4' and (a, b) == ('r2', 'r3')
            assert nb(a) - {b} == {'r1'} and nb(b) - {a} == {'r4'}
            continue
        y = b if x == a else a
        old, new = nb(x) - {y}, nb(y) - {x}
        old, new = old - new, new - old
        assert x in (a, b) and all(o in old and w in new for o, w in relations), (tail, a, b)
        sure = order_of(x, agents, F)
        follows = all(q in sure for q in relations)
        enough = (any(set(zip(p, sorted(new))) <= set(relations) for p in itertools.permutations(old)) or
                  any(all((o, w) in relations for w in new) for o in old) or
                  any(all((o, w) in relations for o in old) for w in new))
        if not (follows and enough):
            bad += 1
    pairs = [frozenset(e[0]) for e in entries]
    assert len(set(pairs)) == len(pairs)
    assert set(pairs) == {frozenset(p) for p in itertools.combinations(order + ['l'] * withl, 2)}
    return bad


def other_parts(tail, F):
    """(i), (ii), (iii), (v), (vi) of the lemma"""
    s = names(tail)
    seats = ['l'] + s + ['v']
    e = s[-1]

    def nb(x):
        return {seats[seats.index(x) - 1], seats[seats.index(x) + 1]}

    def sure(x, p, q):
        return (p, q) in order_of(x, list(dict.fromkeys(['1', 'v', 'l'] + s)), F)
    one = AXIS[s[0]] <= AXIS['l'] + 3 and sure(s[0], s[1], 'l')
    two = all(any(w != 'l' and sure(x, w, 'l') for w in nb(x)) for x in s[1:-1])
    three = sure(e, s[-2], 'l')
    five = all(all(sure(x, w, '1') for w in nb(x) - {e}) or
               any(sure(x, w, '1') and sure(x, w, e) for w in nb(x) - {e}) for x in s[:-1])
    low = {f'{tail[0]}1', f'{tail[0]}2'}
    return one and two and three and five and all(nb(x) != low for x in s)


if __name__ == '__main__':
    nocase = 'nocase' in sys.argv
    total = rejected = 0
    seen = []
    for tail, entries in read_table():
        withl = any('l' in e[0] for e in entries)
        assert withl == (tail != 'r3r4r2r1r5')
        seen.append(tail)
        bad, parts = 0, True
        for base, case in TAILS[tail]:
            F = facts(base + ('' if nocase else case))
            bad = max(bad, check(tail, entries, F, withl))
            parts = parts and other_parts(tail, F)
        total += len(entries)
        rejected += bad
        print(f'tail {tail}: entries {len(entries)}, every pair once, not accepted {bad}; '
              f'other parts of the lemma {"hold" if parts else "NOT SHOWN"}')
    assert seen == list(TAILS)
    print(f'all: entries {total}, not accepted {rejected}')
