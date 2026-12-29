# Supplementary programs for "Swap-stable seatings at separate tables under iteratively mutually best preferences"

This folder holds the programs and Lean files of the paper `ue07-tables.tex`, `ue07-tables.pdf`. Agents rank each other and are split into cliques of prescribed sizes; two agents of different cliques block if both prefer the neighbours that they get by trading places, and a partition is stable if no two agents block. The profiles are iteratively mutually best (IMB): the agents split into successive pairs of mutual favourites. The paper compares three rules for sets of neighbours. If only the best neighbour counts, a stable partition always exists if and only if t >= q - 2, where t is the number of cliques of size one and q the number of cliques of odd size at least three (Theorem A). Under the responsive rule RS, k triangles can fail for every k >= 3 (Theorem B), and a condition on the multiplicities of the odd sizes is sufficient (Theorem C). Under the rule FG, in which every new neighbour must be better than every old one, a stable partition always exists if there are not too many triangles (Theorem D), if q <= t + 6 (Theorem E) and without strong arrows (Theorem 5.2), and it exists with high probability for random rankings (Theorem F). Three finite statements are decided by computer: Proposition 4.6 on seven pairs (used for Proposition 4.7), and Propositions 5.5 on nine agents and 5.9 on twelve agents (used for Theorem E). In Proposition 5.7 the swaps of ten partitions are listed by a program. Everything else is proved by hand; the other programs of this folder are tests of such proofs.

**Requirements.** Python 3.9 or later with python-sat; the commands were run with Python 3.14.11 and python-sat 1.9.dev25. The solvers CaDiCaL (1.5.3, `cadical153`, and 1.9.5, `cadical195`) and Glucose (4.1, `glucose4`) are those that come with python-sat. Run every command from this folder; the output goes to the screen. Every program is one file that uses no other program, and computes in one thread. Run times are from a Windows laptop at low priority; the runs of more than two minutes were partly made two at a time. A run passes when its output has the expected text; the exit code is not the test, and it is 0 for every command below, the controls included. Rows marked "must fail" are controls: a part of the conditions, of the profile or of the construction is left out or changed, and the program must report a profile, a stable partition or a block. In the expected output three dots stand for text that is left out. The profiles that a solver returns, and the numbers of stable partitions of these profiles, may differ from run to run and between solver builds; the verdicts do not. The program `twelve_agents_two_favourites.py` splits a case that is not decided in ten minutes, so its way and its run time depend on the load of the machine, and its verdict does not. No certificates of unsatisfiability are produced.

**What the solver programs decide.** Each of them builds a propositional formula that says: there are rankings of the stated kind for which every partition in a list has a block. UNSAT means that such rankings do not exist, so one of the partitions is always stable. SAT gives a profile, which is printed and then tested by a separate routine that reads only the rankings and uses the definitions of the paper.

**Two programs for one statement.** Propositions 4.6, 5.5 and 5.9 are decided by two programs each that share no code: `seven_pairs_by_triangles.py` and `seven_pairs_by_swaps.py`; `nine_agents_two_favourites.py` and `nine_agents_first_favourites.py`; `twelve_agents_two_favourites.py` and `twelve_agents_first_arrow.py`. For the seven pairs the first program has variables for the blocks between two triangles, the second one only for single swaps; both put everything into one formula. For nine agents the first program has one case for each digraph of the two favourites, the second one for each map of the first favourites. For twelve agents the second program uses a sharper reduction and another division into cases; both are described in Section 7. The formulas of the two programs of a statement are of the same kind.

**Notation.** Agents are numbered from 0. In IMB profiles the pairs are {0,1}, {2,3}, ..., in the pair order. In printed rankings the best agent comes first. A triple of agents is 2-closed if each of them has one of its two favourites in the triple; such a triangle never blocks (Section 5.3).

## Proposition 4.6 (seven pairs, RS)

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 4.6 | 30 choices of nine agents, 8400 partitions, one formula for 14 agents; CaDiCaL 1.9.5 | `python seven_pairs_by_triangles.py 7` | `7 pairs: choices 30, partitions 8400, ...`; `7 pairs, cadical195: UNSAT, some choice always has a stable partition` | 1 min |
| Proposition 4.6 | second program, CaDiCaL 1.5.3 | `python seven_pairs_by_swaps.py 7` | `7 pairs: choices 30, partitions 8400, ...`; `7 pairs, cadical153: UNSAT, some choice always has a stable partition` | 1 min |
| Proposition 4.6 | second program, Glucose, without the assumption on the names inside the pairs | `python seven_pairs_by_swaps.py 7 solver=glucose4 nonames` | `7 pairs, glucose4: UNSAT, some choice always has a stable partition` | 1 min |
| After Proposition 4.6 | **Control, must fail.** six pairs, four of the first five: the statement is false, and a profile is found and tested | `python seven_pairs_by_triangles.py 6` | `6 pairs, cadical195: SAT, a profile without such a choice`; `direct test: IMB True, partitions 2800, RS-stable among them 0` | 7 s |
| After Proposition 4.6 | **Control, must fail.** second program, six pairs | `python seven_pairs_by_swaps.py 6` | `6 pairs, cadical153: SAT, a profile without a stable choice`; `recount from the definition: RS-stable partitions 0 of 2800` | 10 s |

## Theorem E: Propositions 5.5 (nine agents) and 5.9 (twelve agents), FG

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 5.5 | the 2374 digraphs of the two favourites without a 2-closed triple; for each no rankings block all 280 partitions; CaDiCaL | `python nine_agents_two_favourites.py` | `... without a 2-closed triple, up to isomorphism: 2374`; `cadical153: UNSAT for 2374 of 2374 digraphs` | 1 min |
| Proposition 5.5 | the same with Glucose | `python nine_agents_two_favourites.py solver=glucose4` | `glucose4: UNSAT for 2374 of 2374 digraphs` | 1 min |
| Proposition 5.5 | **Control, must fail.** only 140 of the 280 partitions must have a block; no partition of the formula is stable for the profile that is found, others are | `python nine_agents_two_favourites.py partitions=140` | `cadical153: SAT after 775 digraphs without a solution`; `direct test: stable partitions 81 of 280, among those of the formula 0` | 1 min |
| Proposition 5.5 | second program, the 797 maps of the first favourites, in four parts (I = 1, 2, 3, 4) | `python nine_agents_first_favourites.py part=I/4` | `maps without fixed points, up to isomorphism: 797, in this run 200; ...` (199 for I = 2, 3, 4); `part 1 of 4, glucose4: UNSAT for 200 of 200 maps` (199 of 199) | 8 to 13 min for each part |
| Proposition 5.5 | **Control, must fail.** second program, only 140 of the 280 partitions | `python nine_agents_first_favourites.py partitions=140` | `SAT for the map (1, 2, 3, 0, 0, 4, 5, 6, 7), after 43 maps without a solution`; `direct test: stable partitions ... of 280, among those of the formula 0` | 20 s |
| Proposition 5.9 | the 1676 cases by the two favourites of the agents 10 and 11, with all 15400 partitions, in six parts (I = 1, ..., 6) | `python twelve_agents_two_favourites.py part=I/6` | `cases up to equivalence 7254, of these without a contradiction 1676`; `partitions in the formula: 15400 of 15400, ...`; `part 1 of 6: UNSAT for 280 of 280 cases` (also 280 for I = 2, and 279 for I = 3 to 6) | 5 to 15 min for each part |
| Proposition 5.9 | **Control, must fail.** only 150 of the 15400 partitions | `python twelve_agents_two_favourites.py partitions=150` | `SAT in case 0`; `direct test: pair order True, no 2-closed triple True, stable partitions ... of 15400, among those of the formula 0` | 2 s |
| Proposition 5.9 | second program: seven of the twelve cases V:U (the pair of v, the agent u), 1132 subcases each | `python twelve_agents_first_arrow.py root=8:0,8:1,8:8,6:0,6:1,6:6,4:4` | `case 8:0 part 1 of 1: UNSAT for 1132 of 1132 subcases`, and the same for the other six cases | 13 min |
| Proposition 5.9 | second program: the case 4:0 | `python twelve_agents_first_arrow.py root=4:0` | `case 4:0 part 1 of 1: UNSAT for 1132 of 1132 subcases` | 7 min |
| Proposition 5.9 | second program: the case 4:1, in six parts (I = 1, ..., 6) | `python twelve_agents_first_arrow.py root=4:1 part=I/6` | `case 4:1 part 1 of 6: UNSAT for 189 of 189 subcases` (188 for I = 5, 6) | 2 to 5 min for each part |
| Proposition 5.9 | second program: the case 2:0, in four parts (I = 1, ..., 4) | `python twelve_agents_first_arrow.py root=2:0 part=I/4` | `case 2:0 part 1 of 4: UNSAT for 283 of 283 subcases` | 4 to 10 min for each part |
| Proposition 5.9 | second program: the case 2:2, in four parts (I = 1, ..., 4) | `python twelve_agents_first_arrow.py root=2:2 part=I/4` | `case 2:2 part 1 of 4: UNSAT for 283 of 283 subcases` | 4 to 17 min for each part |
| Proposition 5.9 | second program: the case 2:1, in twelve parts (I = 1, ..., 12) | `python twelve_agents_first_arrow.py root=2:1 part=I/12` | `case 2:1 part 1 of 12: UNSAT for 95 of 95 subcases` (94 for I = 5 to 12) | 2 to 10 min for each part |
| Proposition 5.9 | **Control, must fail.** second program, only 100 of the 15400 partitions | `python twelve_agents_first_arrow.py partitions=100` | `SAT in case 2:0`; `direct test: stable partitions ... of 15400, among those of the formula 0` | 6 s |

The table lists every part of both programs for twelve agents. A part can be cut further: `part=I/6` is the union of `part=J/12` for J = I and I + 6, and in the same way for other numbers.

## Theorem A

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem A(b) and the equivalences | the profile V_n, all lists with 3 <= n <= 14: a best-only-stable partition exists if and only if t >= q - 2; the partition of Figure 1 | `python best_only_threshold.py 3 14` | `Figure 1: ... blocking pairs of cliques 0`; `n = 9: lists 30, with a stable partition 29, without 1, lists that contradict t >= q - 2: 0`; `n = 14: lists 135, with a stable partition 133, without 2, lists that contradict t >= q - 2: 0`; the last number is 0 in every line | 22 s |
| Theorem A(b) | **Control, must fail.** a profile with the same lower and higher agents in which partners are each other's favourites; it is stable for all lists (Proposition 2.3) | `python best_only_threshold.py 9 11 control` | `n = 9: ... lists that contradict t >= q - 2: 1 [[3, 3, 3]]`; `n = 11: ... lists that contradict t >= q - 2: 2 [[5, 3, 3], [3, 3, 3, 2]]` | under 1 s |
| Theorem A(a) | the construction of the proof for 1000 random IMB profiles and lists; all swaps under best-only, RS and FG | `python constructions.py A 1000` | `Theorem A, as in the proof: partitions built 1000, ... partitions with a block 0` | 6 s |
| Theorem A(a) | **Control, must fail.** the same, but the cuts take any pairs and any further agent and not those of Lemma 2.4 | `python constructions.py A 300 unclosed` | `Theorem A, control unclosed: partitions built 300, ... partitions with a block 140` | 1 s |

## Theorem B

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem B, Proposition 4.1 | the profile (4) and its extensions for k = 4, 5, 6 are IMB and have no RS-stable partition into k triangles; the rankings (4) are printed | `python triangles_profile.py 3 4 5 6` | `k = 3: agents 9, ... partitions 280, RS-stable 0`; `k = 4: agents 12, ... RS-stable 0`; `k = 5: agents 15, ... RS-stable 0`; `k = 6: agents 18, ... RS-stable 0` | 8 s |
| Proposition 4.1 | the twins of a letter in random order, 1000 times | `python triangles_profile.py twins 1000` | `profiles 1000, with an RS-stable partition 0` | 15 s |
| Theorem B | **Control, must fail.** one changed ranking (twice), another order in place of (5), and a common ranking of twelve agents; all are IMB and have stable partitions | `python triangles_profile.py control` | `RS-stable 2`; `RS-stable 6`; `RS-stable 72`; `RS-stable 15400` at the ends of the four lines | 2 s |

## Theorems C, D and 5.2

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem C | the construction of the proof for 1000 random IMB profiles and lists with (2), RS | `python constructions.py C 1000` | `Theorem C, as in the proof: partitions built 1000, ... partitions with a block 0` | 7 s |
| Theorem C | **Control, must fail.** cuts without Lemma 2.4 | `python constructions.py C 300 unclosed` | `Theorem C, control unclosed: partitions built 300, ... partitions with a block 73` | 2 s |
| Theorem D | the construction of the proof for 1000 random IMB profiles and lists with (3), FG | `python constructions.py D 1000` | `Theorem D, as in the proof: partitions built 1000, ... partitions with a block 0` | 5 s |
| Theorem D | **Control, must fail.** cuts without Lemma 2.4 | `python constructions.py D 300 unclosed` | `Theorem D, control unclosed: partitions built 300, ... partitions with a block 58` | 1 s |
| Theorem D, Case 2 | **Control, must fail.** one profile with nine agents: the late pairs in the order of the proof, and in the reverse order | `python constructions.py D 1 late` | `Theorem D, one profile, as in the proof: ... partitions with a block 0`; `Theorem D, one profile, control late: ... partitions with a block 1` | under 1 s |
| Theorem 5.2 | the construction of the proof for 1000 random IMB profiles without strong arrows among the cores | `python constructions.py 5.2 1000` | `Theorem 5.2, as in the proof: partitions built 1000, ... partitions with a block 0` | 2 s |
| Theorem 5.2 | **Control, must fail.** strong arrows are kept | `python constructions.py 5.2 500 strong` | `Theorem 5.2, control strong: partitions built 500, ... partitions with a block 39` | 1 s |

## Example 5.4 and Proposition 5.7

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Example 5.4, Proposition 5.7, Figure 3 | all partitions and all swaps of the two profiles under FG; the ten blocks named in the example; the swaps of the figure | `python small_profiles.py` | `Example 5.4: partitions into sizes 3 and 2: 10, FG-stable 0 [], blocks of the example confirmed 10 of 10`; `Proposition 5.7: partitions into two triangles: 10, FG-stable 6: ...`; `partitions with exactly one block 4, on a cycle 3, from which no stable one is reached 4` | under 1 s |
| Example 5.4, Proposition 5.7 | **Control, must fail.** the ranking of agent 0 is changed in both profiles | `python small_profiles.py control` | `FG-stable 1 ['013\|24'], blocks of the example confirmed 9 of 10`; `on a cycle 0, from which no stable one is reached 0` | under 1 s |

## Folders and files

- `ue07-tables.tex`, `ue07-tables.pdf`: the paper.
- `seven_pairs_by_triangles.py`, `seven_pairs_by_swaps.py`: Proposition 4.6.
- `nine_agents_two_favourites.py`, `nine_agents_first_favourites.py`: Proposition 5.5.
- `twelve_agents_two_favourites.py`, `twelve_agents_first_arrow.py`: Proposition 5.9.
- `best_only_threshold.py`: the profile V_n of Definition 3.2 and Theorem A(b).
- `triangles_profile.py`: the profile (4) with its extensions, Theorem B.
- `constructions.py`: the constructions in the proofs of Theorems A(a), C, D and 5.2.
- `small_profiles.py`: the profiles of Example 5.4 and Proposition 5.7.
- `lean`: the Lean files, see below.

## Lean formalization

The folder `lean` holds the Lean 4 formalization described in the paragraph "Formalization" of Section 7: `Threshold.lean` (Theorem A(b)), `Existence.lean` (Theorem A(a) without the running time, and the second sentence of Theorem B), `Triangles.lean` (Proposition 4.1 and the first sentence of Theorem B for all k >= 3), `TwoCliques.lean` (Lemma 4.3), `StrongArrows.lean` (Theorem 5.2), `Small.lean` (Example 5.4 and Proposition 5.7) and `Preliminaries.lean` (Proposition 2.3, the remark after Definition 1.1 on RS and utilities, and the statement of Section 4 that only cliques of equal size block under RS). `lean/README.md` states what each theorem says, what is not formalized, the versions, and how to check the files; `lean/gen/mutate.py` writes changed copies that must not compile.

## Exact arithmetic

Agents, ranks, places and counts are integers, and every search is a propositional formula or a finite enumeration. Floating point is used only for clocks, for the time limit after which `twelve_agents_two_favourites.py` splits a case (which changes the way to a verdict and not the verdict), and in `constructions.py` for the random choice of profiles, where every partition that is built is tested with integers.
