# ue07-tables: Lean files

Swap-stable partitions into cliques of prescribed sizes under iteratively mutually best (IMB) preferences: the threshold for the best-only rule, triangles under the responsive rule RS, profiles without strong arrows under the rule FG, and small profiles.

## Files

- `Threshold.lean`: the profile `V n` has no best-only-stable partition if the odd cliques of size at least three outnumber the singletons by three or more.
- `Existence.lean`: in all other cases every IMB profile has a partition that is stable for every best-compatible rule; with at most eight agents an RS-stable partition always exists.
- `Triangles.lean`: nine agents, and 3k agents for every k >= 3, without an RS-stable partition into triangles.
- `TwoCliques.lean`: the lemma on the cycles of favourites for two equal cliques; two checks of the definitions.
- `StrongArrows.lean`: serial choice, and existence under FG without strong arrows, for all lists.
- `Small.lean`: five agents without an FG-stable partition into sizes 3 and 2, and six agents with a cycle of improving swaps.
- `Preliminaries.lean`: RS and sums of utilities, the sizes of cliques that block under RS, and pairs of mutual favourites for all lists.
- `gen/mutate.py`: the mutation tests.

No Lean file is the output of a script. Each imports Mathlib only and compiles on its own. The central definitions, from `Profile` to `IMB`, have the same text in all seven files.

## The central definitions

- Profile, "each agent has a strict ranking of all other agents": `Profile A` gives each agent x an injective function `rank x` from the agents to the natural numbers; the smaller rank is preferred. The function also has a value at x itself. It has no meaning: no set that x compares contains x.
- `Prefers P x p q`: x prefers p to q.
- `BestOnly P x N O`, "the best member of N is better for x than the best member of O": some member of N is better than every member of O. For nonempty finite sets this is the same.
- `RS P x N O`, "|N| >= |O| and for every i <= |O| the i-th best member of N is better for x than the i-th best member of O": for every b in O, the number of members of N that are better than b is at least the number of members of O that are at least as good as b. If b is the i-th best member of O, this says that at least i members of N are better than b, that is, the i-th best member of N exists and is better than b. `rs_iff_sorted` in `TwoCliques.lean` proves that this is the definition of the paper word for word, with the ranks of both sets listed in increasing order.
- `FG P x N O`: every member of N is better for x than every member of O.
- Partition: a function c from the agents to a type of labels. `clique c l` is the set of the agents with the label l. Different labels are different cliques.
- List, "a multiset of positive integers, the sizes of the cliques": a function `size` from a finite type of labels to the natural numbers. `HasSizes c size` says that for every label l the clique of l has `size l` members. "Partition for the list" is a c with `HasSizes c size`. A label of size 0 is an empty clique; the theorems allow it, and it takes part in nothing. The number t of singletons is the number of labels l with `size l = 1`, the number q of odd cliques of size at least three is the number of labels l with `Odd (size l)` and `3 <= size l`.
- `mates c x`: the set X - x, where X is the clique of x.
- `Blocks P R c x y`, "x and y in different cliques, both of size at least two, both gain by the swap": the labels of x and y differ, `mates c x` and `mates c y` are not empty, x prefers `mates c y` (= Y - y) to `mates c x` (= X - x) by the rule R, and y the reverse. An agent that is alone in its clique never blocks. `trade c x y` is the partition after the swap, and `mates_trade_left`, `mates_trade_right` in `TwoCliques.lean` prove that after it x has the neighbours Y - y and y has the neighbours X - x.
- `Stable P R c`: no two agents block.
- `PairOrder P e`, the pair order: e numbers the agents by 0, 1, ..., n-1. The i-th pair consists of the agents with the numbers 2i and 2i+1. If n is odd, the agent with the number n-1 is the last agent. The condition: if x and y are different agents with the same number divided by two (so they are the two members of a pair) and z has a larger one (so z is in a later pair or is the last agent), then x prefers y to z. Nothing is assumed about agents of earlier pairs or about the ranking of the last agent.
- `IMB P`: there is such an e.

Further definitions, each in the file that uses it: `BestCompatible R` (`Existence.lean`) says that x never prefers a nonempty N to O by R if O contains an agent that is better for x than all members of N; `R` may be any relation. `Full X k` (`Threshold.lean`) says that X contains both agents of the pair k and no agent of a lower pair. `IsFavourite P f` (`TwoCliques.lean`) says that f x is the favourite of x among all other agents. `Partners e x x'` and `pairNo e x` (`StrongArrows.lean`) are "x' is the partner of x" and the number of the pair of x.

## Threshold.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `V_even`, `V_odd` | Definition 3.2 | the two rankings in the definition of the profile, for the agents 2k and 2k+1 |
| `two_sets_full` | Lemma 3.3 | for two disjoint sets of agents of `V n` that do not block, with at least two agents each and at least five together: one is full and the other one lies in higher pairs than its lowest pair; if both are full, all agents of one lie in lower pairs than all agents of the other |
| `odd_cliques_le` | Theorem A(b), its proof | a best-only-stable partition of `V n` has q <= t + 2 |
| `best_only_threshold_fails` | Theorem A(b) | for every n and every list with t + 3 <= q, `V n` is IMB and has no best-only-stable partition for the list |
| `threshold_fails_of_rule` | Theorem A, last sentence, the negative direction | the same for every rule under which x gains whenever the best new neighbour is better than the best old one |

## Existence.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `Stable.of_bestOnly` | Lemma 1.2 | a best-only-stable partition is stable for every best-compatible rule |
| `bestOnly_bestCompatible`, `rs_bestCompatible`, `fg_bestCompatible` | Section 1.2 | the three rules are best-compatible |
| `cut` | Lemma 2.4 | the cutting lemma, for a set of pairs of which every member has a partner |
| `two_odd` | Lemma 3.1, for whole pairs in the pair order | at least k+1 pairs can be split into a clique of size 2k+1 and the rest without a block |
| `best_only_threshold_exists` | Theorem A(a) without the running time | if q <= t + 2, every IMB profile has a partition for the list that is best-only-stable and stable for every best-compatible rule |
| `rs_exists_of_card_le_eight` | Theorem B, second sentence | with at most eight agents every IMB profile has an RS-stable partition for every list |

`best_only_threshold_exists` and `best_only_threshold_fails` together are the equivalence of Theorem A for the best-only rule. The proof of the cutting lemma differs from the written one: it exchanges the last linked pair among the first k pairs for the first pair outside (`exists_entered`) and does not speak about components.

## Triangles.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `nine_asPrinted`, `nine_printed` | the rankings (4) | the profile `nine`, in which everybody prefers A to A', B to B', C to C', has the printed rankings, also as lists |
| `nine_agents_no_stable_partition` | Proposition 4.1 | every profile with the printed rankings, the twins of a foreign letter in either order, is IMB and has no RS-stable partition into three triangles |
| `triangles_no_stable_partition` | Theorem B, first sentence | for every k >= 3 there is an IMB profile on 3k agents without an RS-stable partition into k triangles; it is the profile `big` of the paper |

The agents A, A', B, B', C, C', x, y, z are 0, ..., 8. `cls x z` is the place of the letter of z in the printed row of x, `AsPrinted P` says that P ranks by these places. The proof that nine agents have no stable partition does not follow the table of the paper: the kernel evaluates a test of all 280 partitions (`nine_check`). The lemma on three disjoint pairs (Lemma 4.2) is evaluated in the same way (`pairs_check`). The rest of the proof for k >= 4 follows the paper; the agents u_1, ..., u_m are 0, ..., m-1.

## TwoCliques.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `mates_trade_left`, `mates_trade_right` | Section 1.2, the swap | the neighbours after a swap |
| `rs_iff_sorted` | Definition 1.1, RS | the form of RS used here and the one of the paper agree |
| `exists_favourite` | Section 2, the favourite map | there is a favourite map as soon as there are two agents |
| `two_cliques_cycle_lemma` | Lemma 4.3 | for 2s agents, s >= 3, with arbitrary rankings and a closed set S of s-1 agents: if for no y outside S the partition into S + y and the rest is RS-stable, the favourite map sends the complement of S one to one onto itself, and every agent there returns to itself for the first time after at least three steps |

The set of all agents is the set Z of the paper.

## StrongArrows.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `serial_choice` | Lemma 2.2, the property of the order of choice that its proof uses | of two agents that chose their places in turn, one values its own place at least as good as the place of the other |
| `no_strong_core_arrow_stable` | Theorem 5.2, first statement | fill the cliques of size two with the first pairs; if among the next pairs, one for each larger clique, no agent prefers both members of another of these pairs to its partner, there is an FG-stable partition for the list |
| `no_strong_arrow_stable` | Theorem 5.2, second statement | an IMB profile without strong arrows has an FG-stable partition for every list |

Both theorems hold for all lists, not only for triangles.

## Small.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `five_printed`, `six_printed` | the rankings in Example 5.4 and Proposition 5.7 | the ranks give the printed lists, and each list holds all other agents |
| `three_two_fails` | Example 5.4 | the five agents have no FG-stable partition into sizes 3 and 2 |
| `five_blocks` | Example 5.4 | there are ten partitions into sizes 3 and 2, and in each of them the two agents printed in the example block |
| `six_stable` | Proposition 5.7 | there are ten partitions into two triangles, six are FG-stable, the others are 012\|345, 024\|135, 015\|234, 035\|124 |
| `swaps_cycle_six_agents` | Proposition 5.7 | each of these four has exactly one block; the swaps lead from 012\|345 to 024\|135, to 015\|234 and back, and from 035\|124 to 015\|234 |
| `six_never_ends` | Proposition 5.7 | from none of the four an FG-stable partition can be reached by blocking swaps |

`Same c d` says that c and d are the same partition up to the labels.

## Preliminaries.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `RS.card_le` | Section 4, first paragraph | under RS the new set is at least as large as the old one |
| `Blocks.card_eq_of_rs` | Section 4, first paragraph | two agents that block under RS sit in cliques of equal size |
| `stable_rs_of_sizes_ne` | Section 4, first paragraph | a partition in which no two cliques with at least two members have the same size is RS-stable |
| `RS.sum_le`, `exists_utility_of_not_rs` | the remark after Definition 1.1, the two directions | if x prefers N to O under RS, N has the larger sum for all utilities without negative values that agree with the ranking of x (O not empty); if x does not and N, O are disjoint, some positive utilities with values in the natural numbers that agree with the ranking give O the larger sum |
| `rs_iff_utilities` | the remark after Definition 1.1 | for disjoint N and O, O not empty: x prefers N to O under RS if and only if N has the larger sum for all positive real utilities that agree with the ranking of x |
| `pairOrder_of_mutual` | Proposition 2.3, its assumption | if the members of every pair are each other's favourites among all agents, the order is a pair order |
| `mutual_favourites_stable` | Proposition 2.3 | if the members of every pair are each other's favourites among all agents, every list has a partition that is best-only-stable and stable for every best-compatible rule |

A utility agrees with the ranking of x if it is larger for a than for b whenever x prefers a to b; it is a function on all agents, and its value at x itself plays no role. The file repeats `serial_choice`, `BestCompatible`, `Stable.of_bestOnly` and the lemmas on pairs (`pairNo`, `grp`, `pair_eq`, `exists_partner`, `card_grp`) from `Existence.lean`.

## Hypotheses that stand for unformalized steps

None. All hypotheses of the theorems belong to the statements.

## Not formalized

- Theorem A: that the partition is found in polynomial time.
- Theorems C, D, E and F.
- Theorem 4.4, Corollary 4.5, Propositions 4.6, 4.7, 5.3, 5.5 and 5.9, Theorem 5.6, and Lemmas 5.1 and 5.8.
- Theorem A: the equivalence of its three statements as one theorem. The two directions are `best_only_threshold_exists` and `best_only_threshold_fails`, in two files.
- Lemma 2.1 as a statement of its own. It is used inside `seats_all` in `Existence.lean`.
- Lemma 2.2(a) and (b) as statements on gains under FG and under the best-only rule. `serial_choice` is the property of the order of choice from which they follow.
- Lemma 2.5(b). Part (a) is `Fav.not_gain` and `noBlock_of_closed` in `Existence.lean`.
- Lemma 3.1 for a set with arbitrary rankings that contains the pairs. `two_odd` is the case of a union of pairs of the pair order, which the proof of Theorem A uses; the proof of Theorem C uses the general case.
- Lemma 4.2 as a statement on the order (5). It is the evaluated test `pairs_good` in `Triangles.lean`.
- Example 5.4: the value of Π(3,2).

## Versions and how to check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Copy the seven `.lean` files into a folder `R/ue07-tables` of a Lake project with these versions. From the root of that project run `lake env lean R/ue07-tables/Threshold.lean`, and the same for `Existence.lean`, `Triangles.lean`, `TwoCliques.lean`, `StrongArrows.lean`, `Small.lean` and `Preliminaries.lean`. Each must end with exit status 0 and print nothing but one line for each `#print axioms` at its end, with axioms among propext, Classical.choice, Quot.sound. Run times on a laptop at low priority with one thread: about 1 to 3 minutes for each file, and about 5 minutes for `Existence.lean`; `Triangles.lean` needs about 4 GB of memory. No file contains `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern` or `opaque`, and `axiom` occurs only in the commands `#print axioms`.

The mutation tests: from the folder that holds these files with their `gen` subfolder, `python gen/mutate.py <folder>` writes nine changed copies into the existing folder `<folder>`: a smaller excess of odd cliques in `Threshold.lean`, a larger one and nine agents in `Existence.lean`, one ranking and the order of the nine agents changed in `Triangles.lean`, cycles of length four in `TwoCliques.lean`, strong arrows allowed in `StrongArrows.lean`, one ranking and one of the four partitions changed in `Small.lean`. None of them may compile.
