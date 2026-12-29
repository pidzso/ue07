# ue07-rows: Lean files

Swap-stable orders on paths and cycles under responsive set comparison (RS): the natural orders under monotone crossing, the fixed arrangements on forests and on disjoint unions of complete graphs, the potential for single-peaked profiles and for at most five agents, the cycles of trades on six agents, the maps of favourites that settle the order, and the three classes with ties.

## Files

- `Path.lean`: the order 0, 1, ..., n-1 on the path and the cyclic order 0, 2, 4, ..., 5, 3, 1 are stable for every profile with (M+).
- `Potential.lean`: for single-peaked profiles with (M+) every improving trade raises the sum of u*v over the edges, on every finite graph, and with (M-) it lowers it; the same for every profile with (M+) or (M-) on at most five agents.
- `Fixed.lean`: which pairs of neighbourhoods exclude a trade under (M+); the breadth-first numbering of a forest and consecutive numbers on a disjoint union of complete graphs are stable for every profile with (M+), and the complete bipartite graph with one side numbered first for every profile with (M-).
- `Swaps.lean`: the profile on six agents, and the three trades that repeat on the hexagon and on two triangles.
- `Universal.lean`: the maps of favourites that have one order of the path which is stable for every profile with these favourites.
- `ThreeClass.lean`: three classes with ties, no stable order on the path.
- `gen/mutate.py`: the mutation tests.

No Lean file is the output of a script. Each imports Mathlib only and compiles on its own. The definitions `Profile`, `Prefers`, `Beats`, `nbhd`, `trade` have the same text in every file, `Blocks` and `Stable` in every file but `ThreeClass.lean`, `MPlus` in `Path.lean`, `Potential.lean`, `Swaps.lean` and `Fixed.lean`, `MMinus` in `Potential.lean` and `Fixed.lean`, `Improving` in `Potential.lean` and `Swaps.lean`. The agents 1, ..., n of the paper are 0, ..., n-1 in Lean (`Fin n`) where they are numbered.

## The central definitions

- Profile, "every agent has a strict ranking of the other agents": `Profile A` gives each agent x an injective function `rank x` from the agents to the natural numbers; the smaller rank is preferred. The function also has a value at x itself. It has no meaning: a neighbourhood of x never contains x, and `MPlus`, `SinglePeaked` and `HasFavourites` leave x out.
- `Prefers P x p q`: x prefers p to q.
- `Beats P x N O`, "N beats O for x": "N is not O" is the first condition; "there is an injection from O into N" is a function g that is injective on O (`Set.InjOn g O`) and has g o in N for all o in O; "that sends every agent to an equal or better one" says that `rank x (g o)` is at most `rank x o`. As `rank x` is injective, equal rank means the same agent.
- Arrangement, "a bijection between the agents and the vertices of a graph": an equivalence s from the vertices V of a graph `G` to the agents (written with the Greek letter sigma in the files). For the path (`SimpleGraph.pathGraph n`) `s i` is the agent at place i, for the cycle (`SimpleGraph.cycleGraph n`) the same in cyclic order.
- `nbhd G s x`: the set of the agents on the vertices adjacent to the vertex of x.
- `trade s x y`, "x and y trade places": the arrangement s followed by the exchange of x and y. All other agents stay. "Adjacent agents stay neighbours" is not an extra rule, it follows (`nbhd_trade_left`, `nbhd_trade_right`: y is a new neighbour of x if and only if it is an old one, and the other new neighbours of x are the old neighbours of y other than x).
- `Blocks P G s x y`, "both gain by trading places": x and y are different, and for each of them the neighbourhood after the trade beats the one before it. The two agents may be adjacent or not.
- `Stable P G s`: no two agents block. On the path this covers the end agents.
- `Improving P G s t`: t arises from s by the trade of a blocking pair.
- `MPlus P` is (M+): for x < y and r < p with {x,y} and {r,p} disjoint, if x prefers p to r then y prefers p to r. `MMinus P` is (M-): under the same conditions, if y prefers p to r then x prefers p to r.
- `SinglePeaked P`: single-peaked on the natural order of the agents, both implications of the definition, for p < q < r and x none of them.
- `HasFavourites P f`: f x is the favourite of x, for every agent x. `UniversalOrder f s`: s is stable on the path for every profile with the favourite map f.
- Ties, in `ThreeClass.lean`: a ranking with ties is a function `r` in place of `rank`, equal values mean indifference. `BeatsTies r x N O` is "an injection from O into N sends every agent to an equally good or better one", and in addition it sends some agent to a strictly better one or misses an agent of N. For strict rankings of finitely many agents this is `Beats` (`beatsTies_iff_beats`). The paper defines this comparison by utilities; `BeatsTies.total_lt` proves that `BeatsTies` implies that every positive additive utility that is constant on ties and respects the strict preferences (`Agrees`) gives N more than O. This is the direction that a theorem on the absence of stable orders needs.

## Path.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `path_order_stable` | Theorem C(a), the path | for every n and every profile with (M+), the order 0, 1, ..., n-1 of the path is stable |
| `zigzag_adj` | Theorem C(a), the cycle | in the cyclic order `zigzag n` = 0, 2, 4, ..., 5, 3, 1 two agents are neighbours if and only if they differ by two, or are the first two, or are the last two |
| `cycle_order_stable` | Theorem C(a), the cycle | for every n >= 3 and every profile with (M+), this cyclic order is stable |
| `exists_stable_path_and_cycle` | Theorem C(a) | so stable arrangements exist on the path and on every cycle |

## Potential.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `initial_segment_nonneg` | the lemma in the proof of Theorem B(a) | the lemma for a signed weight in place of the difference of two sets |
| `potential_trade` | Theorem B(a) | the change of the sum of u*v over the edges in a trade, for any trade |
| `swap_raises_potential` | Theorem B(a), the case (M+) | for a single-peaked profile with (M+), on every finite graph, the trade of a blocking pair raises the sum of u*v over the edges, u and v the numbers 1, ..., n of the agents |
| `improving_trades_bound` | Theorem B(a), the case (M+) | a sequence of k improving trades has k <= (number of edges) n^2 |
| `improving_trades_end` | Theorem B(a), the case (M+) | there is no infinite sequence of improving trades |
| `exists_stable_of_singlePeaked` | Theorem B(a), the case (M+) | a stable arrangement exists on every graph with n vertices |
| `swap_lowers_potential` | Theorem B(a), the case (M-) | for a single-peaked profile with (M-), on every finite graph, the trade of a blocking pair lowers the sum of u*v over the edges |
| `improving_trades_bound_mminus` | Theorem B(a), the case (M-) | a sequence of k improving trades has k <= (number of edges) n^2 |
| `improving_trades_end_mminus`, `exists_stable_of_singlePeaked_mminus` | Theorem B(a), the case (M-) | there is no infinite sequence of improving trades, and a stable arrangement exists on every graph with n vertices |
| `new_minus_old_single` | Theorem B(b), n <= 5 | for n <= 5 and any profile: if x and y block, there are agents p and q other than x and y such that x prefers q to p, y prefers p to q, and the numbers of the new neighbours of x minus the numbers of its old neighbours sum to q - p (in the proof: x loses exactly p and wins exactly q) |
| `swap_raises_potential_five`, `swap_lowers_potential_five` | Theorem B(b), n <= 5 | for n <= 5 and a profile with (M+), single-peaked or not, on every finite graph the trade of a blocking pair raises the sum of u*v over the edges; with (M-) it lowers it |
| `improving_trades_bound_five`, `improving_trades_end_five` | Theorem B(b), n <= 5 | for n <= 5 and (M+) or (M-): a sequence of k improving trades has k <= (number of edges) n^2, and no infinite sequence exists |

The proof of `swap_lowers_potential` applies `initial_segment_nonneg` with the two agents exchanged and the weight negated, as the paper does. The bound (number of edges) n^2 for n <= 5 is not stated in the paper, which says only that every sequence is finite.

## Fixed.lean

Call a neighbour of x *exchanged* (in a trade with y) if it is not y and not a neighbour of y; these are the sets X and Y of Section 5.2.

| Lean name | Paper | Meaning |
|---|---|---|
| `Blocks.exchange` | (F2), and "two blocking agents give a trading quadruple" | if x and y block, every exchanged neighbour of x has an equal or better (for x) exchanged neighbour of y, and every exchanged neighbour of y has an equal or worse (for x) exchanged neighbour of x |
| `Blocks.total_eq`, `Blocks.exists_lost` | (F0) | if x and y block, the new neighbourhood of x has as many agents as the old one, and x has an exchanged neighbour |
| `not_blocks_of_separated` | Lemma 5.3(i) | under (M+), x < y do not block if every exchanged neighbour of x is smaller than every exchanged neighbour of y |
| `not_blocks_of_one_inversion` | Lemma 5.3(i) and (iii) | under (M+), x < y do not block if there is an agent b such that whenever an exchanged neighbour q of y is smaller than an exchanged neighbour p of x, then q = b and some exchanged neighbour of x is smaller than b |
| `forest_order_stable` | Theorem C(a), forests | let `par` map the agents 0, ..., n-1 to themselves with `par v <= v` for all v and `par` monotone, and join v to `par v` whenever they differ; for every profile with (M+) the arrangement with agent i on vertex i is stable |
| `not_blocks_of_parts`, `stable_of_parts` | Theorem C(a), disjoint unions | if a monotone function c is constant along the edges (the parts of the graph have consecutive blocks of numbers), then under (M+) two agents with different values of c do not block; so the arrangement is stable if no two agents of the same part block |
| `cluster_order_stable` | Theorem C(a), disjoint unions of complete graphs | for monotone c and the graph that joins two different agents iff c has the same value on them, the arrangement with agent i on vertex i is stable for every profile with (M+) |
| `not_blocks_of_separated_mminus` | Lemma 5.3, the case (M-) of (i) | under (M-), x < y do not block if every exchanged neighbour of x is larger than every exchanged neighbour of y |
| `biclique_order_stable` | Theorem C(b), complete bipartite graphs | for the complete bipartite graph with the sides 0, ..., a-1 and a, ..., n-1 the arrangement with agent i on vertex i is stable for every profile with (M-) |

A numbering of a forest by breadth-first search, tree after tree, gives such a map `par` (the parent of a vertex, a root being its own parent): parents come before their children, and the parents of later vertices are not earlier. The path with the order 0, 1, ..., n-1 is the case `par v = v - 1`. That every forest has such a numbering, and that every disjoint union of complete graphs is of the form in `cluster_order_stable`, is not formalized. The cases (i) and (iii) of Lemma 5.3 are instances of `not_blocks_of_one_inversion`: in (iii) the only element of Y below an element of X is b, and a is an element of X below b. `stable_of_parts` reduces a disjoint union to its parts, but the theorems for the path, the cycle and the forest are stated for a graph that is one such part, so mixed unions are not covered.

## Swaps.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `six_printed` | Theorem B(b), the six lists | the ranks of `six` give the printed lists, and each list holds all other agents |
| `swaps_cycle_hexagon` | Theorem B(b), n = 6, C6 | `six` satisfies (M+), and on the hexagon with the cyclic order 1 2 3 4 5 6 the trades of 3 and 6, 2 and 5, 1 and 4, made one after the other, are improving; after them every agent has the neighbours it had at the beginning |
| `hexagon_never_ends` | Theorem B(b), n = 6, C6 | so an infinite sequence of improving trades starts there |
| `swaps_cycle_triangles` | Theorem B(b), n = 6, two K3 | the same on two triangles, from {1,2,6}, {3,4,5}, with the trades of 2 and 5, 3 and 6, 1 and 4 |
| `triangles_never_end` | Theorem B(b), n = 6, two K3 | so an infinite sequence of improving trades starts there |

## Universal.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `universal_iff_marks` | Theorem 7.2, the form with marks in its proof | for n >= 4 an order is stable for every profile with the favourite map f if and only if one of the two end agents has its neighbour as favourite and there is a place c such that every inner agent left of c has its left neighbour as favourite and every inner agent right of c its right one |
| `universal_order_iff` | Theorem 7.2 | for n >= 4 agents: such an order exists if and only if there are lists p, c, q of agents, p and q not empty, c with at most one agent, such that p reversed, c, q lists every agent once, p and q are directed paths of x -> f(x), and in this order one of the two end agents has its neighbour as favourite |

In `universal_iff_marks` the agent at the place c is free. If it has neither neighbour as favourite it is the agent marked 0; otherwise the marks read L...L R...R. So the condition says the same as L...L R...R or L...L 0 R...R. In the last condition of `universal_order_iff` `<+:` means "is the beginning of" and `<:+` "is the end of". The paper assumes that f has no fixed points; the Lean theorems hold without this assumption.

## ThreeClass.lean

| Lean name | Paper | Meaning |
|---|---|---|
| `beatsTies_iff_beats` | Theorem F(a), the comparison | for strict rankings the comparison with ties is `Beats` |
| `BeatsTies.total_lt` | Theorem F(a), the comparison | if N beats O, every utility that agrees with the ranking gives N more |
| `word_blocked` | Theorem F(a) | every word with three letters U, three V and at least six W has two inner places that block on the level of classes |
| `three_class_no_stable_order_12` | Theorem F(a), n = 12 | \|U\| = \|V\| = 3, \|W\| = 6: in every order of the path two agents block |
| `three_class_no_stable_order` | Theorem F(a), all n >= 12 | the same for \|U\| = \|V\| = 3 and every \|W\| >= 6 |
| `three_class_no_stable_utility` | Theorem F(a), all n >= 12 | in every order there are two agents such that both gain by their trade for all utilities of theirs that are positive, constant on the classes and agree with the ranking of the classes |

The proof of `word_blocked` differs from the written one. A search goes through all words from left to right and leaves a branch when two places block. It remembers the last five letters, the letters with their neighbours that are farther back, and the numbers of letters, the number of W cut off at 6. A step that changes nothing is not followed, so the search is finite (10831 calls) and covers every number of W. It is proved to be complete (`search_run`, `step_none`, `step_some`, `run_word`) and evaluated by the kernel (`search_start`, `decide +kernel`).

## Hypotheses that stand for unformalized steps

None. All hypotheses of the theorems belong to the statements.

## Not formalized

- The comparison of the class of Theorem B(a) with 1-Euclidean, globally ranked and iteratively mutually best profiles.
- Theorem C(a) for disjoint unions that mix paths, cycles, forests and complete graphs; Theorem C(b) for the path, the cycles and the forests; the case (ii) of Lemma 5.3 for sets of any kind (it is used for two neighbours in `Path.lean`).
- Theorem B(b) for n > 6 and for the cycles with 6m vertices.
- Theorem F(a) and its section: that no profile of this kind fails for n <= 11; the statement for larger classes U and V; the converse of `BeatsTies.total_lt`.
- Theorems A, D and E, Theorem F(b), Theorem 7.1, and the statements that belong to them.

## Versions and how to check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Copy the six `.lean` files into a folder `R/ue07-rows` of a Lake project with these versions. From the root of that project run `lake env lean R/ue07-rows/Path.lean`, and the same for `Potential.lean`, `Fixed.lean`, `Swaps.lean`, `Universal.lean` and `ThreeClass.lean`. Each must end with exit status 0 and print nothing but one line for each `#print axioms` at its end, with axioms among propext, Classical.choice, Quot.sound. Run times on a laptop at low priority: 1 to 2 minutes for each file. No file contains `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern` or `opaque`, and `axiom` occurs only in the commands `#print axioms`.

The mutation tests: from the folder that holds these files with their `gen` subfolder, `python gen/mutate.py <folder>` writes eleven changed copies into the existing folder `<folder>`: the crossing condition (M+) reversed in `Path.lean`, in `Potential.lean` and in `Fixed.lean`, the condition (M-) replaced by (M+) in `Potential.lean` and in `Fixed.lean`, six agents in place of five in `Potential.lean`, one ranking and the start on two triangles changed in `Swaps.lean`, three agents in place of four in `Universal.lean`, and |W| >= 5 and |U| = 2 in `ThreeClass.lean`. None of them may compile.
