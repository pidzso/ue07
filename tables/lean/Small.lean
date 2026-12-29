import Mathlib

/-!
Two small profiles under the rule FG: five agents without a stable partition into cliques of
sizes 3 and 2, and six agents for which improving swaps go round in a cycle.
-/

namespace Tables

open Finset

/-! ### Common definitions (the same text in every file) -/

/-- A profile of strict rankings: `rank x` is injective, the smaller rank is preferred.
The value `rank x x` has no meaning; no set that `x` compares contains `x`. -/
structure Profile (A : Type*) where
  rank : A → A → ℕ
  inj : ∀ x, Function.Injective (rank x)

/-- `x` prefers `p` to `q`. -/
def Prefers {A : Type*} (P : Profile A) (x p q : A) : Prop := P.rank x p < P.rank x q

instance {A : Type*} (P : Profile A) (x p q : A) : Decidable (Prefers P x p q) :=
  Nat.decLt _ _

/-- A comparison rule: for a profile and an agent `x`, does `x` prefer the set `N` to `O`? -/
abbrev Rule (A : Type*) := Profile A → A → Finset A → Finset A → Prop

/-- Best-only: some member of `N` is better than every member of `O`. -/
def BestOnly {A : Type*} : Rule A := fun P x N O => ∃ a ∈ N, ∀ b ∈ O, Prefers P x a b

/-- Responsive (RS): if `b` is the `i`-th best member of `O`, then at least `i` members of `N`
are better than `b`. -/
def RS {A : Type*} : Rule A := fun P x N O =>
  ∀ b ∈ O, #{o ∈ O | P.rank x o ≤ P.rank x b} ≤ #{a ∈ N | Prefers P x a b}

/-- FG: every member of `N` is better than every member of `O`. -/
def FG {A : Type*} : Rule A := fun P x N O => ∀ a ∈ N, ∀ b ∈ O, Prefers P x a b

section partitions
variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

/-- A partition is a map `c` from the agents to labels; the clique with the label `l`. -/
def clique (c : A → L) (l : L) : Finset A := {x | c x = l}

/-- The neighbours of `x`: its clique without `x`. -/
def mates (c : A → L) (x : A) : Finset A := (clique c (c x)).erase x

/-- The cliques have the prescribed sizes. -/
def HasSizes (c : A → L) (size : L → ℕ) : Prop := ∀ l, #(clique c l) = size l

/-- `x` and `y` block: they sit in different cliques, neither is alone, and both prefer the
neighbours of the other one to their own. -/
def Blocks (P : Profile A) (R : Rule A) (c : A → L) (x y : A) : Prop :=
  c x ≠ c y ∧ (mates c x).Nonempty ∧ (mates c y).Nonempty ∧
    R P x (mates c y) (mates c x) ∧ R P y (mates c x) (mates c y)

/-- Nobody blocks. -/
def Stable (P : Profile A) (R : Rule A) (c : A → L) : Prop := ∀ x y, ¬ Blocks P R c x y

/-- The partition after `x` and `y` swap. -/
def trade (c : A → L) (x y : A) : A → L := fun z => c (Equiv.swap x y z)

/-- `e` numbers the agents by `0, 1, 2, ...` such that the pairs are the agents with the numbers
`2 i` and `2 i + 1`, in the order of `i`, and each member of a pair prefers the other one to all
agents of later pairs and to the last agent, whose number is `2 i` if it has no partner. -/
def PairOrder (P : Profile A) (e : A ≃ Fin (Fintype.card A)) : Prop :=
  ∀ x y z, x ≠ y → (e x).val / 2 = (e y).val / 2 → (e x).val / 2 < (e z).val / 2 →
    Prefers P x y z

/-- Iteratively mutually best. -/
def IMB (P : Profile A) : Prop := ∃ e, PairOrder P e

end partitions

/-! ### The definitions can be evaluated -/

section decidable
variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]

instance (P : Profile A) (x : A) (N O : Finset A) : Decidable (FG P x N O) :=
  inferInstanceAs (Decidable (∀ a ∈ N, ∀ b ∈ O, Prefers P x a b))

instance [Fintype L] (c : A → L) (size : L → ℕ) : Decidable (HasSizes c size) :=
  inferInstanceAs (Decidable (∀ l, #(clique c l) = size l))

instance (P : Profile A) (c : A → L) (x y : A) : Decidable (Blocks P FG c x y) :=
  inferInstanceAs (Decidable (c x ≠ c y ∧ (mates c x).Nonempty ∧ (mates c y).Nonempty ∧
    FG P x (mates c y) (mates c x) ∧ FG P y (mates c x) (mates c y)))

instance (P : Profile A) (c : A → L) : Decidable (Stable P FG c) :=
  inferInstanceAs (Decidable (∀ x y, ¬ Blocks P FG c x y))

end decidable

/-! ### Five agents, sizes three and two -/

/-- The rankings of the five agents, from best to worst. -/
def fiveLists : Fin 5 → List (Fin 5) :=
  ![[2, 1, 3, 4], [4, 3, 2, 0], [1, 4, 0, 3], [0, 2, 4, 1], [3, 0, 1, 2]]

/-- The places of the agents `0, ..., 4` in the ranking of each agent. -/
def five : Profile (Fin 5) where
  rank := ![![0, 2, 1, 3, 4], ![4, 0, 3, 2, 1], ![3, 1, 0, 4, 2], ![1, 4, 2, 0, 3],
    ![2, 3, 4, 1, 0]]
  inj := by unfold Function.Injective; decide +kernel

theorem five_printed :
    ∀ x, (fiveLists x).Pairwise (Prefers five x) ∧ ∀ z, z ∈ fiveLists x ↔ z ≠ x := by
  decide +kernel

/-- The five agents have no FG-stable partition into a clique of size three and one of size
two. -/
theorem three_two_fails :
    ¬ ∃ c : Fin 5 → Fin 2, HasSizes c ![3, 2] ∧ Stable five FG c := by
  have h : ∀ c : Fin 5 → Fin 2, HasSizes c ![3, 2] → ¬ Stable five FG c := by decide +kernel
  rintro ⟨c, h1, h2⟩
  exact h c h1 h2

/-- The ten partitions into a clique of size three (label 0) and one of size two (label 1), each
with the block that is printed in Example 5.4: 012|34 with 1, 3; 013|24 with 0, 4; 014|23 with
4, 2; 023|14 with 2, 4; 024|13 with 2, 3; 034|12 with 0, 1; 234|01 with 3, 1; 134|02 with 3, 2;
124|03 with 4, 0; 123|04 with 1, 0. -/
theorem five_blocks :
    #{c : Fin 5 → Fin 2 | HasSizes c ![3, 2]} = 10 ∧
    Blocks five FG (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) 1 3 ∧
    Blocks five FG (![0, 0, 1, 0, 1] : Fin 5 → Fin 2) 0 4 ∧
    Blocks five FG (![0, 0, 1, 1, 0] : Fin 5 → Fin 2) 4 2 ∧
    Blocks five FG (![0, 1, 0, 0, 1] : Fin 5 → Fin 2) 2 4 ∧
    Blocks five FG (![0, 1, 0, 1, 0] : Fin 5 → Fin 2) 2 3 ∧
    Blocks five FG (![0, 1, 1, 0, 0] : Fin 5 → Fin 2) 0 1 ∧
    Blocks five FG (![1, 1, 0, 0, 0] : Fin 5 → Fin 2) 3 1 ∧
    Blocks five FG (![1, 0, 1, 0, 0] : Fin 5 → Fin 2) 3 2 ∧
    Blocks five FG (![1, 0, 0, 1, 0] : Fin 5 → Fin 2) 4 0 ∧
    Blocks five FG (![1, 0, 0, 0, 1] : Fin 5 → Fin 2) 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Six agents, two triangles -/

/-- The rankings of the six agents, from best to worst. -/
def sixLists : Fin 6 → List (Fin 6) :=
  ![[1, 3, 5, 4, 2], [3, 5, 0, 4, 2], [5, 0, 1, 4, 3], [2, 4, 0, 1, 5], [0, 2, 1, 5, 3],
    [3, 2, 4, 1, 0]]

/-- The places of the agents `0, ..., 5` in the ranking of each agent. -/
def six : Profile (Fin 6) where
  rank := ![![0, 1, 5, 2, 4, 3], ![3, 0, 5, 1, 4, 2], ![2, 3, 0, 5, 4, 1], ![3, 4, 1, 0, 2, 5],
    ![1, 3, 2, 5, 0, 4], ![5, 4, 2, 1, 3, 0]]
  inj := by unfold Function.Injective; decide +kernel

theorem six_printed :
    ∀ x, (sixLists x).Pairwise (Prefers six x) ∧ ∀ z, z ∈ sixLists x ↔ z ≠ x := by
  decide +kernel

/-- `c` and `d` are the same partition, up to the labels. -/
def Same (c d : Fin 6 → Fin 2) : Prop := ∀ x y, c x = c y ↔ d x = d y

instance (c d : Fin 6 → Fin 2) : Decidable (Same c d) :=
  inferInstanceAs (Decidable (∀ x y, c x = c y ↔ d x = d y))

/-- The partition 012 | 345. -/
def p₁ : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]
/-- The partition 024 | 135. -/
def p₂ : Fin 6 → Fin 2 := ![0, 1, 0, 1, 0, 1]
/-- The partition 015 | 234. -/
def p₃ : Fin 6 → Fin 2 := ![0, 0, 1, 1, 1, 0]
/-- The partition 035 | 124. -/
def p₄ : Fin 6 → Fin 2 := ![0, 1, 1, 0, 1, 0]

/-- `c` is one of the four partitions. -/
def Bad (c : Fin 6 → Fin 2) : Prop := Same c p₁ ∨ Same c p₂ ∨ Same c p₃ ∨ Same c p₄

instance (c : Fin 6 → Fin 2) : Decidable (Bad c) :=
  inferInstanceAs (Decidable (Same c p₁ ∨ Same c p₂ ∨ Same c p₃ ∨ Same c p₄))

/-- One improving swap leads from `c` to `d`. -/
def Improving (c d : Fin 6 → Fin 2) : Prop := ∃ x y, Blocks six FG c x y ∧ d = trade c x y

/-- There are ten partitions into two triangles (counted by those in which agent 0 has the
label 0), six of them are FG-stable, and the other four are `p₁`, `p₂`, `p₃`, `p₄`. -/
theorem six_stable :
    #{c : Fin 6 → Fin 2 | c 0 = 0 ∧ HasSizes c (fun _ => 3)} = 10 ∧
    #{c : Fin 6 → Fin 2 | c 0 = 0 ∧ HasSizes c (fun _ => 3) ∧ Stable six FG c} = 6 ∧
    ∀ c : Fin 6 → Fin 2, HasSizes c (fun _ => 3) → (¬ Stable six FG c ↔ Bad c) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Each of the four partitions has exactly one block. The swaps lead from 012 | 345 to
024 | 135, to 015 | 234 and back to 012 | 345, and from 035 | 124 to 015 | 234. -/
theorem swaps_cycle_six_agents :
    (∀ x y, Blocks six FG p₁ x y ↔ (x = 1 ∧ y = 4) ∨ (x = 4 ∧ y = 1)) ∧
    (∀ x y, Blocks six FG p₂ x y ↔ (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0)) ∧
    (∀ x y, Blocks six FG p₃ x y ↔ (x = 5 ∧ y = 2) ∨ (x = 2 ∧ y = 5)) ∧
    (∀ x y, Blocks six FG p₄ x y ↔ (x = 3 ∧ y = 1) ∨ (x = 1 ∧ y = 3)) ∧
    Same (trade p₁ 1 4) p₂ ∧ Same (trade p₂ 0 3) p₃ ∧ Same (trade p₃ 5 2) p₁ ∧
    Same (trade p₄ 3 1) p₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem bad_step : ∀ c : Fin 6 → Fin 2, Bad c → ∀ x y, Blocks six FG c x y → Bad (trade c x y) := by
  decide +kernel

theorem bad_not_stable : ∀ c : Fin 6 → Fin 2, Bad c → ¬ Stable six FG c := by decide +kernel

/-- From none of the four partitions a stable one can be reached by improving swaps. -/
theorem six_never_ends {c d : Fin 6 → Fin 2} (hc : Bad c)
    (h : Relation.ReflTransGen Improving c d) : ¬ Stable six FG d := by
  have h1 : Bad d := by
    induction h with
    | refl => exact hc
    | tail _ h2 ih =>
      obtain ⟨x, y, hb, rfl⟩ := h2
      exact bad_step _ ih x y hb
  exact bad_not_stable d h1

end Tables

#print axioms Tables.five_printed
#print axioms Tables.three_two_fails
#print axioms Tables.five_blocks
#print axioms Tables.six_printed
#print axioms Tables.six_stable
#print axioms Tables.swaps_cycle_six_agents
#print axioms Tables.six_never_ends
