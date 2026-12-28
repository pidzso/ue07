import Mathlib

/-!
A profile on six agents with monotone crossing for which improving trades go round in a cycle.
-/

namespace Rows

/-! ### Common definitions (the same text in every file) -/

/-- A profile of strict rankings: `rank x` is injective, the smaller rank is preferred.
The value `rank x x` has no meaning; no neighbourhood of `x` contains `x`. -/
structure Profile (A : Type*) where
  rank : A → A → ℕ
  inj : ∀ x, Function.Injective (rank x)

/-- `x` prefers `p` to `q`. -/
def Prefers {A : Type*} (P : Profile A) (x p q : A) : Prop := P.rank x p < P.rank x q

/-- The RS comparison: for the agent `x` the set `N` beats the set `O`. The sets differ, and an
injection from `O` into `N` sends every element to an equal or better one. -/
def Beats {A : Type*} (P : Profile A) (x : A) (N O : Set A) : Prop :=
  N ≠ O ∧ ∃ g : A → A, Set.InjOn g O ∧ ∀ o ∈ O, g o ∈ N ∧ P.rank x (g o) ≤ P.rank x o

/-- The neighbours of the agent `x` in the arrangement `σ` on the graph `G`. -/
def nbhd {V A : Type*} (G : SimpleGraph V) (σ : V ≃ A) (x : A) : Set A :=
  {z | G.Adj (σ.symm x) (σ.symm z)}

/-- The arrangement after `x` and `y` trade places. -/
def trade {V A : Type*} [DecidableEq A] (σ : V ≃ A) (x y : A) : V ≃ A :=
  σ.trans (Equiv.swap x y)

/-- `x` and `y` block: both prefer the neighbourhood they get when they trade places. -/
def Blocks {V A : Type*} [DecidableEq A] (P : Profile A) (G : SimpleGraph V) (σ : V ≃ A)
    (x y : A) : Prop :=
  x ≠ y ∧ Beats P x (nbhd G (trade σ x y) x) (nbhd G σ x) ∧
    Beats P y (nbhd G (trade σ x y) y) (nbhd G σ y)

/-- No two agents, adjacent or not, block. -/
def Stable {V A : Type*} [DecidableEq A] (P : Profile A) (G : SimpleGraph V) (σ : V ≃ A) : Prop :=
  ∀ x y, ¬ Blocks P G σ x y

/-- Monotone crossing (M+): for `x < y` and `r < p`, all different, if `x` prefers `p` to `r`
then `y` prefers `p` to `r`. -/
def MPlus {A : Type*} [LinearOrder A] (P : Profile A) : Prop :=
  ∀ x y r p : A, x < y → r < p → x ≠ r → x ≠ p → y ≠ r → y ≠ p →
    Prefers P x p r → Prefers P y p r

/-- `τ` arises from `σ` by one improving trade. -/
def Improving {V A : Type*} [DecidableEq A] (P : Profile A) (G : SimpleGraph V)
    (σ τ : V ≃ A) : Prop :=
  ∃ x y, Blocks P G σ x y ∧ τ = trade σ x y

/-! ### Neighbourhoods after a trade -/

section basics
variable {V A : Type*} [DecidableEq A] {P : Profile A} {G : SimpleGraph V} {σ : V ≃ A}

theorem nbhd_trade_left (x y : A) (h : x ≠ y) :
    nbhd G (trade σ x y) x =
      {z | (z = y ∧ y ∈ nbhd G σ x) ∨ (z ≠ x ∧ z ≠ y ∧ z ∈ nbhd G σ y)} := by
  ext z
  simp only [nbhd, trade, Set.mem_ofPred_eq, Equiv.symm_trans_apply, Equiv.symm_swap,
    Equiv.swap_apply_left]
  by_cases hx : z = x
  · subst hx; simp [h]
  by_cases hy : z = y
  · subst hy; simp [G.adj_comm]
  · simp [Equiv.swap_apply_of_ne_of_ne hx hy, hx, hy]

theorem trade_comm (x y : A) : trade σ x y = trade σ y x := by
  simp [trade, Equiv.swap_comm]

theorem nbhd_trade_right (x y : A) (h : x ≠ y) :
    nbhd G (trade σ x y) y =
      {z | (z = x ∧ x ∈ nbhd G σ y) ∨ (z ≠ y ∧ z ≠ x ∧ z ∈ nbhd G σ x)} := by
  rw [trade_comm, nbhd_trade_left y x h.symm]

/-- The neighbourhoods after a trade depend on the neighbourhoods before it only. -/
theorem nbhd_trade_congr {τ : V ≃ A} (h : ∀ a, nbhd G τ a = nbhd G σ a) (x y a : A) :
    nbhd G (trade τ x y) a = nbhd G (trade σ x y) a := by
  ext z
  have h1 := Set.ext_iff.1 (h (Equiv.swap x y a)) (Equiv.swap x y z)
  simpa [nbhd, trade] using h1

theorem Blocks.congr {τ : V ≃ A} (h : ∀ a, nbhd G τ a = nbhd G σ a) {x y : A}
    (b : Blocks P G σ x y) : Blocks P G τ x y := by
  refine ⟨b.1, ?_, ?_⟩
  · rw [nbhd_trade_congr h, h]; exact b.2.1
  · rw [nbhd_trade_congr h, h]; exact b.2.2

omit [DecidableEq A] in
/-- Two agents that beat two others one by one. -/
theorem beats_pair {x a b c d : A} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (h1 : Prefers P x c a) (h2 : Prefers P x d b) : Beats P x {c, d} {a, b} := by
  classical
  refine ⟨fun e => ?_, fun z => if z = a then c else d, ?_, ?_⟩
  · have : a ∈ ({c, d} : Set A) := by rw [e]; simp
    rcases this with h | h
    · exact hac h
    · exact had h
  · rintro u (rfl | rfl) v (rfl | rfl) e
    · rfl
    · simp [hab.symm, hcd] at e
    · simp [hab.symm, hcd.symm] at e
    · rfl
  · rintro o (rfl | rfl)
    · simpa using le_of_lt h1
    · simpa [hab.symm] using le_of_lt h2

/-- A blocking pair of agents that are not adjacent: `x` has the neighbours `a`, `b`, and `y` has
`c`, `d`; `x` prefers `c` to `a` and `d` to `b`, and `y` prefers `b` to `c` and `a` to `d`. -/
theorem blocks_of_pairs {x y a b c d : A}
    (hx : ∀ z, G.Adj (σ.symm x) (σ.symm z) ↔ z = a ∨ z = b)
    (hy : ∀ z, G.Adj (σ.symm y) (σ.symm z) ↔ z = c ∨ z = d)
    (hd : [x, y, a, b, c, d].Nodup)
    (h1 : Prefers P x c a) (h2 : Prefers P x d b) (h3 : Prefers P y b c) (h4 : Prefers P y a d) :
    Blocks P G σ x y := by
  have hNx : nbhd G σ x = {a, b} := by ext z; exact hx z
  have hNy : nbhd G σ y = {c, d} := by ext z; exact hy z
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨xy, xa, xb, xc, xd⟩, ⟨ya, yb, yc, yd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd, -⟩ := hd
  refine ⟨xy, ?_, ?_⟩
  · have : nbhd G (trade σ x y) x = {c, d} := by
      rw [nbhd_trade_left x y xy, hNx, hNy]; ext z
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; grind
    rw [this, hNx]; exact beats_pair ab cd ac ad h1 h2
  · have : nbhd G (trade σ x y) y = {b, a} := by
      rw [nbhd_trade_right x y xy, hNx, hNy]; ext z
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; grind
    rw [this, hNy]; exact beats_pair cd (Ne.symm ab) (Ne.symm bc) (Ne.symm ac) h3 h4

/-- Three improving trades that lead back to the same neighbourhoods can be repeated for ever. -/
theorem infinite_of_three {x₁ y₁ x₂ y₂ x₃ y₃ : A} (b₁ : Blocks P G σ x₁ y₁)
    (b₂ : Blocks P G (trade σ x₁ y₁) x₂ y₂)
    (b₃ : Blocks P G (trade (trade σ x₁ y₁) x₂ y₂) x₃ y₃)
    (ret : ∀ a, nbhd G (trade (trade (trade σ x₁ y₁) x₂ y₂) x₃ y₃) a = nbhd G σ a) :
    ∃ s : ℕ → (V ≃ A), s 0 = σ ∧ ∀ k, Improving P G (s k) (s (k + 1)) := by
  let Good : (V ≃ A) → Prop := fun τ => (∀ a, nbhd G τ a = nbhd G σ a) ∨
    (∀ a, nbhd G τ a = nbhd G (trade σ x₁ y₁) a) ∨
    (∀ a, nbhd G τ a = nbhd G (trade (trade σ x₁ y₁) x₂ y₂) a)
  have next : ∀ τ : {τ // Good τ}, ∃ τ' : {τ // Good τ}, Improving P G τ.1 τ'.1 := by
    rintro ⟨τ, h | h | h⟩
    · exact ⟨⟨trade τ x₁ y₁, Or.inr (Or.inl (nbhd_trade_congr h x₁ y₁))⟩, x₁, y₁, b₁.congr h, rfl⟩
    · exact ⟨⟨trade τ x₂ y₂, Or.inr (Or.inr (nbhd_trade_congr h x₂ y₂))⟩, x₂, y₂, b₂.congr h, rfl⟩
    · exact ⟨⟨trade τ x₃ y₃, Or.inl fun a => (nbhd_trade_congr h x₃ y₃ a).trans (ret a)⟩,
        x₃, y₃, b₃.congr h, rfl⟩
  choose f hf using next
  refine ⟨fun k => (f^[k] ⟨σ, Or.inl fun _ => rfl⟩).1, rfl, fun k => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hf _

end basics

/-! ### The profile on six agents (agent `i` of the list is `i - 1` here) -/

/-- The rankings as printed, from best to worst. -/
def printed : Fin 6 → List (Fin 6) :=
  ![[1, 2, 3, 5, 4], [2, 0, 3, 5, 4], [0, 5, 3, 4, 1], [2, 0, 5, 4, 1], [5, 2, 0, 3, 1],
    [3, 4, 2, 1, 0]]

/-- The places of the agents `0, ..., 5` in the ranking of each agent, the agent inserted. -/
def sixRank : Fin 6 → Fin 6 → ℕ :=
  ![![0, 1, 2, 3, 5, 4], ![1, 2, 0, 3, 5, 4], ![1, 5, 0, 3, 4, 2], ![1, 5, 0, 3, 4, 2],
    ![2, 5, 1, 3, 4, 0], ![5, 4, 3, 1, 2, 0]]

def six : Profile (Fin 6) where
  rank := sixRank
  inj := by unfold Function.Injective; decide +kernel

instance (x p q : Fin 6) : Decidable (Prefers six x p q) :=
  inferInstanceAs (Decidable (sixRank x p < sixRank x q))

/-- The profile `six` is the printed one. -/
theorem six_printed : ∀ x, (printed x).Pairwise (Prefers six x) ∧ ∀ z, z ∈ printed x ↔ z ≠ x := by
  decide +kernel

theorem six_mplus : MPlus six := by
  unfold MPlus; decide +kernel

/-! ### The hexagon -/

/-- On the cycle with six vertices, from the cyclic order 1 2 3 4 5 6, the trades of 3 and 6, of
2 and 5, and of 1 and 4 are improving, and after them every agent has its first neighbours. -/
theorem swaps_cycle_hexagon :
    MPlus six ∧
    Blocks six (SimpleGraph.cycleGraph 6) (Equiv.refl _) 2 5 ∧
    Blocks six (SimpleGraph.cycleGraph 6) (trade (Equiv.refl _) 2 5) 1 4 ∧
    Blocks six (SimpleGraph.cycleGraph 6) (trade (trade (Equiv.refl _) 2 5) 1 4) 0 3 ∧
    ∀ a, nbhd (SimpleGraph.cycleGraph 6) (trade (trade (trade (Equiv.refl _) 2 5) 1 4) 0 3) a =
      nbhd (SimpleGraph.cycleGraph 6) (Equiv.refl _) a := by
  refine ⟨six_mplus, ?_, ?_, ?_, ?_⟩
  · exact blocks_of_pairs (a := 3) (b := 1) (c := 0) (d := 4) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact blocks_of_pairs (a := 0) (b := 5) (c := 2) (d := 3) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact blocks_of_pairs (a := 2) (b := 4) (c := 1) (d := 5) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h : ∀ a z, (SimpleGraph.cycleGraph 6).Adj
        ((trade (trade (trade (Equiv.refl (Fin 6)) 2 5) 1 4) 0 3).symm a)
        ((trade (trade (trade (Equiv.refl (Fin 6)) 2 5) 1 4) 0 3).symm z) ↔
        (SimpleGraph.cycleGraph 6).Adj a z := by decide +kernel
    intro a; ext z; exact h a z

/-- So on the hexagon there is an infinite sequence of improving trades. -/
theorem hexagon_never_ends : ∃ s : ℕ → (Fin 6 ≃ Fin 6), s 0 = Equiv.refl _ ∧
    ∀ k, Improving six (SimpleGraph.cycleGraph 6) (s k) (s (k + 1)) :=
  let ⟨_, b₁, b₂, b₃, ret⟩ := swaps_cycle_hexagon
  infinite_of_three b₁ b₂ b₃ ret

/-! ### Two triangles -/

/-- Two disjoint triangles, on the vertices `0, 1, 2` and `3, 4, 5`. -/
def triangles : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ i.val / 3 = j.val / 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel triangles.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ i.val / 3 = j.val / 3))

/-- The agents 1, 2, 6 in one triangle and 3, 4, 5 in the other. -/
def startTriangles : Fin 6 ≃ Fin 6 where
  toFun := ![0, 1, 5, 2, 3, 4]
  invFun := ![0, 1, 3, 4, 5, 2]
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- On two triangles, from {1, 2, 6} and {3, 4, 5}, the trades of 2 and 5, of 3 and 6, and of
1 and 4 are improving, and after them every agent has its first neighbours. -/
theorem swaps_cycle_triangles :
    MPlus six ∧
    Blocks six triangles startTriangles 1 4 ∧
    Blocks six triangles (trade startTriangles 1 4) 2 5 ∧
    Blocks six triangles (trade (trade startTriangles 1 4) 2 5) 0 3 ∧
    ∀ a, nbhd triangles (trade (trade (trade startTriangles 1 4) 2 5) 0 3) a =
      nbhd triangles startTriangles a := by
  refine ⟨six_mplus, ?_, ?_, ?_, ?_⟩
  · exact blocks_of_pairs (a := 0) (b := 5) (c := 2) (d := 3) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact blocks_of_pairs (a := 3) (b := 1) (c := 0) (d := 4) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact blocks_of_pairs (a := 2) (b := 4) (c := 1) (d := 5) (by decide +kernel)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h : ∀ a z, triangles.Adj
        ((trade (trade (trade startTriangles 1 4) 2 5) 0 3).symm a)
        ((trade (trade (trade startTriangles 1 4) 2 5) 0 3).symm z) ↔
        triangles.Adj (startTriangles.symm a) (startTriangles.symm z) := by decide +kernel
    intro a; ext z; exact h a z

/-- So on two triangles there is an infinite sequence of improving trades. -/
theorem triangles_never_end : ∃ s : ℕ → (Fin 6 ≃ Fin 6), s 0 = startTriangles ∧
    ∀ k, Improving six triangles (s k) (s (k + 1)) :=
  let ⟨_, b₁, b₂, b₃, ret⟩ := swaps_cycle_triangles
  infinite_of_three b₁ b₂ b₃ ret

end Rows

#print axioms Rows.six_printed
#print axioms Rows.swaps_cycle_hexagon
#print axioms Rows.hexagon_never_ends
#print axioms Rows.swaps_cycle_triangles
#print axioms Rows.triangles_never_end
