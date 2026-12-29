import Mathlib

/-!
Fixed arrangements under monotone crossing: which pairs of neighbourhoods exclude a trade, the
breadth-first numbering of a forest, and consecutive numbers on a disjoint union of complete
graphs.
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

theorem Blocks.symm {x y : A} (h : Blocks P G σ x y) : Blocks P G σ y x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.symm, ?_, ?_⟩
  · rw [trade_comm]; exact h3
  · rw [trade_comm]; exact h2

end basics


/-! ### From the comparison to counts -/

section counts
open Classical in
/-- If `N` beats `O` then for every `k` at least as many members of `N` as of `O` have rank
below `k`; and `N` has at least as many members as `O`. -/
theorem Beats.count {A : Type*} [Fintype A] {P : Profile A} {x : A} {N O : Set A}
    (h : Beats P x N O) :
    (∀ k, (0 : ℤ) ≤ ∑ v with P.rank x v < k,
      ((if v ∈ N then 1 else 0) - (if v ∈ O then 1 else 0))) ∧
    (0 : ℤ) ≤ ∑ v, ((if v ∈ N then 1 else 0) - (if v ∈ O then 1 else 0)) := by
  obtain ⟨-, g, hg, hm⟩ := h
  constructor
  · intro k
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_nonneg, Nat.cast_le]
    apply Finset.card_le_card_of_injOn g
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hv ⊢
      exact ⟨(hm v hv.2).2.trans_lt hv.1, (hm v hv.2).1⟩
    · intro u hu v hv e
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hu hv
      exact hg hu.2 hv.2 e
  · rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_nonneg, Nat.cast_le]
    apply Finset.card_le_card_of_injOn g
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact (hm v hv).1
    · intro u hu v hv e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      exact hg hu hv e

open Classical in
/-- Only the exchanged neighbours count: if `N` beats `O`, every member of `O` that is not in `N`
has an equal or better member of `N` that is not in `O`. -/
theorem Beats.exists_better {A : Type*} [Fintype A] {P : Profile A} {x : A} {N O : Set A}
    (h : Beats P x N O) {p : A} (hpO : p ∈ O) (hpN : p ∉ N) :
    ∃ q, q ∈ N ∧ q ∉ O ∧ P.rank x q ≤ P.rank x p := by
  by_contra hcon
  push Not at hcon
  have h1 := h.count.1 (P.rank x p + 1)
  have h2 : ∑ v with P.rank x v < P.rank x p + 1,
      ((if v ∈ N then (1 : ℤ) else 0) - (if v ∈ O then 1 else 0)) <
      ∑ v with P.rank x v < P.rank x p + 1, (0 : ℤ) := by
    apply Finset.sum_lt_sum
    · intro v hv
      have hv' : P.rank x v < P.rank x p + 1 := (Finset.mem_filter.1 hv).2
      by_cases hN : v ∈ N <;> by_cases hO : v ∈ O
      · simp [hN, hO]
      · have := hcon v hN hO; omega
      · simp [hN, hO]
      · simp [hN, hO]
    · exact ⟨p, by simp, by simp [hpO, hpN]⟩
  rw [Finset.sum_const_zero] at h2
  omega

open Classical in
/-- If `N` beats `O` and both have the same number of members, every member of `N` that is not in
`O` has an equal or worse member of `O` that is not in `N`. -/
theorem Beats.exists_worse {A : Type*} [Fintype A] {P : Profile A} {x : A} {N O : Set A}
    (h : Beats P x N O)
    (htot : ∑ v, ((if v ∈ N then (1 : ℤ) else 0) - (if v ∈ O then 1 else 0)) = 0)
    {q : A} (hqN : q ∈ N) (hqO : q ∉ O) :
    ∃ p, p ∈ O ∧ p ∉ N ∧ P.rank x q ≤ P.rank x p := by
  by_contra hcon
  push Not at hcon
  have h1 := h.count.1 (P.rank x q)
  have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => P.rank x v < P.rank x q)
    (fun v => ((if v ∈ N then (1 : ℤ) else 0) - (if v ∈ O then 1 else 0)))
  have h3 : ∑ v with ¬ P.rank x v < P.rank x q, (0 : ℤ) <
      ∑ v with ¬ P.rank x v < P.rank x q,
        ((if v ∈ N then (1 : ℤ) else 0) - (if v ∈ O then 1 else 0)) := by
    apply Finset.sum_lt_sum
    · intro v hv
      have hv' : ¬ P.rank x v < P.rank x q := (Finset.mem_filter.1 hv).2
      by_cases hN : v ∈ N <;> by_cases hO : v ∈ O
      · simp [hN, hO]
      · simp [hN, hO]
      · have := hcon v hO hN; omega
      · simp [hN, hO]
    · exact ⟨q, by simp, by simp [hqN, hqO]⟩
  rw [Finset.sum_const_zero] at h3
  have h4 := h2.trans htot
  beta_reduce at h4
  omega

end counts

/-- Among the agents with a property, if there is one, one has the least rank. -/
theorem exists_best {A : Type*} (s : A → Prop) (f : A → ℕ) (h : ∃ a, s a) :
    ∃ a, s a ∧ ∀ b, s b → f a ≤ f b := by
  classical
  have hex : ∃ k, ∃ a, s a ∧ f a = k := by
    obtain ⟨a, ha⟩ := h
    exact ⟨f a, a, ha, rfl⟩
  obtain ⟨a, ha, e⟩ := Nat.find_spec hex
  exact ⟨a, ha, fun b hb => by rw [e]; exact Nat.find_min' hex ⟨b, hb, rfl⟩⟩

/-- Among finitely many agents with a property, if there is one, one has the largest rank. -/
theorem exists_worst {A : Type*} [Fintype A] (s : A → Prop) (f : A → ℕ) (h : ∃ a, s a) :
    ∃ a, s a ∧ ∀ b, s b → f b ≤ f a := by
  classical
  obtain ⟨a, ha⟩ := h
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ.filter s) f ⟨a, by simp [ha]⟩
  exact ⟨m, (Finset.mem_filter.1 hm).2, fun b hb => hmax b (by simp [hb])⟩

/-! ### The neighbours that a trade exchanges -/

section exchanged
variable {V A : Type*} [DecidableEq A] {P : Profile A} {G : SimpleGraph V} {σ : V ≃ A}

theorem mem_trade_left_iff (x y z : A) (h : x ≠ y) :
    z ∈ nbhd G (trade σ x y) x ↔
      (z = y ∧ y ∈ nbhd G σ x) ∨ (z ≠ x ∧ z ≠ y ∧ z ∈ nbhd G σ y) :=
  Set.ext_iff.1 (nbhd_trade_left (G := G) (σ := σ) x y h) z

omit [DecidableEq A] in
theorem not_mem_nbhd_self (a : A) : a ∉ nbhd G σ a := by simp [nbhd]

/-- The neighbours that `x` loses by the trade with `y` are its neighbours other than `y` that
are not neighbours of `y`. -/
theorem lost_iff (x y z : A) (h : x ≠ y) :
    (z ∈ nbhd G σ x ∧ z ∉ nbhd G (trade σ x y) x) ↔
      (z ∈ nbhd G σ x ∧ z ≠ y ∧ z ∉ nbhd G σ y) := by
  rw [mem_trade_left_iff x y z h]
  constructor
  · rintro ⟨h1, h2⟩
    have hzx : z ≠ x := by
      rintro rfl
      exact not_mem_nbhd_self _ h1
    have hzy : z ≠ y := by
      intro e
      apply h2
      left
      refine ⟨e, ?_⟩
      rw [← e]; exact h1
    exact ⟨h1, hzy, fun h3 => h2 (Or.inr ⟨hzx, hzy, h3⟩)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun h4 => h4.elim (fun h5 => h2 h5.1) (fun h5 => h3 h5.2.2)⟩

/-- The neighbours that `x` wins by the trade with `y` are the neighbours of `y` other than `x`
that are not neighbours of `x`. -/
theorem won_iff (x y z : A) (h : x ≠ y) :
    (z ∈ nbhd G (trade σ x y) x ∧ z ∉ nbhd G σ x) ↔
      (z ∈ nbhd G σ y ∧ z ≠ x ∧ z ∉ nbhd G σ x) := by
  rw [mem_trade_left_iff x y z h]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exfalso
      apply h2
      rw [h1.1]; exact h1.2
    · exact ⟨h1.2.2, h1.1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    have hzy : z ≠ y := by
      rintro rfl
      exact not_mem_nbhd_self _ h1
    exact ⟨Or.inr ⟨h2, hzy, h1⟩, h3⟩

variable [Fintype A]

open Classical in
/-- Two agents that block have the same number of neighbours: the new neighbourhood of `x` has as
many members as the old one. -/
theorem Blocks.total_eq {x y : A} (h : Blocks P G σ x y) :
    ∑ v, ((if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) -
      (if v ∈ nbhd G σ x then 1 else 0)) = 0 := by
  obtain ⟨hne, bx, bY⟩ := h
  obtain ⟨-, tx⟩ := bx.count
  obtain ⟨-, ty⟩ := bY.count
  set w : A → ℤ := fun v => (if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) -
      (if v ∈ nbhd G σ x then 1 else 0) with hw
  have irr : ∀ a, a ∉ nbhd G σ a := fun a => by simp [nbhd]
  have wx : w x = 0 := by
    simp only [hw, nbhd_trade_left x y hne, Set.mem_ofPred_eq]; simp [hne, irr]
  have wy : w y = 0 := by
    simp only [hw, nbhd_trade_left x y hne, Set.mem_ofPred_eq]; simp
  have neg : ∀ v, ((if v ∈ nbhd G (trade σ x y) y then (1 : ℤ) else 0) -
      (if v ∈ nbhd G σ y then 1 else 0)) = - w v := by
    intro v
    by_cases h1 : v = x
    · subst h1; rw [wx, nbhd_trade_right v y hne]; simp
    by_cases h2 : v = y
    · subst h2; rw [wy, nbhd_trade_right x v hne]; simp [h1, irr]
    · simp only [hw, nbhd_trade_right x y hne, nbhd_trade_left x y hne, Set.mem_ofPred_eq]
      simp [h1, h2]
  simp only [neg] at ty
  rw [Finset.sum_neg_distrib] at ty
  have tot : ∑ v, w v = 0 := le_antisymm (by omega) tx
  exact tot

/-- Only the exchanged neighbours count. If `x` and `y` block, every neighbour that `x` loses has
an equal or better one among those that `x` wins, and every neighbour that `x` wins has an equal
or worse one among those that `x` loses. -/
theorem Blocks.exchange {x y : A} (hB : Blocks P G σ x y) :
    (∀ p, p ∈ nbhd G σ x → p ≠ y → p ∉ nbhd G σ y →
      ∃ q, (q ∈ nbhd G σ y ∧ q ≠ x ∧ q ∉ nbhd G σ x) ∧ P.rank x q ≤ P.rank x p) ∧
    (∀ q, q ∈ nbhd G σ y → q ≠ x → q ∉ nbhd G σ x →
      ∃ p, (p ∈ nbhd G σ x ∧ p ≠ y ∧ p ∉ nbhd G σ y) ∧ P.rank x q ≤ P.rank x p) := by
  have tx := hB.total_eq
  obtain ⟨hne, bx, -⟩ := hB
  constructor
  · intro p h1 h2 h3
    obtain ⟨h4, h5⟩ := (lost_iff x y p hne).2 ⟨h1, h2, h3⟩
    obtain ⟨q, h6, h7, h8⟩ := bx.exists_better h4 h5
    exact ⟨q, (won_iff x y q hne).1 ⟨h6, h7⟩, h8⟩
  · intro q h1 h2 h3
    obtain ⟨h4, h5⟩ := (won_iff x y q hne).2 ⟨h1, h2, h3⟩
    obtain ⟨p, h6, h7, h8⟩ := bx.exists_worse tx h4 h5
    exact ⟨p, (lost_iff x y p hne).1 ⟨h6, h7⟩, h8⟩

/-- If `x` and `y` block, `x` loses a neighbour. -/
theorem Blocks.exists_lost {x y : A} (hB : Blocks P G σ x y) :
    ∃ p, p ∈ nbhd G σ x ∧ p ≠ y ∧ p ∉ nbhd G σ y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨-, h2⟩ := hB.exchange
  obtain ⟨hne, bx, -⟩ := hB
  apply bx.1
  ext z
  constructor
  · intro h1
    by_contra h3
    obtain ⟨h4, h5, h6⟩ := (won_iff x y z hne).1 ⟨h1, h3⟩
    obtain ⟨p, ⟨h7, h8, h9⟩, -⟩ := h2 z h4 h5 h6
    exact h9 (hcon p h7 h8)
  · intro h1
    by_contra h3
    obtain ⟨h4, h5, h6⟩ := (lost_iff x y z hne).1 ⟨h1, h3⟩
    exact h6 (hcon z h4 h5)

end exchanged

/-! ### Pairs of neighbourhoods that exclude a trade -/

section excluded
variable {V A : Type*} [Fintype A] [LinearOrder A] {P : Profile A} {G : SimpleGraph V}
  {σ : V ≃ A}

/-- Let (M+) hold and `x < y`. Call a neighbour of `x` exchanged if it is not `y` and not a
neighbour of `y`, and in the same way for `y`. Suppose that whenever an exchanged neighbour `q` of
`y` is smaller than an exchanged neighbour `p` of `x`, then `q` is the agent `b`, and some
exchanged neighbour of `x` is smaller than `b`. Then `x` and `y` do not block. -/
theorem not_blocks_of_one_inversion (hM : MPlus P) {x y : A} (hxy : x < y) (b : A)
    (hinv : ∀ p q, p ∈ nbhd G σ x → p ≠ y → p ∉ nbhd G σ y →
      q ∈ nbhd G σ y → q ≠ x → q ∉ nbhd G σ x → q < p →
      q = b ∧ ∃ a, (a ∈ nbhd G σ x ∧ a ≠ y ∧ a ∉ nbhd G σ y) ∧ a < b) :
    ¬ Blocks P G σ x y := by
  intro hB
  obtain ⟨x1, x2⟩ := hB.exchange
  obtain ⟨y1, y2⟩ := hB.symm.exchange
  obtain ⟨p₀, hp₀⟩ := hB.exists_lost
  obtain ⟨q₀, hq₀⟩ := hB.symm.exists_lost
  obtain ⟨q, ⟨hq1, hq2, hq3⟩, hqmin⟩ := exists_best
    (fun q => q ∈ nbhd G σ y ∧ q ≠ x ∧ q ∉ nbhd G σ x) (P.rank x) ⟨q₀, hq₀⟩
  obtain ⟨p, ⟨hp1, hp2, hp3⟩, hpmin⟩ := exists_best
    (fun p => p ∈ nbhd G σ x ∧ p ≠ y ∧ p ∉ nbhd G σ y) (P.rank y) ⟨p₀, hp₀⟩
  obtain ⟨p', ⟨hp'1, hp'2, hp'3⟩, hpmax⟩ := exists_worst
    (fun p => p ∈ nbhd G σ x ∧ p ≠ y ∧ p ∉ nbhd G σ y) (P.rank x) ⟨p₀, hp₀⟩
  obtain ⟨q', ⟨hq'1, hq'2, hq'3⟩, hqmax⟩ := exists_worst
    (fun q => q ∈ nbhd G σ y ∧ q ≠ x ∧ q ∉ nbhd G σ x) (P.rank y) ⟨q₀, hq₀⟩
  -- `q` is the best exchanged agent for `x`, `p` for `y`; `p'` is the worst for `x`, `q'` for `y`
  have bestx : ∀ r, r ∈ nbhd G σ x → r ≠ y → r ∉ nbhd G σ y → P.rank x q ≤ P.rank x r := by
    intro r h1 h2 h3
    obtain ⟨s, hs, h4⟩ := x1 r h1 h2 h3
    exact (hqmin s hs).trans h4
  have besty : ∀ r, r ∈ nbhd G σ y → r ≠ x → r ∉ nbhd G σ x → P.rank y p ≤ P.rank y r := by
    intro r h1 h2 h3
    obtain ⟨s, hs, h4⟩ := y1 r h1 h2 h3
    exact (hpmin s hs).trans h4
  have worstx : ∀ r, r ∈ nbhd G σ y → r ≠ x → r ∉ nbhd G σ x → P.rank x r ≤ P.rank x p' := by
    intro r h1 h2 h3
    obtain ⟨s, hs, h4⟩ := x2 r h1 h2 h3
    exact h4.trans (hpmax s hs)
  have worsty : ∀ r, r ∈ nbhd G σ x → r ≠ y → r ∉ nbhd G σ y → P.rank y r ≤ P.rank y q' := by
    intro r h1 h2 h3
    obtain ⟨s, hs, h4⟩ := y2 r h1 h2 h3
    exact h4.trans (hqmax s hs)
  -- a neighbour `r` of `x` below a neighbour `s` of `y`: not both `x` likes `s` at least as much
  -- as `r` and `y` likes `r` at least as much as `s`
  have cross : ∀ r s, r ∈ nbhd G σ x → r ≠ y → s ∈ nbhd G σ y → s ≠ x → r ≠ s → r < s →
      P.rank x s ≤ P.rank x r → P.rank y r ≤ P.rank y s → False := by
    intro r s h1 h2 h3 h4 h5 h6 h7 h8
    have hxr : x ≠ r := by
      rintro rfl
      exact not_mem_nbhd_self _ h1
    have hys : y ≠ s := by
      rintro rfl
      exact not_mem_nbhd_self _ h3
    have h9 : Prefers P x s r := lt_of_le_of_ne h7 fun e => h5 (P.inj x e).symm
    exact absurd (hM x y r s hxy h6 hxr (Ne.symm h4) (Ne.symm h2) hys h9) (not_lt.2 h8)
  have hpq : p ≠ q := by
    rintro rfl
    exact hq3 hp1
  have hqb : q = b ∧ ∃ a, (a ∈ nbhd G σ x ∧ a ≠ y ∧ a ∉ nbhd G σ y) ∧ a < b := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact (cross p q hp1 hp2 hq1 hq2 hpq h (bestx p hp1 hp2 hp3) (besty q hq1 hq2 hq3)).elim
    · exact hinv p q hp1 hp2 hp3 hq1 hq2 hq3 h
  have hp'q' : p' ≠ q' := by
    rintro rfl
    exact hq'3 hp'1
  have hq'b : q' = b := by
    rcases lt_or_gt_of_ne hp'q' with h | h
    · exact (cross p' q' hp'1 hp'2 hq'1 hq'2 hp'q' h (worstx q' hq'1 hq'2 hq'3)
        (worsty p' hp'1 hp'2 hp'3)).elim
    · exact (hinv p' q' hp'1 hp'2 hp'3 hq'1 hq'2 hq'3 h).1
  obtain ⟨hqb1, a, ⟨ha1, ha2, ha3⟩, hab⟩ := hqb
  have h1 : P.rank x q ≤ P.rank x a := bestx a ha1 ha2 ha3
  have h2 : P.rank y a ≤ P.rank y q' := worsty a ha1 ha2 ha3
  rw [hqb1] at h1 hq1 hq2
  rw [hq'b] at h2
  exact cross a b ha1 ha2 hq1 hq2 hab.ne hab h1 h2

/-- Under (M+) two agents `x < y` do not block if every exchanged neighbour of `x` is smaller than
every exchanged neighbour of `y`. -/
theorem not_blocks_of_separated (hM : MPlus P) {x y : A} (hxy : x < y)
    (hsep : ∀ a b, a ∈ nbhd G σ x → a ≠ y → a ∉ nbhd G σ y →
      b ∈ nbhd G σ y → b ≠ x → b ∉ nbhd G σ x → a < b) : ¬ Blocks P G σ x y :=
  not_blocks_of_one_inversion hM hxy x fun p q h1 h2 h3 h4 h5 h6 h7 =>
    absurd (hsep p q h1 h2 h3 h4 h5 h6) (not_lt.2 h7.le)

end excluded

/-! ### Forests, parts in consecutive blocks, and complete graphs -/

section blocks
variable {n : ℕ} {P : Profile (Fin n)}

/-- The forest in which `par v` is the parent of `v`; the roots are the `v` with `par v = v`. -/
def forest (par : Fin n → Fin n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (par v = u ∨ par u = v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Let no parent come after its child and let `par` be monotone, as in a numbering of a forest by
breadth-first search, tree after tree. Under (M+) the arrangement that puts agent `i` on vertex
`i` is stable. -/
theorem forest_order_stable (par : Fin n → Fin n) (hle : ∀ v, par v ≤ v) (hmono : Monotone par)
    (P : Profile (Fin n)) (hM : MPlus P) : Stable P (forest par) (Equiv.refl (Fin n)) := by
  have mem : ∀ u v : Fin n, v ∈ nbhd (forest par) (Equiv.refl (Fin n)) u ↔
      u ≠ v ∧ (par v = u ∨ par u = v) := by
    intro u v; simp [nbhd, forest]
  have key : ∀ v w : Fin n, v < w → ¬ Blocks P (forest par) (Equiv.refl (Fin n)) v w := by
    intro v w hvw
    apply not_blocks_of_one_inversion hM hvw (par w)
    intro p q hp1 _ _ hq1 hq2 hq3 hqp
    rw [mem] at hp1 hq1 hq3
    have hq3' : par q ≠ v ∧ par v ≠ q :=
      ⟨fun e => hq3 ⟨hq2.symm, Or.inl e⟩, fun e => hq3 ⟨hq2.symm, Or.inr e⟩⟩
    rcases hq1.2 with hq | hq
    · -- `q` is a child of `w`
      exfalso
      have h1 := hle q
      rw [hq] at h1
      have hwq : w < q := lt_of_le_of_ne h1 hq1.1
      rcases hp1.2 with hp | hp
      · have h2 := hmono hqp.le
        rw [hq, hp] at h2
        exact absurd (hvw.trans_le h2) (lt_irrefl _)
      · have h2 := hle v
        rw [hp] at h2
        exact absurd (((hqp.trans_le h2).trans hvw).trans hwq) (lt_irrefl _)
    · -- `q` is the parent of `w`
      rcases hp1.2 with hp | hp
      swap
      · exfalso
        have h2 := hmono hvw.le
        rw [hp, hq] at h2
        exact absurd (hqp.trans_le h2) (lt_irrefl _)
      -- `p` is a child of `v`
      have hroot : par v ≠ v := by
        intro e
        have h1 := hmono hvw.le
        rw [e, hq] at h1
        have h2 : v < q := lt_of_le_of_ne h1 (Ne.symm hq2)
        have h3 := hmono hqp.le
        rw [hp] at h3
        have h4 := hmono h2.le
        rw [e] at h4
        exact hq3'.1 (le_antisymm h3 h4)
      have hav : par v < v := lt_of_le_of_ne (hle v) hroot
      have hne : par v ≠ par w := by
        intro e
        rw [hq] at e
        exact hq3'.2 e
      refine ⟨hq.symm, par v, ⟨?_, ?_, ?_⟩, lt_of_le_of_ne (hmono hvw.le) hne⟩
      · rw [mem]; exact ⟨hav.ne', Or.inr rfl⟩
      · exact (hav.trans hvw).ne
      · rw [mem]
        rintro ⟨-, h1 | h1⟩
        · have h2 := hle (par v)
          rw [h1] at h2
          exact absurd ((h2.trans_lt hav).trans hvw) (lt_irrefl _)
        · exact hne h1.symm
  intro x y hb
  rcases lt_or_gt_of_ne hb.1 with h | h
  · exact key x y h hb
  · exact key y x h hb.symm

/-- Let every edge of `G` join two agents with the same value of `c`, and let `c` be monotone:
the parts of the graph have consecutive blocks of numbers. Under (M+) two agents of different
parts do not block in the arrangement that puts agent `i` on vertex `i`. -/
theorem not_blocks_of_parts (hM : MPlus P) (G : SimpleGraph (Fin n)) (c : Fin n → ℕ)
    (hc : Monotone c) (hG : ∀ i j, G.Adj i j → c i = c j) {x y : Fin n} (hne : c x ≠ c y) :
    ¬ Blocks P G (Equiv.refl (Fin n)) x y := by
  have key : ∀ x y : Fin n, x < y → c x ≠ c y → ¬ Blocks P G (Equiv.refl (Fin n)) x y := by
    intro x y hxy hne
    apply not_blocks_of_separated hM hxy
    intro a b ha _ _ hb _ _
    have h1 : c x = c a := hG x a (by simpa [nbhd] using ha)
    have h2 : c y = c b := hG y b (by simpa [nbhd] using hb)
    have h3 : c x < c y := lt_of_le_of_ne (hc hxy.le) hne
    by_contra h4
    have h5 := hc (not_lt.1 h4)
    omega
  intro hb
  rcases lt_trichotomy x y with h | h | h
  · exact key x y h hne hb
  · exact hne (by rw [h])
  · exact key y x h (Ne.symm hne) hb.symm

/-- So this arrangement is stable if no two agents of the same part block. -/
theorem stable_of_parts (hM : MPlus P) (G : SimpleGraph (Fin n)) (c : Fin n → ℕ)
    (hc : Monotone c) (hG : ∀ i j, G.Adj i j → c i = c j)
    (hin : ∀ x y, c x = c y → ¬ Blocks P G (Equiv.refl (Fin n)) x y) :
    Stable P G (Equiv.refl (Fin n)) := by
  intro x y hb
  by_cases h : c x = c y
  · exact hin x y h hb
  · exact not_blocks_of_parts hM G c hc hG h hb

/-- The disjoint union of complete graphs in which two vertices are adjacent iff they are
different and have the same value of `c`. -/
def cluster (c : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ c i = c j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Under (M+), on a disjoint union of complete graphs the arrangement that gives every complete
graph consecutive numbers is stable. -/
theorem cluster_order_stable (c : Fin n → ℕ) (hc : Monotone c) (P : Profile (Fin n))
    (hM : MPlus P) : Stable P (cluster c) (Equiv.refl (Fin n)) := by
  have key : ∀ x y : Fin n, x < y → ¬ Blocks P (cluster c) (Equiv.refl (Fin n)) x y := by
    intro x y hxy
    apply not_blocks_of_separated hM hxy
    intro a b ha hay hay' hb _ _
    have ha' : x ≠ a ∧ c x = c a := by simpa [nbhd, cluster] using ha
    have hb' : y ≠ b ∧ c y = c b := by simpa [nbhd, cluster] using hb
    have h1 : c y ≠ c a := by
      intro e
      apply hay'
      have : y ≠ a ∧ c y = c a := ⟨Ne.symm hay, e⟩
      simpa [nbhd, cluster] using this
    have h2 := hc hxy.le
    have h6 := ha'.2
    have h7 := hb'.2
    by_contra h4
    have h5 := hc (not_lt.1 h4)
    omega
  intro x y hb
  rcases lt_or_gt_of_ne hb.1 with h | h
  · exact key x y h hb
  · exact key y x h hb.symm

end blocks

/-! ### The case (M-): complete bipartite graphs -/

/-- Monotone crossing (M-): for `x < y` and `r < p`, all different, if `y` prefers `p` to `r`
then `x` prefers `p` to `r`. -/
def MMinus {A : Type*} [LinearOrder A] (P : Profile A) : Prop :=
  ∀ x y r p : A, x < y → r < p → x ≠ r → x ≠ p → y ≠ r → y ≠ p →
    Prefers P y p r → Prefers P x p r

section minus
variable {V A : Type*} [Fintype A] [LinearOrder A] {P : Profile A} {G : SimpleGraph V}
  {σ : V ≃ A}

/-- Under (M-) two agents `x < y` do not block if every exchanged neighbour of `x` is larger than
every exchanged neighbour of `y`. -/
theorem not_blocks_of_separated_mminus (hM : MMinus P) {x y : A} (hxy : x < y)
    (hsep : ∀ a b, a ∈ nbhd G σ x → a ≠ y → a ∉ nbhd G σ y →
      b ∈ nbhd G σ y → b ≠ x → b ∉ nbhd G σ x → b < a) : ¬ Blocks P G σ x y := by
  intro hB
  obtain ⟨x1, -⟩ := hB.exchange
  obtain ⟨y1, -⟩ := hB.symm.exchange
  obtain ⟨p₀, hp₀⟩ := hB.exists_lost
  obtain ⟨q₀, hq₀⟩ := hB.symm.exists_lost
  obtain ⟨q, ⟨hq1, hq2, hq3⟩, hqmin⟩ := exists_best
    (fun q => q ∈ nbhd G σ y ∧ q ≠ x ∧ q ∉ nbhd G σ x) (P.rank x) ⟨q₀, hq₀⟩
  obtain ⟨p, ⟨hp1, hp2, hp3⟩, hpmin⟩ := exists_best
    (fun p => p ∈ nbhd G σ x ∧ p ≠ y ∧ p ∉ nbhd G σ y) (P.rank y) ⟨p₀, hp₀⟩
  have h1 : P.rank x q ≤ P.rank x p := by
    obtain ⟨s, hs, h4⟩ := x1 p hp1 hp2 hp3
    exact (hqmin s hs).trans h4
  have h2 : P.rank y p ≤ P.rank y q := by
    obtain ⟨s, hs, h4⟩ := y1 q hq1 hq2 hq3
    exact (hpmin s hs).trans h4
  have hqp : q < p := hsep p q hp1 hp2 hp3 hq1 hq2 hq3
  have hxp : x ≠ p := by
    rintro rfl
    exact not_mem_nbhd_self _ hp1
  have hyq : y ≠ q := by
    rintro rfl
    exact not_mem_nbhd_self _ hq1
  have h3 : Prefers P y p q := lt_of_le_of_ne h2 fun e => hqp.ne' (P.inj y e)
  exact absurd (hM x y q p hxy hqp (Ne.symm hq2) hxp hyq (Ne.symm hp2) h3) (not_lt.2 h1)

end minus

section bipartite
variable {n : ℕ}

/-- The complete bipartite graph with the sides `0, ..., a-1` and `a, ..., n-1`. -/
def biclique (a : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val < a ∧ a ≤ j.val) ∨ (j.val < a ∧ a ≤ i.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Under (M-), on a complete bipartite graph the arrangement that gives the first numbers to one
side is stable. -/
theorem biclique_order_stable (a : ℕ) (P : Profile (Fin n)) (hM : MMinus P) :
    Stable P (biclique a) (Equiv.refl (Fin n)) := by
  have mem : ∀ u v : Fin n, v ∈ nbhd (biclique a) (Equiv.refl (Fin n)) u ↔
      (u.val < a ∧ a ≤ v.val) ∨ (v.val < a ∧ a ≤ u.val) := by
    intro u v; simp [nbhd, biclique]
  have key : ∀ x y : Fin n, x < y → ¬ Blocks P (biclique a) (Equiv.refl (Fin n)) x y := by
    intro x y hxy
    apply not_blocks_of_separated_mminus hM hxy
    intro p q hp1 _ hp3 hq1 _ hq3
    rw [mem] at hp1 hp3 hq1 hq3
    have h : x.val < y.val := hxy
    rw [Fin.lt_def]
    omega
  intro x y hb
  rcases lt_or_gt_of_ne hb.1 with h | h
  · exact key x y h hb
  · exact key y x h hb.symm

end bipartite

end Rows

#print axioms Rows.Blocks.exchange
#print axioms Rows.not_blocks_of_one_inversion
#print axioms Rows.not_blocks_of_separated
#print axioms Rows.forest_order_stable
#print axioms Rows.not_blocks_of_parts
#print axioms Rows.stable_of_parts
#print axioms Rows.cluster_order_stable
#print axioms Rows.not_blocks_of_separated_mminus
#print axioms Rows.biclique_order_stable
