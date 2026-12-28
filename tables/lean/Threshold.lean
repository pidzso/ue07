import Mathlib

/-!
The profile `V n`, for which best-only-stable partitions need many cliques of size one.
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

/-! ### First facts -/

section basics
variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L] {P : Profile A} {c : A → L}

omit [DecidableEq A] in
theorem mem_clique {x : A} {l : L} : x ∈ clique c l ↔ c x = l := by simp [clique]

theorem mem_mates {x z : A} : z ∈ mates c x ↔ z ≠ x ∧ c z = c x := by simp [mates, clique]

theorem disjoint_mates {x y : A} (h : c x ≠ c y) : Disjoint (mates c x) (mates c y) :=
  disjoint_left.2 fun _ hx hy => h ((mem_mates.1 hx).2.symm.trans (mem_mates.1 hy).2)

/-- A rule that lets everybody gain more often has fewer stable partitions. -/
theorem Stable.mono {R R' : Rule A} (h : ∀ x (N O : Finset A), Disjoint N O → N.Nonempty →
    O.Nonempty → R P x N O → R' P x N O) (hs : Stable P R' c) : Stable P R c := by
  rintro x y ⟨h0, h1, h2, h3, h4⟩
  exact hs x y ⟨h0, h1, h2, h _ _ _ (disjoint_mates h0).symm h2 h1 h3,
    h _ _ _ (disjoint_mates h0) h1 h2 h4⟩

end basics

/-! ### The profile -/

/-- The place of `z` in the ranking of `x`: first the smaller agents, then the larger ones, both
in decreasing order, but an even `x` puts `x + 1` before all other larger agents. -/
def vRank (n x z : ℕ) : ℕ :=
  if z ≤ x then x - z else if x % 2 = 0 ∧ z = x + 1 then n else 2 * n - z

/-- The profile `V n` on the agents `0, 1, ..., n - 1`. -/
def V (n : ℕ) : Profile (Fin n) where
  rank x z := vRank n x z
  inj := by
    intro x a b h
    have ha := a.isLt
    have hb := b.isLt
    have hx := x.isLt
    apply Fin.ext
    simp only [vRank] at h
    split_ifs at h <;> omega

/-- The ranking of `2 k` in `V n`: first all agents of lower pairs, in decreasing order, then
`2 k + 1`, then all agents of higher pairs, in decreasing order. -/
theorem V_even {n : ℕ} {x z w : Fin n} (hx : x.val % 2 = 0) (hz : z ≠ x) (hw : w ≠ x) :
    Prefers (V n) x z w ↔
      (z.val / 2 < x.val / 2 ∧ (w.val < z.val ∨ x.val / 2 ≤ w.val / 2)) ∨
      (z.val / 2 = x.val / 2 ∧ x.val / 2 < w.val / 2) ∨
      (x.val / 2 < w.val / 2 ∧ w.val < z.val) := by
  have h1 := z.isLt
  have h2 := w.isLt
  have h3 := x.isLt
  have h4 : z.val ≠ x.val := fun e => hz (Fin.ext e)
  have h5 : w.val ≠ x.val := fun e => hw (Fin.ext e)
  simp only [Prefers, V, vRank]
  split_ifs <;> omega

/-- The ranking of `2 k + 1` in `V n`: first `2 k`, then all agents of lower pairs, in decreasing
order, then all agents of higher pairs, in decreasing order. -/
theorem V_odd {n : ℕ} {x z w : Fin n} (hx : x.val % 2 = 1) (hz : z ≠ x) (hw : w ≠ x) :
    Prefers (V n) x z w ↔
      (z.val / 2 = x.val / 2 ∧ w ≠ z) ∨
      (z.val / 2 < x.val / 2 ∧ (w.val < z.val ∨ x.val / 2 < w.val / 2)) ∨
      (x.val / 2 < w.val / 2 ∧ w.val < z.val) := by
  have h1 := z.isLt
  have h2 := w.isLt
  have h3 := x.isLt
  have h4 : z.val ≠ x.val := fun e => hz (Fin.ext e)
  have h5 : w.val ≠ x.val := fun e => hw (Fin.ext e)
  have h6 : w ≠ z ↔ w.val ≠ z.val := by rw [Ne, Fin.ext_iff]
  rw [h6]
  simp only [Prefers, V, vRank]
  split_ifs <;> omega

theorem V_imb (n : ℕ) : IMB (V n) := by
  refine ⟨finCongr (Fintype.card_fin n).symm, ?_⟩
  intro x y z hxy h1 h2
  have h3 : x.val ≠ y.val := fun e => hxy (Fin.ext e)
  have h4 := y.isLt
  have h5 := z.isLt
  have h6 := x.isLt
  simp only [finCongr_apply, Fin.val_cast] at h1 h2
  simp only [Prefers, V, vRank]
  split_ifs <;> omega

theorem pref_lt {n : ℕ} {x z w : Fin n} (h : z.val < x.val) (h' : w.val < z.val ∨ x.val < w.val) :
    Prefers (V n) x z w := by
  have h1 := z.isLt
  have h2 := w.isLt
  have h3 := x.isLt
  simp only [Prefers, V, vRank]
  split_ifs <;> omega

theorem pref_gt {n : ℕ} {x z w : Fin n} (h : x.val < w.val) (h' : w.val < z.val)
    (h'' : ¬ (x.val % 2 = 0 ∧ w.val = x.val + 1)) : Prefers (V n) x z w := by
  have h1 := z.isLt
  have h2 := w.isLt
  have h3 := x.isLt
  simp only [Prefers, V, vRank]
  split_ifs <;> omega

/-! ### Two sets that do not block -/

/-- No member of `X` blocks with a member of `Y`. -/
def NoBlock {A : Type*} [DecidableEq A] (P : Profile A) (R : Rule A) (X Y : Finset A) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ (R P x (Y.erase y) (X.erase x) ∧ R P y (X.erase x) (Y.erase y))

/-- `X` contains both agents of the lowest pair that it meets, and this is the pair `k`. -/
def Full {n : ℕ} (X : Finset (Fin n)) (k : ℕ) : Prop :=
  (∃ x ∈ X, x.val = 2 * k) ∧ (∃ x ∈ X, x.val = 2 * k + 1) ∧ ∀ x ∈ X, 2 * k ≤ x.val

theorem Full.unique {n k k' : ℕ} {X : Finset (Fin n)} (h : Full X k) (h' : Full X k') : k = k' := by
  obtain ⟨⟨x, hx, ex⟩, -, h1⟩ := h
  obtain ⟨⟨y, hy, ey⟩, -, h2⟩ := h'
  have := h1 y hy
  have := h2 x hx
  omega

theorem two_sets_left {n : ℕ} {X Y : Finset (Fin n)} (hd : Disjoint X Y) (hX : 2 ≤ #X)
    (hY : 2 ≤ #Y) (h5 : 5 ≤ #X + #Y) (hN : NoBlock (V n) BestOnly X Y) {x₀ : Fin n}
    (hx₀ : x₀ ∈ X) (hmX : ∀ x ∈ X, x₀.val ≤ x.val) (hmY : ∀ y ∈ Y, x₀.val < y.val) :
    ∃ k, Full X k ∧ (∀ y ∈ Y, 2 * k + 2 ≤ y.val) ∧
      ∀ k', Full Y k' → ∀ x ∈ X, x.val < 2 * k' := by
  have hne : ∀ x ∈ X, ∀ y ∈ Y, x.val ≠ y.val := fun x hx y hy e =>
    disjoint_left.1 hd hx (Fin.ext e ▸ hy)
  have hv : ∀ {a b : Fin n}, a ≠ b → a.val ≠ b.val := fun h e => h (Fin.ext e)
  obtain ⟨y₁, hy₁, hm₁⟩ := Y.exists_min_image (fun y => y.val) (card_pos.1 (by omega))
  have hcY := card_erase_of_mem hy₁
  have hcX := card_erase_of_mem hx₀
  obtain ⟨y₂, hy₂, hm₂⟩ := (Y.erase y₁).exists_min_image (fun y => y.val)
    (card_pos.1 (by omega))
  obtain ⟨x₁, hx₁, hmx₁⟩ := (X.erase x₀).exists_min_image (fun y => y.val)
    (card_pos.1 (by omega))
  have hy₂' := mem_erase.1 hy₂
  have hx₁' := mem_erase.1 hx₁
  have e1 : ∀ b ∈ Y.erase y₁, y₁.val < b.val := fun b hb =>
    lt_of_le_of_ne (hm₁ b (mem_of_mem_erase hb)) (hv (ne_of_mem_erase hb).symm)
  have e2 : ∀ b ∈ Y.erase y₂, b = y₁ ∨ y₂.val < b.val := by
    intro b hb
    by_cases h : b = y₁
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_ne (hm₂ b (mem_erase.2 ⟨h, mem_of_mem_erase hb⟩))
        (hv (ne_of_mem_erase hb).symm))
  have e3 : ∀ b ∈ X.erase x₀, x₀.val < b.val := fun b hb =>
    lt_of_le_of_ne (hmX b (mem_of_mem_erase hb)) (hv (ne_of_mem_erase hb).symm)
  have h12 := e1 y₂ hy₂
  have h01 := hmY y₁ hy₁
  -- all agents of `X` are smaller than `y₂`
  have low : ∀ x ∈ X, x.val < y₂.val := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x', hx', hge⟩ := hcon
    obtain ⟨x, hx, hmin⟩ := (X.filter fun x => y₂.val < x.val).exists_min_image
      (fun y => y.val) ⟨x', mem_filter.2 ⟨hx', lt_of_le_of_ne hge (hne x' hx' y₂ hy₂'.2).symm⟩⟩
    obtain ⟨hxX, hxy⟩ := mem_filter.1 hx
    have hx0 : x₀ ≠ x := fun e => by rw [← e] at hxy; omega
    refine hN x hxX y₁ hy₁ ⟨⟨y₂, hy₂, fun b hb => pref_lt hxy ?_⟩,
      ⟨x₀, mem_erase.2 ⟨hx0, hx₀⟩, fun b hb => pref_lt h01 (Or.inr (e1 b hb))⟩⟩
    have hb' := mem_erase.1 hb
    rcases lt_or_gt_of_ne (hne b hb'.2 y₂ hy₂'.2) with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_ne (hmin b (mem_filter.2 ⟨hb'.2, h⟩)) (hv hb'.1.symm))
  -- `X` is full
  have full : x₀.val % 2 = 0 ∧ ∃ x ∈ X, x.val = x₀.val + 1 := by
    by_contra hnf
    have g0 : ∀ z ∈ Y, y₂.val ≤ z.val → ∀ b ∈ X.erase x₀, Prefers (V n) x₀ z b := by
      intro z hz hyz b hb
      have hbX := mem_of_mem_erase hb
      exact pref_gt (e3 b hb) (lt_of_lt_of_le (low b hbX) hyz) fun h => hnf ⟨h.1, b, hbX, h.2⟩
    by_cases hc : x₁.val < y₁.val
    · exact hN x₀ hx₀ y₁ hy₁ ⟨⟨y₂, hy₂, g0 y₂ hy₂'.2 le_rfl⟩,
        ⟨x₁, hx₁, fun b hb => pref_lt hc (Or.inr (e1 b hb))⟩⟩
    have hc' : y₁.val < x₁.val := lt_of_le_of_ne (not_lt.1 hc) (hne x₁ hx₁'.2 y₁ hy₁).symm
    by_cases h3 : 3 ≤ #Y
    · obtain ⟨y₃, hy₃⟩ : ((Y.erase y₁).erase y₂).Nonempty :=
        card_pos.1 (by rw [card_erase_of_mem hy₂]; omega)
      have hy₃' := mem_erase.1 hy₃
      have hy₃'' := mem_erase.1 hy₃'.2
      refine hN x₀ hx₀ y₂ hy₂'.2 ⟨⟨y₃, mem_erase.2 ⟨hy₃'.1, hy₃''.2⟩,
        g0 y₃ hy₃''.2 (hm₂ y₃ hy₃'.2)⟩, ⟨x₁, hx₁, fun b hb => pref_lt (low x₁ hx₁'.2) ?_⟩⟩
      rcases e2 b hb with rfl | h
      · exact Or.inl hc'
      · exact Or.inr h
    · obtain ⟨x₂, hx₂⟩ : ((X.erase x₀).erase x₁).Nonempty :=
        card_pos.1 (by rw [card_erase_of_mem hx₁]; omega)
      have hx₂' := mem_erase.1 hx₂
      have hx₂'' := mem_erase.1 hx₂'.2
      have e4 : ∀ b ∈ X.erase x₁, b = x₀ ∨ x₁.val < b.val := by
        intro b hb
        by_cases h : b = x₀
        · exact Or.inl h
        · exact Or.inr (lt_of_le_of_ne (hmx₁ b (mem_erase.2 ⟨h, mem_of_mem_erase hb⟩))
            (hv (ne_of_mem_erase hb).symm))
      have h12' : x₁.val < x₂.val := by
        rcases e4 x₂ (mem_erase.2 ⟨hx₂'.1, hx₂''.2⟩) with h | h
        · exact absurd h hx₂''.1
        · exact h
      refine hN x₁ hx₁'.2 y₂ hy₂'.2 ⟨⟨y₁, mem_erase.2 ⟨hy₂'.1.symm, hy₁⟩,
        fun b hb => pref_lt hc' ?_⟩, ⟨x₂, mem_erase.2 ⟨hx₂'.1, hx₂''.2⟩,
        fun b hb => pref_lt (low x₂ hx₂''.2) ?_⟩⟩
      · rcases e4 b hb with rfl | h
        · exact Or.inl h01
        · exact Or.inr h
      · rcases e2 b hb with rfl | h
        · exact Or.inl (by omega)
        · exact Or.inr h
  obtain ⟨h0, x', hx', ex'⟩ := full
  refine ⟨x₀.val / 2, ⟨⟨x₀, hx₀, by omega⟩, ⟨x', hx', by omega⟩, fun x hx => ?_⟩,
    fun y hy => ?_, ?_⟩
  · have := hmX x hx; omega
  · have h1 := hmY y hy
    have h2 := hne x' hx' y hy
    omega
  · rintro k' ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩, hk'⟩ x hx
    have h1 : y₂.val ≤ 2 * k' + 1 := by
      by_cases h : b = y₁
      · have h2 := hk' y₁ hy₁
        have h3 := hm₁ a ha
        rw [← h] at h3
        omega
      · have := hm₂ b (mem_erase.2 ⟨h, hb⟩)
        omega
    have h2 := low x hx
    have h3 := hne x hx a ha
    omega

/-- Let `X` and `Y` be disjoint sets of agents of `V n` that do not block, each with at least two
agents, together with at least five. Then one of them contains both agents of the lowest pair that
it meets, all agents of the other one lie in higher pairs than this one, and if the other one has
the same property, all agents of the first lie in lower pairs than all agents of the second. -/
theorem two_sets_full {n : ℕ} {X Y : Finset (Fin n)} (hd : Disjoint X Y) (hX : 2 ≤ #X)
    (hY : 2 ≤ #Y) (h5 : 5 ≤ #X + #Y) (hN : NoBlock (V n) BestOnly X Y) :
    (∃ k, Full X k ∧ (∀ y ∈ Y, 2 * k + 2 ≤ y.val) ∧
      ∀ k', Full Y k' → ∀ x ∈ X, x.val < 2 * k') ∨
    (∃ k, Full Y k ∧ (∀ x ∈ X, 2 * k + 2 ≤ x.val) ∧
      ∀ k', Full X k' → ∀ y ∈ Y, y.val < 2 * k') := by
  obtain ⟨x₀, hx₀, hmX⟩ := X.exists_min_image (fun y => y.val) (card_pos.1 (by omega))
  obtain ⟨y₀, hy₀, hmY⟩ := Y.exists_min_image (fun y => y.val) (card_pos.1 (by omega))
  have hne : x₀.val ≠ y₀.val := fun e => disjoint_left.1 hd hx₀ (Fin.ext e ▸ hy₀)
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (two_sets_left hd hX hY h5 hN hx₀ hmX fun y hy => lt_of_lt_of_le h (hmY y hy))
  · exact Or.inr (two_sets_left hd.symm hY hX (by omega) (fun y hy x hx hb => hN x hx y hy hb.symm)
      hy₀ hmY fun x hx => lt_of_lt_of_le h (hmX x hx))

/-! ### Counting the cliques of size one -/

/-- A set of odd size contains an agent without its partner. -/
theorem exists_unpaired {n : ℕ} {X : Finset (Fin n)} (h : Odd #X) :
    ∃ u ∈ X, ∀ u' ∈ X, u'.val / 2 = u.val / 2 → u' = u := by
  by_contra hcon
  push Not at hcon
  choose g g1 g2 g3 using hcon
  have hs : ∑ _x ∈ X, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution g (fun a ha => by decide) (fun a ha _ => g3 a ha) g1 ?_
    intro a ha
    have h1 := g2 a ha
    have h2 := g2 (g a ha) (g1 a ha)
    have h3 : (g a ha).val ≠ a.val := fun e => g3 a ha (Fin.ext e)
    have h4 : (g (g a ha) (g1 a ha)).val ≠ (g a ha).val := fun e => g3 _ (g1 a ha) (Fin.ext e)
    exact Fin.ext (by omega)
  rw [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at hs
  exact (Nat.not_even_iff_odd.2 h) hs

/-- In a best-only-stable partition of `V n` the number of cliques of odd size at least three
exceeds the number of cliques of size one by at most two. -/
theorem odd_cliques_le {n : ℕ} {L : Type*} [Fintype L] [DecidableEq L] {c : Fin n → L}
    (hs : Stable (V n) BestOnly c) :
    #{l | Odd #(clique c l) ∧ 3 ≤ #(clique c l)} ≤ #{l | #(clique c l) = 1} + 2 := by
  classical
  -- two cliques do not block
  have two : ∀ l l', l ≠ l' → 2 ≤ #(clique c l) → 2 ≤ #(clique c l') →
      5 ≤ #(clique c l) + #(clique c l') → _ := fun l l' hll h1 h2 h3 =>
    two_sets_full (X := clique c l) (Y := clique c l')
      (disjoint_left.2 fun z hz hz' => hll ((mem_clique.1 hz).symm.trans (mem_clique.1 hz')))
      h1 h2 h3 (by
        rintro x hx y hy ⟨h4, h5⟩
        have ex := mem_clique.1 hx
        have ey := mem_clique.1 hy
        subst ex ey
        refine hs x y ⟨hll, ?_, ?_, h4, h5⟩
        · exact card_pos.1 (by rw [mates, card_erase_of_mem hx]; omega)
        · exact card_pos.1 (by rw [mates, card_erase_of_mem hy]; omega))
  set Q : Finset L := {l | Odd #(clique c l) ∧ 3 ≤ #(clique c l)} with hQ
  set T : Finset L := {l | #(clique c l) = 1} with hT
  by_contra hlt
  push Not at hlt
  have memQ : ∀ {l}, l ∈ Q ↔ Odd #(clique c l) ∧ 3 ≤ #(clique c l) := by simp [hQ]
  set F : Finset L := Q.filter fun l => ∃ k, Full (clique c l) k with hF
  have hFQ : ∀ {l}, l ∈ F → l ∈ Q := fun h => (mem_filter.1 h).1
  -- at most one clique is not full
  have h1 : #(Q.filter fun l => ¬ ∃ k, Full (clique c l) k) ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    by_contra hab
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    have h3 := (memQ.1 ha1).2
    have h4 := (memQ.1 hb1).2
    rcases two a b hab (by omega) (by omega) (by omega) with ⟨k, hk, -⟩ | ⟨k, hk, -⟩
    · exact ha2 ⟨k, hk⟩
    · exact hb2 ⟨k, hk⟩
  have h2 := card_filter_add_card_filter_not (s := Q) (fun l => ∃ k, Full (clique c l) k)
  rw [← hF] at h2
  have hk : ∀ l : L, ∃ k, l ∈ F → Full (clique c l) k := by
    intro l
    by_cases hl : l ∈ F
    · obtain ⟨k, hk⟩ := (mem_filter.1 hl).2
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose k hk using hk
  obtain ⟨m, hm, hmax⟩ := F.exists_max_image k (card_pos.1 (by omega))
  have hkm := hk m hm
  obtain ⟨⟨xm, hxm, exm⟩, -, hkm3⟩ := hkm
  -- every other full clique has an agent whose partner is alone
  have key : ∀ i : L, ∃ u u' : Fin n, i ∈ F.erase m →
      c u = i ∧ u'.val / 2 = u.val / 2 ∧ u' ≠ u ∧ #(clique c (c u')) = 1 := by
    intro i
    by_cases hi : i ∈ F.erase m
    swap
    · exact ⟨xm, xm, fun h => absurd h hi⟩
    obtain ⟨him, hiF⟩ := mem_erase.1 hi
    have hki := hk i hiF
    have ci := memQ.1 (hFQ hiF)
    have cm := memQ.1 (hFQ hm)
    have below : ∀ x ∈ clique c i, x.val < 2 * k m := by
      rcases two i m him (by omega) (by omega) (by omega) with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
      · exact h (k m) (hk m hm)
      · have h3 := h (k i) hki xm hxm
        have h4 := hmax i hiF
        omega
    obtain ⟨u, hu, hu'⟩ := exists_unpaired ci.1
    have hul := below u hu
    have hxl := xm.isLt
    let u' : Fin n := ⟨2 * (u.val / 2) + 1 - u.val % 2, by omega⟩
    have hu1 : u'.val / 2 = u.val / 2 := by
      change (2 * (u.val / 2) + 1 - u.val % 2) / 2 = u.val / 2
      omega
    have hu2 : u'.val ≠ u.val := by
      change 2 * (u.val / 2) + 1 - u.val % 2 ≠ u.val
      omega
    have hu3 : u' ≠ u := fun e => hu2 (by rw [e])
    refine ⟨u, u', fun _ => ⟨mem_clique.1 hu, hu1, hu3, ?_⟩⟩
    have hself : u' ∈ clique c (c u') := mem_clique.2 rfl
    have hpos := card_pos.2 ⟨u', hself⟩
    by_contra hone
    have hKi : i ≠ c u' := fun e => hu3 (hu' u' (mem_clique.2 e.symm) hu1)
    have hKm : m ≠ c u' := by
      intro e
      have := hkm3 u' (mem_clique.2 e.symm)
      omega
    rcases two m (c u') hKm (by omega) (by omega) (by omega) with ⟨k1, h3, h4, -⟩ | ⟨k1, h3, -, -⟩
    · have h5 := h4 u' hself
      have h6 := h3.unique (hk m hm)
      omega
    · rcases two i (c u') hKi (by omega) (by omega) (by omega) with ⟨-, -, -, h4⟩ | ⟨-, -, -, h4⟩
      · have h5 := h4 k1 h3 u hu
        have h6 := h3.2.2 u' hself
        omega
      · have h5 := h4 (k i) hki u' hself
        have h6 := hki.2.2 u hu
        omega
  choose u u' hu using key
  have h3 : #(F.erase m) ≤ #T := by
    refine card_le_card_of_injOn (fun i => c (u' i)) (fun i hi => ?_) ?_
    · simpa [hT] using (hu i hi).2.2.2
    · intro i hi j hj hij
      obtain ⟨a1, a2, a3, a4⟩ := hu i hi
      obtain ⟨b1, b2, b3, b4⟩ := hu j hj
      have hij' : c (u' i) = c (u' j) := hij
      have e1 : u' i = u' j := card_le_one.1 a4.le _ (mem_clique.2 rfl) _ (mem_clique.2 hij'.symm)
      rw [e1] at a2 a3
      have a3' : (u' j).val ≠ (u i).val := fun e => a3 (Fin.ext e)
      have b3' : (u' j).val ≠ (u j).val := fun e => b3 (Fin.ext e)
      have e2 : u i = u j := Fin.ext (by omega)
      rw [← a1, ← b1, e2]
  rw [card_erase_of_mem hm] at h3
  omega

/-- For every `n` and every list of clique sizes in which the cliques of odd size at least three
outnumber the cliques of size one by three or more, the profile `V n` is IMB and has no
best-only-stable partition with these sizes. -/
theorem best_only_threshold_fails (n : ℕ) {L : Type*} [Fintype L] [DecidableEq L] (size : L → ℕ)
    (h : #{l | size l = 1} + 3 ≤ #{l | Odd (size l) ∧ 3 ≤ size l}) :
    IMB (V n) ∧ ¬ ∃ c : Fin n → L, HasSizes c size ∧ Stable (V n) BestOnly c := by
  refine ⟨V_imb n, ?_⟩
  rintro ⟨c, hc, hs⟩
  have h1 := odd_cliques_le hs
  simp only [hc _] at h1
  omega

/-- The same for every comparison rule under which an agent gains whenever the best new
neighbour is better than the best old one. -/
theorem threshold_fails_of_rule (n : ℕ) {L : Type*} [Fintype L] [DecidableEq L] (size : L → ℕ)
    (h : #{l | size l = 1} + 3 ≤ #{l | Odd (size l) ∧ 3 ≤ size l}) (R : Rule (Fin n))
    (hR : ∀ x (N O : Finset (Fin n)), Disjoint N O → N.Nonempty → O.Nonempty →
      BestOnly (V n) x N O → R (V n) x N O) :
    ¬ ∃ c : Fin n → L, HasSizes c size ∧ Stable (V n) R c := fun ⟨c, hc, hs⟩ =>
  (best_only_threshold_fails n size h).2 ⟨c, hc, hs.mono hR⟩

end Tables

#print axioms Tables.V_even
#print axioms Tables.V_odd
#print axioms Tables.two_sets_full
#print axioms Tables.odd_cliques_le
#print axioms Tables.best_only_threshold_fails
#print axioms Tables.threshold_fails_of_rule
