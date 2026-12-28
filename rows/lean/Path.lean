import Mathlib

/-!
Natural orders on the path and on the cycle under monotone crossing preferences.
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

omit [DecidableEq A] in
/-- What the comparison says about two sets of two agents. -/
theorem Beats.two {x a b c d : A} (h : Beats P x {c, d} {a, b}) (hab : a ≠ b) :
    (P.rank x c ≤ P.rank x a ∧ P.rank x d ≤ P.rank x b) ∨
      (P.rank x d ≤ P.rank x a ∧ P.rank x c ≤ P.rank x b) := by
  obtain ⟨-, g, hg, hm⟩ := h
  obtain ⟨ha, ha'⟩ := hm a (by simp)
  obtain ⟨hb, hb'⟩ := hm b (by simp)
  have hne : g a ≠ g b := fun e => hab (hg (by simp) (by simp) e)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hne
  · left; rw [ha] at ha'; rw [hb] at hb'; exact ⟨ha', hb'⟩
  · right; rw [ha] at ha'; rw [hb] at hb'; exact ⟨ha', hb'⟩
  · exact absurd (ha.trans hb.symm) hne

omit [DecidableEq A] in
theorem Beats.one {x a c : A} (h : Beats P x {c} {a}) : P.rank x c ≤ P.rank x a := by
  obtain ⟨-, g, -, hm⟩ := h
  obtain ⟨ha, ha'⟩ := hm a (by simp)
  simp only [Set.mem_singleton_iff] at ha
  rwa [ha] at ha'

omit [DecidableEq A] in
/-- One agent does not beat two. -/
theorem not_beats_one_two {x a b c : A} (hab : a ≠ b) : ¬ Beats P x {c} {a, b} := by
  rintro ⟨-, g, hg, hm⟩
  have ha := (hm a (by simp)).1
  have hb := (hm b (by simp)).1
  simp only [Set.mem_singleton_iff] at ha hb
  exact hab (hg (by simp) (by simp) (ha.trans hb.symm))

end basics

/-! ### Which pairs of neighbourhoods exclude a trade -/

section crossing
variable {A : Type*} [LinearOrder A] {P : Profile A}

theorem MPlus.le (hM : MPlus P) {x y r p : A} (hxy : x < y) (hrp : r ≤ p)
    (h1 : x ≠ r) (h2 : x ≠ p) (h3 : y ≠ r) (h4 : y ≠ p) (h : P.rank x p ≤ P.rank x r) :
    P.rank y p ≤ P.rank y r := by
  rcases hrp.eq_or_lt with e | hlt
  · rw [e]
  · refine (hM x y r p hxy hlt h1 h2 h3 h4 (lt_of_le_of_ne h ?_)).le
    exact fun e => hlt.ne' (P.inj x e)

/-- One changed neighbour on each side, in the natural order. -/
theorem no_trade_one (hM : MPlus P) {x y p q : A} (hxy : x < y) (hpq : p ≤ q)
    (h1 : x ≠ p) (h2 : x ≠ q) (h3 : y ≠ p) (h4 : y ≠ q)
    (hx : P.rank x q ≤ P.rank x p) (hy : P.rank y p ≤ P.rank y q) : p = q :=
  P.inj y (le_antisymm hy (hM.le hxy hpq h1 h2 h3 h4 hx))

/-- Two neighbours each, ordered in the natural way. -/
theorem no_trade_two (hM : MPlus P) {x y p₁ p₂ q₁ q₂ : A} (hxy : x < y)
    (hp : p₁ < p₂) (hq : q₁ < q₂) (h₁ : p₁ ≤ q₁) (h₂ : p₂ ≤ q₂)
    (hx1 : x ≠ p₁) (hx2 : x ≠ p₂) (hx3 : x ≠ q₁) (hx4 : x ≠ q₂)
    (hy1 : y ≠ p₁) (hy2 : y ≠ p₂) (hy3 : y ≠ q₁) (hy4 : y ≠ q₂)
    (hx : (P.rank x q₁ ≤ P.rank x p₁ ∧ P.rank x q₂ ≤ P.rank x p₂) ∨
      (P.rank x q₂ ≤ P.rank x p₁ ∧ P.rank x q₁ ≤ P.rank x p₂))
    (hy : (P.rank y p₁ ≤ P.rank y q₁ ∧ P.rank y p₂ ≤ P.rank y q₂) ∨
      (P.rank y p₂ ≤ P.rank y q₁ ∧ P.rank y p₁ ≤ P.rank y q₂)) :
    p₁ = q₁ ∧ p₂ = q₂ := by
  have m1 := hM.le hxy h₁ hx1 hx3 hy1 hy3
  have m2 := hM.le hxy h₂ hx2 hx4 hy2 hy4
  have m3 := hM.le hxy (h₁.trans hq.le) hx1 hx4 hy1 hy4
  have n1 : P.rank y p₁ ≠ P.rank y q₂ := fun e => (h₁.trans_lt hq).ne (P.inj y e)
  have n2 : P.rank y p₁ ≠ P.rank y p₂ := fun e => hp.ne (P.inj y e)
  have n3 : P.rank y q₁ ≠ P.rank y q₂ := fun e => hq.ne (P.inj y e)
  have n4 : P.rank x p₁ ≠ P.rank x q₂ := fun e => (h₁.trans_lt hq).ne (P.inj x e)
  have n5 : P.rank x p₁ ≠ P.rank x p₂ := fun e => hp.ne (P.inj x e)
  have n6 : P.rank x q₁ ≠ P.rank x q₂ := fun e => hq.ne (P.inj x e)
  have k1 : P.rank y p₁ = P.rank y q₁ → P.rank x p₁ = P.rank x q₁ := fun e => by rw [P.inj y e]
  have k2 : P.rank y p₂ = P.rank y q₂ → P.rank x p₂ = P.rank x q₂ := fun e => by rw [P.inj y e]
  have key : P.rank y p₁ = P.rank y q₁ ∧ P.rank y p₂ = P.rank y q₂ := by omega
  exact ⟨P.inj y key.1, P.inj y key.2⟩

variable {V : Type*} {G : SimpleGraph V} {σ : V ≃ A}

/-- Two agents that are not adjacent, with two neighbours each. -/
theorem not_blocks_far (hM : MPlus P) {x y p₁ p₂ q₁ q₂ : A} (hxy : x < y)
    (hNx : nbhd G σ x = {p₁, p₂}) (hNy : nbhd G σ y = {q₁, q₂})
    (hp : p₁ < p₂) (hq : q₁ < q₂) (h₁ : p₁ ≤ q₁) (h₂ : p₂ ≤ q₂)
    (hx1 : x ≠ p₁) (hx2 : x ≠ p₂) (hx3 : x ≠ q₁) (hx4 : x ≠ q₂)
    (hy1 : y ≠ p₁) (hy2 : y ≠ p₂) (hy3 : y ≠ q₁) (hy4 : y ≠ q₂) : ¬ Blocks P G σ x y := by
  rintro ⟨-, bx, bY⟩
  have ex : nbhd G (trade σ x y) x = {q₁, q₂} := by
    rw [nbhd_trade_left x y hxy.ne, hNx, hNy]
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  have ey : nbhd G (trade σ x y) y = {p₁, p₂} := by
    rw [nbhd_trade_right x y hxy.ne, hNx, hNy]
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  rw [ex, hNx] at bx
  rw [ey, hNy] at bY
  obtain ⟨e1, e2⟩ := no_trade_two hM hxy hp hq h₁ h₂ hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4
    (bx.two hp.ne) (bY.two hq.ne)
  exact bx.1 (by rw [e1, e2])

/-- Two adjacent agents, with one more neighbour each. -/
theorem not_blocks_adj (hM : MPlus P) {x y p q : A} (hxy : x < y)
    (hNx : nbhd G σ x = {y, p}) (hNy : nbhd G σ y = {x, q}) (h : p ≤ q)
    (hx1 : x ≠ p) (hx2 : x ≠ q) (hy1 : y ≠ p) (hy2 : y ≠ q) : ¬ Blocks P G σ x y := by
  rintro ⟨-, bx, bY⟩
  have ex : nbhd G (trade σ x y) x = {y, q} := by
    rw [nbhd_trade_left x y hxy.ne, hNx, hNy]
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  have ey : nbhd G (trade σ x y) y = {x, p} := by
    rw [nbhd_trade_right x y hxy.ne, hNx, hNy]
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  rw [ex, hNx] at bx
  rw [ey, hNy] at bY
  have b1 := bx.two hy1
  have b2 := bY.two hx2
  have e := no_trade_one hM hxy h hx1 hx2 hy1 hy2 (by omega) (by omega)
  exact bx.1 (by rw [e])

/-- It is enough to look at `x < y`. -/
theorem stable_of_lt (h : ∀ x y, x < y → ¬ Blocks P G σ x y) : Stable P G σ := by
  intro x y b
  rcases lt_or_gt_of_ne b.1 with hlt | hlt
  · exact h x y hlt b
  · exact h y x hlt b.symm

end crossing

/-! ### The path -/

/-- Under (M+) the order `0, 1, ..., n-1` of the path is stable: no two agents, adjacent or not,
end agents included, both gain by trading places. -/
theorem path_order_stable (n : ℕ) (P : Profile (Fin n)) (hM : MPlus P) :
    Stable P (SimpleGraph.pathGraph n) (Equiv.refl (Fin n)) := by
  have mem : ∀ x z : Fin n, z ∈ nbhd (SimpleGraph.pathGraph n) (Equiv.refl (Fin n)) x ↔
      x.val + 1 = z.val ∨ z.val + 1 = x.val := by
    intro x z; simp [nbhd, SimpleGraph.pathGraph_adj]
  -- the neighbourhoods
  have inner : ∀ x : Fin n, ∀ h0 : 0 < x.val, ∀ h1 : x.val + 1 < n,
      nbhd (SimpleGraph.pathGraph n) (Equiv.refl (Fin n)) x =
        {⟨x.val - 1, by omega⟩, ⟨x.val + 1, h1⟩} := by
    intro x h0 h1; ext z
    simp only [mem, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]; omega
  apply stable_of_lt
  intro x y hxy
  have hlt : x.val < y.val := hxy
  have hy := y.isLt
  by_cases hx0 : 0 < x.val
  · have hNx := inner x hx0 (by omega)
    by_cases hy1 : y.val + 1 < n
    · have hNy := inner y (by omega) hy1
      by_cases hadj : y.val = x.val + 1
      · refine not_blocks_adj (p := ⟨x.val - 1, by omega⟩) (q := ⟨y.val + 1, hy1⟩) hM hxy
          ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · rw [hNx, Set.pair_comm]; congr 1; exact Fin.ext hadj.symm
        · rw [hNy]; congr 1; apply Fin.ext; simp only; omega
        all_goals simp only [Fin.le_def, ne_eq, Fin.ext_iff]; omega
      · refine not_blocks_far hM hxy hNx hNy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals simp only [Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff]; omega
    · -- `x` is inner, `y` is the last agent
      rintro ⟨-, bx, -⟩
      have ex : nbhd (SimpleGraph.pathGraph n) (trade (Equiv.refl (Fin n)) x y) x =
          {if y.val = x.val + 1 then y else ⟨y.val - 1, by omega⟩} := by
        rw [nbhd_trade_left x y hxy.ne]; ext z
        simp only [Set.mem_ofPred_eq, mem, Set.mem_singleton_iff]
        split_ifs <;> simp only [Fin.ext_iff, ne_eq] <;> omega
      rw [ex, hNx] at bx
      exact not_beats_one_two (by simp only [ne_eq, Fin.ext_iff]; omega) bx
  · by_cases hy1 : y.val + 1 < n
    · -- `x` is the first agent, `y` is inner
      rintro ⟨-, -, bY⟩
      have ey : nbhd (SimpleGraph.pathGraph n) (trade (Equiv.refl (Fin n)) x y) y =
          {if y.val = x.val + 1 then x else ⟨x.val + 1, by omega⟩} := by
        rw [nbhd_trade_right x y hxy.ne]; ext z
        simp only [Set.mem_ofPred_eq, mem, Set.mem_singleton_iff]
        split_ifs <;> simp only [Fin.ext_iff, ne_eq] <;> omega
      rw [ey, inner y (by omega) hy1] at bY
      exact not_beats_one_two (by simp only [ne_eq, Fin.ext_iff]; omega) bY
    · -- the two ends
      rintro ⟨-, bx, bY⟩
      by_cases hadj : y.val = x.val + 1
      · apply bx.1
        rw [nbhd_trade_left x y hxy.ne]; ext z
        simp only [Set.mem_ofPred_eq, mem, Fin.ext_iff, ne_eq]; omega
      · have ox : nbhd (SimpleGraph.pathGraph n) (Equiv.refl (Fin n)) x =
            {⟨x.val + 1, by omega⟩} := by
          ext z; simp only [mem, Set.mem_singleton_iff, Fin.ext_iff]; omega
        have oy : nbhd (SimpleGraph.pathGraph n) (Equiv.refl (Fin n)) y =
            {⟨y.val - 1, by omega⟩} := by
          ext z; simp only [mem, Set.mem_singleton_iff, Fin.ext_iff]; omega
        have ex : nbhd (SimpleGraph.pathGraph n) (trade (Equiv.refl (Fin n)) x y) x =
            {⟨y.val - 1, by omega⟩} := by
          rw [nbhd_trade_left x y hxy.ne]; ext z
          simp only [Set.mem_ofPred_eq, mem, Set.mem_singleton_iff, Fin.ext_iff, ne_eq]; omega
        have ey : nbhd (SimpleGraph.pathGraph n) (trade (Equiv.refl (Fin n)) x y) y =
            {⟨x.val + 1, by omega⟩} := by
          rw [nbhd_trade_right x y hxy.ne]; ext z
          simp only [Set.mem_ofPred_eq, mem, Set.mem_singleton_iff, Fin.ext_iff, ne_eq]; omega
        rw [ex, ox] at bx
        rw [ey, oy] at bY
        have e := no_trade_one hM hxy (p := ⟨x.val + 1, by omega⟩) (q := ⟨y.val - 1, by omega⟩)
          (by simp only [Fin.le_def]; omega)
          (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega)
          (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega)
          bx.one bY.one
        exact bx.1 (by rw [e])

/-! ### The cycle -/

/-- The cyclic order `0, 2, 4, ..., 5, 3, 1`: the agent at place `i` is `2i` if `2i < n` and
`2(n-1-i)+1` otherwise. -/
def zigzag (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨if 2 * i.val < n then 2 * i.val else 2 * (n - 1 - i.val) + 1, by
    have := i.isLt; split_ifs <;> omega⟩
  invFun k := ⟨if k.val % 2 = 0 then k.val / 2 else n - 1 - k.val / 2, by
    have := k.isLt; split_ifs <;> omega⟩
  left_inv i := by
    have := i.isLt
    apply Fin.ext; simp only
    by_cases h : 2 * i.val < n
    · rw [ite_eq_left h, ite_eq_left (by omega)]; omega
    · rw [ite_eq_right h, ite_eq_right (by omega)]; omega
  right_inv k := by
    have := k.isLt
    apply Fin.ext; simp only
    by_cases h : k.val % 2 = 0
    · rw [ite_eq_left h, ite_eq_left (by omega)]; omega
    · rw [ite_eq_right h, ite_eq_right (by omega)]; omega

/-- In the cyclic order `zigzag n` two agents are neighbours iff they differ by two, or are the
first two, or are the last two. -/
theorem zigzag_adj {n : ℕ} (hn : 3 ≤ n) (x z : Fin n) :
    z ∈ nbhd (SimpleGraph.cycleGraph n) (zigzag n) x ↔
      x.val + 2 = z.val ∨ z.val + 2 = x.val ∨ x.val + z.val = 1 ∨ x.val + z.val = 2 * n - 3 := by
  have hx := x.isLt
  have hz := z.isLt
  have sub1 : ∀ u v : Fin n, (u - v).val = 1 ↔ u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val = n - 1) := by
    intro u v
    have hu := u.isLt
    have hv := v.isLt
    rw [Fin.sub_def]; simp only
    by_cases h : v.val ≤ u.val
    · rw [show n - v.val + u.val = (u.val - v.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [nbhd, Set.mem_ofPred_eq, SimpleGraph.cycleGraph_adj', sub1]
  simp only [zigzag, Equiv.coe_fn_symm_mk]
  split_ifs <;> omega

/-- Under (M+) the cyclic order `0, 2, 4, ..., 5, 3, 1` is stable on the cycle. -/
theorem cycle_order_stable (n : ℕ) (hn : 3 ≤ n) (P : Profile (Fin n)) (hM : MPlus P) :
    Stable P (SimpleGraph.cycleGraph n) (zigzag n) := by
  have mem := @zigzag_adj n hn
  apply stable_of_lt
  intro x y hxy
  have hlt : x.val < y.val := hxy
  have hy := y.isLt
  have nb : ∀ x : Fin n, ∃ p q : Fin n,
      p.val = (if x.val = 0 then 1 else if x.val = 1 then 0 else x.val - 2) ∧
      q.val = (if x.val + 1 = n then n - 2 else if x.val + 2 = n then n - 1 else x.val + 2) ∧
      nbhd (SimpleGraph.cycleGraph n) (zigzag n) x = {p, q} := by
    intro x
    have hx := x.isLt
    refine ⟨⟨if x.val = 0 then 1 else if x.val = 1 then 0 else x.val - 2, by split_ifs <;> omega⟩,
      ⟨if x.val + 1 = n then n - 2 else if x.val + 2 = n then n - 1 else x.val + 2,
        by split_ifs <;> omega⟩, rfl, rfl, ?_⟩
    ext z
    have hz := z.isLt
    simp only [mem, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
    split_ifs <;> omega
  obtain ⟨p₁, p₂, hp1, hp2, hNx⟩ := nb x
  obtain ⟨q₁, q₂, hq1, hq2, hNy⟩ := nb y
  by_cases hadj : y ∈ nbhd (SimpleGraph.cycleGraph n) (zigzag n) x
  · have hx' : ∃ p : Fin n, p ≠ y ∧ nbhd (SimpleGraph.cycleGraph n) (zigzag n) x = {y, p} := by
      rw [hNx] at hadj ⊢
      have hne : p₁ ≠ p₂ := by rw [ne_eq, Fin.ext_iff]; split_ifs at hp1 hp2 <;> omega
      rcases hadj with e | e
      · exact ⟨p₂, by rw [e]; exact hne.symm, by rw [e]⟩
      · rw [Set.mem_singleton_iff] at e
        exact ⟨p₁, by rw [e]; exact hne, by rw [e, Set.pair_comm]⟩
    have hy' : ∃ q : Fin n, q ≠ x ∧ nbhd (SimpleGraph.cycleGraph n) (zigzag n) y = {x, q} := by
      have hadj' : x ∈ nbhd (SimpleGraph.cycleGraph n) (zigzag n) y := by
        simp only [mem] at hadj ⊢; omega
      rw [hNy] at hadj' ⊢
      have hne : q₁ ≠ q₂ := by rw [ne_eq, Fin.ext_iff]; split_ifs at hq1 hq2 <;> omega
      rcases hadj' with e | e
      · exact ⟨q₂, by rw [e]; exact hne.symm, by rw [e]⟩
      · rw [Set.mem_singleton_iff] at e
        exact ⟨q₁, by rw [e]; exact hne, by rw [e, Set.pair_comm]⟩
    obtain ⟨p, hpy, hp⟩ := hx'
    obtain ⟨q, hqx, hq⟩ := hy'
    have mp : p ∈ nbhd (SimpleGraph.cycleGraph n) (zigzag n) x := by rw [hp]; simp
    have mq : q ∈ nbhd (SimpleGraph.cycleGraph n) (zigzag n) y := by rw [hq]; simp
    rw [mem] at mp mq hadj
    have hpl := p.isLt
    have hql := q.isLt
    rw [ne_eq, Fin.ext_iff] at hpy hqx
    refine not_blocks_adj hM hxy hp hq ?_ ?_ ?_ ?_ ?_
    all_goals simp only [Fin.le_def, ne_eq, Fin.ext_iff]; omega
  · rw [mem] at hadj
    refine not_blocks_far hM hxy hNx hNy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff, hp1, hp2, hq1, hq2]
      split_ifs <;> omega

/-- On the path and on every cycle a stable arrangement exists for every profile with (M+). -/
theorem exists_stable_path_and_cycle (n : ℕ) (P : Profile (Fin n)) (hM : MPlus P) :
    (∃ σ : Fin n ≃ Fin n, Stable P (SimpleGraph.pathGraph n) σ) ∧
      (3 ≤ n → ∃ σ : Fin n ≃ Fin n, Stable P (SimpleGraph.cycleGraph n) σ) :=
  ⟨⟨_, path_order_stable n P hM⟩, fun hn => ⟨_, cycle_order_stable n hn P hM⟩⟩

end Rows

#print axioms Rows.path_order_stable
#print axioms Rows.zigzag_adj
#print axioms Rows.cycle_order_stable
#print axioms Rows.exists_stable_path_and_cycle
