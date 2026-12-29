import Mathlib

/-!
Single-peaked preferences with monotone crossing: every improving trade raises a potential.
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

/-- Single-peaked on the natural order of the agents: for `p < q < r`, none of them `x`,
if `x` prefers `p` to `q` then `x` prefers `q` to `r`, and if `x` prefers `r` to `q` then `x`
prefers `q` to `p`. -/
def SinglePeaked {A : Type*} [LinearOrder A] (P : Profile A) : Prop :=
  ∀ x p q r : A, p < q → q < r → x ≠ p → x ≠ q → x ≠ r →
    (Prefers P x p q → Prefers P x q r) ∧ (Prefers P x r q → Prefers P x q p)

/-- The number of an agent, `1, ..., n`. -/
def num {n : ℕ} (a : Fin n) : ℕ := a.val + 1

/-- The sum of `u * v` over the edges `{u, v}` of the arrangement, `u`, `v` the numbers of the
agents at the two ends of the edge. -/
def potential {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V ≃ Fin n) : ℕ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => num (σ u) * num (σ v), fun _ _ => Nat.mul_comm _ _⟩ e

/-- `τ` arises from `σ` by one improving trade. -/
def Improving {V A : Type*} [DecidableEq A] (P : Profile A) (G : SimpleGraph V)
    (σ τ : V ≃ A) : Prop :=
  ∃ x y, Blocks P G σ x y ∧ τ = trade σ x y

/-! ### Two single-peaked rankings with the crossing condition -/

section lemma_one
variable {A : Type*} [LinearOrder A]

/-- `S` is linearly ordered, `rx` and `ry` are two single-peaked rankings of `S` such that for
`r < p` the second prefers `p` to `r` whenever the first does. If a signed weight `w` of total 0 is
at most 0 on every lower set of the first ranking and at least 0 on every lower set of the second,
then it is at least 0 on every initial segment of `S`. -/
theorem initial_segment_nonneg (S : Finset A) (rx ry : A → ℕ) (w : A → ℤ)
    (ix : Function.Injective rx) (iy : Function.Injective ry)
    (sx : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p < q → q < r →
      (rx p < rx q → rx q < rx r) ∧ (rx r < rx q → rx q < rx p))
    (sy : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p < q → q < r →
      (ry p < ry q → ry q < ry r) ∧ (ry r < ry q → ry q < ry p))
    (hM : ∀ r ∈ S, ∀ p ∈ S, r < p → rx p < rx r → ry p < ry r)
    (tot : ∑ v ∈ S, w v = 0)
    (lx : ∀ b ∈ S, ∑ v ∈ S with rx b ≤ rx v, w v ≤ 0)
    (ly : ∀ c ∈ S, 0 ≤ ∑ v ∈ S with ry c ≤ ry v, w v) :
    ∀ c ∈ S, 0 ≤ ∑ v ∈ S with v ≤ c, w v := by
  intro c₀ hc₀
  obtain ⟨p, hpS, hp⟩ := S.exists_min_image rx ⟨c₀, hc₀⟩
  obtain ⟨q, hqS, hq⟩ := S.exists_min_image ry ⟨c₀, hc₀⟩
  have hpq : p ≤ q := by
    by_contra h
    push Not at h
    have h1 : rx p < rx q := lt_of_le_of_ne (hp q hqS) fun e => h.ne' (ix e)
    exact absurd (hM q hqS p hpS h h1) (not_lt.2 (hq p hpS))
  -- final segments right of `q`
  have claimB : ∀ b ∈ S, q < b →
      (∀ a ∈ S, a < p → rx b ≤ rx a → 0 ≤ ∑ v ∈ S with v ≤ a, w v) →
      ∑ v ∈ S with b ≤ v, w v ≤ 0 := by
    intro b hb hqb ih
    have hpb : p < b := hpq.trans_lt hqb
    have hrpb : rx p < rx b := lt_of_le_of_ne (hp b hb) fun e => hpb.ne (ix e)
    set T := S.filter (fun v => v < p ∧ rx b ≤ rx v) with hT
    have split : S.filter (fun v => rx b ≤ rx v) = S.filter (fun v => b ≤ v) ∪ T := by
      ext v
      simp only [hT, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hv, h⟩
        rcases le_or_gt b v with h1 | h1
        · exact Or.inl ⟨hv, h1⟩
        · right
          refine ⟨hv, ?_, h⟩
          by_contra h2
          push Not at h2
          rcases h2.eq_or_lt with e | h3
          · rw [e] at hrpb; omega
          · have h4 : rx p < rx v := lt_of_le_of_ne (hp v hv) fun e => h3.ne (ix e)
            have := (sx p hpS v hv b hb h3 h1).1 h4
            omega
      · rintro (⟨hv, h⟩ | ⟨hv, -, h⟩)
        · refine ⟨hv, ?_⟩
          rcases h.eq_or_lt with e | h1
          · rw [e]
          · exact ((sx p hpS b hb v hv hpb h1).1 hrpb).le
        · exact ⟨hv, h⟩
    have disj : Disjoint (S.filter (fun v => b ≤ v)) T := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [hT, Finset.mem_filter] at hv hv'
      exact absurd (hpb.trans_le hv.2) (not_lt.2 hv'.2.1.le)
    have h1 := lx b hb
    rw [split, Finset.sum_union disj] at h1
    have h2 : 0 ≤ ∑ v ∈ T, w v := by
      rcases T.eq_empty_or_nonempty with e | hne
      · rw [e]; simp
      · have ha := T.max'_mem hne
        set a := T.max' hne with hadef
        have ha' := ha
        simp only [hT, Finset.mem_filter] at ha'
        obtain ⟨haS, hap, hab⟩ := ha'
        have hTa : T = S.filter (fun v => v ≤ a) := by
          ext v
          constructor
          · intro hv
            have h3 := T.le_max' v hv
            simp only [hT, Finset.mem_filter] at hv
            exact Finset.mem_filter.2 ⟨hv.1, h3⟩
          · intro hv
            obtain ⟨hvS, hva⟩ := Finset.mem_filter.1 hv
            rcases hva.eq_or_lt with e | h3
            · rw [e]; exact ha
            · have h4 : rx p < rx a := lt_of_le_of_ne (hp a haS) fun e => hap.ne' (ix e)
              have h5 := (sx v hvS a haS p hpS h3 hap).2 h4
              simp only [hT, Finset.mem_filter]
              exact ⟨hvS, h3.trans hap, by omega⟩
        rw [hTa]
        exact ih a haS hap hab
    omega
  -- initial segments left of `q`
  have case1 : ∀ m : ℕ, ∀ c ∈ S, (S.filter (fun v => v < c)).card = m → c < q →
      0 ≤ ∑ v ∈ S with v ≤ c, w v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro c hc hcard hcq
    have hrqc : ry q < ry c := lt_of_le_of_ne (hq c hc) fun e => hcq.ne' (iy e)
    set R := S.filter (fun v => q < v ∧ ry c ≤ ry v) with hR
    have split : S.filter (fun v => ry c ≤ ry v) = S.filter (fun v => v ≤ c) ∪ R := by
      ext v
      simp only [hR, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hv, h⟩
        rcases le_or_gt v c with h1 | h1
        · exact Or.inl ⟨hv, h1⟩
        · right
          refine ⟨hv, ?_, h⟩
          by_contra h2
          push Not at h2
          rcases h2.eq_or_lt with e | h3
          · rw [← e] at hrqc; omega
          · have h4 : ry q < ry v := lt_of_le_of_ne (hq v hv) fun e => h3.ne' (iy e)
            have := (sy c hc v hv q hqS h1 h3).2 h4
            omega
      · rintro (⟨hv, h⟩ | ⟨hv, -, h⟩)
        · refine ⟨hv, ?_⟩
          rcases h.eq_or_lt with e | h1
          · rw [e]
          · exact ((sy v hv c hc q hqS h1 hcq).2 hrqc).le
        · exact ⟨hv, h⟩
    have disj : Disjoint (S.filter (fun v => v ≤ c)) R := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [hR, Finset.mem_filter] at hv hv'
      exact absurd (hv'.2.1.trans_le hv.2) (not_lt.2 hcq.le)
    have h1 := ly c hc
    rw [split, Finset.sum_union disj] at h1
    have h2 : ∑ v ∈ R, w v ≤ 0 := by
      rcases R.eq_empty_or_nonempty with e | hne
      · rw [e]; simp
      · have hb := R.min'_mem hne
        set b := R.min' hne with hbdef
        have hb' := hb
        simp only [hR, Finset.mem_filter] at hb'
        obtain ⟨hbS, hqb, hcb⟩ := hb'
        have hcb' : c < b := hcq.trans hqb
        have hRb : R = S.filter (fun v => b ≤ v) := by
          ext v
          constructor
          · intro hv
            have h3 := R.min'_le v hv
            simp only [hR, Finset.mem_filter] at hv
            exact Finset.mem_filter.2 ⟨hv.1, h3⟩
          · intro hv
            obtain ⟨hvS, hva⟩ := Finset.mem_filter.1 hv
            rcases hva.eq_or_lt with e | h3
            · rw [← e]; exact hb
            · have h4 : ry q < ry b := lt_of_le_of_ne (hq b hbS) fun e => hqb.ne (iy e)
              have h5 := (sy q hqS b hbS v hvS hqb h3).1 h4
              simp only [hR, Finset.mem_filter]
              exact ⟨hvS, hqb.trans h3, by omega⟩
        rw [hRb]
        apply claimB b hbS hqb
        intro a ha hap hba
        have hac : a < c := by
          by_contra h3
          push Not at h3
          have hcp : c < p := h3.trans_lt hap
          have h4 : rx c ≤ rx a → False := by
            intro _
            have h5 : ¬ rx b < rx c := fun h6 => by
              have := hM c hc b hbS hcb' h6
              omega
            rcases h3.eq_or_lt with e | h6
            · subst e
              rcases hba.eq_or_lt with e' | h7
              · exact hcb'.ne' (ix e')
              · exact h5 h7
            · have h7 : rx p < rx a := lt_of_le_of_ne (hp a ha) fun e => hap.ne' (ix e)
              have h8 := (sx c hc a ha p hpS h6 hap).2 h7
              omega
          rcases h3.eq_or_lt with e | h6
          · exact h4 (by rw [e])
          · have h7 : rx p < rx a := lt_of_le_of_ne (hp a ha) fun e => hap.ne' (ix e)
            have h8 := (sx c hc a ha p hpS h6 hap).2 h7
            have h5 : ¬ rx b < rx c := fun h9 => by
              have := hM c hc b hbS hcb' h9
              omega
            omega
        refine ih _ ?_ a ha rfl (hac.trans hcq)
        rw [← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨a, Finset.mem_filter.2 ⟨ha, hac⟩, by simp⟩
        · intro v hv
          obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
          exact Finset.mem_filter.2 ⟨hv1, hv2.trans hac⟩
    omega
  rcases lt_or_ge c₀ q with h | h
  · exact case1 _ c₀ hc₀ rfl h
  · -- right of `q`
    set R := S.filter (fun v => c₀ < v) with hR
    have h1 : ∑ v ∈ S with v ≤ c₀, w v + ∑ v ∈ R, w v = 0 := by
      rw [← tot, ← Finset.sum_filter_add_sum_filter_not S (fun v => v ≤ c₀)]
      simp [hR]
    have h2 : ∑ v ∈ R, w v ≤ 0 := by
      rcases R.eq_empty_or_nonempty with e | hne
      · rw [e]; simp
      · have hb := R.min'_mem hne
        set b := R.min' hne with hbdef
        have hb' := hb
        simp only [hR, Finset.mem_filter] at hb'
        have hRb : R = S.filter (fun v => b ≤ v) := by
          ext v
          constructor
          · intro hv
            have h3 := R.min'_le v hv
            simp only [hR, Finset.mem_filter] at hv
            exact Finset.mem_filter.2 ⟨hv.1, h3⟩
          · intro hv
            obtain ⟨hvS, hva⟩ := Finset.mem_filter.1 hv
            simp only [hR, Finset.mem_filter]
            exact ⟨hvS, hb'.2.trans_le hva⟩
        rw [hRb]
        apply claimB b hb'.1 (h.trans_lt hb'.2)
        intro a ha hap _
        exact case1 _ a ha rfl (hap.trans_le hpq)
    omega

end lemma_one

/-! ### Weighted sums -/

/-- A weight that is not 0, of total 0, and at least 0 on every initial segment has a negative
weighted sum of the numbers. -/
theorem sum_mul_num_neg {n : ℕ} (w : Fin n → ℤ) (tot : ∑ v, w v = 0)
    (seg : ∀ t : ℕ, 0 ≤ ∑ v with v.val ≤ t, w v) (hw : w ≠ 0) :
    ∑ v, w v * (num v : ℤ) < 0 := by
  have h1 : ∀ v : Fin n, ((n : ℤ) - v.val) =
      ∑ t ∈ Finset.range n, if v.val ≤ t then (1 : ℤ) else 0 := by
    intro v
    have hv := v.isLt
    rw [Finset.sum_boole]
    have : (Finset.range n).filter (fun t => v.val ≤ t) = Finset.Ico v.val n := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]; omega
  have h2 : ∑ v, w v * ((n : ℤ) - v.val) = ∑ t ∈ Finset.range n, ∑ v with v.val ≤ t, w v := by
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have h3 : ∑ v, w v * (num v : ℤ) = - ∑ v, w v * ((n : ℤ) - v.val) := by
    have h4 : ∑ v, w v * (num v : ℤ) + ∑ v, w v * ((n : ℤ) - v.val) = 0 := by
      rw [← Finset.sum_add_distrib]
      have : ∀ v : Fin n, w v * (num v : ℤ) + w v * ((n : ℤ) - v.val) = w v * (n + 1) := by
        intro v; simp only [num]; push_cast; ring
      simp_rw [this]
      rw [← Finset.sum_mul, tot, zero_mul]
    omega
  have h5 : 0 < ∑ t ∈ Finset.range n, ∑ v with v.val ≤ t, w v := by
    have hne : (Finset.univ.filter (fun v => w v ≠ 0)).Nonempty := by
      obtain ⟨v, hv⟩ := Function.ne_iff.1 hw
      exact ⟨v, by simpa using hv⟩
    set v₀ := (Finset.univ.filter (fun v => w v ≠ 0)).min' hne with hv₀
    have h6 : w v₀ ≠ 0 := by
      have := Finset.min'_mem _ hne
      exact (Finset.mem_filter.1 this).2
    have h7 : ∑ v with v.val ≤ v₀.val, w v = w v₀ := by
      apply Finset.sum_eq_single_of_mem
      · simp
      · intro v hv hvne
        by_contra h8
        have := Finset.min'_le (Finset.univ.filter (fun v => w v ≠ 0)) v (by simpa using h8)
        have h9 : v ≤ v₀ := (Finset.mem_filter.1 hv).2
        exact hvne (le_antisymm h9 this)
    refine Finset.sum_pos' (fun t _ => seg t) ⟨v₀.val, by simp, ?_⟩
    have := seg v₀.val
    rw [h7] at this ⊢
    exact lt_of_le_of_ne this h6.symm
  rw [h3, h2]; omega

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

end counts

section potential
variable {V : Type*} [Fintype V] {n : ℕ} {P : Profile (Fin n)} {G : SimpleGraph V}
  {σ : V ≃ Fin n}

omit [Fintype V] in
open Classical in
/-- The numbers of the new neighbours of `x`, minus those of the old ones, have a negative sum. -/
theorem new_minus_old_neg (hS : SinglePeaked P) (hM : MPlus P) {x y : Fin n} (hxy : x < y)
    (h : Blocks P G σ x y) :
    ∑ v, ((if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) -
      (if v ∈ nbhd G σ x then 1 else 0)) * (num v : ℤ) < 0 := by
  obtain ⟨hne, bx, bY⟩ := h
  obtain ⟨cx, tx⟩ := bx.count
  obtain ⟨cy, ty⟩ := bY.count
  set w : Fin n → ℤ := fun v => (if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) -
      (if v ∈ nbhd G σ x then 1 else 0) with hw
  have irr : ∀ a, a ∉ nbhd G σ a := fun a => by simp [nbhd]
  have hsymm : y ∈ nbhd G σ x ↔ x ∈ nbhd G σ y := by simp [nbhd, G.adj_comm]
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
  simp only [neg] at cy ty
  rw [Finset.sum_neg_distrib] at ty
  simp only [Finset.sum_neg_distrib] at cy
  have tot : ∑ v, w v = 0 := le_antisymm (by omega) tx
  set S : Finset (Fin n) := Finset.univ.filter (fun v => v ≠ x ∧ v ≠ y) with hSdef
  have memS : ∀ v, v ∈ S ↔ v ≠ x ∧ v ≠ y := fun v => by simp [hSdef]
  have toS : ∀ (p : Fin n → Prop) [DecidablePred p],
      ∑ v ∈ S with p v, w v = ∑ v with p v, w v := by
    intro p _
    apply Finset.sum_subset
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.2
    · intro v hv hv'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, memS] at hv hv'
      by_cases h1 : v = x
      · rw [h1]; exact wx
      by_cases h2 : v = y
      · rw [h2]; exact wy
      · exact absurd ⟨⟨h1, h2⟩, hv⟩ hv'
  have totS : ∑ v ∈ S, w v = 0 := by
    have := toS (fun _ => True)
    simpa [tot] using this
  have seg := initial_segment_nonneg S (P.rank x) (P.rank y) w (P.inj x) (P.inj y)
    (fun p hp q hq r hr h1 h2 => by
      rw [memS] at hp hq hr
      exact hS x p q r h1 h2 hp.1.symm hq.1.symm hr.1.symm)
    (fun p hp q hq r hr h1 h2 => by
      rw [memS] at hp hq hr
      exact hS y p q r h1 h2 hp.2.symm hq.2.symm hr.2.symm)
    (fun r hr p hp h1 h2 => by
      rw [memS] at hp hr
      exact hM x y r p hxy h1 hr.1.symm hp.1.symm hr.2.symm hp.2.symm h2)
    totS
    (fun b _ => by
      rw [toS]
      have h1 : ∑ v with P.rank x v < P.rank x b, w v +
          ∑ v with P.rank x b ≤ P.rank x v, w v = 0 := by
        rw [← tot, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun v => P.rank x v < P.rank x b)]
        simp only [not_lt]
      have h2 : 0 ≤ ∑ v with P.rank x v < P.rank x b, w v := cx (P.rank x b)
      linarith)
    (fun c _ => by
      rw [toS]
      have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v => P.rank y v < P.rank y c) w
      simp only [not_lt] at h1
      have h2 := cy (P.rank y c)
      omega)
  apply sum_mul_num_neg w tot
  · intro t
    rw [← toS (fun v => v.val ≤ t)]
    rcases (S.filter (fun v => v.val ≤ t)).eq_empty_or_nonempty with e | hne'
    · rw [e]; simp
    · have hc := Finset.max'_mem _ hne'
      set c := (S.filter (fun v => v.val ≤ t)).max' hne' with hcdef
      have hc' := Finset.mem_filter.1 hc
      have : S.filter (fun v => v.val ≤ t) = S.filter (fun v => v ≤ c) := by
        ext v
        constructor
        · intro hv
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1, Finset.le_max' _ v hv⟩
        · intro hv
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
          exact Finset.mem_filter.2 ⟨h1, le_trans (Fin.le_def.1 h2) hc'.2⟩
      rw [this]
      exact seg c hc'.1
  · intro h0
    apply bx.1
    ext v
    have h1 : w v = 0 := by rw [h0]; rfl
    simp only [hw] at h1
    by_cases h2 : v ∈ nbhd G (trade σ x y) x <;> by_cases h3 : v ∈ nbhd G σ x <;>
      simp [h2, h3] at h1 ⊢

/-! ### The potential as a sum over ordered pairs -/

theorem sum_adj_eq_two_mul [DecidableRel G.Adj] (F : Sym2 V → ℤ) :
    ∑ u, ∑ v, (if G.Adj u v then F s(u, v) else 0) = 2 * ∑ e ∈ G.edgeFinset, F e := by
  classical
  have h1 : ∑ d : G.Dart, F d.edge = 2 * ∑ e ∈ G.edgeFinset, F e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
      (g := SimpleGraph.Dart.edge) (fun d _ => by
        rw [SimpleGraph.mem_edgeFinset]; exact d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F e)
      (fun d hd => by rw [(Finset.mem_filter.1 hd).2]), Finset.sum_const,
      G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.1 he)]
    simp
  rw [← h1, ← Fintype.sum_prod_type', ← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun d _ => d.toProd)
    (fun p hp => ⟨p, (Finset.mem_filter.1 hp).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro d _; simp
  · intro p _; simp
  · intro d _; rfl
  · intro p _; rfl
  · intro d _; rfl

theorem two_mul_potential [DecidableRel G.Adj] (σ : V ≃ Fin n) :
    2 * (potential G σ : ℤ) =
      ∑ u, ∑ v, (if G.Adj u v then (num (σ u) : ℤ) * (num (σ v) : ℤ) else 0) := by
  have h := sum_adj_eq_two_mul (G := G) (fun e =>
    ((Sym2.lift ⟨fun u v => num (σ u) * num (σ v), fun u v => Nat.mul_comm _ _⟩ e : ℕ) : ℤ))
  rw [potential]; push_cast
  rw [← h]
  simp

/-- The change of the potential in a trade. -/
theorem potential_trade [DecidableRel G.Adj] {x y : Fin n} (hne : x ≠ y) :
    2 * (potential G (trade σ x y) : ℤ) - 2 * (potential G σ : ℤ) =
      2 * ((num y : ℤ) - num x) *
        ((∑ b, if G.Adj (σ.symm x) (σ.symm b) then (num b : ℤ) else 0) -
          (∑ b, if G.Adj (σ.symm y) (σ.symm b) then (num b : ℤ) else 0) -
          ((num y : ℤ) - num x) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0)) := by
  set H : Fin n → Fin n → ℤ := fun a b => if G.Adj (σ.symm a) (σ.symm b) then 1 else 0 with hH
  set L : Fin n → ℤ := fun a => (num a : ℤ) with hL
  set δ : ℤ := L y - L x with hδ
  set e : Fin n → ℤ := fun a => (if a = x then 1 else 0) - (if a = y then 1 else 0) with he
  have Hsymm : ∀ a b, H a b = H b a := fun a b => by simp only [hH, G.adj_comm]
  have Hirr : ∀ a, H a a = 0 := fun a => by simp [hH]
  have hsw : ∀ a, L (Equiv.swap x y a) = L a + δ * e a := by
    intro a
    by_cases h1 : a = x
    · subst h1; simp [he, hne, hδ]
    by_cases h2 : a = y
    · subst h2; simp [he, hne.symm, hδ]
    · simp [he, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  have esum : ∀ F : Fin n → ℤ, ∑ a, e a * F a = F x - F y := by
    intro F
    simp [he, sub_mul, Finset.sum_sub_distrib]
  have p0 : 2 * (potential G σ : ℤ) = ∑ a, ∑ b, H a b * (L a * L b) := by
    rw [two_mul_potential, ← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [hH, hL]
  have p1 : 2 * (potential G (trade σ x y) : ℤ) =
      ∑ a, ∑ b, H a b * ((L a + δ * e a) * (L b + δ * e b)) := by
    rw [two_mul_potential, ← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hsw a, ← hsw b]
    simp [hH, hL, trade]
  have expand : ∀ a b, H a b * ((L a + δ * e a) * (L b + δ * e b)) =
      H a b * (L a * L b) + δ * (e a * (H a b * L b)) + δ * (e b * (H b a * L a)) +
        δ ^ 2 * (e a * (e b * H a b)) := by
    intro a b; rw [Hsymm b a]; ring
  have s1 : ∑ a, ∑ b, e a * (H a b * L b) = (∑ b, H x b * L b) - ∑ b, H y b * L b := by
    simp_rw [← Finset.mul_sum]
    exact esum fun a => ∑ b, H a b * L b
  have s2 : ∑ a, ∑ b, e b * (H b a * L a) = (∑ b, H x b * L b) - ∑ b, H y b * L b := by
    rw [Finset.sum_comm]; exact s1
  have s3 : ∑ a, ∑ b, e a * (e b * H a b) = -2 * H x y := by
    simp_rw [← Finset.mul_sum]
    rw [esum fun a => ∑ b, e b * H a b, esum fun b => H x b, esum fun b => H y b, Hirr, Hirr,
      Hsymm y x]; ring
  rw [p1, p0]
  simp_rw [expand, Finset.sum_add_distrib, ← Finset.mul_sum] at *
  have r : ∀ a, (∑ b, if G.Adj (σ.symm a) (σ.symm b) then (num b : ℤ) else 0) =
      ∑ b, H a b * L b := by
    intro a
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [hH, hL]
  rw [r, r, s1, s2, s3]
  change _ = 2 * δ * (_ - _ - δ * H x y)
  ring

/-- If the profile is single-peaked on the natural order and has (M+), then on every finite graph
every improving trade raises the sum of `u * v` over the edges. -/
theorem swap_raises_potential [DecidableRel G.Adj] (hS : SinglePeaked P) (hM : MPlus P)
    {x y : Fin n} (h : Blocks P G σ x y) : potential G σ < potential G (trade σ x y) := by
  classical
  wlog hxy : x < y generalizing x y with W
  · rw [trade_comm]
    exact W h.symm (lt_of_le_of_ne (not_lt.1 hxy) h.1.symm)
  have hneg := new_minus_old_neg hS hM hxy h
  have hc := potential_trade (G := G) (σ := σ) hxy.ne
  have hne := hxy.ne
  have old : ∑ v, (if v ∈ nbhd G σ x then (1 : ℤ) else 0) * (num v : ℤ) =
      ∑ b, if G.Adj (σ.symm x) (σ.symm b) then (num b : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : G.Adj (σ.symm x) (σ.symm v) <;> simp [nbhd, h1]
  have new : ∑ v, (if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) * (num v : ℤ) =
      (∑ b, if G.Adj (σ.symm y) (σ.symm b) then (num b : ℤ) else 0) +
        ((num y : ℤ) - num x) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0) := by
    have h1 : ∀ v, (if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) * (num v : ℤ) =
        (if G.Adj (σ.symm y) (σ.symm v) then (num v : ℤ) else 0) +
          ((if v = y then (num y : ℤ) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0) else 0) -
          (if v = x then (num x : ℤ) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0) else 0)) := by
      intro v
      rw [nbhd_trade_left x y hne]
      simp only [Set.mem_ofPred_eq, nbhd]
      by_cases h1 : v = x
      · subst h1; simp only [G.adj_comm (σ.symm y)]; simp [hne]
      by_cases h2 : v = y
      · subst h2; simp [h1]
      · simp [h1, h2]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    by_cases h2 : G.Adj (σ.symm x) (σ.symm y) <;> simp [h2]
  simp_rw [sub_mul] at hneg
  rw [Finset.sum_sub_distrib, old, new] at hneg
  have hδ : (0 : ℤ) < (num y : ℤ) - num x := by
    have : x.val < y.val := hxy
    simp only [num]; push_cast; omega
  have : (0 : ℤ) < 2 * (potential G (trade σ x y) : ℤ) - 2 * (potential G σ : ℤ) := by
    rw [hc]
    apply mul_pos (by omega)
    linarith
  omega

/-- The potential is at most `|E| n^2`. -/
theorem potential_le [DecidableRel G.Adj] (σ : V ≃ Fin n) :
    potential G σ ≤ G.edgeFinset.card * n ^ 2 := by
  rw [potential]
  apply Finset.sum_le_card_nsmul
  intro e _
  induction e with
  | _ u v =>
    simp only [Sym2.lift_mk, num, sq]
    exact Nat.mul_le_mul (σ u).isLt (σ v).isLt

/-- A sequence of improving trades has at most `|E| n^2` steps. -/
theorem improving_trades_bound [DecidableRel G.Adj] (hS : SinglePeaked P) (hM : MPlus P)
    (s : ℕ → (V ≃ Fin n)) (k : ℕ) (h : ∀ i < k, Improving P G (s i) (s (i + 1))) :
    k ≤ G.edgeFinset.card * n ^ 2 := by
  have h1 : ∀ i ≤ k, i ≤ potential G (s i) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      obtain ⟨x, y, hb, e⟩ := h i (by omega)
      have := swap_raises_potential hS hM hb
      rw [← e] at this
      have := ih (by omega)
      omega
  exact (h1 k le_rfl).trans (potential_le _)

/-- There is no infinite sequence of improving trades. -/
theorem improving_trades_end (hS : SinglePeaked P) (hM : MPlus P) :
    ¬ ∃ s : ℕ → (V ≃ Fin n), ∀ i, Improving P G (s i) (s (i + 1)) := by
  classical
  rintro ⟨s, hs⟩
  have := improving_trades_bound hS hM s (G.edgeFinset.card * n ^ 2 + 1) (fun i _ => hs i)
  omega

/-- A stable arrangement exists on every finite graph with `n` vertices. -/
theorem exists_stable_of_singlePeaked (hS : SinglePeaked P) (hM : MPlus P) (σ₀ : V ≃ Fin n) :
    ∃ σ : V ≃ Fin n, Stable P G σ := by
  classical
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image (Finset.univ : Finset (V ≃ Fin n))
    (potential G) ⟨σ₀, Finset.mem_univ _⟩
  exact ⟨σ, fun x y hb => absurd (swap_raises_potential hS hM hb)
    (not_lt.2 (hσ _ (Finset.mem_univ _)))⟩

/-! ### The case (M-) -/

/-- Monotone crossing (M-): for `x < y` and `r < p`, all different, if `y` prefers `p` to `r`
then `x` prefers `p` to `r`. -/
def MMinus {A : Type*} [LinearOrder A] (P : Profile A) : Prop :=
  ∀ x y r p : A, x < y → r < p → x ≠ r → x ≠ p → y ≠ r → y ≠ p →
    Prefers P y p r → Prefers P x p r

omit [Fintype V] in
open Classical in
/-- Under (M-) the numbers of the new neighbours of `x`, minus those of the old ones, have a
positive sum. -/
theorem new_minus_old_pos (hS : SinglePeaked P) (hM : MMinus P) {x y : Fin n} (hxy : x < y)
    (h : Blocks P G σ x y) :
    0 < ∑ v, ((if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) -
      (if v ∈ nbhd G σ x then 1 else 0)) * (num v : ℤ) := by
  obtain ⟨hne, bx, bY⟩ := h
  obtain ⟨cx, tx⟩ := bx.count
  obtain ⟨cy, ty⟩ := bY.count
  set w : Fin n → ℤ := fun v => (if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) -
      (if v ∈ nbhd G σ x then 1 else 0) with hw
  have irr : ∀ a, a ∉ nbhd G σ a := fun a => by simp [nbhd]
  have hsymm : y ∈ nbhd G σ x ↔ x ∈ nbhd G σ y := by simp [nbhd, G.adj_comm]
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
  simp only [neg] at cy ty
  rw [Finset.sum_neg_distrib] at ty
  simp only [Finset.sum_neg_distrib] at cy
  have tot : ∑ v, w v = 0 := le_antisymm (by omega) tx
  set S : Finset (Fin n) := Finset.univ.filter (fun v => v ≠ x ∧ v ≠ y) with hSdef
  have memS : ∀ v, v ∈ S ↔ v ≠ x ∧ v ≠ y := fun v => by simp [hSdef]
  have toS : ∀ (p : Fin n → Prop) [DecidablePred p],
      ∑ v ∈ S with p v, w v = ∑ v with p v, w v := by
    intro p _
    apply Finset.sum_subset
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.2
    · intro v hv hv'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, memS] at hv hv'
      by_cases h1 : v = x
      · rw [h1]; exact wx
      by_cases h2 : v = y
      · rw [h2]; exact wy
      · exact absurd ⟨⟨h1, h2⟩, hv⟩ hv'
  have totS : ∑ v ∈ S, w v = 0 := by
    have := toS (fun _ => True)
    simpa [tot] using this
  -- the lemma with the two agents exchanged and the weight negated
  have seg := initial_segment_nonneg S (P.rank y) (P.rank x) (fun v => - w v) (P.inj y) (P.inj x)
    (fun p hp q hq r hr h1 h2 => by
      rw [memS] at hp hq hr
      exact hS y p q r h1 h2 hp.2.symm hq.2.symm hr.2.symm)
    (fun p hp q hq r hr h1 h2 => by
      rw [memS] at hp hq hr
      exact hS x p q r h1 h2 hp.1.symm hq.1.symm hr.1.symm)
    (fun r hr p hp h1 h2 => by
      rw [memS] at hp hr
      exact hM x y r p hxy h1 hr.1.symm hp.1.symm hr.2.symm hp.2.symm h2)
    (by simp only [Finset.sum_neg_distrib, totS, neg_zero])
    (fun b _ => by
      simp only [Finset.sum_neg_distrib]
      rw [toS]
      have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v => P.rank y v < P.rank y b) w
      simp only [not_lt] at h1
      have h2 := cy (P.rank y b)
      omega)
    (fun c _ => by
      simp only [Finset.sum_neg_distrib]
      rw [toS]
      have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v => P.rank x v < P.rank x c) w
      simp only [not_lt] at h1
      have h2 : 0 ≤ ∑ v with P.rank x v < P.rank x c, w v := cx (P.rank x c)
      omega)
  have key : ∑ v, (- w v) * (num v : ℤ) < 0 := by
    apply sum_mul_num_neg (fun v => - w v)
    · simp only [Finset.sum_neg_distrib, tot, neg_zero]
    · intro t
      simp only [Finset.sum_neg_distrib]
      rw [← toS (fun v => v.val ≤ t)]
      rcases (S.filter (fun v => v.val ≤ t)).eq_empty_or_nonempty with e | hne'
      · rw [e]; simp
      · have hc := Finset.max'_mem _ hne'
        set c := (S.filter (fun v => v.val ≤ t)).max' hne' with hcdef
        have hc' := Finset.mem_filter.1 hc
        have : S.filter (fun v => v.val ≤ t) = S.filter (fun v => v ≤ c) := by
          ext v
          constructor
          · intro hv
            exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1, Finset.le_max' _ v hv⟩
          · intro hv
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
            exact Finset.mem_filter.2 ⟨h1, le_trans (Fin.le_def.1 h2) hc'.2⟩
        rw [this]
        have h3 := seg c hc'.1
        simp only [Finset.sum_neg_distrib] at h3
        exact h3
    · intro h0
      apply bx.1
      ext v
      have h1 : w v = 0 := by
        have h2 := congrFun h0 v
        simpa using h2
      simp only [hw] at h1
      by_cases h2 : v ∈ nbhd G (trade σ x y) x <;> by_cases h3 : v ∈ nbhd G σ x <;>
        simp [h2, h3] at h1 ⊢
  simp only [neg_mul, Finset.sum_neg_distrib] at key
  have key' : 0 < ∑ v, w v * (num v : ℤ) := by omega
  exact key'

/-- If the profile is single-peaked on the natural order and has (M-), then on every finite graph
every improving trade lowers the sum of `u * v` over the edges. -/
theorem swap_lowers_potential [DecidableRel G.Adj] (hS : SinglePeaked P) (hM : MMinus P)
    {x y : Fin n} (h : Blocks P G σ x y) : potential G (trade σ x y) < potential G σ := by
  classical
  wlog hxy : x < y generalizing x y with W
  · rw [trade_comm]
    exact W h.symm (lt_of_le_of_ne (not_lt.1 hxy) h.1.symm)
  have hpos := new_minus_old_pos hS hM hxy h
  have hc := potential_trade (G := G) (σ := σ) hxy.ne
  have hne := hxy.ne
  have old : ∑ v, (if v ∈ nbhd G σ x then (1 : ℤ) else 0) * (num v : ℤ) =
      ∑ b, if G.Adj (σ.symm x) (σ.symm b) then (num b : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : G.Adj (σ.symm x) (σ.symm v) <;> simp [nbhd, h1]
  have new : ∑ v, (if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) * (num v : ℤ) =
      (∑ b, if G.Adj (σ.symm y) (σ.symm b) then (num b : ℤ) else 0) +
        ((num y : ℤ) - num x) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0) := by
    have h1 : ∀ v, (if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) * (num v : ℤ) =
        (if G.Adj (σ.symm y) (σ.symm v) then (num v : ℤ) else 0) +
          ((if v = y then (num y : ℤ) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0) else 0) -
          (if v = x then (num x : ℤ) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0) else 0)) := by
      intro v
      rw [nbhd_trade_left x y hne]
      simp only [Set.mem_ofPred_eq, nbhd]
      by_cases h1 : v = x
      · subst h1; simp only [G.adj_comm (σ.symm y)]; simp [hne]
      by_cases h2 : v = y
      · subst h2; simp [h1]
      · simp [h1, h2]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    by_cases h2 : G.Adj (σ.symm x) (σ.symm y) <;> simp [h2]
  simp_rw [sub_mul] at hpos
  rw [Finset.sum_sub_distrib, old, new] at hpos
  have hδ : (0 : ℤ) < (num y : ℤ) - num x := by
    have : x.val < y.val := hxy
    simp only [num]; push_cast; omega
  have : 2 * (potential G (trade σ x y) : ℤ) - 2 * (potential G σ : ℤ) < 0 := by
    rw [hc]
    apply mul_neg_of_pos_of_neg (by omega)
    linarith
  omega

/-- Under (M-) a sequence of improving trades has at most `|E| n^2` steps. -/
theorem improving_trades_bound_mminus [DecidableRel G.Adj] (hS : SinglePeaked P) (hM : MMinus P)
    (s : ℕ → (V ≃ Fin n)) (k : ℕ) (h : ∀ i < k, Improving P G (s i) (s (i + 1))) :
    k ≤ G.edgeFinset.card * n ^ 2 := by
  have h1 : ∀ i ≤ k, i + potential G (s i) ≤ potential G (s 0) := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      obtain ⟨x, y, hb, e⟩ := h i (by omega)
      have := swap_lowers_potential hS hM hb
      rw [← e] at this
      have := ih (by omega)
      omega
  have h2 := h1 k le_rfl
  have h3 := potential_le (G := G) (s 0)
  omega

/-- Under (M-) there is no infinite sequence of improving trades. -/
theorem improving_trades_end_mminus (hS : SinglePeaked P) (hM : MMinus P) :
    ¬ ∃ s : ℕ → (V ≃ Fin n), ∀ i, Improving P G (s i) (s (i + 1)) := by
  classical
  rintro ⟨s, hs⟩
  have := improving_trades_bound_mminus hS hM s (G.edgeFinset.card * n ^ 2 + 1) (fun i _ => hs i)
  omega

/-- Under (M-) a stable arrangement exists on every finite graph with `n` vertices. -/
theorem exists_stable_of_singlePeaked_mminus (hS : SinglePeaked P) (hM : MMinus P)
    (σ₀ : V ≃ Fin n) : ∃ σ : V ≃ Fin n, Stable P G σ := by
  classical
  obtain ⟨σ, -, hσ⟩ := Finset.exists_min_image (Finset.univ : Finset (V ≃ Fin n))
    (potential G) ⟨σ₀, Finset.mem_univ _⟩
  exact ⟨σ, fun x y hb => absurd (swap_lowers_potential hS hM hb)
    (not_lt.2 (hσ _ (Finset.mem_univ _)))⟩

/-! ### At most five agents -/

open Classical in
/-- The change of the potential in a trade, by the numbers of the neighbours that `x` wins and
loses. -/
theorem potential_change [DecidableRel G.Adj] {x y : Fin n} (hne : x ≠ y) :
    (potential G (trade σ x y) : ℤ) - (potential G σ : ℤ) =
      - (((num y : ℤ) - num x) *
        ∑ v, ((if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) -
          (if v ∈ nbhd G σ x then 1 else 0)) * (num v : ℤ)) := by
  have hc := potential_trade (G := G) (σ := σ) hne
  have old : ∑ v, (if v ∈ nbhd G σ x then (1 : ℤ) else 0) * (num v : ℤ) =
      ∑ b, if G.Adj (σ.symm x) (σ.symm b) then (num b : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : G.Adj (σ.symm x) (σ.symm v) <;> simp [nbhd, h1]
  have new : ∑ v, (if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) * (num v : ℤ) =
      (∑ b, if G.Adj (σ.symm y) (σ.symm b) then (num b : ℤ) else 0) +
        ((num y : ℤ) - num x) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0) := by
    have h1 : ∀ v, (if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) * (num v : ℤ) =
        (if G.Adj (σ.symm y) (σ.symm v) then (num v : ℤ) else 0) +
          ((if v = y then (num y : ℤ) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0) else 0) -
          (if v = x then (num x : ℤ) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0) else 0)) := by
      intro v
      rw [nbhd_trade_left x y hne]
      simp only [Set.mem_ofPred_eq, nbhd]
      by_cases h1 : v = x
      · subst h1; simp only [G.adj_comm (σ.symm y)]; simp [hne]
      by_cases h2 : v = y
      · subst h2; simp [h1]
      · simp [h1, h2]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    by_cases h2 : G.Adj (σ.symm x) (σ.symm y) <;> simp [h2]
  have key : ∑ v, ((if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) -
      (if v ∈ nbhd G σ x then 1 else 0)) * (num v : ℤ) =
      (∑ b, if G.Adj (σ.symm y) (σ.symm b) then (num b : ℤ) else 0) +
        ((num y : ℤ) - num x) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0) -
        ∑ b, if G.Adj (σ.symm x) (σ.symm b) then (num b : ℤ) else 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, old, new]
    ring
  rw [key]
  have h2 : 2 * ((potential G (trade σ x y) : ℤ) - (potential G σ : ℤ)) =
      2 * - (((num y : ℤ) - num x) *
        ((∑ b, if G.Adj (σ.symm y) (σ.symm b) then (num b : ℤ) else 0) +
          ((num y : ℤ) - num x) * (if G.Adj (σ.symm x) (σ.symm y) then 1 else 0) -
          ∑ b, if G.Adj (σ.symm x) (σ.symm b) then (num b : ℤ) else 0)) := by
    linear_combination hc
  exact mul_left_cancel₀ (by norm_num) h2

omit [Fintype V] in
open Classical in
/-- With at most five agents two agents that block exchange one neighbour each: `x` loses `p` and
wins `q`, and prefers `q` to `p`, and `y` prefers `p` to `q`. No assumption on the profile. -/
theorem new_minus_old_single (hn : n ≤ 5) {x y : Fin n} (h : Blocks P G σ x y) :
    ∃ p q : Fin n, Prefers P x q p ∧ Prefers P y p q ∧ x ≠ p ∧ x ≠ q ∧ y ≠ p ∧ y ≠ q ∧
      ∑ v, ((if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) -
        (if v ∈ nbhd G σ x then 1 else 0)) * (num v : ℤ) = (num q : ℤ) - num p := by
  obtain ⟨hne, bx, bY⟩ := h
  obtain ⟨cx, tx⟩ := bx.count
  obtain ⟨cy, ty⟩ := bY.count
  set w : Fin n → ℤ := fun v => (if v ∈ nbhd G (trade σ x y) x then (1 : ℤ) else 0) -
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
  simp only [neg] at cy ty
  rw [Finset.sum_neg_distrib] at ty
  simp only [Finset.sum_neg_distrib] at cy
  have tot : ∑ v, w v = 0 := le_antisymm (by omega) tx
  have bound : ∀ v, w v = -1 ∨ w v = 0 ∨ w v = 1 := by
    intro v
    simp only [hw]
    by_cases h2 : v ∈ nbhd G (trade σ x y) x <;> by_cases h3 : v ∈ nbhd G σ x <;> simp [h2, h3]
  have hw0 : ∃ v, w v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply bx.1
    ext v
    have h1 := hcon v
    simp only [hw] at h1
    by_cases h2 : v ∈ nbhd G (trade σ x y) x <;> by_cases h3 : v ∈ nbhd G σ x <;>
      simp [h2, h3] at h1 ⊢
  -- a lost and a won neighbour
  obtain ⟨p, hp⟩ : ∃ p, w p = -1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨v₀, hv₀⟩ := hw0
    have h1 : 0 < ∑ v, w v := by
      refine Finset.sum_pos' (fun v _ => ?_) ⟨v₀, Finset.mem_univ _, ?_⟩
      · have := bound v; have := hcon v; omega
      · have := bound v₀; have := hcon v₀; omega
    omega
  obtain ⟨q, hq⟩ : ∃ q, w q = 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ v, w v < ∑ v : Fin n, (0 : ℤ) := by
      refine Finset.sum_lt_sum (fun v _ => ?_) ⟨p, Finset.mem_univ _, ?_⟩
      · have := bound v; have := hcon v; omega
      · omega
    rw [Finset.sum_const_zero] at h1
    omega
  have hxp : x ≠ p := by rintro rfl; omega
  have hxq : x ≠ q := by rintro rfl; omega
  have hyp : y ≠ p := by rintro rfl; omega
  have hyq : y ≠ q := by rintro rfl; omega
  have hpq : p ≠ q := by rintro rfl; omega
  -- no other neighbour is exchanged
  have rest : ∀ v, v ≠ p → v ≠ q → w v = 0 := by
    intro v hvp hvq
    by_contra hv
    have hxv : x ≠ v := by rintro rfl; exact hv wx
    have hyv : y ≠ v := by rintro rfl; exact hv wy
    have n1 : x ∉ ({y, p, q, v} : Finset (Fin n)) := by simp [hne, hxp, hxq, hxv]
    have n2 : y ∉ ({p, q, v} : Finset (Fin n)) := by simp [hyp, hyq, hyv]
    have n3 : p ∉ ({q, v} : Finset (Fin n)) := by simp [hpq, Ne.symm hvp]
    have n4 : q ∉ ({v} : Finset (Fin n)) := by simp [Ne.symm hvq]
    have hc5 : ({x, y, p, q, v} : Finset (Fin n)).card = 5 := by
      rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2,
        Finset.card_insert_of_notMem n3, Finset.card_insert_of_notMem n4, Finset.card_singleton]
    have hle := Finset.card_le_univ ({x, y, p, q, v} : Finset (Fin n))
    rw [Fintype.card_fin] at hle
    have hU : ({x, y, p, q, v} : Finset (Fin n)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
    have tot' : ∑ u ∈ ({x, y, p, q, v} : Finset (Fin n)), w u = 0 := by rw [hU]; exact tot
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_insert n4,
      Finset.sum_singleton] at tot'
    omega
  have hwv : ∀ v, w v = (if v = q then (1 : ℤ) else 0) - (if v = p then 1 else 0) := by
    intro v
    by_cases h1 : v = q
    · rw [h1, hq]; simp [Ne.symm hpq]
    by_cases h2 : v = p
    · rw [h2, hp]; simp [hpq]
    · rw [rest v h2 h1]; simp [h1, h2]
  refine ⟨p, q, ?_, ?_, hxp, hxq, hyp, hyq, ?_⟩
  · -- `x` prefers `q` to `p`
    by_contra hcon
    have hle : P.rank x p ≤ P.rank x q := not_lt.1 hcon
    have hlt : P.rank x p < P.rank x q := lt_of_le_of_ne hle fun e => hpq (P.inj x e)
    have h1 : 0 ≤ ∑ v with P.rank x v < P.rank x p + 1, w v := cx (P.rank x p + 1)
    have h2 : ∑ v with P.rank x v < P.rank x p + 1, w v <
        ∑ v with P.rank x v < P.rank x p + 1, (0 : ℤ) := by
      refine Finset.sum_lt_sum (fun v hv => ?_) ⟨p, by simp, by omega⟩
      have hv' : P.rank x v < P.rank x p + 1 := (Finset.mem_filter.1 hv).2
      by_cases h3 : v = q
      · rw [h3] at hv'; omega
      · by_cases h4 : v = p
        · have : w v = -1 := by rw [h4]; exact hp
          omega
        · have := rest v h4 h3
          omega
    rw [Finset.sum_const_zero] at h2
    omega
  · -- `y` prefers `p` to `q`
    by_contra hcon
    have hle : P.rank y q ≤ P.rank y p := not_lt.1 hcon
    have hlt : P.rank y q < P.rank y p := lt_of_le_of_ne hle fun e => hpq (P.inj y e).symm
    have h1 := cy (P.rank y q + 1)
    have h2 : ∑ v with P.rank y v < P.rank y q + 1, (0 : ℤ) <
        ∑ v with P.rank y v < P.rank y q + 1, w v := by
      refine Finset.sum_lt_sum (fun v hv => ?_) ⟨q, by simp, by omega⟩
      have hv' : P.rank y v < P.rank y q + 1 := (Finset.mem_filter.1 hv).2
      by_cases h3 : v = p
      · rw [h3] at hv'; omega
      · by_cases h4 : v = q
        · have : w v = 1 := by rw [h4]; exact hq
          omega
        · have := rest v h3 h4
          omega
    rw [Finset.sum_const_zero] at h2
    omega
  · have esum : ∑ v, ((if v = q then (1 : ℤ) else 0) - (if v = p then 1 else 0)) * (num v : ℤ) =
        (num q : ℤ) - num p := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [← esum]
    exact Finset.sum_congr rfl fun v _ => congrArg (fun t => t * (num v : ℤ)) (hwv v)

/-- With at most five agents and (M+), on every finite graph every improving trade raises the sum
of `u * v` over the edges. The profile need not be single-peaked. -/
theorem swap_raises_potential_five [DecidableRel G.Adj] (hn : n ≤ 5) (hM : MPlus P)
    {x y : Fin n} (h : Blocks P G σ x y) : potential G σ < potential G (trade σ x y) := by
  wlog hxy : x < y generalizing x y with W
  · rw [trade_comm]
    exact W h.symm (lt_of_le_of_ne (not_lt.1 hxy) h.1.symm)
  obtain ⟨p, q, h1, h2, hxp, hxq, hyp, hyq, hsum⟩ := new_minus_old_single hn h
  have hqp : q < p := by
    by_contra hcon
    have hpq : p < q := lt_of_le_of_ne (not_lt.1 hcon) fun e => by
      rw [e] at h1; exact lt_irrefl _ h1
    exact absurd (hM x y p q hxy hpq hxp hxq hyp hyq h1) (not_lt.2 (le_of_lt h2))
  have hch := potential_change (G := G) (σ := σ) hxy.ne
  rw [hsum] at hch
  have hδ : (0 : ℤ) < (num y : ℤ) - num x := by
    have : x.val < y.val := hxy
    simp only [num]; push_cast; omega
  have hd : (num q : ℤ) - num p < 0 := by
    have : q.val < p.val := hqp
    simp only [num]; push_cast; omega
  have : (0 : ℤ) < (potential G (trade σ x y) : ℤ) - (potential G σ : ℤ) := by
    rw [hch]; exact neg_pos.2 (mul_neg_of_pos_of_neg hδ hd)
  omega

/-- With at most five agents and (M-) every improving trade lowers the sum. -/
theorem swap_lowers_potential_five [DecidableRel G.Adj] (hn : n ≤ 5) (hM : MMinus P)
    {x y : Fin n} (h : Blocks P G σ x y) : potential G (trade σ x y) < potential G σ := by
  wlog hxy : x < y generalizing x y with W
  · rw [trade_comm]
    exact W h.symm (lt_of_le_of_ne (not_lt.1 hxy) h.1.symm)
  obtain ⟨p, q, h1, h2, hxp, hxq, hyp, hyq, hsum⟩ := new_minus_old_single hn h
  have hpq : p < q := by
    by_contra hcon
    have hqp : q < p := lt_of_le_of_ne (not_lt.1 hcon) fun e => by
      rw [e] at h1; exact lt_irrefl _ h1
    exact absurd (hM x y q p hxy hqp hxq hxp hyq hyp h2) (not_lt.2 (le_of_lt h1))
  have hch := potential_change (G := G) (σ := σ) hxy.ne
  rw [hsum] at hch
  have hδ : (0 : ℤ) < (num y : ℤ) - num x := by
    have : x.val < y.val := hxy
    simp only [num]; push_cast; omega
  have hd : (0 : ℤ) < (num q : ℤ) - num p := by
    have : p.val < q.val := hpq
    simp only [num]; push_cast; omega
  have : (potential G (trade σ x y) : ℤ) - (potential G σ : ℤ) < 0 := by
    rw [hch]; exact neg_lt_zero.2 (mul_pos hδ hd)
  omega

/-- With at most five agents and (M+) or (M-), a sequence of improving trades has at most
`|E| n^2` steps. -/
theorem improving_trades_bound_five [DecidableRel G.Adj] (hn : n ≤ 5) (hM : MPlus P ∨ MMinus P)
    (s : ℕ → (V ≃ Fin n)) (k : ℕ) (h : ∀ i < k, Improving P G (s i) (s (i + 1))) :
    k ≤ G.edgeFinset.card * n ^ 2 := by
  rcases hM with hM | hM
  · have h1 : ∀ i ≤ k, i ≤ potential G (s i) := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        obtain ⟨x, y, hb, e⟩ := h i (by omega)
        have := swap_raises_potential_five hn hM hb
        rw [← e] at this
        have := ih (by omega)
        omega
    exact (h1 k le_rfl).trans (potential_le _)
  · have h1 : ∀ i ≤ k, i + potential G (s i) ≤ potential G (s 0) := by
      intro i
      induction i with
      | zero => intro _; omega
      | succ i ih =>
        intro hi
        obtain ⟨x, y, hb, e⟩ := h i (by omega)
        have := swap_lowers_potential_five hn hM hb
        rw [← e] at this
        have := ih (by omega)
        omega
    have h2 := h1 k le_rfl
    have h3 := potential_le (G := G) (s 0)
    omega

/-- With at most five agents and (M+) or (M-) there is no infinite sequence of improving
trades. -/
theorem improving_trades_end_five (hn : n ≤ 5) (hM : MPlus P ∨ MMinus P) :
    ¬ ∃ s : ℕ → (V ≃ Fin n), ∀ i, Improving P G (s i) (s (i + 1)) := by
  classical
  rintro ⟨s, hs⟩
  have := improving_trades_bound_five hn hM s (G.edgeFinset.card * n ^ 2 + 1) (fun i _ => hs i)
  omega

end potential

end Rows

#print axioms Rows.initial_segment_nonneg
#print axioms Rows.potential_trade
#print axioms Rows.swap_raises_potential
#print axioms Rows.improving_trades_bound
#print axioms Rows.improving_trades_end
#print axioms Rows.exists_stable_of_singlePeaked
#print axioms Rows.swap_lowers_potential
#print axioms Rows.improving_trades_bound_mminus
#print axioms Rows.improving_trades_end_mminus
#print axioms Rows.exists_stable_of_singlePeaked_mminus
#print axioms Rows.swap_raises_potential_five
#print axioms Rows.swap_lowers_potential_five
#print axioms Rows.improving_trades_bound_five
#print axioms Rows.improving_trades_end_five
