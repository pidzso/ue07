import Mathlib

/-!
Statements of Sections 1, 2 and 4 that hold for all rankings or for all lists: the comparison of
RS with sums of utilities, the sizes of cliques that block under RS, and pairs of mutual
favourites.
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

/-! ### Serial choice (the same text as in `Existence.lean`) -/

section choice
variable {W L : Type*} [DecidableEq W] [DecidableEq L] [Fintype L]

/-- The choosers of a finite set take the places one after the other, `cap l` places with the
label `l`, each the place with the smallest value `b u l` among the free ones. Then of two
choosers one values its own place at least as good as the place of the other. -/
theorem serial_choice [Nonempty L] (b : W → L → ℕ) (S : Finset W) :
    ∀ cap : L → ℕ, ∑ l, cap l = #S → ∃ g : W → L, (∀ l, #{u ∈ S | g u = l} = cap l) ∧
      ∀ u ∈ S, ∀ w ∈ S, b u (g u) ≤ b u (g w) ∨ b w (g w) ≤ b w (g u) := by
  induction S using Finset.induction_on with
  | empty =>
    intro cap hcap
    rw [card_empty, sum_eq_zero_iff] at hcap
    exact ⟨fun _ => Classical.arbitrary L, fun l => by simp [hcap l (mem_univ l)], by simp⟩
  | insert w S hw ih =>
    intro cap hcap
    rw [card_insert_of_notMem hw] at hcap
    have hne : (univ.filter fun l => 0 < cap l).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hcon
      have : ∑ l, cap l = 0 := sum_eq_zero fun l hl => by have := hcon hl; omega
      omega
    obtain ⟨m, hm, hmin⟩ := exists_min_image _ (b w) hne
    have hm0 := (mem_filter.1 hm).2
    have hcap' : ∑ l, (if l = m then cap l - 1 else cap l) = #S := by
      have h1 : ∑ l, cap l = ∑ l, ((if l = m then cap l - 1 else cap l) + if l = m then 1 else 0) :=
        sum_congr rfl fun l _ => by
          split_ifs with h
          · subst h; omega
          · rfl
      rw [sum_add_distrib, sum_ite_eq' univ m, ite_eq_left (mem_univ m)] at h1
      omega
    obtain ⟨g, hg1, hg2⟩ := ih _ hcap'
    have hgS : ∀ u ∈ S, Function.update g w m u = g u := fun u hu =>
      Function.update_of_ne (ne_of_mem_of_not_mem hu hw) _ _
    have hgw : Function.update g w m w = m := Function.update_self ..
    have hfree : ∀ u ∈ S, b w m ≤ b w (g u) := by
      intro u hu
      refine hmin _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have h1 : 0 < #{v ∈ S | g v = g u} := card_pos.2 ⟨u, mem_filter.2 ⟨hu, rfl⟩⟩
      rw [hg1] at h1
      split_ifs at h1 <;> omega
    refine ⟨Function.update g w m, fun l => ?_, ?_⟩
    · have h1 : {u ∈ S | Function.update g w m u = l} = {u ∈ S | g u = l} :=
        filter_congr fun u hu => by rw [hgS u hu]
      rw [filter_insert, hgw, h1]
      split_ifs with h
      · rw [card_insert_of_notMem fun h' => hw (mem_filter.1 h').1, hg1]
        subst h
        rw [ite_eq_left rfl]; omega
      · rw [hg1, ite_eq_right fun e => h e.symm]
    · intro u hu v hv
      rcases mem_insert.1 hu with rfl | hu' <;> rcases mem_insert.1 hv with rfl | hv'
      · exact Or.inl le_rfl
      · rw [hgw, hgS v hv']; exact Or.inl (hfree v hv')
      · rw [hgw, hgS u hu']; exact Or.inr (hfree u hu')
      · rw [hgS u hu', hgS v hv']; exact hg2 u hu' v hv'

end choice

/-! ### RS and the sizes of the cliques -/

section sizes
variable {A : Type*} {P : Profile A}

/-- Under RS the new set is at least as large as the old one. -/
theorem RS.card_le {x : A} {N O : Finset A} (h : RS P x N O) : #O ≤ #N := by
  rcases O.eq_empty_or_nonempty with rfl | hO
  · simp
  obtain ⟨b, hb, hmax⟩ := O.exists_max_image (P.rank x) hO
  have h1 := h b hb
  rw [filter_true_of_mem hmax] at h1
  exact h1.trans (card_filter_le _ _)

end sizes

section blocks
variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L] {P : Profile A} {c : A → L}

omit [DecidableEq A] in
theorem mem_clique {x : A} {l : L} : x ∈ clique c l ↔ c x = l := by simp [clique]

theorem mem_mates {x z : A} : z ∈ mates c x ↔ z ≠ x ∧ c z = c x := by simp [mates, clique]

/-- Only cliques of equal size block under RS. -/
theorem Blocks.card_eq_of_rs {x y : A} (h : Blocks P RS c x y) :
    #(clique c (c x)) = #(clique c (c y)) := by
  obtain ⟨-, -, -, h1, h2⟩ := h
  have h3 := h1.card_le
  have h4 := h2.card_le
  have hx : x ∈ clique c (c x) := mem_clique.2 rfl
  have hy : y ∈ clique c (c y) := mem_clique.2 rfl
  have h5 : #(mates c x) = #(clique c (c x)) - 1 := card_erase_of_mem hx
  have h6 : #(mates c y) = #(clique c (c y)) - 1 := card_erase_of_mem hy
  have h7 := card_pos.2 ⟨x, hx⟩
  have h8 := card_pos.2 ⟨y, hy⟩
  omega

/-- If no two cliques with at least two members have the same size, the partition is
RS-stable. -/
theorem stable_rs_of_sizes_ne
    (h : ∀ l l', l ≠ l' → 2 ≤ #(clique c l) → #(clique c l) ≠ #(clique c l')) :
    Stable P RS c := by
  intro x y hb
  have hx : x ∈ clique c (c x) := mem_clique.2 rfl
  have h1 := card_pos.2 hb.2.1
  have h2 : #(mates c x) = #(clique c (c x)) - 1 := card_erase_of_mem hx
  exact h _ _ hb.1 (by omega) hb.card_eq_of_rs

end blocks

/-! ### RS and sums of utilities -/

section utilities
variable {A : Type*} [DecidableEq A] {P : Profile A}

/-- If `x` prefers `N` to `O` under RS, then `N` has at least the sum of utilities of `O`, and a
larger one if `O` is not empty, for all utilities without negative values that agree with the
ranking of `x`. -/
theorem RS.sum_le (u : A → ℝ) (x : A) (hu0 : ∀ a, 0 ≤ u a)
    (hu : ∀ a b, Prefers P x a b → u b < u a) :
    ∀ (n : ℕ) (N O : Finset A), #O = n → RS P x N O →
      ∑ o ∈ O, u o ≤ ∑ a ∈ N, u a ∧ (O.Nonempty → ∑ o ∈ O, u o < ∑ a ∈ N, u a) := by
  intro n
  induction n with
  | zero =>
    intro N O hO _
    rw [card_eq_zero] at hO
    subst hO
    refine ⟨?_, fun h => absurd h (by simp)⟩
    rw [sum_empty]
    exact sum_nonneg fun a _ => hu0 a
  | succ n ih =>
    intro N O hO h
    have hne : O.Nonempty := card_pos.1 (by omega)
    -- the worst member `b` of `O`, and the worst member `a` of `N` that is better than `b`
    obtain ⟨b, hb, hmax⟩ := O.exists_max_image (P.rank x) hne
    have h1 := h b hb
    rw [filter_true_of_mem hmax] at h1
    have hne' : ({a ∈ N | Prefers P x a b}).Nonempty := card_pos.1 (by omega)
    obtain ⟨a, ha, hamax⟩ := exists_max_image _ (P.rank x) hne'
    obtain ⟨haN, hab⟩ := mem_filter.1 ha
    have key : RS P x (N.erase a) (O.erase b) := by
      intro b' hb'
      obtain ⟨hbb, hb'O⟩ := mem_erase.1 hb'
      have h2 := h b' hb'O
      have h3 : #{o ∈ O.erase b | P.rank x o ≤ P.rank x b'} ≤ #(O.erase b) := card_filter_le _ _
      rw [card_erase_of_mem hb] at h3
      by_cases hc : Prefers P x a b'
      · have h4 : {a' ∈ N | Prefers P x a' b} ⊆ {a' ∈ N | Prefers P x a' b'} := by
          intro a' ha'
          obtain ⟨h5, -⟩ := mem_filter.1 ha'
          exact mem_filter.2 ⟨h5, lt_of_le_of_lt (hamax a' ha') hc⟩
        have h5 : #{a' ∈ N.erase a | Prefers P x a' b'} =
            #{a' ∈ N | Prefers P x a' b'} - 1 := by
          rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨haN, hc⟩)]
        have h6 := card_le_card h4
        omega
      · have h5 : {a' ∈ N.erase a | Prefers P x a' b'} = {a' ∈ N | Prefers P x a' b'} := by
          rw [filter_erase, erase_eq_of_notMem]
          exact fun h => hc (mem_filter.1 h).2
        rw [h5]
        exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans h2
    have ih' := (ih (N.erase a) (O.erase b) (by rw [card_erase_of_mem hb]; omega) key).1
    have h7 : ∑ o ∈ O, u o < ∑ a ∈ N, u a := by
      rw [← add_sum_erase O u hb, ← add_sum_erase N u haN]
      exact add_lt_add_of_lt_of_le (hu a b hab) ih'
    exact ⟨h7.le, fun _ => h7⟩

omit [DecidableEq A] in
/-- If `x` does not prefer `N` to `O` under RS and the sets are disjoint, there are positive
utilities that agree with the ranking of `x` and give `O` the larger sum: about `M + 1` for the
agents that are at least as good as the member `b` of `O` at which RS fails, and at most
`R + 1`, with `#N * (R + 1) = M`, for the others. -/
theorem exists_utility_of_not_rs [Fintype A] {x : A} {N O : Finset A} (hd : Disjoint N O)
    (h : ¬ RS P x N O) : ∃ u : A → ℕ, (∀ a, 0 < u a) ∧ (∀ a b, Prefers P x a b → u b < u a) ∧
      ∑ a ∈ N, u a < ∑ o ∈ O, u o := by
  unfold RS at h
  push Not at h
  obtain ⟨b, hb, hlt⟩ := h
  obtain ⟨R, hR⟩ : ∃ R, ∀ a, P.rank x a ≤ R :=
    ⟨univ.sup (P.rank x), fun a => le_sup (f := P.rank x) (mem_univ a)⟩
  obtain ⟨M, hM⟩ : ∃ M, M = #N * (R + 1) := ⟨_, rfl⟩
  let u : A → ℕ := fun a =>
    (if P.rank x a ≤ P.rank x b then M + 1 else 0) + (R + 1 - P.rank x a)
  have hu : ∀ a, u a =
      (if P.rank x a ≤ P.rank x b then M + 1 else 0) + (R + 1 - P.rank x a) := fun _ => rfl
  refine ⟨u, fun a => ?_, fun a c hac => ?_, ?_⟩
  · have h1 := hR a
    rw [hu]
    split_ifs <;> omega
  · have h1 := hR a
    have h2 := hR c
    unfold Prefers at hac
    rw [hu, hu]
    split_ifs <;> omega
  · have e1 : ∑ a ∈ N, u a = #{a ∈ N | P.rank x a ≤ P.rank x b} * (M + 1) +
        ∑ a ∈ N, (R + 1 - P.rank x a) := by
      simp only [hu]
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
    have e2 : #{o ∈ O | P.rank x o ≤ P.rank x b} * (M + 1) ≤ ∑ o ∈ O, u o := by
      simp only [hu]
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
      exact Nat.le_add_right _ _
    have e3 : {a ∈ N | P.rank x a ≤ P.rank x b} = {a ∈ N | Prefers P x a b} := by
      refine filter_congr fun a ha => ?_
      have hab : a ≠ b := fun e => disjoint_left.1 hd ha (e ▸ hb)
      have h1 : P.rank x a ≠ P.rank x b := fun e => hab (P.inj x e)
      unfold Prefers
      omega
    have e4 : ∑ a ∈ N, (R + 1 - P.rank x a) ≤ M := by
      have h1 := sum_le_card_nsmul N (fun a => R + 1 - P.rank x a) (R + 1)
        fun a _ => Nat.sub_le _ _
      rw [smul_eq_mul] at h1
      rw [hM]
      exact h1
    have e5 : (#{a ∈ N | Prefers P x a b} + 1) * (M + 1) ≤
        #{o ∈ O | P.rank x o ≤ P.rank x b} * (M + 1) := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at e5
    rw [e1, e3]
    omega

/-- The remark after Definition 1.1: for disjoint sets `N` and `O`, `O` not empty, `x` prefers `N`
to `O` under RS if and only if `N` has the larger sum of utilities for all positive utilities of
single agents that agree with the ranking of `x`. -/
theorem rs_iff_utilities [Fintype A] {x : A} {N O : Finset A} (hd : Disjoint N O)
    (hO : O.Nonempty) :
    RS P x N O ↔ ∀ u : A → ℝ, (∀ a, 0 < u a) → (∀ a b, Prefers P x a b → u b < u a) →
      ∑ o ∈ O, u o < ∑ a ∈ N, u a := by
  constructor
  · intro h u hu0 hu
    exact (RS.sum_le u x (fun a => (hu0 a).le) hu _ N O rfl h).2 hO
  · intro h
    by_contra hn
    obtain ⟨u, hu0, hu, hlt⟩ := exists_utility_of_not_rs hd hn
    have h1 := h (fun a => (u a : ℝ)) (fun a => by exact_mod_cast hu0 a)
      (fun a b hab => by exact_mod_cast hu a b hab)
    have h2 : ((∑ o ∈ O, u o : ℕ) : ℝ) < ((∑ a ∈ N, u a : ℕ) : ℝ) := by
      push_cast
      exact h1
    have h3 := Nat.cast_lt.1 h2
    omega

end utilities

/-! ### Pairs of mutual favourites -/

section favourites
variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L] {P : Profile A}
  {e : A ≃ Fin (Fintype.card A)}

omit [Fintype A] [DecidableEq A] in
theorem not_both {x p q : A} (h : Prefers P x p q) (h' : Prefers P x q p) : False :=
  lt_asymm h h'

/-- The number of the pair of an agent in the order `e`, counted from 0. -/
def pairNo (e : A ≃ Fin (Fintype.card A)) (x : A) : ℕ := (e x).val / 2

/-- The members of the pairs with numbers in `I`. -/
def grp (e : A ≃ Fin (Fintype.card A)) (I : Finset ℕ) : Finset A := {x | pairNo e x ∈ I}

omit [DecidableEq A] in
theorem mem_grp {x : A} {I : Finset ℕ} : x ∈ grp e I ↔ pairNo e x ∈ I := by simp [grp]

omit [DecidableEq A] in
theorem pair_eq (e : A ≃ Fin (Fintype.card A)) {i : ℕ} (hi : 2 * i + 1 < Fintype.card A) :
    ∃ p q, p ≠ q ∧ ∀ x, pairNo e x = i ↔ x = p ∨ x = q := by
  refine ⟨e.symm ⟨2 * i, by omega⟩, e.symm ⟨2 * i + 1, hi⟩, ?_, ?_⟩
  · intro h
    have := congrArg Fin.val (e.symm.injective h)
    simp only at this
    omega
  · intro x
    rw [Equiv.eq_symm_apply, Equiv.eq_symm_apply, Fin.ext_iff, Fin.ext_iff]
    simp only [pairNo]
    omega

omit [DecidableEq A] in
theorem exists_partner {x : A} (hx : 2 * pairNo e x + 1 < Fintype.card A) :
    ∃ x', x ≠ x' ∧ pairNo e x = pairNo e x' ∧ ∀ z, pairNo e z = pairNo e x → z = x ∨ z = x' := by
  obtain ⟨p, q, hpq, h⟩ := pair_eq e hx
  rcases (h x).1 rfl with rfl | rfl
  · exact ⟨q, hpq, ((h q).2 (Or.inr rfl)).symm, fun z hz => (h z).1 hz⟩
  · exact ⟨p, hpq.symm, ((h p).2 (Or.inl rfl)).symm, fun z hz => ((h z).1 hz).symm⟩

theorem card_grp {I : Finset ℕ} (hI : ∀ i ∈ I, 2 * i + 1 < Fintype.card A) :
    #(grp e I) = 2 * #I := by
  rw [card_eq_sum_card_fiberwise (f := pairNo e) (t := I) (fun x hx => mem_grp.1 (mem_coe.1 hx))]
  have h : ∀ i ∈ I, #{x ∈ grp e I | pairNo e x = i} = 2 := by
    intro i hi
    obtain ⟨p, q, hpq, h⟩ := pair_eq e (hI i hi)
    have h1 : {x ∈ grp e I | pairNo e x = i} = {p, q} := by
      ext x
      rw [mem_filter, mem_grp, h, mem_insert, mem_singleton]
      exact ⟨fun h2 => h2.2, fun h2 => ⟨by rw [(h x).2 h2]; exact hi, h2⟩⟩
    rw [h1, card_pair hpq]
  rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]

/-- A comparison rule is best-compatible if `x` never prefers the nonempty set `N` to `O` when `O`
contains an agent that is better for `x` than all members of `N`. -/
def BestCompatible (R : Rule A) : Prop :=
  ∀ P x (N O : Finset A), N.Nonempty → (∃ b ∈ O, ∀ a ∈ N, Prefers P x b a) → ¬ R P x N O

/-- A best-only-stable partition is stable for every best-compatible rule. -/
theorem Stable.of_bestOnly {c : A → L} (hs : Stable P BestOnly c) {R : Rule A}
    (hR : BestCompatible R) : Stable P R c := by
  have key : ∀ x y, c x ≠ c y → (mates c x).Nonempty → (mates c y).Nonempty →
      R P x (mates c y) (mates c x) → BestOnly P x (mates c y) (mates c x) := by
    intro x y hxy h1 h2 h3
    obtain ⟨a, ha, hmin⟩ := (mates c y).exists_min_image (P.rank x) h2
    refine ⟨a, ha, fun b hb => ?_⟩
    by_contra hcon
    have hab : a ≠ b := by
      rintro rfl
      have h4 := (mem_filter.1 (mem_of_mem_erase ha)).2
      have h5 := (mem_filter.1 (mem_of_mem_erase hb)).2
      exact hxy (h5.symm.trans h4)
    have h4 : P.rank x b < P.rank x a :=
      lt_of_le_of_ne (not_lt.1 hcon) fun e => hab (P.inj x e).symm
    exact hR P x _ _ h2 ⟨b, hb, fun a' ha' => lt_of_lt_of_le h4 (hmin a' ha')⟩ h3
  rintro x y ⟨h0, h1, h2, h3, h4⟩
  exact hs x y ⟨h0, h1, h2, key x y h0 h1 h2 h3, key y x h0.symm h2 h1 h4⟩

omit [DecidableEq A] [DecidableEq L] in
/-- If the two members of every pair are each other's favourites among all agents, the order is
a pair order, so the profile is IMB. -/
theorem pairOrder_of_mutual
    (hm : ∀ x y z, x ≠ y → pairNo e x = pairNo e y → z ≠ x → z ≠ y → Prefers P x y z) :
    PairOrder P e := by
  intro x y z hxy h1 h2
  refine hm x y z hxy h1 ?_ ?_
  · rintro rfl
    omega
  · rintro rfl
    omega

variable [Fintype L]

/-- Proposition 2.3: if in the order `e` the two members of every pair are each other's favourites
among all agents, then for every list there is a partition that is best-only-stable and stable
for every best-compatible rule. A clique of size `s` gets `s / 2` pairs, rounded down, and the
remaining seats, at most one in each clique, are taken by serial choice. -/
theorem mutual_favourites_stable (e : A ≃ Fin (Fintype.card A))
    (hm : ∀ x y z, x ≠ y → pairNo e x = pairNo e y → z ≠ x → z ≠ y → Prefers P x y z)
    (size : L → ℕ) (hsum : ∑ l, size l = Fintype.card A) :
    ∃ c : A → L, HasSizes c size ∧ Stable P BestOnly c ∧
      ∀ R : Rule A, BestCompatible R → Stable P R c := by
  classical
  rcases isEmpty_or_nonempty L with hL | hL
  · have h0 : Fintype.card A = 0 := by rw [← hsum]; simp
    have : IsEmpty A := Fintype.card_eq_zero_iff.1 h0
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, fun _ _ => isEmptyElim⟩
  suffices hex : ∃ c : A → L, HasSizes c size ∧ Stable P BestOnly c by
    obtain ⟨c, h1, h2⟩ := hex
    exact ⟨c, h1, h2, fun R hR => h2.of_bestOnly hR⟩
  let capP : L → ℕ := fun l => size l / 2
  let capS : L → ℕ := fun l => size l % 2
  have hcap : 2 * ∑ l, capP l + ∑ l, capS l = Fintype.card A := by
    rw [← hsum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => Nat.div_add_mod (size l) 2
  have hI : ∀ i ∈ range (Fintype.card A / 2), 2 * i + 1 < Fintype.card A := by
    intro i hi
    have := mem_range.1 hi
    omega
  obtain ⟨I₀, hI₀, hcI⟩ := exists_subset_card_eq (s := range (Fintype.card A / 2))
    (n := ∑ l, capP l) (by rw [card_range]; omega)
  have hI₀' : ∀ i ∈ I₀, 2 * i + 1 < Fintype.card A := fun i hi => hI i (hI₀ hi)
  -- the cores
  obtain ⟨h, hh, -⟩ := serial_choice (fun (_ : ℕ) (_ : L) => 0) I₀ capP hcI.symm
  let T : L → Finset A := fun l => grp e {i ∈ I₀ | h i = l}
  have memT : ∀ {x l}, x ∈ T l ↔ pairNo e x ∈ I₀ ∧ h (pairNo e x) = l := by
    intro x l; simp only [T, mem_grp, mem_filter]
  have cardT : ∀ l, #(T l) = 2 * capP l := by
    intro l
    simp only [T]
    rw [card_grp fun i hi => hI₀' i (mem_filter.1 hi).1, hh]
  -- the choosers
  let S : Finset A := (grp e I₀)ᶜ
  have memS : ∀ {x}, x ∈ S ↔ pairNo e x ∉ I₀ := by
    intro x; simp only [S, mem_compl, mem_grp]
  have cardS : ∑ l, capS l = #S := by
    simp only [S]
    rw [card_compl, card_grp hI₀', hcI]
    omega
  let b : A → L → ℕ := fun x l =>
    if hT : (T l).Nonempty then (T l).inf' hT (P.rank x) else 0
  obtain ⟨g, hg1, hg2⟩ := serial_choice b S capS cardS
  let c : A → L := fun x => if pairNo e x ∈ I₀ then h (pairNo e x) else g x
  have core : ∀ {x}, pairNo e x ∈ I₀ → c x = h (pairNo e x) := fun hx => ite_eq_left hx
  have free : ∀ {x}, pairNo e x ∉ I₀ → c x = g x := fun hx => ite_eq_right hx
  have split : ∀ l, clique c l = T l ∪ {x ∈ S | g x = l} := by
    intro l
    ext x
    rw [mem_clique, mem_union, memT, mem_filter, memS]
    by_cases hx : pairNo e x ∈ I₀
    · rw [core hx]; simp [hx]
    · rw [free hx]; simp [hx]
  have disj : ∀ l, Disjoint (T l) {x ∈ S | g x = l} := by
    intro l
    refine disjoint_left.2 fun x hx hx' => ?_
    exact (memS.1 (mem_filter.1 hx').1) (memT.1 hx).1
  have hsize : HasSizes c size := by
    intro l
    rw [split, card_union_of_disjoint (disj l), cardT, hg1]
    exact Nat.div_add_mod (size l) 2
  refine ⟨c, hsize, ?_⟩
  -- a member of a core sits with its partner and does not gain
  have coreNo : ∀ x y, c x ≠ c y → pairNo e x ∈ I₀ →
      ¬ BestOnly P x (mates c y) (mates c x) := by
    rintro x y hxy hx0 ⟨a, ha, hb⟩
    obtain ⟨x', h1, h2, -⟩ := exists_partner (e := e) (x := x) (hI₀' _ hx0)
    have hx0' : pairNo e x' ∈ I₀ := by rw [← h2]; exact hx0
    have hx' : x' ∈ mates c x := by
      rw [mem_mates]
      refine ⟨h1.symm, ?_⟩
      rw [core hx0, core hx0', h2]
    have hax : a ≠ x := by
      intro e1
      rw [e1] at ha
      exact hxy (mem_mates.1 ha).2
    have hax' : a ≠ x' := by
      intro e1
      rw [e1] at ha
      exact hxy ((mem_mates.1 hx').2.symm.trans (mem_mates.1 ha).2)
    exact not_both (hb x' hx') (hm x x' a h1 h2 hax hax')
  -- the neighbours of a chooser are the core of its clique
  have only : ∀ x, pairNo e x ∉ I₀ → mates c x = T (c x) := by
    intro x hx0
    have hxS : x ∈ S := memS.2 hx0
    have hgx : g x = c x := (free hx0).symm
    have h3 : #{u ∈ S | g u = c x} ≤ 1 := by
      rw [hg1]
      show size (c x) % 2 ≤ 1
      omega
    ext z
    rw [mates, mem_erase, split, mem_union]
    constructor
    · rintro ⟨h4, h5 | h5⟩
      · exact h5
      · exact absurd (card_le_one.1 h3 z h5 x (mem_filter.2 ⟨hxS, hgx⟩)) h4
    · intro h4
      exact ⟨fun h5 => hx0 (h5 ▸ (memT.1 h4).1), Or.inl h4⟩
  have fin : ∀ u l l', (T l).Nonempty → (T l').Nonempty → BestOnly P u (T l') (T l) →
      ¬ b u l ≤ b u l' := by
    rintro u l l' hl hl' ⟨n, hn, hb⟩ hle
    simp only [b, dite_eq_left hl, dite_eq_left hl'] at hle
    obtain ⟨s, hs, es⟩ := (T l).exists_mem_eq_inf' hl (P.rank u)
    rw [es] at hle
    exact absurd (hb s hs) (not_lt.2 (hle.trans (inf'_le _ hn)))
  rintro x y ⟨h0, h4, h5, h6, h7⟩
  by_cases hx0 : pairNo e x ∈ I₀
  · exact coreNo x y h0 hx0 h6
  by_cases hy0 : pairNo e y ∈ I₀
  · exact coreNo y x h0.symm hy0 h7
  -- two choosers
  have ex := only x hx0
  have ey := only y hy0
  rw [ex] at h4
  rw [ey] at h5
  rw [ex, ey] at h6 h7
  have h3 := hg2 x (memS.2 hx0) y (memS.2 hy0)
  rw [← free hx0, ← free hy0] at h3
  rcases h3 with h3 | h3
  · exact fin x _ _ h4 h5 h6 h3
  · exact fin y _ _ h5 h4 h7 h3

end favourites

end Tables

#print axioms Tables.RS.card_le
#print axioms Tables.Blocks.card_eq_of_rs
#print axioms Tables.stable_rs_of_sizes_ne
#print axioms Tables.RS.sum_le
#print axioms Tables.exists_utility_of_not_rs
#print axioms Tables.rs_iff_utilities
#print axioms Tables.pairOrder_of_mutual
#print axioms Tables.mutual_favourites_stable
