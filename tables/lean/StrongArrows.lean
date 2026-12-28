import Mathlib

/-!
Under the rule FG an IMB profile without strong arrows between the core pairs has a stable
partition for every list of clique sizes.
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

/-! ### Serial choice -/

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

omit [DecidableEq L] in
/-- The labels with sizes at least two can be numbered such that the sizes do not decrease. -/
theorem exists_labels [Nonempty L] (size : L → ℕ) :
    ∃ lab : ℕ → L, (∀ i < #{l | 2 ≤ size l}, 2 ≤ size (lab i)) ∧
      (∀ l, 2 ≤ size l → ∃ i < #{l | 2 ≤ size l}, lab i = l) ∧
      (∀ i < #{l | 2 ≤ size l}, ∀ j < #{l | 2 ≤ size l}, lab i = lab j → i = j) ∧
      ∀ i j, i ≤ j → j < #{l | 2 ≤ size l} → size (lab i) ≤ size (lab j) := by
  set K : Finset L := {l | 2 ≤ size l} with hK
  let e : Fin #K ≃ K := K.equivFin.symm
  let f : Fin #K → ℕ := fun i => size (e i)
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  let lab : ℕ → L := fun i =>
    if h : i < #K then (e (Tuple.sort f ⟨i, h⟩)).1 else Classical.arbitrary L
  have hlab : ∀ i (h : i < #K), lab i = (e (Tuple.sort f ⟨i, h⟩)).1 := fun i h => dite_eq_left h
  refine ⟨lab, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlab i hi]
    exact (mem_filter.1 (e (Tuple.sort f ⟨i, hi⟩)).2).2
  · intro l hl
    let i := (Tuple.sort f).symm (e.symm ⟨l, mem_filter.2 ⟨mem_univ l, hl⟩⟩)
    refine ⟨i.val, i.isLt, ?_⟩
    rw [hlab _ i.isLt]
    simp [i]
  · intro i hi j hj h
    rw [hlab i hi, hlab j hj] at h
    have h1 := (Tuple.sort f).injective (e.injective (Subtype.ext h))
    exact congrArg Fin.val h1
  · intro i j hij hj
    rw [hlab i (by omega), hlab j hj]
    exact hmono (show (⟨i, by omega⟩ : Fin #K) ≤ ⟨j, hj⟩ from hij)

end choice

/-! ### The partition -/

section main
variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L] {P : Profile A} {c : A → L}

omit [DecidableEq A] in
theorem mem_clique {x : A} {l : L} : x ∈ clique c l ↔ c x = l := by simp [clique]

theorem mem_mates {x z : A} : z ∈ mates c x ↔ z ≠ x ∧ c z = c x := by simp [mates, clique]

theorem Blocks.symm {R : Rule A} {x y : A} (h : Blocks P R c x y) : Blocks P R c y x :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- The number of the pair of an agent in the order `e`, counted from 0. -/
def pairNo (e : A ≃ Fin (Fintype.card A)) (x : A) : ℕ := (e x).val / 2

/-- `x` and `x'` are partners in the order `e`. -/
def Partners (e : A ≃ Fin (Fintype.card A)) (x x' : A) : Prop := x ≠ x' ∧ pairNo e x = pairNo e x'

omit [DecidableEq A] in
/-- The pair with the number `i`. -/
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

theorem card_pairNo (e : A ≃ Fin (Fintype.card A)) {i : ℕ} (hi : 2 * i + 1 < Fintype.card A) :
    #{x | pairNo e x = i} = 2 := by
  obtain ⟨p, q, hpq, h⟩ := pair_eq e hi
  have h1 : ({x | pairNo e x = i} : Finset A) = {p, q} := by ext x; simp [h]
  rw [h1, card_pair hpq]

variable [Fintype L]

/-- Let `d` be the number of cliques of size two and `k` the number of cliques of size at least
two. In the pair order `e` the pairs with the numbers `0, ..., d - 1` form the cliques of size
two, and the next ones, up to `k - 1`, are the cores of the larger cliques. If no agent of a core
pair prefers both members of another core pair to its partner, the profile has an FG-stable
partition with the given sizes. -/
theorem no_strong_core_arrow_stable {e : A ≃ Fin (Fintype.card A)} (he : PairOrder P e)
    (size : L → ℕ) (hsum : ∑ l, size l = Fintype.card A)
    (hns : ∀ x x' y z, Partners e x x' → Partners e y z →
      #{l | size l = 2} ≤ pairNo e x → pairNo e x < #{l | 2 ≤ size l} →
      #{l | size l = 2} ≤ pairNo e y → pairNo e y < #{l | 2 ≤ size l} →
      pairNo e x ≠ pairNo e y → ¬ (Prefers P x y x' ∧ Prefers P x z x')) :
    ∃ c : A → L, HasSizes c size ∧ Stable P FG c := by
  classical
  rcases isEmpty_or_nonempty L with hL | hL
  · have h0 : Fintype.card A = 0 := by rw [← hsum]; simp
    have : IsEmpty A := Fintype.card_eq_zero_iff.1 h0
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  obtain ⟨lab, lab1, lab2, lab3, lab4⟩ := exists_labels size
  set k := #{l | 2 ≤ size l} with hk
  set d := #{l | size l = 2} with hd
  -- the seats outside the cores
  let cap : L → ℕ := fun l => if 2 ≤ size l then size l - 2 else size l
  have hcap : ∑ l, cap l + 2 * k = Fintype.card A := by
    rw [← hsum, hk, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [cap]
    split_ifs <;> omega
  have hpair : ∀ i < k, #{x | pairNo e x = i} = 2 := fun i hi => card_pairNo e (by omega)
  -- the choosers
  let S : Finset A := {x | ¬ pairNo e x < k}
  have hS : ∑ l, cap l = #S := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset A)) (fun x => pairNo e x < k)
    have h2 : #{x | pairNo e x < k} = 2 * k := by
      rw [card_eq_sum_card_fiberwise (f := pairNo e) (t := range k)
        (fun x hx => by simpa using hx)]
      have h3 : ∀ i ∈ range k, #{x ∈ ({x | pairNo e x < k} : Finset A) | pairNo e x = i} = 2 := by
        intro i hi
        rw [← hpair i (mem_range.1 hi), filter_filter]
        congr 1
        ext x
        have := mem_range.1 hi
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨by omega, h⟩
      rw [sum_congr rfl h3, sum_const, card_range, smul_eq_mul, mul_comm]
    rw [card_univ] at h1
    change _ = #{x | ¬ pairNo e x < k}
    omega
  -- the core of a clique and the value of its best member
  let T : L → Finset A := fun l => {x | pairNo e x < k ∧ lab (pairNo e x) = l}
  have memT : ∀ {x l}, x ∈ T l ↔ pairNo e x < k ∧ lab (pairNo e x) = l := by simp [T]
  let b : A → L → ℕ := fun x l => if h : (T l).Nonempty then (T l).inf' h (P.rank x) else 0
  obtain ⟨g, hg1, hg2⟩ := serial_choice b S cap hS
  let c : A → L := fun x => if pairNo e x < k then lab (pairNo e x) else g x
  have core : ∀ {x}, pairNo e x < k → c x = lab (pairNo e x) := fun h => ite_eq_left h
  have free : ∀ {x}, ¬ pairNo e x < k → c x = g x := fun h => ite_eq_right h
  have hTc : ∀ {x l}, x ∈ T l → c x = l := fun h => by
    rw [core (memT.1 h).1]; exact (memT.1 h).2
  have hTcard : ∀ l, 2 ≤ size l → #(T l) = 2 := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := lab2 l hl
    rw [← hpair i hi]
    congr 1
    ext x
    rw [memT]
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => lab3 _ h.1 _ hi h.2
    · rintro rfl; exact ⟨hi, rfl⟩
  -- the sizes
  have hsizes : HasSizes c size := by
    intro l
    have h1 := card_filter_add_card_filter_not (s := clique c l) (fun x => pairNo e x < k)
    have h2 : {x ∈ clique c l | pairNo e x < k} = T l := by
      ext x
      rw [mem_filter, mem_clique, memT]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨h4, by rw [← core h4]; exact h3⟩
      · rintro ⟨h3, h4⟩; exact ⟨by rw [core h3]; exact h4, h3⟩
    have h3 : {x ∈ clique c l | ¬ pairNo e x < k} = {x ∈ S | g x = l} := by
      ext x
      simp only [mem_filter, mem_clique, S, mem_univ, true_and]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨h4, by rw [← free h4]; exact h3⟩
      · rintro ⟨h3, h4⟩; exact ⟨by rw [free h3]; exact h4, h3⟩
    rw [h2, h3, hg1 l] at h1
    by_cases hl : 2 ≤ size l
    · rw [hTcard l hl] at h1
      simp only [cap, ite_eq_left hl] at h1
      omega
    · have h4 : T l = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨h5, h6⟩ := memT.1 hx
        exact hl (h6 ▸ lab1 _ h5)
      rw [h4, card_empty] at h1
      simp only [cap, ite_eq_right hl] at h1
      omega
  -- every core agent sits with its partner
  have partner : ∀ x, pairNo e x < k → ∃ x', Partners e x x' ∧ x' ∈ mates c x := by
    intro x hx
    obtain ⟨p, q, hpq, h⟩ := pair_eq e (i := pairNo e x) (by omega)
    have hp := (h p).2 (Or.inl rfl)
    have hq := (h q).2 (Or.inr rfl)
    have aux : ∀ z, z ≠ x → pairNo e z = pairNo e x → Partners e x z ∧ z ∈ mates c x := by
      intro z hz h'
      exact ⟨⟨hz.symm, h'.symm⟩, mem_mates.2 ⟨hz, by rw [core hx, core (h' ▸ hx), h']⟩⟩
    rcases (h x).1 rfl with h' | h'
    · exact ⟨q, aux q (fun e => hpq (h' ▸ e.symm)) hq⟩
    · exact ⟨p, aux p (fun e => hpq (h' ▸ e)) hp⟩
  -- a core agent gains from agents of earlier pairs only
  have early : ∀ x y, c x ≠ c y → pairNo e x < k → FG P x (mates c y) (mates c x) →
      ∀ a ∈ mates c y, pairNo e a < pairNo e x := by
    intro x y hxy hx hF a ha
    obtain ⟨x', hx', hm⟩ := partner x hx
    have h1 := hF a ha x' hm
    rcases lt_trichotomy (pairNo e a) (pairNo e x) with h | h | h
    · exact h
    · exfalso
      apply hxy
      rw [← (mem_mates.1 ha).2, core hx, core (h ▸ hx), h]
    · exact absurd (he x x' a hx'.1 hx'.2 h) (lt_asymm h1)
  -- a clique in which a chooser has a neighbour has size at least three
  have big : ∀ w, ¬ pairNo e w < k → (mates c w).Nonempty → 3 ≤ size (c w) := by
    intro w hw hm
    have h1 : 2 ≤ size (c w) := by
      rw [← hsizes (c w)]
      have h2 := card_pos.2 hm
      rw [mates, card_erase_of_mem (mem_clique.2 rfl)] at h2
      omega
    have h2 : 0 < cap (g w) := by
      rw [← hg1]
      exact card_pos.2 ⟨w, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hw⟩, rfl⟩⟩
    rw [free hw] at h1 ⊢
    simp only [cap, ite_eq_left h1] at h2
    omega
  -- cores of cliques of size at least three come after the cliques of size two
  have late : ∀ i < k, 3 ≤ size (lab i) → d ≤ i := by
    intro i hi h3
    rw [← card_range i]
    refine (card_le_card (s := ({l | size l = 2} : Finset L)) (t := (range i).image lab) ?_).trans
      card_image_le
    intro l hl
    have h4 := (mem_filter.1 hl).2
    obtain ⟨j, hj, rfl⟩ := lab2 l h4.ge
    refine mem_image.2 ⟨j, mem_range.2 ?_, rfl⟩
    by_contra hcon
    have := lab4 i j (not_lt.1 hcon) hj
    omega
  -- no core agent blocks
  have noCore : ∀ x y, pairNo e x < k → ¬ Blocks P FG c x y := by
    rintro x y hx ⟨hxy, -, hy0, hFx, hFy⟩
    have hE := early x y hxy hx hFx
    obtain ⟨x', hx', hmx⟩ := partner x hx
    by_cases hy : pairNo e y < k
    · obtain ⟨y', hy', hmy⟩ := partner y hy
      have h1 := hE y' hmy
      have h2 := early y x hxy.symm hy hFy x' hmx
      have h3 := hx'.2
      have h4 := hy'.2
      omega
    · have h3 := big y hy hy0
      obtain ⟨p, q, hpq, hT⟩ := card_eq_two.1 (hTcard (c y) (by omega))
      have hp : p ∈ T (c y) := by rw [hT]; simp
      have hq : q ∈ T (c y) := by rw [hT]; simp
      obtain ⟨hp1, hp2⟩ := memT.1 hp
      obtain ⟨hq1, hq2⟩ := memT.1 hq
      have mp : p ∈ mates c y := mem_mates.2 ⟨fun e => hy (e ▸ hp1), hTc hp⟩
      have mq : q ∈ mates c y := mem_mates.2 ⟨fun e => hy (e ▸ hq1), hTc hq⟩
      have h5 := hE p mp
      have h6 := late _ hp1 (by rw [hp2]; exact h3)
      exact hns x x' p q hx' ⟨hpq, lab3 _ hp1 _ hq1 (hp2.trans hq2.symm)⟩ (by omega) hx h6 hp1
        h5.ne' ⟨hFx p mp x' hmx, hFx q mq x' hmx⟩
  refine ⟨c, hsizes, fun x y hB => ?_⟩
  by_cases hx : pairNo e x < k
  · exact noCore x y hx hB
  by_cases hy : pairNo e y < k
  · exact noCore y x hy hB.symm
  -- two choosers
  obtain ⟨hxy, hx0, hy0, hFx, hFy⟩ := hB
  have aux : ∀ u w, ¬ pairNo e u < k → ¬ pairNo e w < k → (mates c u).Nonempty →
      (mates c w).Nonempty → FG P u (mates c w) (mates c u) → b u (g u) ≤ b u (g w) → False := by
    intro u w hu hw hu0 hw0 hF hle
    have h1 : (T (g u)).Nonempty := card_pos.1 (by
      rw [hTcard (g u) (by have := big u hu hu0; rw [free hu] at this; omega)]; omega)
    have h2 : (T (g w)).Nonempty := card_pos.1 (by
      rw [hTcard (g w) (by have := big w hw hw0; rw [free hw] at this; omega)]; omega)
    simp only [b, dite_eq_left h1, dite_eq_left h2] at hle
    obtain ⟨s, hs, es⟩ := (T (g u)).exists_mem_eq_inf' h1 (P.rank u)
    obtain ⟨t, ht, et⟩ := (T (g w)).exists_mem_eq_inf' h2 (P.rank u)
    rw [es, et] at hle
    have ms : s ∈ mates c u :=
      mem_mates.2 ⟨fun e => hu (e ▸ (memT.1 hs).1), by rw [hTc hs, free hu]⟩
    have mt : t ∈ mates c w :=
      mem_mates.2 ⟨fun e => hw (e ▸ (memT.1 ht).1), by rw [hTc ht, free hw]⟩
    exact absurd (hF t mt s ms) (not_lt.2 hle)
  have inS : ∀ {u}, ¬ pairNo e u < k → u ∈ S := fun h => mem_filter.2 ⟨mem_univ _, h⟩
  rcases hg2 x (inS hx) y (inS hy) with h | h
  · exact aux x y hx hy hx0 hy0 hFx h
  · exact aux y x hy hx hy0 hx0 hFy h

/-- If in the pair order `e` no agent prefers both members of an earlier pair to its partner, then
the profile has an FG-stable partition for every list of clique sizes. -/
theorem no_strong_arrow_stable {e : A ≃ Fin (Fintype.card A)} (he : PairOrder P e)
    (hns : ∀ x x' y z, Partners e x x' → Partners e y z → pairNo e y < pairNo e x →
      ¬ (Prefers P x y x' ∧ Prefers P x z x'))
    (size : L → ℕ) (hsum : ∑ l, size l = Fintype.card A) :
    ∃ c : A → L, HasSizes c size ∧ Stable P FG c := by
  refine no_strong_core_arrow_stable he size hsum ?_
  rintro x x' y z hx hy - - - - hne ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_asymm h1 (he x x' y hx.1 hx.2 h)
  · exact hns x x' y z hx hy h ⟨h1, h2⟩

end main

end Tables

#print axioms Tables.serial_choice
#print axioms Tables.no_strong_core_arrow_stable
#print axioms Tables.no_strong_arrow_stable
