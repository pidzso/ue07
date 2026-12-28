import Mathlib

/-!
If the cliques of odd size at least three outnumber the cliques of size one by at most two, every
IMB profile has a partition that is stable for every best-compatible comparison rule.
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

end choice

/-! ### A closed set of pairs that is entered by a link -/

/-- The first `k` elements of a finite set of numbers. -/
theorem exists_first (I : Finset ℕ) : ∀ k ≤ #I, ∃ D ⊆ I, #D = k ∧
    ∀ d ∈ D, ∀ x ∈ I, x ∉ D → d < x := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨D, hD, hc, hlt⟩ := ih (by omega)
    obtain ⟨m, hm, hmin⟩ := (I \ D).exists_min_image id
      (card_pos.1 (by rw [card_sdiff_of_subset hD]; omega))
    obtain ⟨hmI, hmD⟩ := mem_sdiff.1 hm
    refine ⟨insert m D, insert_subset hmI hD, by rw [card_insert_of_notMem hmD, hc], ?_⟩
    intro d hd x hx hxD
    rw [mem_insert, not_or] at hxD
    rcases mem_insert.1 hd with rfl | hd
    · exact lt_of_le_of_ne (hmin x (mem_sdiff.2 ⟨hx, hxD.2⟩)) (Ne.symm hxD.1)
    · exact hlt d hd x hx hxD.2

/-- Let links lead from numbers in `I` to smaller numbers in `I`, and let there be a link. Then
there is a set of exactly `k` members of `I` that no link leaves and that some link enters. -/
theorem exists_entered (I : Finset ℕ) {k : ℕ} (hk : 1 ≤ k) (hkI : k < #I) (ln : ℕ → ℕ → Prop)
    (hln : ∀ a ∈ I, ∀ b, ln a b → b ∈ I ∧ b < a) (hex : ∃ a ∈ I, ∃ b, ln a b) :
    ∃ T ⊆ I, #T = k ∧ (∀ a ∈ T, ∀ b, ln a b → b ∈ T) ∧ ∃ a ∈ I, a ∉ T ∧ ∃ b ∈ T, ln a b := by
  classical
  obtain ⟨D, hD, hc, hlt⟩ := exists_first I k hkI.le
  have clD : ∀ a ∈ D, ∀ b, ln a b → b ∈ D := by
    intro a ha b hab
    obtain ⟨h1, h2⟩ := hln a (hD ha) b hab
    by_contra h3
    have := hlt a ha b h1 h3
    omega
  by_cases h1 : ∃ a ∈ I, a ∉ D ∧ ∃ b ∈ D, ln a b
  · exact ⟨D, hD, hc, clD, h1⟩
  push Not at h1
  by_cases h2 : ∃ a ∈ D, ∃ b, ln a b
  · -- exchange the last linked number of `D` for the first number outside
    obtain ⟨q, hq, hqmin⟩ := (I \ D).exists_min_image id
      (card_pos.1 (by rw [card_sdiff_of_subset hD]; omega))
    obtain ⟨hqI, hqD⟩ := mem_sdiff.1 hq
    have hq0 : ∀ b, ¬ ln q b := by
      intro b hb
      obtain ⟨h3, h4⟩ := hln q hqI b hb
      by_cases h5 : b ∈ D
      · exact h1 q hqI hqD b h5 hb
      · have := hqmin b (mem_sdiff.2 ⟨h3, h5⟩)
        simp only [id] at this
        omega
    obtain ⟨a, ha, b, hab⟩ := h2
    obtain ⟨p, hp, hpmax⟩ := (D.filter fun a => ∃ b, ln a b).exists_max_image id
      ⟨a, mem_filter.2 ⟨ha, b, hab⟩⟩
    obtain ⟨hpD, b', hb'⟩ := mem_filter.1 hp
    have hpq : p ≠ q := ne_of_mem_of_not_mem hpD hqD
    refine ⟨insert q (D.erase p), insert_subset hqI ((erase_subset _ _).trans hD), ?_, ?_,
      p, hD hpD, ?_, b', ?_, hb'⟩
    · rw [card_insert_of_notMem fun h => hqD (mem_of_mem_erase h), card_erase_of_mem hpD]
      omega
    · intro x hx y hxy
      rcases mem_insert.1 hx with rfl | hx
      · exact absurd hxy (hq0 y)
      · obtain ⟨hxp, hxD⟩ := mem_erase.1 hx
        refine mem_insert_of_mem (mem_erase.2 ⟨?_, clD x hxD y hxy⟩)
        rintro rfl
        have h3 := (hln x (hD hxD) y hxy).2
        have h4 := hpmax x (mem_filter.2 ⟨hxD, y, hxy⟩)
        simp only [id] at h4
        omega
    · rw [mem_insert, not_or]
      exact ⟨hpq, fun h => (mem_erase.1 h).1 rfl⟩
    · have h3 := (hln p (hD hpD) b' hb').2
      exact mem_insert_of_mem (mem_erase.2 ⟨by omega, clD p hpD b' hb'⟩)
  · -- no number of `D` has a link: exchange one of them for the target of the first link
    push Not at h2
    obtain ⟨a, ha, b, hab⟩ := hex
    obtain ⟨p, hp, hpmin⟩ := (I.filter fun a => ∃ b, ln a b).exists_min_image id
      ⟨a, mem_filter.2 ⟨ha, b, hab⟩⟩
    obtain ⟨hpI, b', hb'⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := hln p hpI b' hb'
    have hpD : p ∉ D := fun h => h2 p h b' hb'
    have hbD : b' ∉ D := fun h => h1 p hpI hpD b' h hb'
    have hb0 : ∀ y, ¬ ln b' y := by
      intro y hy
      have := hpmin b' (mem_filter.2 ⟨h3, y, hy⟩)
      simp only [id] at this
      omega
    obtain ⟨d, hd⟩ := card_pos.1 (show 0 < #D by omega)
    refine ⟨insert b' (D.erase d), insert_subset h3 ((erase_subset _ _).trans hD), ?_, ?_,
      p, hpI, ?_, b', mem_insert_self _ _, hb'⟩
    · rw [card_insert_of_notMem fun h => hbD (mem_of_mem_erase h), card_erase_of_mem hd]
      omega
    · intro x hx y hxy
      rcases mem_insert.1 hx with rfl | hx
      · exact absurd hxy (hb0 y)
      · exact absurd hxy (h2 x (mem_of_mem_erase hx) y)
    · rw [mem_insert, not_or]
      exact ⟨by omega, fun h => hpD (mem_of_mem_erase h)⟩

/-! ### Favourites in a set, and sets that do not block -/

section sets
variable {A : Type*} [DecidableEq A] {P : Profile A}

omit [DecidableEq A] in
theorem not_both {x p q : A} (h : Prefers P x p q) (h' : Prefers P x q p) : False :=
  lt_asymm h h'

/-- `y` is the favourite of `x` in the set `R`. -/
def Fav (P : Profile A) (R : Finset A) (x y : A) : Prop :=
  y ∈ R ∧ y ≠ x ∧ ∀ z ∈ R, z ≠ x → z ≠ y → Prefers P x y z

theorem exists_fav {R : Finset A} {x : A} (h : (R.erase x).Nonempty) : ∃ y, Fav P R x y := by
  obtain ⟨y, hy, hmin⟩ := (R.erase x).exists_min_image (P.rank x) h
  exact ⟨y, mem_of_mem_erase hy, ne_of_mem_erase hy, fun z hz hzx hzy =>
    lt_of_le_of_ne (hmin z (mem_erase.2 ⟨hzx, hz⟩)) fun e => hzy (P.inj x e).symm⟩

/-- No member of `X` blocks with a member of `Y`. -/
def NoBlock (P : Profile A) (X Y : Finset A) : Prop := ∀ x ∈ X, ∀ y ∈ Y,
  ¬ (BestOnly P x (Y.erase y) (X.erase x) ∧ BestOnly P y (X.erase x) (Y.erase y))

theorem NoBlock.symm {X Y : Finset A} (h : NoBlock P X Y) : NoBlock P Y X :=
  fun x hx y hy hb => h y hy x hx hb.symm

/-- An agent that sits with its favourite in `R` gains from no subset of `R`. -/
theorem Fav.not_gain {R X N : Finset A} {x y : A} (h : Fav P R x y) (hx : x ∈ X) (hy : y ∈ X)
    (hN : N ⊆ R) (hd : Disjoint X N) : ¬ BestOnly P x N (X.erase x) := by
  rintro ⟨a, ha, hb⟩
  exact not_both (hb y (mem_erase.2 ⟨h.2.1, hy⟩))
    (h.2.2 a (hN ha) (fun e => disjoint_left.1 hd hx (e ▸ ha))
      fun e => disjoint_left.1 hd hy (e ▸ ha))

/-- A set whose members sit with their favourites in `R` blocks with no other subset of `R`. -/
theorem noBlock_of_closed {R X Y : Finset A} (h : ∀ x ∈ X, ∃ y ∈ X, Fav P R x y) (hY : Y ⊆ R)
    (hd : Disjoint X Y) : NoBlock P X Y := by
  rintro x hx y - ⟨h1, -⟩
  obtain ⟨z, hz, hf⟩ := h x hx
  exact hf.not_gain hx hz ((erase_subset _ _).trans hY)
    (hd.mono_right (erase_subset _ _)) h1

end sets

/-! ### Pairs -/

section pairs
variable {A : Type*} [Fintype A] [DecidableEq A] {P : Profile A}
  {e : A ≃ Fin (Fintype.card A)}

/-- The number of the pair of an agent in the order `e`, counted from 0. -/
def pairNo (e : A ≃ Fin (Fintype.card A)) (x : A) : ℕ := (e x).val / 2

/-- The members of the pairs with numbers in `I`. -/
def grp (e : A ≃ Fin (Fintype.card A)) (I : Finset ℕ) : Finset A := {x | pairNo e x ∈ I}

/-- The agents of the pairs from the number `a` on, and the last agent. -/
def rest (e : A ≃ Fin (Fintype.card A)) (a : ℕ) : Finset A := {x | a ≤ pairNo e x}

omit [DecidableEq A] in
theorem mem_grp {x : A} {I : Finset ℕ} : x ∈ grp e I ↔ pairNo e x ∈ I := by simp [grp]

omit [DecidableEq A] in
theorem mem_rest {x : A} {a : ℕ} : x ∈ rest e a ↔ a ≤ pairNo e x := by simp [rest]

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

theorem card_rest {a : ℕ} (ha : 2 * a ≤ Fintype.card A) :
    #(rest e a) = Fintype.card A - 2 * a := by
  have h1 : rest e a = (grp e (range a))ᶜ := by
    ext x; rw [mem_compl, mem_grp, mem_rest, mem_range, not_lt]
  rw [h1, card_compl, card_grp fun i hi => by have := mem_range.1 hi; omega, card_range]

omit [DecidableEq A] in
/-- The favourite of a member of a pair in a set of pairs is not in a later pair. -/
theorem Fav.early (he : PairOrder P e) {I : Finset ℕ}
    (hI : ∀ i ∈ I, 2 * i + 1 < Fintype.card A) {x y : A} (hx : x ∈ grp e I)
    (h : Fav P (grp e I) x y) : pairNo e y ≤ pairNo e x := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x', h1, h2, -⟩ := exists_partner (hI _ (mem_grp.1 hx))
  refine not_both (he x x' y h1 h2 hlt) (h.2.2 x' ?_ h1.symm ?_)
  · rw [mem_grp, ← h2]; exact mem_grp.1 hx
  · rintro rfl; omega

/-- Cutting: in a set of more than `k` pairs either every member of a pair has its partner as
favourite, or there are `k` pairs that contain the favourites of their members and the favourite
of an agent `v` of another pair. -/
theorem cut (he : PairOrder P e) {I : Finset ℕ} (hI : ∀ i ∈ I, 2 * i + 1 < Fintype.card A)
    {k : ℕ} (hk : 1 ≤ k) (hkI : k < #I) :
    (∀ x ∈ grp e I, ∃ y, pairNo e y = pairNo e x ∧ Fav P (grp e I) x y) ∨
    ∃ T ⊆ I, #T = k ∧ (∀ x ∈ grp e T, ∃ y ∈ grp e T, Fav P (grp e I) x y) ∧
      ∃ v ∈ grp e I, pairNo e v ∉ T ∧ ∃ y ∈ grp e T, Fav P (grp e I) v y := by
  have hfav : ∀ x ∈ grp e I, ∃ y, Fav P (grp e I) x y := by
    intro x hx
    obtain ⟨x', h1, h2, -⟩ := exists_partner (hI _ (mem_grp.1 hx))
    exact exists_fav ⟨x', mem_erase.2 ⟨h1.symm, by rw [mem_grp, ← h2]; exact mem_grp.1 hx⟩⟩
  let ln : ℕ → ℕ → Prop := fun a b =>
    a ≠ b ∧ ∃ x y, pairNo e x = a ∧ pairNo e y = b ∧ Fav P (grp e I) x y
  by_cases hex : ∃ a ∈ I, ∃ b, ln a b
  · right
    obtain ⟨T, hT, hc, hcl, a, haI, haT, b, hb, hne, x, y, rfl, rfl, hxy⟩ :=
      exists_entered I hk hkI ln (by
        rintro a ha b ⟨hab, x, y, rfl, rfl, h⟩
        have h1 := h.early he hI (mem_grp.2 ha)
        exact ⟨mem_grp.1 h.1, by omega⟩) hex
    refine ⟨T, hT, hc, ?_, x, mem_grp.2 haI, haT, y, mem_grp.2 hb, hxy⟩
    intro x hx
    have hx' := mem_grp.1 hx
    obtain ⟨y, hy⟩ := hfav x (mem_grp.2 (hT hx'))
    refine ⟨y, mem_grp.2 ?_, hy⟩
    by_cases h : pairNo e x = pairNo e y
    · rw [← h]; exact hx'
    · exact hcl _ hx' _ ⟨h, x, y, rfl, rfl, hy⟩
  · left
    intro x hx
    obtain ⟨y, hy⟩ := hfav x hx
    refine ⟨y, ?_, hy⟩
    by_contra h
    exact hex ⟨_, mem_grp.1 hx, _, fun h' => h h'.symm, x, y, rfl, rfl, hy⟩

/-- Two odd cliques: a set of at least `k + 2` pairs can be split into a clique of size `2 k + 1`
and a second one without a block. -/
theorem two_odd (he : PairOrder P e) {I : Finset ℕ} (hI : ∀ i ∈ I, 2 * i + 1 < Fintype.card A)
    {k : ℕ} (hkI : k + 1 ≤ #I) :
    ∃ S ⊆ grp e I, #S = 2 * k ∧ ∃ u ∈ grp e I, u ∉ S ∧
      NoBlock P (insert u S) ((grp e I \ S).erase u) := by
  obtain ⟨D, hD, hc, hlt⟩ := exists_first I k (by omega)
  obtain ⟨j, hj, hjmin⟩ := (I \ D).exists_min_image id
    (card_pos.1 (by rw [card_sdiff_of_subset hD]; omega))
  obtain ⟨hjI, hjD⟩ := mem_sdiff.1 hj
  set S := grp e D with hS
  set R := grp e I \ S with hR
  have hSI : S ⊆ grp e I := fun x hx => mem_grp.2 (hD (mem_grp.1 hx))
  have memR : ∀ {x}, x ∈ R ↔ pairNo e x ∈ I ∧ pairNo e x ∉ D := by
    intro x; rw [hR, mem_sdiff, mem_grp, hS, mem_grp]
  have hcard : #S = 2 * k := by rw [hS, card_grp fun i hi => hI i (hD hi), hc]
  -- members of `S` sit with their partners
  have hSn : ∀ x ∈ S, ∀ u N, N ⊆ R → ¬ BestOnly P x N ((insert u S).erase x) := by
    rintro x hx u N hN ⟨n, hn, hb⟩
    have hx' := mem_grp.1 hx
    obtain ⟨x', h1, h2, -⟩ := exists_partner (hI _ (hD hx'))
    have h3 := memR.1 (hN hn)
    exact not_both (hb x' (mem_erase.2 ⟨h1.symm, mem_insert_of_mem
      (mem_grp.2 (h2 ▸ hx'))⟩)) (he x x' n h1 h2 (hlt _ hx' _ h3.1 h3.2))
  -- the next pair
  obtain ⟨p, p', hpp, hp⟩ := pair_eq e (hI j hjI)
  have ep := (hp p).2 (Or.inl rfl)
  have ep' := (hp p').2 (Or.inr rfl)
  have pR : p ∈ R := memR.2 (by rw [ep]; exact ⟨hjI, hjD⟩)
  have pR' : p' ∈ R := memR.2 (by rw [ep']; exact ⟨hjI, hjD⟩)
  have later : ∀ z ∈ R, z ≠ p → z ≠ p' → j < pairNo e z := by
    intro z hz h1 h2
    obtain ⟨h3, h4⟩ := memR.1 hz
    refine lt_of_le_of_ne (hjmin _ (mem_sdiff.2 ⟨h3, h4⟩)) fun h => ?_
    rcases (hp z).1 h.symm with h | h
    · exact h1 h
    · exact h2 h
  -- `z` is better for `r` than all of `S`
  let G : A → A → Prop := fun r z => z ∈ R ∧ z ≠ r ∧ ∀ s ∈ S, Prefers P r z s
  have Gp : ∀ {z}, G p z → G p p' := by
    rintro z ⟨h1, h2, h3⟩
    by_cases h : z = p'
    · exact h ▸ ⟨h1, h2, h3⟩
    · exact ⟨pR', hpp.symm, fun s hs => lt_trans
        (he p p' z hpp (ep.trans ep'.symm) (by have := later z h1 h2 h; rwa [← ep] at this))
        (h3 s hs)⟩
  have Gp' : ∀ {z}, G p' z → G p' p := by
    rintro z ⟨h1, h2, h3⟩
    by_cases h : z = p
    · exact h ▸ ⟨h1, h2, h3⟩
    · exact ⟨pR, hpp, fun s hs => lt_trans
        (he p' p z hpp.symm (ep'.trans ep.symm)
          (by have := later z h1 h h2; rwa [← ep'] at this)) (h3 s hs)⟩
  by_contra hno
  have hg : ∀ u, ∃ y, u ∈ R → y ∈ R ∧ (∃ z, G u z ∧ z ≠ y) ∧ ∀ z, G y z → z = u := by
    intro u
    by_cases hu : u ∈ R
    swap
    · exact ⟨u, fun h => absurd h hu⟩
    have huS : u ∉ S := (mem_sdiff.1 hu).2
    have h1 : ¬ NoBlock P (insert u S) (R.erase u) := fun h =>
      hno ⟨S, hSI, hcard, u, (mem_sdiff.1 hu).1, huS, h⟩
    unfold NoBlock at h1
    push Not at h1
    obtain ⟨x, hx, y, hy, h2, h3⟩ := h1
    obtain ⟨hyu, hyR⟩ := mem_erase.1 hy
    have hN : (R.erase u).erase y ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
    rcases mem_insert.1 hx with rfl | hxS
    swap
    · exact absurd h2 (hSn x hxS u _ hN)
    rw [erase_insert huS] at h2 h3
    refine ⟨y, fun _ => ⟨hyR, ?_, ?_⟩⟩
    · obtain ⟨z, hz, h4⟩ := h2
      obtain ⟨h5, h6⟩ := mem_erase.1 hz
      exact ⟨z, ⟨mem_of_mem_erase h6, ne_of_mem_erase h6, h4⟩, h5⟩
    · rintro z ⟨h4, h5, h6⟩
      obtain ⟨s, hs, h7⟩ := h3
      by_contra h8
      exact not_both (h7 z (mem_erase.2 ⟨h5, mem_erase.2 ⟨h8, h4⟩⟩)) (h6 s hs)
  choose g hg using hg
  have Gg : ∀ u ∈ R, G (g u) u := by
    intro u hu
    obtain ⟨h1, -, h2⟩ := hg u hu
    obtain ⟨-, ⟨z, hz, -⟩, -⟩ := hg (g u) h1
    have := h2 z hz
    rwa [this] at hz
  have hsurj : Set.SurjOn g R R := by
    refine surjOn_of_injOn_of_card_le g (fun u hu => (hg u hu).1) ?_ le_rfl
    intro u hu w hw h
    have h1 := Gg u hu
    rw [show g u = g w from h] at h1
    exact (hg w hw).2.2 u h1
  obtain ⟨r, hr, er⟩ := hsurj (mem_coe.2 pR')
  obtain ⟨r', hr', er'⟩ := hsurj (mem_coe.2 pR)
  have h1 := (hg r hr).2.2
  have h2 := (hg r' hr').2.2
  rw [er] at h1
  rw [er'] at h2
  have h3 : p = r := h1 p (Gp' (er ▸ Gg r hr))
  obtain ⟨-, ⟨z, hz, hz'⟩, -⟩ := hg p pR
  apply hz'
  rw [h3, er, h2 z hz, h2 p' (Gp hz)]

end pairs

/-! ### Seating a set of agents -/

section seating
variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L] {P : Profile A}
  {e : A ≃ Fin (Fintype.card A)} {size : L → ℕ}

/-- The members of `R` with the label `l`. -/
def part (c : A → L) (R : Finset A) (l : L) : Finset A := {x ∈ R | c x = l}

omit [Fintype A] [DecidableEq A] in
theorem mem_part {c : A → L} {R : Finset A} {l : L} {x : A} :
    x ∈ part c R l ↔ x ∈ R ∧ c x = l := by simp [part]

omit [Fintype A] [DecidableEq A] in
theorem disjoint_part {c : A → L} {R : Finset A} {l l' : L} (h : l ≠ l') :
    Disjoint (part c R l) (part c R l') :=
  disjoint_left.2 fun _ hx hy => h ((mem_part.1 hx).2.symm.trans (mem_part.1 hy).2)

/-- The set `R` can be seated in cliques with the labels in `K` and the prescribed sizes such that
no two of the cliques with labels in `M` block. -/
def Seats (P : Profile A) (size : L → ℕ) (M K : Finset L) (R : Finset A) : Prop :=
  ∃ c : A → L, (∀ x ∈ R, c x ∈ K) ∧ (∀ l ∈ K, #(part c R l) = size l) ∧
    ∀ l ∈ M, ∀ l' ∈ M, l ≠ l' → NoBlock P (part c R l) (part c R l')

variable [Fintype L] [Nonempty L]

omit [Nonempty L] in
theorem sum_ite_mem_card (K : Finset L) : ∑ l, (if l ∈ K then 1 else 0) = #K := by
  rw [sum_boole]; simp

/-- Pairs of mutual favourites. -/
theorem seats_mutual {I : Finset ℕ} (hI : ∀ i ∈ I, 2 * i + 1 < Fintype.card A) {Q U : Finset L}
    (hQU : Disjoint Q U) (hQ : ∀ l ∈ Q, Odd (size l) ∧ 3 ≤ size l) (hU : ∀ l ∈ U, size l = 1)
    (hc : #U + 2 = #Q) (hs : 2 * #I + 2 = ∑ l ∈ Q, size l + #Q)
    (hm : ∀ x ∈ grp e I, ∃ y, pairNo e y = pairNo e x ∧ Fav P (grp e I) x y) :
    Seats P size Q (Q ∪ U) (grp e I) := by
  classical
  let capP : L → ℕ := fun l => if l ∈ Q then (size l - 1) / 2 else 0
  have hcapP : 2 * ∑ l, capP l + #Q = ∑ l ∈ Q, size l := by
    have h1 : ∑ l, capP l = ∑ l ∈ Q, (size l - 1) / 2 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [h1, mul_sum, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨⟨m, hm⟩, h3⟩ := hQ l hl
    omega
  obtain ⟨I₀, hI₀, hcI⟩ := exists_subset_card_eq (s := I) (n := ∑ l, capP l) (by omega)
  obtain ⟨h, hh, -⟩ := serial_choice (fun (_ : ℕ) (_ : L) => 0) I₀ capP hcI.symm
  let T : L → Finset A := fun l => grp e {i ∈ I₀ | h i = l}
  have memT : ∀ {x l}, x ∈ T l ↔ pairNo e x ∈ I₀ ∧ h (pairNo e x) = l := by
    intro x l; simp only [T, mem_grp, mem_filter]
  have cardT : ∀ l, #(T l) = 2 * capP l := by
    intro l
    simp only [T]
    rw [card_grp fun i hi => hI i (hI₀ (mem_filter.1 hi).1), hh]
  let S : Finset A := grp e (I \ I₀)
  have cardS : ∑ l, (if l ∈ Q ∪ U then 1 else 0) = #S := by
    rw [sum_ite_mem_card, card_union_of_disjoint hQU]
    simp only [S]
    rw [card_grp fun i hi => hI i (mem_sdiff.1 hi).1, card_sdiff_of_subset hI₀]
    omega
  let b : A → L → ℕ := fun x l => if h : (T l).Nonempty then (T l).inf' h (P.rank x) else 0
  obtain ⟨g, hg1, hg2⟩ := serial_choice b S _ cardS
  let c : A → L := fun x => if pairNo e x ∈ I₀ then h (pairNo e x) else g x
  have core : ∀ {x}, pairNo e x ∈ I₀ → c x = h (pairNo e x) := fun h => ite_eq_left h
  have free : ∀ {x}, pairNo e x ∉ I₀ → c x = g x := fun h => ite_eq_right h
  have memS : ∀ {x}, x ∈ S ↔ pairNo e x ∈ I ∧ pairNo e x ∉ I₀ := by
    intro x; simp only [S, mem_grp, mem_sdiff]
  have split : ∀ l, part c (grp e I) l = T l ∪ {x ∈ S | g x = l} := by
    intro l
    ext x
    rw [mem_part, mem_union, memT, mem_filter, memS, mem_grp]
    by_cases hx : pairNo e x ∈ I₀
    · rw [core hx]; simp [hx, hI₀ hx]
    · rw [free hx]; simp [hx]
  have disj : ∀ l, Disjoint (T l) {x ∈ S | g x = l} := by
    intro l
    refine disjoint_left.2 fun x hx hx' => ?_
    exact (memS.1 (mem_filter.1 hx').1).2 (memT.1 hx).1
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hx0 : pairNo e x ∈ I₀
    · rw [core hx0]
      have h1 : 0 < #{i ∈ I₀ | h i = h (pairNo e x)} := card_pos.2 ⟨_, mem_filter.2 ⟨hx0, rfl⟩⟩
      rw [hh] at h1
      simp only [capP] at h1
      split_ifs at h1 with h2
      · exact mem_union_left _ h2
      · omega
    · rw [free hx0]
      have h1 : 0 < #{u ∈ S | g u = g x} :=
        card_pos.2 ⟨x, mem_filter.2 ⟨memS.2 ⟨mem_grp.1 hx, hx0⟩, rfl⟩⟩
      rw [hg1] at h1
      split_ifs at h1 with h2
      · exact h2
      · omega
  · intro l hl
    rw [split, card_union_of_disjoint (disj l), cardT, hg1, ite_eq_left hl]
    rcases mem_union.1 hl with h1 | h1
    · obtain ⟨⟨m, hm⟩, h3⟩ := hQ l h1
      simp only [capP, ite_eq_left h1]
      omega
    · have h2 : l ∉ Q := fun h => disjoint_left.1 hQU h h1
      simp only [capP, ite_eq_right h2, hU l h1]
  · intro l hl l' hl' hll x hx y hy ⟨h1, h2⟩
    -- members of cores do not gain
    have coreNo : ∀ l l' x y, l ≠ l' → x ∈ part c (grp e I) l → y ∈ part c (grp e I) l' →
        pairNo e x ∈ I₀ → ¬ BestOnly P x ((part c (grp e I) l').erase y)
          ((part c (grp e I) l).erase x) := by
      intro l l' x y hll hx hy hx0
      obtain ⟨hxI, hxl⟩ := mem_part.1 hx
      obtain ⟨z, hz, hf⟩ := hm x hxI
      refine hf.not_gain hx (mem_part.2 ⟨hf.1, ?_⟩)
        ((erase_subset _ _).trans (filter_subset _ _))
        ((disjoint_part hll).mono_right (erase_subset _ _))
      rw [core (by rw [hz]; exact hx0), hz, ← core hx0, hxl]
    by_cases hx0 : pairNo e x ∈ I₀
    · exact coreNo l l' x y hll hx hy hx0 h1
    by_cases hy0 : pairNo e y ∈ I₀
    · exact coreNo l' l y x hll.symm hy hx hy0 h2
    -- two choosers
    have only : ∀ l ∈ Q, ∀ x ∈ part c (grp e I) l, pairNo e x ∉ I₀ →
        (part c (grp e I) l).erase x = T l ∧ x ∈ S ∧ g x = l := by
      intro l hl x hx hx0
      obtain ⟨hxI, hxl⟩ := mem_part.1 hx
      have hxS : x ∈ S := memS.2 ⟨mem_grp.1 hxI, hx0⟩
      have hgx : g x = l := by rw [← free hx0]; exact hxl
      have h3 : #{u ∈ S | g u = l} ≤ 1 := by
        rw [hg1]; split_ifs <;> omega
      refine ⟨?_, hxS, hgx⟩
      ext z
      rw [mem_erase, split, mem_union]
      constructor
      · rintro ⟨h4, h5 | h5⟩
        · exact h5
        · exact absurd (card_le_one.1 h3 z h5 x (mem_filter.2 ⟨hxS, hgx⟩)) h4
      · intro h4
        exact ⟨fun h5 => hx0 (h5 ▸ (memT.1 h4).1), Or.inl h4⟩
    obtain ⟨ex, hxS, hgx⟩ := only l hl x hx hx0
    obtain ⟨ey, hyS, hgy⟩ := only l' hl' y hy hy0
    rw [ex, ey] at h1 h2
    have hT : ∀ l ∈ Q, (T l).Nonempty := by
      intro l hl
      have h3 := (hQ l hl).2
      refine card_pos.1 ?_
      rw [cardT]
      simp only [capP, ite_eq_left hl]
      omega
    have fin : ∀ u l l', l ∈ Q → l' ∈ Q → BestOnly P u (T l') (T l) → ¬ b u l ≤ b u l' := by
      rintro u l l' hl hl' ⟨n, hn, hb⟩ hle
      simp only [b, dite_eq_left (hT l hl), dite_eq_left (hT l' hl')] at hle
      obtain ⟨s, hs, es⟩ := (T l).exists_mem_eq_inf' (hT l hl) (P.rank u)
      rw [es] at hle
      exact absurd (hb s hs) (not_lt.2 (hle.trans (inf'_le _ hn)))
    have h3 := hg2 x hxS y hyS
    rw [hgx, hgy] at h3
    rcases h3 with h3 | h3
    · exact fin x l l' hl hl' h1 h3
    · exact fin y l' l hl' hl h2 h3

/-- `q + 2` odd cliques and `q` cliques of size one, filled with whole pairs. -/
theorem seats_pairs (he : PairOrder P e) (q : ℕ) :
    ∀ (I : Finset ℕ) (Q U : Finset L), (∀ i ∈ I, 2 * i + 1 < Fintype.card A) → Disjoint Q U →
      (∀ l ∈ Q, Odd (size l) ∧ 3 ≤ size l) → (∀ l ∈ U, size l = 1) → #Q = q + 2 → #U = q →
      2 * #I + 2 = ∑ l ∈ Q, size l + #Q → Seats P size Q (Q ∪ U) (grp e I) := by
  induction q with
  | zero =>
    intro I Q U hI hQU hQ hU hq hu hs
    obtain ⟨l₁, l₂, hl, rfl⟩ := card_eq_two.1 hq
    rw [card_eq_zero] at hu
    subst hu
    rw [sum_pair hl, hq] at hs
    obtain ⟨⟨k, hk⟩, h1⟩ := hQ l₁ (by simp)
    obtain ⟨-, h2⟩ := hQ l₂ (by simp)
    obtain ⟨S, hS, hcS, u, hu, huS, hN⟩ := two_odd he hI (k := k) (by omega)
    have cI := card_grp (e := e) hI
    let c : A → L := fun x => if x ∈ insert u S then l₁ else l₂
    have p1 : part c (grp e I) l₁ = insert u S := by
      ext x
      rw [mem_part]
      by_cases hx : x ∈ insert u S
      · simp only [c, ite_eq_left hx, hx, and_true, iff_true]
        rcases mem_insert.1 hx with rfl | h
        · exact hu
        · exact hS h
      · simp only [c, ite_eq_right hx, hx, hl.symm, and_false]
    have p2 : part c (grp e I) l₂ = (grp e I \ S).erase u := by
      ext x
      rw [mem_part, mem_erase, mem_sdiff]
      by_cases hx : x ∈ insert u S
      · simp only [c, ite_eq_left hx, hl, and_false, false_iff]
        rcases mem_insert.1 hx with rfl | h
        · simp
        · simp [h]
      · simp only [c, ite_eq_right hx, and_true]
        rw [mem_insert, not_or] at hx
        simp [hx]
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x _
      simp only [c]
      split_ifs <;> simp
    · intro l hl'
      rw [union_empty, mem_insert, mem_singleton] at hl'
      rcases hl' with rfl | rfl
      · rw [p1, card_insert_of_notMem huS, hcS]; omega
      · rw [p2, card_erase_of_mem (mem_sdiff.2 ⟨hu, huS⟩), card_sdiff_of_subset hS, cI, hcS]
        omega
    · intro l hl1 l' hl2 hll
      rw [mem_insert, mem_singleton] at hl1 hl2
      rcases hl1 with rfl | rfl <;> rcases hl2 with rfl | rfl
      · exact absurd rfl hll
      · rw [p1, p2]; exact hN
      · rw [p1, p2]; exact hN.symm
      · exact absurd rfl hll
  | succ q ih =>
    intro I Q U hI hQU hQ hU hq hu hs
    obtain ⟨l₀, hl₀⟩ := card_pos.1 (show 0 < #Q by omega)
    obtain ⟨t₀, ht₀⟩ := card_pos.1 (show 0 < #U by omega)
    obtain ⟨⟨k, hk⟩, h1⟩ := hQ l₀ hl₀
    have hsum := add_sum_erase Q size hl₀
    have hcQ := card_erase_of_mem hl₀
    have hcU := card_erase_of_mem ht₀
    have h3 : 3 * #(Q.erase l₀) ≤ ∑ l ∈ Q.erase l₀, size l := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun l hl => (hQ l (mem_of_mem_erase hl)).2
    rcases cut he hI (k := k) (by omega) (by omega) with hm | ⟨T, hT, hcT, hcl, v, hv, hvT, y, hy, hf⟩
    · exact seats_mutual hI hQU hQ hU (by omega) hs hm
    have hvI := mem_grp.1 hv
    obtain ⟨v', hvv, hv', honly⟩ := exists_partner (hI _ hvI)
    set I' := (I \ T).erase (pairNo e v) with hI'
    have memI' : ∀ {i}, i ∈ I' ↔ i ≠ pairNo e v ∧ i ∈ I ∧ i ∉ T := by
      intro i; rw [hI', mem_erase, mem_sdiff]
    have hcI' : #I' = #I - k - 1 := by
      rw [hI', card_erase_of_mem (mem_sdiff.2 ⟨hvI, hvT⟩), card_sdiff_of_subset hT, hcT]
    obtain ⟨c', a1, a2, a3⟩ := ih I' (Q.erase l₀) (U.erase t₀) (fun i hi => hI i (memI'.1 hi).2.1)
      (hQU.mono (erase_subset _ _) (erase_subset _ _)) (fun l hl => hQ l (mem_of_mem_erase hl))
      (fun l hl => hU l (mem_of_mem_erase hl)) (by omega) (by omega) (by omega)
    set C := insert v (grp e T) with hC
    have hvC : v ∉ grp e T := fun h => hvT (mem_grp.1 h)
    have hv'C : v' ∉ C := by
      rw [hC, mem_insert, not_or, mem_grp, ← hv']
      exact ⟨hvv.symm, hvT⟩
    have hv'I : v' ∈ grp e I := by rw [mem_grp, ← hv']; exact hvI
    have hCI : C ⊆ grp e I := insert_subset hv fun x hx => mem_grp.2 (hT (mem_grp.1 hx))
    let c : A → L := fun x => if x ∈ C then l₀ else if x = v' then t₀ else c' x
    have c1 : ∀ {x}, x ∈ C → c x = l₀ := fun h => ite_eq_left h
    have c2 : c v' = t₀ := by simp only [c, ite_eq_right hv'C, ite_true]
    have other : ∀ x ∈ grp e I, x ∉ C → x ≠ v' → x ∈ grp e I' ∧ c x = c' x := by
      intro x hx hxC hxv
      refine ⟨mem_grp.2 (memI'.2 ⟨fun h => ?_, mem_grp.1 hx, fun h => ?_⟩), ?_⟩
      · rcases honly x h with rfl | h'
        · exact hxC (mem_insert_self _ _)
        · exact hxv h'
      · exact hxC (mem_insert_of_mem (mem_grp.2 h))
      · simp only [c, ite_eq_right hxC, ite_eq_right hxv]
    have back : ∀ x ∈ grp e I', x ∈ grp e I ∧ x ∉ C ∧ x ≠ v' := by
      intro x hx
      obtain ⟨b1, b2, b3⟩ := memI'.1 (mem_grp.1 hx)
      refine ⟨mem_grp.2 b2, ?_, ?_⟩
      · rw [hC, mem_insert, not_or, mem_grp]
        exact ⟨by rintro rfl; exact b1 rfl, b3⟩
      · rintro rfl; exact b1 hv'.symm
    have hlt : l₀ ≠ t₀ := by rintro rfl; exact disjoint_left.1 hQU hl₀ ht₀
    have in' : ∀ x ∈ grp e I', c' x ≠ l₀ ∧ c' x ≠ t₀ := by
      intro x hx
      rcases mem_union.1 (a1 x hx) with h | h
      · refine ⟨ne_of_mem_erase h, ?_⟩
        intro h'; rw [h'] at h
        exact disjoint_left.1 hQU (mem_of_mem_erase h) ht₀
      · refine ⟨?_, ne_of_mem_erase h⟩
        intro h'; rw [h'] at h
        exact disjoint_left.1 hQU hl₀ (mem_of_mem_erase h)
    have p1 : part c (grp e I) l₀ = C := by
      ext x
      rw [mem_part]
      constructor
      · rintro ⟨h4, h5⟩
        by_contra hxC
        by_cases hxv : x = v'
        · rw [hxv, c2] at h5; exact hlt h5.symm
        · obtain ⟨h6, h7⟩ := other x h4 hxC hxv
          exact (in' x h6).1 (h7 ▸ h5)
      · exact fun h4 => ⟨hCI h4, c1 h4⟩
    have p2 : part c (grp e I) t₀ = {v'} := by
      ext x
      rw [mem_part, mem_singleton]
      constructor
      · rintro ⟨h4, h5⟩
        by_contra hxv
        by_cases hxC : x ∈ C
        · rw [c1 hxC] at h5; exact hlt h5
        · obtain ⟨h6, h7⟩ := other x h4 hxC hxv
          exact (in' x h6).2 (h7 ▸ h5)
      · rintro rfl; exact ⟨hv'I, c2⟩
    have p3 : ∀ l, l ≠ l₀ → l ≠ t₀ → part c (grp e I) l = part c' (grp e I') l := by
      intro l h4 h5
      ext x
      rw [mem_part, mem_part]
      constructor
      · rintro ⟨h6, h7⟩
        have hxC : x ∉ C := fun h => h4 (by rw [← h7, c1 h])
        have hxv : x ≠ v' := fun h => h5 (by rw [← h7, h, c2])
        obtain ⟨h8, h9⟩ := other x h6 hxC hxv
        exact ⟨h8, h9 ▸ h7⟩
      · rintro ⟨h6, h7⟩
        obtain ⟨b1, b2, b3⟩ := back x h6
        exact ⟨b1, by rw [(other x b1 b2 b3).2]; exact h7⟩
    have closed : ∀ x ∈ C, ∃ y ∈ C, Fav P (grp e I) x y := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨y, mem_insert_of_mem hy, hf⟩
      · obtain ⟨z, hz, hz'⟩ := hcl x hx
        exact ⟨z, mem_insert_of_mem hz, hz'⟩
    have first : ∀ l, l ≠ l₀ → NoBlock P (part c (grp e I) l₀) (part c (grp e I) l) := by
      intro l h4
      refine noBlock_of_closed (R := grp e I) ?_ (filter_subset _ _) (disjoint_part h4.symm)
      rw [p1]; exact closed
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxC : x ∈ C
      · rw [c1 hxC]; exact mem_union_left _ hl₀
      by_cases hxv : x = v'
      · rw [hxv, c2]; exact mem_union_right _ ht₀
      obtain ⟨h4, h5⟩ := other x hx hxC hxv
      rw [h5]
      exact union_subset_union (erase_subset _ _) (erase_subset _ _) (a1 x h4)
    · intro l hl
      by_cases h4 : l = l₀
      · rw [h4, p1, hC, card_insert_of_notMem hvC, card_grp fun i hi => hI i (hT hi), hcT]
        omega
      by_cases h5 : l = t₀
      · rw [h5, p2, card_singleton, hU t₀ ht₀]
      rw [p3 l h4 h5]
      refine a2 l ?_
      rcases mem_union.1 hl with h | h
      · exact mem_union_left _ (mem_erase.2 ⟨h4, h⟩)
      · exact mem_union_right _ (mem_erase.2 ⟨h5, h⟩)
    · intro l hl l' hl' hll
      by_cases h4 : l = l₀
      · rw [h4]; exact first l' (h4 ▸ hll.symm)
      by_cases h5 : l' = l₀
      · rw [h5]; exact (first l h4).symm
      have h6 : ∀ l ∈ Q, l ≠ t₀ := by
        rintro l hl rfl; exact disjoint_left.1 hQU hl ht₀
      rw [p3 l h4 (h6 l hl), p3 l' h5 (h6 l' hl')]
      exact a3 l (mem_erase.2 ⟨h4, hl⟩) l' (mem_erase.2 ⟨h5, hl'⟩) hll

/-- Odd cliques and cliques of size one, filled with the pairs from the number `a` on. -/
theorem seats_odd (he : PairOrder P e) {Q U : Finset L} (hQU : Disjoint Q U)
    (hQ : ∀ l ∈ Q, Odd (size l) ∧ 3 ≤ size l) (hU : ∀ l ∈ U, size l = 1) (hqu : #Q ≤ #U + 2)
    {a : ℕ} (hs : 2 * a + ∑ l ∈ Q, size l + #U = Fintype.card A) :
    Seats P size Q (Q ∪ U) (rest e a) := by
  have cR := card_rest (e := e) (a := a) (by omega)
  have sumU : ∑ l ∈ U, size l = #U := by rw [sum_congr rfl hU, card_eq_sum_ones]
  by_cases h1 : #Q ≤ 1
  · -- at most one clique with more than one seat
    have h2 : ∑ l, (if l ∈ Q ∪ U then size l else 0) = #(rest e a) := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_union hQU, sumU, cR]
      omega
    obtain ⟨c, hc, -⟩ := serial_choice (fun (_ : A) (_ : L) => 0) (rest e a) _ h2
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x hx
      have h3 : 0 < #{u ∈ rest e a | c u = c x} := card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
      rw [hc] at h3
      split_ifs at h3 with h4
      · exact h4
      · omega
    · intro l hl
      rw [part, hc, ite_eq_left hl]
    · intro l hl l' hl' hll
      exact absurd (card_le_one.1 h1 l hl l' hl') hll
  obtain ⟨m, hm⟩ : 2 ∣ ∑ l ∈ Q, size l + #Q := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine dvd_sum fun l hl => ?_
    obtain ⟨⟨k, hk⟩, -⟩ := hQ l hl
    exact ⟨k + 1, by omega⟩
  obtain ⟨U₀, hU₀, hcU⟩ := exists_subset_card_eq (s := U) (n := #Q - 2) (by omega)
  have hI : ∀ i ∈ Ico a (a + (m - 1)), 2 * i + 1 < Fintype.card A := by
    intro i hi
    have := mem_Ico.1 hi
    omega
  obtain ⟨c₀, a1, a2, a3⟩ := seats_pairs (size := size) he (#Q - 2) (Ico a (a + (m - 1))) Q U₀ hI
    (hQU.mono_right hU₀) hQ (fun l hl => hU l (hU₀ hl)) (by omega) hcU
    (by rw [Nat.card_Ico]; omega)
  have h2 : ∑ l, (if l ∈ U \ U₀ then 1 else 0) = #(rest e (a + (m - 1))) := by
    rw [sum_ite_mem_card, card_sdiff_of_subset hU₀, card_rest (by omega)]
    omega
  obtain ⟨g, hg, -⟩ := serial_choice (fun (_ : A) (_ : L) => 0) _ _ h2
  let c : A → L := fun x => if pairNo e x < a + (m - 1) then c₀ x else g x
  have c1 : ∀ {x}, pairNo e x < a + (m - 1) → c x = c₀ x := fun h => ite_eq_left h
  have c2 : ∀ {x}, ¬ pairNo e x < a + (m - 1) → c x = g x := fun h => ite_eq_right h
  have in1 : ∀ x ∈ rest e a, pairNo e x < a + (m - 1) → x ∈ grp e (Ico a (a + (m - 1))) :=
    fun x hx h => mem_grp.2 (mem_Ico.2 ⟨mem_rest.1 hx, h⟩)
  have in2 : ∀ x, ¬ pairNo e x < a + (m - 1) → g x ∈ U \ U₀ := by
    intro x h
    have h3 : 0 < #{u ∈ rest e (a + (m - 1)) | g u = g x} :=
      card_pos.2 ⟨x, mem_filter.2 ⟨mem_rest.2 (not_lt.1 h), rfl⟩⟩
    rw [hg] at h3
    split_ifs at h3 with h4
    · exact h4
    · omega
  have p1 : ∀ l ∈ Q ∪ U₀, part c (rest e a) l = part c₀ (grp e (Ico a (a + (m - 1)))) l := by
    intro l hl
    ext x
    rw [mem_part, mem_part]
    constructor
    · rintro ⟨h3, h4⟩
      by_cases hx : pairNo e x < a + (m - 1)
      · exact ⟨in1 x h3 hx, by rw [← c1 hx]; exact h4⟩
      · have h5 := mem_sdiff.1 (in2 x hx)
        rw [← c2 hx, h4] at h5
        rcases mem_union.1 hl with h | h
        · exact absurd h5.1 (disjoint_left.1 hQU h)
        · exact absurd h h5.2
    · rintro ⟨h3, h4⟩
      have h5 := mem_Ico.1 (mem_grp.1 h3)
      exact ⟨mem_rest.2 h5.1, by rw [c1 h5.2]; exact h4⟩
  have p2 : ∀ l ∈ U \ U₀, part c (rest e a) l = {x ∈ rest e (a + (m - 1)) | g x = l} := by
    intro l hl
    ext x
    rw [mem_part, mem_filter, mem_rest, mem_rest]
    constructor
    · rintro ⟨h3, h4⟩
      by_cases hx : pairNo e x < a + (m - 1)
      · have h5 := a1 x (mem_grp.2 (mem_Ico.2 ⟨h3, hx⟩))
        rw [← c1 hx, h4] at h5
        obtain ⟨h6, h7⟩ := mem_sdiff.1 hl
        rcases mem_union.1 h5 with h | h
        · exact absurd h6 (disjoint_left.1 hQU h)
        · exact absurd h h7
      · exact ⟨not_lt.1 hx, by rw [← c2 hx]; exact h4⟩
    · rintro ⟨h3, h4⟩
      exact ⟨by omega, by rw [c2 (not_lt.2 h3)]; exact h4⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro x hx
    by_cases h : pairNo e x < a + (m - 1)
    · rw [c1 h]
      exact union_subset_union_right hU₀ (a1 x (in1 x hx h))
    · rw [c2 h]
      exact mem_union_right _ (mem_sdiff.1 (in2 x h)).1
  · intro l hl
    by_cases h : l ∈ Q ∪ U₀
    · rw [p1 l h]; exact a2 l h
    · rw [mem_union, not_or] at h
      have h3 : l ∈ U := (mem_union.1 hl).resolve_left h.1
      have h4 : l ∈ U \ U₀ := mem_sdiff.2 ⟨h3, h.2⟩
      rw [p2 l h4, hg, ite_eq_left h4, hU l h3]
  · intro l hl l' hl' hll
    rw [p1 l (mem_union_left _ hl), p1 l' (mem_union_left _ hl')]
    exact a3 l hl l' hl' hll

/-- Cliques of even size are filled first. -/
theorem seats_all (he : PairOrder P e) {Q U : Finset L} (hQU : Disjoint Q U)
    (hQ : ∀ l ∈ Q, Odd (size l) ∧ 3 ≤ size l) (hU : ∀ l ∈ U, size l = 1) (hqu : #Q ≤ #U + 2)
    (E : Finset L) : (∀ l ∈ E, Even (size l)) → Disjoint E (Q ∪ U) →
    ∀ a, 2 * a + ∑ l ∈ E, size l + ∑ l ∈ Q, size l + #U = Fintype.card A →
      Seats P size (E ∪ Q) (E ∪ (Q ∪ U)) (rest e a) := by
  induction E using Finset.induction_on with
  | empty =>
    intro _ _ a hs
    rw [empty_union, empty_union]
    exact seats_odd he hQU hQ hU hqu (by rw [sum_empty] at hs; omega)
  | insert l₀ E hl₀ ih =>
    intro hE hd a hs
    rw [sum_insert hl₀] at hs
    obtain ⟨m, hm⟩ := hE l₀ (mem_insert_self _ _)
    rw [disjoint_insert_left] at hd
    obtain ⟨c', a1, a2, a3⟩ := ih (fun l hl => hE l (mem_insert_of_mem hl)) hd.2 (a + m) (by omega)
    let c : A → L := fun x => if pairNo e x < a + m then l₀ else c' x
    have c1 : ∀ {x}, pairNo e x < a + m → c x = l₀ := fun h => ite_eq_left h
    have c2 : ∀ {x}, ¬ pairNo e x < a + m → c x = c' x := fun h => ite_eq_right h
    have hnot : l₀ ∉ E ∪ (Q ∪ U) := by
      rw [mem_union, not_or]; exact ⟨hl₀, hd.1⟩
    have p1 : part c (rest e a) l₀ = grp e (Ico a (a + m)) := by
      ext x
      rw [mem_part, mem_rest, mem_grp, mem_Ico]
      constructor
      · rintro ⟨h3, h4⟩
        refine ⟨h3, ?_⟩
        by_contra h
        rw [c2 h] at h4
        exact hnot (h4 ▸ a1 x (mem_rest.2 (not_lt.1 h)))
      · exact fun h => ⟨h.1, c1 h.2⟩
    have p2 : ∀ l, l ≠ l₀ → part c (rest e a) l = part c' (rest e (a + m)) l := by
      intro l hl
      ext x
      rw [mem_part, mem_part, mem_rest, mem_rest]
      constructor
      · rintro ⟨h3, h4⟩
        have h : ¬ pairNo e x < a + m := fun h => hl (by rw [← h4, c1 h])
        exact ⟨not_lt.1 h, by rw [← c2 h]; exact h4⟩
      · rintro ⟨h3, h4⟩
        exact ⟨by omega, by rw [c2 (not_lt.2 h3)]; exact h4⟩
    have hI : ∀ i ∈ Ico a (a + m), 2 * i + 1 < Fintype.card A := by
      intro i hi
      have := mem_Ico.1 hi
      omega
    have first : ∀ l, l ≠ l₀ → NoBlock P (part c (rest e a) l₀) (part c (rest e a) l) := by
      intro l hl x hx y _ hb
      obtain ⟨⟨n, hn, hb'⟩, -⟩ := hb
      rw [p1] at hx hb'
      rw [p2 l hl] at hn
      have h3 := mem_grp.1 hx
      obtain ⟨x', h4, h5, -⟩ := exists_partner (hI _ h3)
      have h6 := mem_rest.1 (mem_part.1 (mem_of_mem_erase hn)).1
      refine not_both (hb' x' (mem_erase.2 ⟨h4.symm, mem_grp.2 (h5 ▸ h3)⟩)) (he x x' n h4 h5 ?_)
      have := (mem_Ico.1 h3).2
      simp only [pairNo] at this h6
      omega
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x hx
      rw [insert_union]
      by_cases h : pairNo e x < a + m
      · rw [c1 h]; exact mem_insert_self _ _
      · rw [c2 h]; exact mem_insert_of_mem (a1 x (mem_rest.2 (not_lt.1 h)))
    · intro l hl
      by_cases h : l = l₀
      · rw [h, p1, card_grp hI, Nat.card_Ico]; omega
      · rw [p2 l h]
        rw [insert_union] at hl
        exact a2 l ((mem_insert.1 hl).resolve_left h)
    · intro l hl l' hl' hll
      rw [insert_union] at hl hl'
      by_cases h : l = l₀
      · rw [h]; exact first l' (h ▸ hll.symm)
      by_cases h' : l' = l₀
      · rw [h']; exact (first l h).symm
      rw [p2 l h, p2 l' h']
      exact a3 l ((mem_insert.1 hl).resolve_left h) l' ((mem_insert.1 hl').resolve_left h') hll

end seating

/-! ### The theorem -/

section main
variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L] {P : Profile A}

/-- A comparison rule is best-compatible if `x` never prefers the nonempty set `N` to `O` when `O`
contains an agent that is better for `x` than all members of `N`. -/
def BestCompatible (R : Rule A) : Prop :=
  ∀ P x (N O : Finset A), N.Nonempty → (∃ b ∈ O, ∀ a ∈ N, Prefers P x b a) → ¬ R P x N O

omit [Fintype A] [DecidableEq A] in
theorem bestOnly_bestCompatible : BestCompatible (BestOnly (A := A)) := by
  rintro P x N O - ⟨b, hb, h⟩ ⟨a, ha, h'⟩
  exact lt_asymm (h a ha) (h' b hb)

omit [Fintype A] [DecidableEq A] in
theorem rs_bestCompatible : BestCompatible (RS (A := A)) := by
  rintro P x N O - ⟨b, hb, h⟩ h'
  have h1 : 0 < #{o ∈ O | P.rank x o ≤ P.rank x b} :=
    card_pos.2 ⟨b, mem_filter.2 ⟨hb, le_rfl⟩⟩
  obtain ⟨a, ha⟩ := card_pos.1 (h1.trans_le (h' b hb))
  obtain ⟨haN, hab⟩ := mem_filter.1 ha
  exact lt_asymm (h a haN) hab

omit [Fintype A] [DecidableEq A] in
theorem fg_bestCompatible : BestCompatible (FG (A := A)) := by
  rintro P x N O ⟨a, ha⟩ ⟨b, hb, h⟩ h'
  exact lt_asymm (h a ha) (h' a ha b hb)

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

variable [Fintype L]

/-- If the cliques of odd size at least three outnumber the cliques of size one by at most two,
every IMB profile has a partition with the given sizes that is best-only-stable, and stable for
every best-compatible rule. -/
theorem best_only_threshold_exists (hP : IMB P) (size : L → ℕ)
    (hsum : ∑ l, size l = Fintype.card A)
    (h : #{l | Odd (size l) ∧ 3 ≤ size l} ≤ #{l | size l = 1} + 2) :
    ∃ c : A → L, HasSizes c size ∧ Stable P BestOnly c ∧
      ∀ R : Rule A, BestCompatible R → Stable P R c := by
  rcases isEmpty_or_nonempty L with hL | hL
  · have h0 : Fintype.card A = 0 := by rw [← hsum]; simp
    have : IsEmpty A := Fintype.card_eq_zero_iff.1 h0
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, fun _ _ => isEmptyElim⟩
  obtain ⟨e, he⟩ := hP
  set Q : Finset L := {l | Odd (size l) ∧ 3 ≤ size l} with hQ
  set U : Finset L := {l | size l = 1} with hU
  set E : Finset L := {l | Even (size l)} with hE
  have mQ : ∀ {l}, l ∈ Q ↔ Odd (size l) ∧ 3 ≤ size l := by simp [hQ]
  have mU : ∀ {l}, l ∈ U ↔ size l = 1 := by simp [hU]
  have mE : ∀ {l}, l ∈ E ↔ Even (size l) := by simp [hE]
  have d1 : Disjoint Q U := disjoint_left.2 fun l h1 h2 => by
    have := (mQ.1 h1).2
    have := mU.1 h2
    omega
  have d2 : Disjoint E (Q ∪ U) := disjoint_left.2 fun l h1 h2 => by
    have h3 := Nat.not_odd_iff_even.2 (mE.1 h1)
    rcases mem_union.1 h2 with h2 | h2
    · exact h3 (mQ.1 h2).1
    · exact h3 (by rw [mU.1 h2]; decide)
  have hall : E ∪ (Q ∪ U) = univ := by
    rw [eq_univ_iff_forall]
    intro l
    rw [mem_union, mem_union, mQ, mU, mE]
    rcases Nat.even_or_odd (size l) with h1 | h1
    · exact Or.inl h1
    · obtain ⟨k, hk⟩ := h1
      by_cases h2 : size l = 1
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl ⟨⟨k, hk⟩, by omega⟩)
  have hs : 2 * 0 + ∑ l ∈ E, size l + ∑ l ∈ Q, size l + #U = Fintype.card A := by
    rw [← hsum, ← hall, sum_union d2, sum_union d1, sum_congr rfl fun l hl => mU.1 hl,
      ← card_eq_sum_ones]
    omega
  obtain ⟨c, -, h2, h3⟩ := seats_all he d1 (fun l => mQ.1) (fun l => mU.1) h E (fun l => mE.1) d2 0 hs
  have hpart : ∀ l, part c (rest e 0) l = clique c l := by
    intro l; ext x; simp [part, rest, clique]
  have hsize : HasSizes c size := fun l => by
    rw [← hpart]; exact h2 l (by rw [hall]; exact mem_univ l)
  have hbest : Stable P BestOnly c := by
    rintro x y ⟨h0, h4, h5, h6, h7⟩
    have big : ∀ x, (mates c x).Nonempty → c x ∈ E ∪ Q := by
      intro x hx
      have h8 := mem_univ (c x)
      rw [← hall, ← union_assoc, mem_union] at h8
      refine h8.resolve_right fun h9 => ?_
      have h10 := card_pos.2 hx
      rw [mates, card_erase_of_mem (by simp [clique]), hsize, mU.1 h9] at h10
      omega
    have h8 := h3 _ (big x h4) _ (big y h5) h0
    rw [hpart, hpart] at h8
    exact h8 x (by simp [clique]) y (by simp [clique]) ⟨h6, h7⟩
  exact ⟨c, hsize, hbest, fun R hR => hbest.of_bestOnly hR⟩

/-- With at most eight agents every IMB profile has an RS-stable partition for every list of
clique sizes. -/
theorem rs_exists_of_card_le_eight (hP : IMB P) (hA : Fintype.card A ≤ 8) (size : L → ℕ)
    (hsum : ∑ l, size l = Fintype.card A) : ∃ c : A → L, HasSizes c size ∧ Stable P RS c := by
  have h1 : 3 * #{l | Odd (size l) ∧ 3 ≤ size l} ≤ ∑ l, size l := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact (sum_le_sum fun l hl => (mem_filter.1 hl).2.2).trans
      (sum_le_sum_of_subset (subset_univ _))
  obtain ⟨c, h2, -, h3⟩ := best_only_threshold_exists hP size hsum (by omega)
  exact ⟨c, h2, h3 RS rs_bestCompatible⟩

end main

end Tables

#print axioms Tables.two_odd
#print axioms Tables.cut
#print axioms Tables.bestOnly_bestCompatible
#print axioms Tables.rs_bestCompatible
#print axioms Tables.fg_bestCompatible
#print axioms Tables.Stable.of_bestOnly
#print axioms Tables.best_only_threshold_exists
#print axioms Tables.rs_exists_of_card_le_eight
