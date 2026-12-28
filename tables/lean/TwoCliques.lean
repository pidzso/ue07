import Mathlib

/-!
Two cliques of equal size: if no way to complete a closed set of `s - 1` agents to a clique of
size `s` gives an RS-stable partition, the favourite map permutes the other agents, and all its
cycles there have length at least three.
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

/-! ### The comparison of whole sets and what a swap does -/

section basics
variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L] {P : Profile A} {c : A → L}

omit [DecidableEq A] in
theorem mem_clique {x : A} {l : L} : x ∈ clique c l ↔ c x = l := by simp [clique]

theorem mem_mates {x z : A} : z ∈ mates c x ↔ z ≠ x ∧ c z = c x := by simp [mates, clique]

/-- After the swap of `x` and `y` the agent `x` has the former neighbours of `y`. -/
theorem mates_trade_left {x y : A} (h : c x ≠ c y) : mates (trade c x y) x = mates c y := by
  ext z
  simp only [mem_mates, trade, Equiv.swap_apply_left]
  by_cases hx : z = x
  · subst hx; simp [h]
  by_cases hy : z = y
  · subst hy; simp [hx, h]
  · simp [hx, hy, Equiv.swap_apply_of_ne_of_ne hx hy]

theorem mates_trade_right {x y : A} (h : c x ≠ c y) : mates (trade c x y) y = mates c x := by
  have h1 : trade c x y = trade c y x := by unfold trade; rw [Equiv.swap_comm]
  rw [h1, mates_trade_left h.symm]

omit [Fintype A] [DecidableEq A] in
/-- A set that is better under RS has a member that is better than all members of the other. -/
theorem RS.bestOnly {x : A} {N O : Finset A} (hO : O.Nonempty) (h : RS P x N O) :
    BestOnly P x N O := by
  obtain ⟨b, hb, hmin⟩ := O.exists_min_image (P.rank x) hO
  have h1 : 0 < #{o ∈ O | P.rank x o ≤ P.rank x b} :=
    card_pos.2 ⟨b, mem_filter.2 ⟨hb, le_rfl⟩⟩
  obtain ⟨a, ha⟩ := card_pos.1 (h1.trans_le (h b hb))
  obtain ⟨haN, hab⟩ := mem_filter.1 ha
  exact ⟨a, haN, fun b' hb' => lt_of_lt_of_le hab (hmin b' hb')⟩

omit [Fintype A] [DecidableEq A] in
/-- RS in the words of its definition for sets of any size: with the ranks of the members of `N`
and of `O` in increasing order, `N` is at least as large as `O` and for each `i` the `i`-th rank
of `N` is smaller than the `i`-th rank of `O`. -/
theorem rs_iff_sorted {x : A} {N O : Finset A} : RS P x N O ↔
    ∃ h : #O ≤ #N, ∀ i : Fin #O,
      (N.map ⟨P.rank x, P.inj x⟩).orderEmbOfFin (card_map _) (Fin.castLE h i) <
        (O.map ⟨P.rank x, P.inj x⟩).orderEmbOfFin (card_map _) i := by
  -- the number of elements of a set of numbers below a bound
  have cnt : ∀ (S : Finset ℕ) (k : ℕ) (hS : #S = k) (r : ℕ),
      #{a ∈ S | a < r} = #{i : Fin k | S.orderEmbOfFin hS i < r} := by
    intro S k hS r
    rw [← card_map (S.orderEmbOfFin hS).toEmbedding]
    congr 1
    ext a
    simp only [mem_filter, mem_map, mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, rfl⟩ : a ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [range_orderEmbOfFin]; exact h1
      exact ⟨i, h2, rfl⟩
    · rintro ⟨i, h1, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, h1⟩
  set N' := N.map ⟨P.rank x, P.inj x⟩ with hN'
  set O' := O.map ⟨P.rank x, P.inj x⟩ with hO'
  have cN : #N' = #N := card_map _
  have cO : #O' = #O := card_map _
  have fN : ∀ r, #{a ∈ N | P.rank x a < r} = #{a ∈ N' | a < r} := by
    intro r; rw [hN', filter_map, card_map]; rfl
  have fO : ∀ r, #{a ∈ O | P.rank x a ≤ r} = #{a ∈ O' | a < r + 1} := by
    intro r; rw [hO', filter_map, card_map]
    congr 1
  have hle : ∀ i : Fin #O, #{a ∈ O' | a < O'.orderEmbOfFin cO i + 1} = i.val + 1 := by
    intro i
    rw [cnt O' _ cO]
    have : ({j : Fin #O | O'.orderEmbOfFin cO j < O'.orderEmbOfFin cO i + 1} : Finset _) =
        Finset.Iic i := by
      ext j; simp
    rw [this, Fin.card_Iic]
  constructor
  · intro h
    have h' : ∀ i : Fin #O, i.val + 1 ≤ #{j : Fin #N | N'.orderEmbOfFin cN j <
        O'.orderEmbOfFin cO i} := by
      intro i
      obtain ⟨b, hb, eb⟩ := mem_map.1 (orderEmbOfFin_mem O' cO i)
      have h1 := h b hb
      simp only [Function.Embedding.coeFn_mk] at eb
      unfold Prefers at h1
      rw [fO, fN, eb, hle, cnt N' _ cN] at h1
      exact h1
    have hcard : #O ≤ #N := by
      rcases Nat.eq_zero_or_pos #O with h0 | h0
      · omega
      · have h1 := h' ⟨#O - 1, by omega⟩
        have h2 := card_le_univ ({j : Fin #N | N'.orderEmbOfFin cN j <
          O'.orderEmbOfFin cO ⟨#O - 1, by omega⟩} : Finset _)
        rw [Fintype.card_fin] at h2
        simp only at h1
        omega
    refine ⟨hcard, fun i => ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 := h' i
    have h2 : ({j : Fin #N | N'.orderEmbOfFin cN j < O'.orderEmbOfFin cO i} : Finset _) ⊆
        Finset.Iio (Fin.castLE hcard i) := by
      intro j hj
      rw [mem_Iio]
      have h3 := lt_of_lt_of_le (mem_filter.1 hj).2 hcon
      exact (N'.orderEmbOfFin cN).lt_iff_lt.1 h3
    have h3 := card_le_card h2
    rw [Fin.card_Iio] at h3
    simp only [Fin.val_castLE] at h3
    omega
  · rintro ⟨hcard, h⟩ b hb
    obtain ⟨i, hi⟩ : P.rank x b ∈ Set.range (O'.orderEmbOfFin cO) := by
      rw [range_orderEmbOfFin]; exact mem_coe.2 (mem_map.2 ⟨b, hb, rfl⟩)
    unfold Prefers
    rw [fO, fN, ← hi, hle, cnt N' _ cN]
    have h2 : Finset.Iic (Fin.castLE hcard i) ⊆
        ({j : Fin #N | N'.orderEmbOfFin cN j < O'.orderEmbOfFin cO i} : Finset _) := by
      intro j hj
      rw [mem_Iic] at hj
      exact mem_filter.2 ⟨mem_univ _,
        lt_of_le_of_lt ((N'.orderEmbOfFin cN).monotone hj) (h i)⟩
    have h3 := card_le_card h2
    rw [Fin.card_Iic] at h3
    simpa using h3

end basics

/-! ### The favourite map -/

section favourites
variable {A : Type*} [Fintype A] [DecidableEq A] {P : Profile A} {f : A → A} {S : Finset A}

/-- `f x` is the favourite of `x` among all other agents, for every agent `x`. -/
def IsFavourite (P : Profile A) (f : A → A) : Prop :=
  ∀ x, f x ≠ x ∧ ∀ y, y ≠ x → y ≠ f x → Prefers P x (f x) y

theorem exists_favourite (P : Profile A) (h : 2 ≤ Fintype.card A) : ∃ f, IsFavourite P f := by
  have h1 : ∀ x : A, ∃ y, y ≠ x ∧ ∀ z, z ≠ x → z ≠ y → Prefers P x y z := by
    intro x
    obtain ⟨y, hy, hmin⟩ := (univ.erase x).exists_min_image (P.rank x)
      (card_pos.1 (by rw [card_erase_of_mem (mem_univ x), card_univ]; omega))
    exact ⟨y, ne_of_mem_erase hy, fun z hz hzy =>
      lt_of_le_of_ne (hmin z (mem_erase.2 ⟨hz, mem_univ z⟩)) fun e => hzy (P.inj x e).symm⟩
  choose f hf using h1
  exact ⟨f, hf⟩

/-- The partition into `S + y` (label `true`) and all other agents (label `false`). -/
def split (S : Finset A) (y : A) : A → Bool := fun z => decide (z ∈ insert y S)

theorem split_sizes {s : ℕ} {y : A} (hs : 1 ≤ s) (hA : Fintype.card A = 2 * s) (hS : #S = s - 1)
    (hy : y ∉ S) : HasSizes (split S y) (fun _ => s) := by
  have h1 : clique (split S y) true = insert y S := by ext z; simp [clique, split]
  have h2 : clique (split S y) false = (insert y S)ᶜ := by ext z; simp [clique, split]
  have h3 : #(insert y S) = s := by rw [card_insert_of_notMem hy]; omega
  rintro (_ | _)
  · change #(clique (split S y) false) = s
    rw [h2, card_compl, h3]; omega
  · rw [h1, h3]

/-- A swap that blocks is a swap of `y` with some `w` outside. -/
theorem exists_swap (hf : IsFavourite P f) (hcl : ∀ x ∈ S, f x ∈ S) {y : A} (hy : y ∉ S)
    (h : ¬ Stable P RS (split S y)) :
    ∃ w, w ∉ S ∧ w ≠ y ∧ (∃ z, z ∉ S ∧ z ≠ y ∧ z ≠ w ∧ ∀ s ∈ S, Prefers P y z s) ∧
      ∃ s ∈ S, ∀ z, z ∉ S → z ≠ y → z ≠ w → Prefers P w s z := by
  -- the agent of the block that sits with `S` is `y`
  have main : ∀ a w, a ∈ insert y S → w ∉ insert y S → Blocks P RS (split S y) a w →
      a = y ∧ (∃ z, z ∉ S ∧ z ≠ y ∧ z ≠ w ∧ ∀ s ∈ S, Prefers P y z s) ∧
      ∃ s ∈ S, ∀ z, z ∉ S → z ≠ y → z ≠ w → Prefers P w s z := by
    rintro a w ha hw ⟨-, h1, h2, h3, h4⟩
    have ma : ∀ z, z ∈ mates (split S y) a ↔ z ≠ a ∧ z ∈ insert y S := by
      intro z
      have : split S y a = true := by simp only [split, ha, decide_true]
      rw [mem_mates, this]; simp only [split, decide_eq_true_eq]
    have mw : ∀ z, z ∈ mates (split S y) w ↔ z ≠ w ∧ z ∉ insert y S := by
      intro z
      have : split S y w = false := by simp only [split, hw, decide_false]
      rw [mem_mates, this]; simp only [split, decide_eq_false_iff_not]
    obtain ⟨z, hz, hz'⟩ := RS.bestOnly h1 h3
    obtain ⟨s, hs, hs'⟩ := RS.bestOnly h2 h4
    rw [mw] at hz
    rw [ma] at hs
    have hay : a = y := by
      by_contra hne
      have haS : a ∈ S := (mem_insert.1 ha).resolve_left hne
      have h5 := hz' (f a) ((ma _).2 ⟨(hf a).1, mem_insert_of_mem (hcl a haS)⟩)
      have h6 := (hf a).2 z (fun e => hz.2 (e ▸ ha))
        (fun e => hz.2 (e ▸ mem_insert_of_mem (hcl a haS)))
      exact absurd h5 (not_lt.2 (le_of_lt h6))
    subst hay
    have hz2 := hz.2
    rw [mem_insert, not_or] at hz2
    refine ⟨rfl, ⟨z, hz2.2, hz2.1, hz.1, fun t ht => hz' t ((ma t).2 ⟨?_, mem_insert_of_mem ht⟩)⟩,
      s, (mem_insert.1 hs.2).resolve_left hs.1, fun t ht hta htw => hs' t ((mw t).2 ⟨htw, ?_⟩)⟩
    · rintro rfl; exact hy ht
    · rw [mem_insert, not_or]; exact ⟨hta, ht⟩
  unfold Stable at h
  push Not at h
  obtain ⟨a, w, hb⟩ := h
  have hne := hb.1
  have hsymm : Blocks P RS (split S y) w a := ⟨hb.1.symm, hb.2.2.1, hb.2.1, hb.2.2.2.2, hb.2.2.2.1⟩
  have fin : ∀ a w, a ∈ insert y S → w ∉ insert y S → Blocks P RS (split S y) a w →
      ∃ w, w ∉ S ∧ w ≠ y ∧ (∃ z, z ∉ S ∧ z ≠ y ∧ z ≠ w ∧ ∀ s ∈ S, Prefers P y z s) ∧
      ∃ s ∈ S, ∀ z, z ∉ S → z ≠ y → z ≠ w → Prefers P w s z := by
    intro a w ha hw hb
    have hw' := hw
    rw [mem_insert, not_or] at hw'
    exact ⟨w, hw'.2, hw'.1, (main a w ha hw hb).2⟩
  by_cases ha : a ∈ insert y S <;> by_cases hw : w ∈ insert y S
  · exact absurd (by simp only [split, ha, hw]) hne
  · exact fin a w ha hw hb
  · exact fin w a hw ha hsymm
  · exact absurd (by simp only [split, ha, hw]) hne

/-- Let `2 s` agents have arbitrary strict rankings, `s ≥ 3`, let `f` be the favourite map, and
let `S` be a set of `s - 1` agents each of which has its favourite in `S`. If for no agent `y`
outside `S` the partition into `S + y` and the other agents is RS-stable, then `f` maps the set of
the agents outside `S` onto itself, one to one, and each of its cycles there has length at least
three. -/
theorem two_cliques_cycle_lemma {s : ℕ} (hs : 3 ≤ s) (hA : Fintype.card A = 2 * s)
    (hf : IsFavourite P f) (hS : #S = s - 1) (hcl : ∀ x ∈ S, f x ∈ S)
    (hno : ∀ y ∉ S, ¬ Stable P RS (split S y)) :
    (∀ y ∉ S, HasSizes (split S y) (fun _ => s)) ∧
      Set.BijOn f {x | x ∉ S} {x | x ∉ S} ∧ ∀ x ∉ S, 3 ≤ Function.minimalPeriod f x := by
  refine ⟨fun y hy => split_sizes (by omega) hA hS hy, ?_⟩
  have hg : ∀ y, ∃ w, y ∉ S → w ∉ S ∧ w ≠ y ∧
      (∃ z, z ∉ S ∧ z ≠ y ∧ z ≠ w ∧ ∀ s ∈ S, Prefers P y z s) ∧
      ∃ s ∈ S, ∀ z, z ∉ S → z ≠ y → z ≠ w → Prefers P w s z := by
    intro y
    by_cases hy : y ∈ S
    · exact ⟨y, fun h => absurd hy h⟩
    · obtain ⟨w, hw⟩ := exists_swap hf hcl hy (hno y hy)
      exact ⟨w, fun _ => hw⟩
  choose g hg using hg
  have asymm : ∀ {x p q : A}, Prefers P x p q → ¬ Prefers P x q p := fun h h' => lt_asymm h h'
  have fg : ∀ y ∉ S, f (g y) = y := by
    intro y hy
    obtain ⟨h1, h2, -, s₀, hs₀, h3⟩ := hg y hy
    obtain ⟨-, -, ⟨z, hz1, hz2, hz3, h4⟩, -⟩ := hg (g y) h1
    obtain ⟨h5, h6⟩ := hf (g y)
    have h7 : f (g y) ∉ S := fun h =>
      asymm (h4 _ h) (h6 z hz2 fun e => hz1 (e ▸ h))
    by_contra hne
    exact asymm (h3 _ h7 hne h5) (h6 s₀ (fun e => h1 (e ▸ hs₀)) fun e => h7 (e ▸ hs₀))
  have gg : ∀ y ∉ S, g (g y) ≠ y := by
    intro y hy e
    obtain ⟨h1, h2, -, s₀, hs₀, h3⟩ := hg y hy
    obtain ⟨-, -, ⟨z, hz1, hz2, hz3, h4⟩, -⟩ := hg (g y) h1
    rw [e] at hz3
    exact asymm (h4 s₀ hs₀) (h3 z hz1 hz3 hz2)
  have gsurj : Set.SurjOn g (Sᶜ : Finset A) (Sᶜ : Finset A) := by
    refine surjOn_of_injOn_of_card_le g ?_ ?_ le_rfl
    · intro y hy
      have hy' : y ∉ S := by simpa using hy
      simpa using (hg y hy').1
    · intro y hy y' hy' e
      have h1 : y ∉ S := by simpa using hy
      have h2 : y' ∉ S := by simpa using hy'
      rw [← fg y h1, ← fg y' h2, e]
  have pre : ∀ x ∉ S, ∃ y ∉ S, g y = x := by
    intro x hx
    obtain ⟨y, hy, e⟩ := gsurj (show x ∈ ((Sᶜ : Finset A) : Set A) by simpa using hx)
    exact ⟨y, by simpa using hy, e⟩
  have maps : Set.MapsTo f {x | x ∉ S} {x | x ∉ S} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := pre x hx
    change f (g y) ∉ S
    rwa [fg y hy]
  have inj : Set.InjOn f {x | x ∉ S} := by
    intro x hx x' hx' e
    obtain ⟨y, hy, rfl⟩ := pre x hx
    obtain ⟨y', hy', rfl⟩ := pre x' hx'
    rw [fg y hy, fg y' hy'] at e
    rw [e]
  refine ⟨⟨maps, inj, fun y hy => ⟨g y, (hg y hy).1, fg y hy⟩⟩, ?_⟩
  intro x hx
  have h2 : f (f x) ≠ x := by
    obtain ⟨y, hy, rfl⟩ := pre x hx
    obtain ⟨y', hy', rfl⟩ := pre y hy
    rw [fg _ hy, fg _ hy']
    exact (gg y' hy').symm
  -- the orbit of `x` is periodic
  have hper : x ∈ Function.periodicPts f := by
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] x
    have aux : ∀ i j, i < j → f^[i] x = f^[j] x → x ∈ Function.periodicPts f := by
      intro i j hij e
      refine ⟨j - i, by omega, ?_⟩
      have h3 : f^[j] x = f^[i] (f^[j - i] x) := by
        rw [← Function.iterate_add_apply]; congr 2; omega
      rw [h3] at e
      exact (inj.iterate maps i hx (maps.iterate (j - i) hx) e).symm
    rcases lt_or_gt_of_ne hij with h | h
    · exact aux i j h e
    · exact aux j i h e.symm
  have h0 := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have h3 := Function.isPeriodicPt_minimalPeriod f x
  by_contra hlt
  have h4 : Function.minimalPeriod f x = 1 ∨ Function.minimalPeriod f x = 2 := by omega
  rcases h4 with h4 | h4
  · rw [h4] at h3; exact (hf x).1 h3
  · rw [h4] at h3; exact h2 h3

end favourites

end Tables

#print axioms Tables.mates_trade_left
#print axioms Tables.mates_trade_right
#print axioms Tables.rs_iff_sorted
#print axioms Tables.exists_favourite
#print axioms Tables.two_cliques_cycle_lemma
