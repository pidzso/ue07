import Mathlib

/-!
Which maps of favourites have one order of the path that is stable for every profile with these
favourites.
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

/-- The profile has the favourite map `f`: every agent `x` prefers `f x` to all other agents. -/
def HasFavourites {A : Type*} (P : Profile A) (f : A → A) : Prop :=
  ∀ x z, z ≠ x → z ≠ f x → Prefers P x (f x) z

/-- The order `σ` of the path (the agent at place `i` is `σ i`) is stable for every profile with
the favourite map `f`. -/
def UniversalOrder {A : Type*} [DecidableEq A] {n : ℕ} (f : A → A) (σ : Fin n ≃ A) : Prop :=
  ∀ P : Profile A, HasFavourites P f → Stable P (SimpleGraph.pathGraph n) σ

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

/-! ### Gains and favourites -/

section gains
variable {A : Type*} {P : Profile A} {f : A → A}

/-- An agent that loses its favourite does not gain. -/
theorem not_beats_of_favourite (hP : HasFavourites P f) {x : A} {N O : Set A}
    (hx : x ∉ N) (hO : f x ∈ O) (hN : f x ∉ N) : ¬ Beats P x N O := by
  rintro ⟨-, g, -, hm⟩
  obtain ⟨h1, h2⟩ := hm _ hO
  have h3 : g (f x) ≠ x := fun e => hx (e ▸ h1)
  have h4 : g (f x) ≠ f x := fun e => hN (e ▸ h1)
  exact absurd (hP x _ h3 h4) (not_lt.2 h2)

/-- At most one new neighbour does not beat two old ones. -/
theorem not_beats_of_subsingleton {x a b : A} {N O : Set A} (hab : a ≠ b) (ha : a ∈ O)
    (hb : b ∈ O) (hN : ∀ u ∈ N, ∀ v ∈ N, u = v) : ¬ Beats P x N O := by
  rintro ⟨-, g, hg, hm⟩
  exact hab (hg ha hb (hN _ (hm a ha).1 _ (hm b hb).1))

/-- One exchanged neighbour. -/
theorem beats_insert {x p q : A} {T : Set A} (hp : p ∉ T) (hq : q ∉ T) (hpq : p ≠ q)
    (h : P.rank x q ≤ P.rank x p) : Beats P x (insert q T) (insert p T) := by
  classical
  refine ⟨fun e => ?_, fun z => if z = p then q else z, ?_, ?_⟩
  · have : p ∈ insert q T := by rw [e]; exact Set.mem_insert _ _
    rcases this with h1 | h1
    · exact hpq h1
    · exact hp h1
  · rintro u hu v hv e
    by_cases h1 : u = p <;> by_cases h2 : v = p
    · rw [h1, h2]
    · simp only [h1, h2, ite_true, ite_false] at e
      rcases hv with hv | hv
      · exact absurd hv h2
      · exact absurd (e ▸ hv) hq
    · simp only [h1, h2, ite_true, ite_false] at e
      rcases hu with hu | hu
      · exact absurd hu h1
      · exact absurd (e ▸ hu) hq
    · simpa [h1, h2] using e
  · rintro o ho
    by_cases h1 : o = p
    · subst h1; simpa using h
    · rcases ho with ho | ho
      · exact absurd ho h1
      · simp [h1, ho]

/-- Rankings with given favourites in which two agents like one given agent each. -/
theorem exists_profile [Fintype A] (f : A → A) {x y p q p' q' : A} (hxy : x ≠ y)
    (hx : f x ≠ p) (hy : f y ≠ p') :
    ∃ P : Profile A, HasFavourites P f ∧ P.rank x q ≤ P.rank x p ∧ P.rank y q' ≤ P.rank y p' := by
  classical
  let e := Fintype.equivFin A
  let s : A → A := fun z => if z = x then q else if z = y then q' else f z
  let r : A → A → ℕ := fun z v => if v = f z then 0 else if v = s z then 1 else 2 + (e v).val
  have ri : ∀ z, Function.Injective (r z) := by
    intro z u v h
    simp only [r] at h
    by_cases h1 : u = f z <;> by_cases h2 : v = f z <;> by_cases h3 : u = s z <;>
      by_cases h4 : v = s z <;> simp only [h1, h2, h3, h4, ite_true, ite_false] at h ⊢ <;>
      first
        | (exfalso; split_ifs at h <;> omega)
        | (exact e.injective (Fin.ext (by omega)))
        | simp_all
  refine ⟨⟨r, ri⟩, ?_, ?_, ?_⟩
  · intro z v _ hv
    change r z (f z) < r z v
    simp only [r, hv, ite_true, ite_false]
    split_ifs <;> omega
  · change r x q ≤ r x p
    simp only [r, s, ite_true, Ne.symm hx, ite_false]
    split_ifs <;> omega
  · change r y q' ≤ r y p'
    simp only [r, s, ite_true, Ne.symm hy, ite_false, Ne.symm hxy]
    split_ifs <;> omega

/-- If two agents exchange one neighbour each and neither loses its favourite, then they block for
some profile with these favourites. -/
theorem not_universal [Fintype A] [DecidableEq A] {n : ℕ} {σ : Fin n ≃ A} {x y p q : A}
    {S T : Set A} (hxy : x ≠ y)
    (ox : nbhd (SimpleGraph.pathGraph n) σ x = insert p S)
    (nx : nbhd (SimpleGraph.pathGraph n) (trade σ x y) x = insert q S)
    (oy : nbhd (SimpleGraph.pathGraph n) σ y = insert q T)
    (ny : nbhd (SimpleGraph.pathGraph n) (trade σ x y) y = insert p T)
    (pS : p ∉ S) (qS : q ∉ S) (pT : p ∉ T) (qT : q ∉ T) (hpq : p ≠ q)
    (hx : f x ≠ p) (hy : f y ≠ q) : ¬ UniversalOrder f σ := by
  intro h
  obtain ⟨P, hP, h1, h2⟩ := exists_profile f (q := q) (q' := p) hxy hx hy
  refine h P hP x y ⟨hxy, ?_, ?_⟩
  · rw [ox, nx]; exact beats_insert pS qS hpq h1
  · rw [oy, ny]; exact beats_insert qT pT hpq.symm h2

end gains

/-! ### The marks -/

section marks
variable {A : Type*} [DecidableEq A] {n : ℕ} {f : A → A}

omit [DecidableEq A] in
theorem mem_old (σ : Fin n ≃ A) (i k : Fin n) :
    σ k ∈ nbhd (SimpleGraph.pathGraph n) σ (σ i) ↔ i.val + 1 = k.val ∨ k.val + 1 = i.val := by
  simp [nbhd, SimpleGraph.pathGraph_adj]

theorem mem_new_left (σ : Fin n ≃ A) {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    σ k ∈ nbhd (SimpleGraph.pathGraph n) (trade σ (σ i) (σ j)) (σ i) ↔
      (k.val = j.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
        (k.val ≠ i.val ∧ k.val ≠ j.val ∧ (j.val + 1 = k.val ∨ k.val + 1 = j.val)) := by
  rw [nbhd_trade_left _ _ (fun e => h (σ.injective e))]
  simp only [Set.mem_ofPred_eq, mem_old, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff, ne_eq]

theorem mem_new_right (σ : Fin n ≃ A) {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    σ k ∈ nbhd (SimpleGraph.pathGraph n) (trade σ (σ i) (σ j)) (σ j) ↔
      (k.val = i.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
        (k.val ≠ i.val ∧ k.val ≠ j.val ∧ (i.val + 1 = k.val ∨ k.val + 1 = i.val)) := by
  rw [trade_comm, mem_new_left σ h.symm]
  constructor <;> rintro (h | h) <;> omega

/-- An order `a_0, ..., a_(n-1)` is stable for every profile with the favourite map `f` iff one of
the two end agents has its neighbour as favourite and there is a place `c` such that every inner
agent left of `c` has its left neighbour as favourite and every inner agent right of `c` its right
neighbour. -/
theorem universal_iff_marks [Fintype A] (hn : 4 ≤ n) (σ : Fin n ≃ A) :
    UniversalOrder f σ ↔
      (f (σ ⟨0, by omega⟩) = σ ⟨1, by omega⟩ ∨
        f (σ ⟨n - 1, by omega⟩) = σ ⟨n - 2, by omega⟩) ∧
      ∃ c : ℕ, ∀ i : ℕ, ∀ h1 : 1 ≤ i, ∀ h2 : i + 1 < n,
        (i < c → f (σ ⟨i, by omega⟩) = σ ⟨i - 1, by omega⟩) ∧
        (c < i → f (σ ⟨i, by omega⟩) = σ ⟨i + 1, h2⟩) := by
  constructor
  · intro hU
    constructor
    · by_contra hcon
      push Not at hcon
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      refine not_universal (x := σ ⟨0, by omega⟩) (y := σ ⟨n - 1, by omega⟩)
        (p := σ ⟨1, by omega⟩) (q := σ ⟨n - 2, by omega⟩) (S := ∅) (T := ∅)
        (fun e => hne (σ.injective e)) ?_ ?_ ?_ ?_ (by simp) (by simp) (by simp) (by simp)
        ?_ hcon.1 hcon.2 hU
      · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
        simp only [mem_old, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
          EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
      · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
        have := k.isLt
        simp only [mem_new_left σ hne, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
          EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
      · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
        have := k.isLt
        simp only [mem_old, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
          EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
      · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
        have := k.isLt
        simp only [mem_new_right σ hne, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
          EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
      · simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
    · -- two adjacent inner agents
      have adj : ∀ i : ℕ, ∀ h1 : 1 ≤ i, ∀ h2 : i + 2 < n,
          f (σ ⟨i, by omega⟩) = σ ⟨i - 1, by omega⟩ ∨
            f (σ ⟨i + 1, by omega⟩) = σ ⟨i + 2, h2⟩ := by
        intro i h1 h2
        by_contra hcon
        push Not at hcon
        have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := by
          simp only [ne_eq, Fin.ext_iff]; omega
        refine not_universal (x := σ ⟨i, by omega⟩) (y := σ ⟨i + 1, by omega⟩)
          (p := σ ⟨i - 1, by omega⟩) (q := σ ⟨i + 2, h2⟩) (S := {σ ⟨i + 1, by omega⟩})
          (T := {σ ⟨i, by omega⟩})
          (fun e => hne (σ.injective e)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcon.1 hcon.2 hU
        · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
          simp only [mem_old, Set.mem_insert_iff, Set.mem_singleton_iff,
            EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
        · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
          simp only [mem_new_left σ hne, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_true,
            EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
        · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
          simp only [mem_old, Set.mem_insert_iff, Set.mem_singleton_iff,
            EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
        · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
          simp only [mem_new_right σ hne, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_true,
            EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
        all_goals
          simp only [ne_eq, Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]
          omega
      by_cases hall : ∃ i : ℕ, 1 ≤ i ∧ ∃ h : i + 1 < n,
          f (σ ⟨i, by omega⟩) ≠ σ ⟨i - 1, by omega⟩
      · classical
        obtain ⟨c1, c2, c3⟩ := Nat.find_spec hall
        set c := Nat.find hall with hc
        have noL : ∀ m : ℕ, ∀ h : c + m + 1 < n,
            f (σ ⟨c + m, by omega⟩) ≠ σ ⟨c + m - 1, by omega⟩ := by
          intro m
          induction m with
          | zero => intro h; exact c3
          | succ m ih =>
            intro h
            have h3 := (adj (c + m) (by omega) (by omega)).resolve_left (ih (by omega))
            intro h4
            have h5 := h3.symm.trans h4
            simp only [EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff] at h5
            omega
        refine ⟨c, fun i h1 h2 => ⟨fun h => ?_, fun h => ?_⟩⟩
        · by_contra h3
          exact Nat.find_min hall h ⟨h1, h2, h3⟩
        · obtain ⟨m, rfl⟩ : ∃ m, i = c + m + 1 := ⟨i - c - 1, by omega⟩
          exact (adj (c + m) (by omega) (by omega)).resolve_left (noL m (by omega))
      · push Not at hall
        exact ⟨n, fun i h1 h2 => ⟨fun _ => hall i h1 h2, fun h => by omega⟩⟩
  · rintro ⟨hend, c, hc⟩ P hP
    have main : ∀ i j : Fin n, i.val < j.val →
        ¬ Blocks P (SimpleGraph.pathGraph n) σ (σ i) (σ j) := by
      intro i j hij hb
      have hj := j.isLt
      have hne : i ≠ j := by rw [ne_eq, Fin.ext_iff]; omega
      obtain ⟨-, bx, bY⟩ := hb
      -- `x` is an inner agent left of `c`
      by_cases hi1 : 1 ≤ i.val ∧ i.val < c
      · have e := (hc i.val hi1.1 (by omega)).1 hi1.2
        refine not_beats_of_favourite hP ?_ ?_ ?_ bx
        · rw [mem_new_left σ hne]; omega
        · rw [show σ i = σ ⟨i.val, by omega⟩ from rfl, e, mem_old]; simp only; omega
        · rw [show f (σ i) = _ from e, mem_new_left σ hne]; simp only; omega
      by_cases hj1 : j.val + 1 < n ∧ c < j.val
      · have e := (hc j.val (by omega) hj1.1).2 hj1.2
        refine not_beats_of_favourite hP ?_ ?_ ?_ bY
        · rw [mem_new_right σ hne]; omega
        · rw [show f (σ j) = _ from e, mem_old]; exact Or.inl rfl
        · rw [show f (σ j) = _ from e, mem_new_right σ hne]; simp only; omega
      by_cases hj2 : j.val + 1 < n
      · -- `x` is the first agent, `y` is inner
        have hi0 : i.val = 0 := by omega
        refine not_beats_of_subsingleton (a := σ ⟨j.val - 1, by omega⟩)
          (b := σ ⟨j.val + 1, hj2⟩) ?_ ?_ ?_ ?_ bY
        · simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
        · rw [mem_old]; simp only; omega
        · rw [mem_old]; exact Or.inl rfl
        · intro u hu v hv
          obtain ⟨k, rfl⟩ := σ.surjective u
          obtain ⟨l, rfl⟩ := σ.surjective v
          rw [mem_new_right σ hne] at hu hv
          congr 1; apply Fin.ext; omega
      by_cases hi2 : 1 ≤ i.val
      · -- `x` is inner, `y` is the last agent
        refine not_beats_of_subsingleton (a := σ ⟨i.val - 1, by omega⟩)
          (b := σ ⟨i.val + 1, by omega⟩) ?_ ?_ ?_ ?_ bx
        · simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
        · rw [mem_old]; simp only; omega
        · rw [mem_old]; exact Or.inl rfl
        · intro u hu v hv
          obtain ⟨k, rfl⟩ := σ.surjective u
          obtain ⟨l, rfl⟩ := σ.surjective v
          have := k.isLt
          have := l.isLt
          rw [mem_new_left σ hne] at hu hv
          congr 1; apply Fin.ext; omega
      · -- the two ends
        have ei : i = ⟨0, by omega⟩ := by apply Fin.ext; simp only; omega
        have ej : j = ⟨n - 1, by omega⟩ := by apply Fin.ext; simp only; omega
        rcases hend with e | e
        · rw [← ei] at e
          refine not_beats_of_favourite hP ?_ ?_ ?_ bx
          · rw [mem_new_left σ hne]; omega
          · rw [e, mem_old]; simp only; omega
          · rw [e, mem_new_left σ hne]; simp only; omega
        · rw [← ej] at e
          refine not_beats_of_favourite hP ?_ ?_ ?_ bY
          · rw [mem_new_right σ hne]; omega
          · rw [e, mem_old]; simp only; omega
          · rw [e, mem_new_right σ hne]; simp only; omega
    intro x y hb
    obtain ⟨i, rfl⟩ := σ.surjective x
    obtain ⟨j, rfl⟩ := σ.surjective y
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact main i j h hb
    · exact hb.1 (by rw [Fin.ext h])
    · exact main j i h hb.symm

end marks

/-! ### The form with two directed paths -/

section paths
variable {A : Type*} [DecidableEq A] {f : A → A}

omit [DecidableEq A] in
theorem suffix_two (l : List A) (h : 2 ≤ l.length) :
    [l[l.length - 2], l[l.length - 1]] <:+ l := by
  refine ⟨l.take (l.length - 2), ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    rw [List.getElem_append]
    split_ifs with h3
    · simp
    · simp only [List.length_take] at h3
      have : i = l.length - 2 ∨ i = l.length - 1 := by omega
      rcases this with rfl | rfl
      · simp
      · have h4 : l.length - 1 - (l.length - 2) = 1 := by omega
        simp [h4]

omit [DecidableEq A] in
theorem prefix_two (l : List A) (h : 2 ≤ l.length) : [l[0], l[1]] <+: l := by
  match l, h with
  | a :: b :: t, _ => exact ⟨t, rfl⟩

/-- For at least four agents: there is one order of the path that is stable for every profile with
the favourite map `f` iff the agents split into two directed paths `p` and `q` of the graph
`x → f x`, both not empty, and at most one further agent, such that in the order `p` reversed,
further agent, `q` one of the two end agents has its neighbour as favourite. -/
theorem universal_order_iff [Fintype A] {n : ℕ} (hn : 4 ≤ n) (hA : Fintype.card A = n)
    (f : A → A) :
    (∃ σ : Fin n ≃ A, UniversalOrder f σ) ↔
      ∃ p c q : List A, p ≠ [] ∧ q ≠ [] ∧ c.length ≤ 1 ∧
        (p.reverse ++ c ++ q).Nodup ∧ (∀ a, a ∈ p.reverse ++ c ++ q) ∧
        p.IsChain (fun x y => f x = y) ∧ q.IsChain (fun x y => f x = y) ∧
        ((∃ a b, [a, b] <+: p.reverse ++ c ++ q ∧ f a = b) ∨
          (∃ a b, [b, a] <:+ p.reverse ++ c ++ q ∧ f a = b)) := by
  constructor
  · rintro ⟨σ, hU⟩
    obtain ⟨hend, c, hc⟩ := (universal_iff_marks hn σ).1 hU
    -- the free place, moved to an inner one
    obtain ⟨d, d1, d2, hd⟩ : ∃ d : ℕ, 1 ≤ d ∧ d + 1 < n ∧ ∀ i : ℕ, ∀ h1 : 1 ≤ i, ∀ h2 : i + 1 < n,
        (i < d → f (σ ⟨i, by omega⟩) = σ ⟨i - 1, by omega⟩) ∧
        (d < i → f (σ ⟨i, by omega⟩) = σ ⟨i + 1, h2⟩) := by
      refine ⟨max 1 (min c (n - 2)), by omega, by omega, fun i h1 h2 => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact (hc i h1 h2).1 (by omega)
      · exact (hc i h1 h2).2 (by omega)
    set l := List.ofFn σ with hl
    have len : l.length = n := by simp [hl]
    have get : ∀ i (h : i < l.length), l[i] = σ ⟨i, by omega⟩ := by
      intro i h; simp [hl]
    have split : ((l.take d).reverse).reverse ++ [σ ⟨d, by omega⟩] ++ l.drop (d + 1) = l := by
      rw [List.reverse_reverse, ← get d (by omega), List.append_assoc, List.singleton_append,
        ← List.drop_eq_getElem_cons, List.take_append_drop]
    refine ⟨(l.take d).reverse, [σ ⟨d, by omega⟩], l.drop (d + 1), ?_, ?_, by simp, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro e
      have := congrArg List.length e
      simp only [List.length_reverse, List.length_take, List.length_nil] at this; omega
    · intro e
      have := congrArg List.length e
      simp only [List.length_drop, List.length_nil] at this; omega
    · rw [split, hl, List.nodup_ofFn]; exact σ.injective
    · intro a; rw [split, hl, List.mem_ofFn]; exact σ.surjective a
    · rw [List.isChain_reverse, List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_take] at hi
      simp only [List.getElem_take, get]
      have := (hd (i + 1) (by omega) (by omega)).1 (by omega)
      simpa [flip] using this
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_drop] at hi
      simp only [List.getElem_drop, get]
      have := (hd (d + 1 + i) (by omega) (by omega)).2 (by omega)
      rw [this]; congr 1
    · rw [split]
      rcases hend with e | e
      · left
        refine ⟨l[0], l[1], prefix_two l (by omega), ?_⟩
        rw [get, get]; exact e
      · right
        refine ⟨l[l.length - 1], l[l.length - 2], suffix_two l (by omega), ?_⟩
        rw [get, get]; simp only [len]; exact e
  · rintro ⟨p, c, q, hp, hq, hcl, nd, cov, chp, chq, hend⟩
    set l := p.reverse ++ c ++ q with hl
    have len : l.length = n := by
      rw [← hA, ← List.toFinset_card_of_nodup nd, ← Finset.card_univ]
      congr 1; ext a; simp [cov a]
    have hpl : 0 < p.length := List.length_pos_iff.2 hp
    have hql : 0 < q.length := List.length_pos_iff.2 hq
    have len2 : l.length = p.length + c.length + q.length := by
      simp [hl, Nat.add_assoc]
    let σ : Fin n ≃ A := (finCongr len.symm).trans (nd.getEquivOfForallMemList l cov)
    have get : ∀ i (h : i < n), σ ⟨i, h⟩ = l[i]'(by omega) := by
      intro i h; simp [σ]
    refine ⟨σ, (universal_iff_marks hn σ).2 ⟨?_, p.length, fun i h1 h2 => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
    · rcases hend with ⟨a, b, ⟨t, ht⟩, e⟩ | ⟨a, b, ⟨t, ht⟩, e⟩
      · left
        rw [get, get]
        have h0 : l[0]'(by omega) = a := by simp [← ht]
        have h1 : l[1]'(by omega) = b := by simp [← ht]
        rw [h0, h1, e]
      · right
        rw [get, get]
        have htl : t.length + 2 = n := by rw [← len, ← ht]; simp
        have h0 : l[n - 1]'(by omega) = a := by
          have : n - 1 = t.length + 1 := by omega
          simp [← ht, this]
        have h1 : l[n - 2]'(by omega) = b := by
          have : n - 2 = t.length := by omega
          simp [← ht, this]
        rw [h0, h1, e]
    · rw [get, get]
      have chr : p.reverse.IsChain (flip fun x y => f x = y) := by
        rw [List.isChain_reverse]; exact chp
      rw [List.isChain_iff_getElem] at chr
      have h3 := chr (i - 1) (by simp only [List.length_reverse]; omega)
      have e1 : l[i]'(by omega) = p.reverse[i - 1 + 1]'(by
          simp only [List.length_reverse]; omega) := by
        have : i - 1 + 1 = i := by omega
        simp only [this]
        simp only [hl, List.append_assoc]
        rw [List.getElem_append_left]
      have e2 : l[i - 1]'(by omega) = p.reverse[i - 1]'(by
          simp only [List.length_reverse]; omega) := by
        simp only [hl, List.append_assoc]
        rw [List.getElem_append_left]
      rw [e1, e2]; exact h3
    · rw [get, get]
      rw [List.isChain_iff_getElem] at chq
      have h3 := chq (i - p.length - c.length) (by omega)
      have e1 : l[i]'(by omega) = q[i - p.length - c.length]'(by omega) := by
        simp only [hl]
        rw [List.getElem_append_right (by simp; omega)]
        congr 1; simp; omega
      have e2 : l[i + 1]'(by omega) = q[i - p.length - c.length + 1]'(by omega) := by
        simp only [hl]
        rw [List.getElem_append_right (by simp; omega)]
        congr 1; simp; omega
      rw [e1, e2]; exact h3

end paths

end Rows

#print axioms Rows.universal_iff_marks
#print axioms Rows.universal_order_iff
