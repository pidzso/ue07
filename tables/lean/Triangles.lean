import Mathlib

/-!
IMB profiles without a partition into triangles that is stable under responsive comparison (RS):
nine agents, and `3 k` agents for every `k ≥ 3`.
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

/-! ### Blocks between two triangles -/

section triples
variable {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L] {P : Profile A} {c : A → L}

omit [DecidableEq A] in
theorem mem_clique {x : A} {l : L} : x ∈ clique c l ↔ c x = l := by simp [clique]

theorem mem_mates {x z : A} : z ∈ mates c x ↔ z ≠ x ∧ c z = c x := by simp [mates, clique]

/-- `x` prefers `n₁`, `n₂` to `o₁`, `o₂` one by one, in one of the two orders. -/
def Up (P : Profile A) (x n₁ n₂ o₁ o₂ : A) : Prop :=
  (Prefers P x n₁ o₁ ∧ Prefers P x n₂ o₂) ∨ (Prefers P x n₁ o₂ ∧ Prefers P x n₂ o₁)

omit [Fintype A] in
theorem rs_pair {x n₁ n₂ o₁ o₂ : A} (hn : n₁ ≠ n₂) (ho : o₁ ≠ o₂) (h1 : Prefers P x n₁ o₁)
    (h2 : Prefers P x n₂ o₂) : RS P x {n₁, n₂} {o₁, o₂} := by
  intro b hb
  refine card_le_card_of_injOn (fun o => if o = o₁ then n₁ else n₂) ?_ ?_
  · intro o ho'
    have h := mem_filter.1 (mem_coe.1 ho')
    have h3 := h.2
    unfold Prefers at h1 h2
    rcases mem_insert.1 h.1 with e | e
    · subst e
      simp only [ite_true, coe_filter, Set.mem_ofPred_eq]
      exact ⟨by simp, lt_of_lt_of_le h1 h3⟩
    · rw [mem_singleton] at e
      subst e
      simp only [ho.symm, ite_false, coe_filter, Set.mem_ofPred_eq]
      exact ⟨by simp, lt_of_lt_of_le h2 h3⟩
  · intro o ho1 o' ho2 e
    have h3 := (mem_filter.1 (mem_coe.1 ho1)).1
    have h4 := (mem_filter.1 (mem_coe.1 ho2)).1
    simp only [mem_insert, mem_singleton] at h3 h4
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl
    · rfl
    · simp [ho.symm, hn] at e
    · simp [ho.symm, hn.symm] at e
    · rfl

omit [Fintype A] in
theorem Up.rs {x n₁ n₂ o₁ o₂ : A} (hn : n₁ ≠ n₂) (ho : o₁ ≠ o₂) (h : Up P x n₁ n₂ o₁ o₂) :
    RS P x {n₁, n₂} {o₁, o₂} := by
  rcases h with h | h
  · exact rs_pair hn ho h.1 h.2
  · rw [pair_comm o₁ o₂]; exact rs_pair hn ho.symm h.1 h.2

theorem mates_of {l : L} {a b d : A} (h : clique c l = {a, b, d}) (hb : a ≠ b) (hd : a ≠ d) :
    c a = l ∧ mates c a = {b, d} := by
  have h1 : c a = l := mem_clique.1 (by rw [h]; simp)
  refine ⟨h1, ?_⟩
  rw [mates, h1, h, erase_insert]
  simp [hb, hd]

theorem blocks_of {l l' : L} {x a b y p q : A} (hl : l ≠ l') (hx : clique c l = {x, a, b})
    (hy : clique c l' = {y, p, q}) (h1 : x ≠ a) (h2 : x ≠ b) (h3 : a ≠ b) (h4 : y ≠ p)
    (h5 : y ≠ q) (h6 : p ≠ q) (h7 : Up P x p q a b) (h8 : Up P y a b p q) :
    Blocks P RS c x y := by
  obtain ⟨e1, m1⟩ := mates_of hx h1 h2
  obtain ⟨e2, m2⟩ := mates_of hy h4 h5
  refine ⟨by rw [e1, e2]; exact hl, ?_, ?_, ?_, ?_⟩
  · rw [m1]; simp
  · rw [m2]; simp
  · rw [m1, m2]; exact h7.rs h6 h3
  · rw [m1, m2]; exact h8.rs h3 h6

omit [DecidableEq A] in
theorem sum_card_clique [Fintype L] (c : A → L) : ∑ l, #(clique c l) = Fintype.card A := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := c) (t := univ) (by simp)]
  rfl

end triples

/-! ### Nine agents -/

/-- The agents are A, A', B, B', C, C', x, y, z, in this order. For each agent the places of the
letters in the printed list, twins at the same place. The entry of `x`, `y`, `z` for itself has
no meaning. -/
def cls : Fin 9 → Fin 9 → ℕ :=
  ![![0, 0, 5, 5, 4, 4, 3, 1, 2], ![0, 0, 5, 5, 4, 4, 3, 1, 2],
    ![0, 0, 1, 1, 4, 4, 3, 5, 2], ![0, 0, 1, 1, 4, 4, 3, 5, 2],
    ![3, 3, 0, 0, 1, 1, 4, 5, 2], ![3, 3, 0, 0, 1, 1, 4, 5, 2],
    ![4, 4, 3, 3, 1, 1, 5, 0, 2], ![4, 4, 2, 2, 0, 0, 1, 5, 3], ![3, 3, 1, 1, 4, 4, 2, 0, 5]]

/-- `P` ranks as printed, the two twins of a foreign letter in either order. -/
def AsPrinted (P : Profile (Fin 9)) : Prop :=
  ∀ x a b, a ≠ x → b ≠ x → cls x a < cls x b → Prefers P x a b

/-- The profile in which everybody prefers A to A', B to B' and C to C'. -/
def nine : Profile (Fin 9) where
  rank x z := 2 * cls x z + z.val % 2
  inj := by unfold Function.Injective; decide +kernel

theorem nine_asPrinted : AsPrinted nine := by unfold AsPrinted; decide +kernel

/-- The rankings of `nine` as lists, from best to worst. -/
def nineLists : Fin 9 → List (Fin 9) :=
  ![[1, 7, 8, 6, 4, 5, 2, 3], [0, 7, 8, 6, 4, 5, 2, 3],
    [0, 1, 3, 8, 6, 4, 5, 7], [0, 1, 2, 8, 6, 4, 5, 7],
    [2, 3, 5, 8, 0, 1, 6, 7], [2, 3, 4, 8, 0, 1, 6, 7],
    [7, 4, 5, 8, 2, 3, 0, 1], [4, 5, 6, 2, 3, 8, 0, 1], [7, 2, 3, 6, 0, 1, 4, 5]]

theorem nine_printed :
    ∀ x, (nineLists x).Pairwise (Prefers nine x) ∧ ∀ z, z ∈ nineLists x ↔ z ≠ x := by
  decide +kernel

theorem cls_pairs : ∀ x y z : Fin 9, x ≠ y → x.val / 2 = y.val / 2 → x.val / 2 < z.val / 2 →
    cls x y < cls x z := by decide +kernel

theorem AsPrinted.imb {P : Profile (Fin 9)} (hP : AsPrinted P) : IMB P := by
  refine ⟨finCongr (Fintype.card_fin 9).symm, ?_⟩
  intro x y z hxy h1 h2
  simp only [finCongr_apply, Fin.val_cast] at h1 h2
  refine hP x y z hxy.symm ?_ (cls_pairs x y z hxy h1 h2)
  rintro rfl
  omega

/-! The finite checks are evaluated by the kernel. To make this fast, the table `cls` is stored
as one number, and orders are tested on natural numbers. -/

/-- The table `cls`: the digit with the number `9 x + z` in base 16. -/
def look (x z : Fin 9) : ℕ :=
  0x502441133351002244205113344254110033254110033253441100253441100213445500213445500 /
    16 ^ (9 * x.val + z.val) % 16

theorem look_eq : ∀ x z, look x z = cls x z := by decide +kernel

/-- `x` is smaller than `y`. -/
def lt (x y : Fin 9) : Bool := Nat.blt x.val y.val

/-- `x` is not in the list `l`. -/
def new (x : Fin 9) (l : List (Fin 9)) : Bool := l.all fun y => !(Nat.beq x.val y.val)

theorem lt_of {x y : Fin 9} (h : x < y) : lt x y = true := by
  rw [lt, Nat.blt_eq]; exact h

theorem new_of {x : Fin 9} {l : List (Fin 9)} (h : ∀ y ∈ l, x ≠ y) : new x l = true := by
  rw [new, List.all_eq_true]
  intro y hy
  cases hb : Nat.beq x.val y.val
  · rfl
  · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb)) (h y hy)

theorem and_of {a b : Bool} (h1 : a = true) (h2 : b = true) : (a && b) = true := by
  rw [h1, h2]; rfl

/-- The comparison of two pairs by the places of the letters. -/
def up (x n₁ n₂ o₁ o₂ : Fin 9) : Bool :=
  (Nat.blt (look x n₁) (look x o₁) && Nat.blt (look x n₂) (look x o₂)) ||
    (Nat.blt (look x n₁) (look x o₂) && Nat.blt (look x n₂) (look x o₁))

/-- `i` with the neighbours `a`, `b` blocks with `j`, whose neighbours are `p`, `q`. -/
def blk (i a b j p q : Fin 9) : Bool := up i p q a b && up j a b p q

/-- The triangles `a b d` and `e f g` block. -/
def tri (a b d e f g : Fin 9) : Bool :=
  blk a b d e f g || blk a b d f e g || blk a b d g e f ||
  blk b a d e f g || blk b a d f e g || blk b a d g e f ||
  blk d a b e f g || blk d a b f e g || blk d a b g e f

/-- For every third triangle `h i j` with `e < h` two of the three triangles block. -/
def Third (a b d e f g : Fin 9) : Prop :=
  ∀ h, (lt e h && new h [a, b, d, e, f, g]) = true →
    ∀ i, (lt h i && new i [a, b, d, e, f, g]) = true →
    ∀ j, (lt i j && new j [a, b, d, e, f, g]) = true →
    (tri a b d e f g || tri a b d h i j || tri e f g h i j) = true

instance (a b d e f g : Fin 9) : Decidable (Third a b d e f g) := by
  unfold Third; infer_instance

/-- In each of the 280 partitions of the nine agents into three triangles two of them block. The
first triangle is the one of agent 0, and the second contains the smallest other agent. -/
theorem nine_check : ∀ b, lt 0 b = true → ∀ d, lt b d = true → ∀ e, new e [0, b, d] = true →
    ∀ f, (lt e f && new f [0, b, d]) = true → ∀ g, (lt f g && new g [0, b, d]) = true →
    Third 0 b d e f g := by
  decide +kernel

theorem new_two {x a b : Fin 9} (h1 : x ≠ a) (h2 : x ≠ b) : new x [a, b] = true :=
  new_of (by simp [h1, h2])

theorem new_three {x a b d : Fin 9} (h : x ≠ a ∧ x ≠ b ∧ x ≠ d) : new x [a, b, d] = true :=
  new_of (by simp [h])

theorem new_four {x a b d e : Fin 9} (h1 : x ≠ a) (h2 : x ≠ b) (h3 : x ≠ d) (h4 : x ≠ e) :
    new x [a, b, d, e] = true := new_of (by simp [h1, h2, h3, h4])

theorem new_six {x a b d e f g : Fin 9} (h : x ≠ a ∧ x ≠ b ∧ x ≠ d) (h' : x ≠ e ∧ x ≠ f ∧ x ≠ g) :
    new x [a, b, d, e, f, g] = true := new_of (by simp [h, h'])

theorem sorted_triple {T : Finset (Fin 9)} (h : #T = 3) :
    ∃ a b d, a < b ∧ b < d ∧ T = {a, b, d} := by
  refine ⟨T.orderEmbOfFin h 0, T.orderEmbOfFin h 1, T.orderEmbOfFin h 2,
    (T.orderEmbOfFin h).strictMono (by decide), (T.orderEmbOfFin h).strictMono (by decide), ?_⟩
  ext z
  rw [← mem_coe, ← range_orderEmbOfFin T h]
  simp only [Set.mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (e | e | e)
    · exact ⟨0, e.symm⟩
    · exact ⟨1, e.symm⟩
    · exact ⟨2, e.symm⟩

section nineagents
variable {L : Type*} [DecidableEq L] {P : Profile (Fin 9)} {c : Fin 9 → L}

theorem up_prefers (hP : AsPrinted P) {x n₁ n₂ o₁ o₂ : Fin 9} (h1 : n₁ ≠ x) (h2 : n₂ ≠ x)
    (h3 : o₁ ≠ x) (h4 : o₂ ≠ x) (h : up x n₁ n₂ o₁ o₂ = true) : Up P x n₁ n₂ o₁ o₂ := by
  simp only [up, look_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with h | h
  · exact Or.inl ⟨hP _ _ _ h1 h3 h.1, hP _ _ _ h2 h4 h.2⟩
  · exact Or.inr ⟨hP _ _ _ h1 h4 h.1, hP _ _ _ h2 h3 h.2⟩

theorem blk_blocks (hP : AsPrinted P) {l l' : L} {i a b j p q : Fin 9} (hl : l ≠ l')
    (hi : clique c l = {i, a, b}) (hj : clique c l' = {j, p, q})
    (h1 : i ≠ a) (h2 : i ≠ b) (h3 : a ≠ b) (h4 : j ≠ p) (h5 : j ≠ q) (h6 : p ≠ q)
    (h : blk i a b j p q = true) : ∃ x y, Blocks P RS c x y := by
  have hd : ∀ z ∈ clique c l, ∀ w ∈ clique c l', z ≠ w := by
    rintro z hz w hw rfl
    exact hl ((mem_clique.1 hz).symm.trans (mem_clique.1 hw))
  simp only [blk, Bool.and_eq_true] at h
  refine ⟨i, j, blocks_of hl hi hj h1 h2 h3 h4 h5 h6 (up_prefers hP ?_ ?_ h1.symm h2.symm h.1)
    (up_prefers hP ?_ ?_ h4.symm h5.symm h.2)⟩
  · exact (hd i (by rw [hi]; simp) p (by rw [hj]; simp)).symm
  · exact (hd i (by rw [hi]; simp) q (by rw [hj]; simp)).symm
  · exact hd a (by rw [hi]; simp) j (by rw [hj]; simp)
  · exact hd b (by rw [hi]; simp) j (by rw [hj]; simp)

theorem tri_blocks (hP : AsPrinted P) {l l' : L} {a b d e f g : Fin 9} (hl : l ≠ l')
    (hi : clique c l = {a, b, d}) (hj : clique c l' = {e, f, g})
    (h1 : a < b) (h2 : b < d) (h3 : e < f) (h4 : f < g)
    (h : tri a b d e f g = true) : ∃ x y, Blocks P RS c x y := by
  have h12 := h1.trans h2
  have h34 := h3.trans h4
  have hi2 : clique c l = {b, a, d} := by rw [hi, insert_comm]
  have hi3 : clique c l = {d, a, b} := by rw [hi, pair_comm b d, insert_comm]
  have hj2 : clique c l' = {f, e, g} := by rw [hj, insert_comm]
  have hj3 : clique c l' = {g, e, f} := by rw [hj, pair_comm f g, insert_comm]
  simp only [tri, Bool.or_eq_true] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact blk_blocks hP hl hi hj h1.ne h12.ne h2.ne h3.ne h34.ne h4.ne h
  · exact blk_blocks hP hl hi hj2 h1.ne h12.ne h2.ne h3.ne' h4.ne h34.ne h
  · exact blk_blocks hP hl hi hj3 h1.ne h12.ne h2.ne h34.ne' h4.ne' h3.ne h
  · exact blk_blocks hP hl hi2 hj h1.ne' h2.ne h12.ne h3.ne h34.ne h4.ne h
  · exact blk_blocks hP hl hi2 hj2 h1.ne' h2.ne h12.ne h3.ne' h4.ne h34.ne h
  · exact blk_blocks hP hl hi2 hj3 h1.ne' h2.ne h12.ne h34.ne' h4.ne' h3.ne h
  · exact blk_blocks hP hl hi3 hj h12.ne' h2.ne' h1.ne h3.ne h34.ne h4.ne h
  · exact blk_blocks hP hl hi3 hj2 h12.ne' h2.ne' h1.ne h3.ne' h4.ne h34.ne h
  · exact blk_blocks hP hl hi3 hj3 h12.ne' h2.ne' h1.ne h34.ne' h4.ne' h3.ne h

/-- Three disjoint triangles, the first with agent 0, the second with the smallest other agent. -/
theorem three_blocks (hP : AsPrinted P) {l₁ l₂ l₃ : L} {b d e f g h i j : Fin 9} (h12 : l₁ ≠ l₂)
    (h13 : l₁ ≠ l₃) (h23 : l₂ ≠ l₃) (ab : 0 < b) (bd : b < d) (ef : e < f) (fg : f < g)
    (hi : h < i) (ij : i < j) (eh : e < h) (T1 : clique c l₁ = {0, b, d})
    (T2 : clique c l₂ = {e, f, g}) (T3 : clique c l₃ = {h, i, j}) :
    ∃ x y, Blocks P RS c x y := by
  have dis : ∀ {l l' : L}, l ≠ l' → ∀ z ∈ clique c l, ∀ w ∈ clique c l', w ≠ z := by
    rintro l l' hll z hz w hw rfl
    exact hll ((mem_clique.1 hz).symm.trans (mem_clique.1 hw))
  have d12 := dis h12
  have d13 := dis h13
  have d23 := dis h23
  rw [T1, T2] at d12
  rw [T1, T3] at d13
  rw [T2, T3] at d23
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at d12 d13 d23
  have key := nine_check b (lt_of ab) d (lt_of bd) e
    (new_three ⟨d12.1.1, d12.2.1.1, d12.2.2.1⟩)
    f (and_of (lt_of ef) (new_three ⟨d12.1.2.1, d12.2.1.2.1, d12.2.2.2.1⟩))
    g (and_of (lt_of fg) (new_three ⟨d12.1.2.2, d12.2.1.2.2, d12.2.2.2.2⟩))
    h (and_of (lt_of eh) (new_six ⟨d13.1.1, d13.2.1.1, d13.2.2.1⟩
      ⟨d23.1.1, d23.2.1.1, d23.2.2.1⟩))
    i (and_of (lt_of hi) (new_six ⟨d13.1.2.1, d13.2.1.2.1, d13.2.2.2.1⟩
      ⟨d23.1.2.1, d23.2.1.2.1, d23.2.2.2.1⟩))
    j (and_of (lt_of ij) (new_six ⟨d13.1.2.2, d13.2.1.2.2, d13.2.2.2.2⟩
      ⟨d23.1.2.2, d23.2.1.2.2, d23.2.2.2.2⟩))
  simp only [Bool.or_eq_true] at key
  rcases key with (key | key) | key
  · exact tri_blocks hP h12 T1 T2 ab bd ef fg key
  · exact tri_blocks hP h13 T1 T3 ab bd hi ij key
  · exact tri_blocks hP h23 T2 T3 ef fg hi ij key

/-- If every agent sits in a triangle, two agents block. -/
theorem nine_blocks (hP : AsPrinted P) (hc : ∀ x, #(clique c (c x)) = 3) :
    ∃ x y, Blocks P RS c x y := by
  have h1 : #(univ : Finset (Fin 9)) = ∑ l ∈ univ.image c, #(clique c l) :=
    card_eq_sum_card_image c univ
  have h2 : ∀ l ∈ univ.image c, #(clique c l) = 3 := by
    intro l hl
    obtain ⟨x, -, rfl⟩ := mem_image.1 hl
    exact hc x
  rw [sum_congr rfl h2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have h0 : c 0 ∈ univ.image c := mem_image_of_mem c (mem_univ 0)
  obtain ⟨l₂, l₃, h23, hl⟩ := card_eq_two.1
    (show #((univ.image c).erase (c 0)) = 2 by rw [card_erase_of_mem h0]; omega)
  have m2 : l₂ ∈ (univ.image c).erase (c 0) := by rw [hl]; simp
  have m3 : l₃ ∈ (univ.image c).erase (c 0) := by rw [hl]; simp
  obtain ⟨a, b, d, ab, bd, T1⟩ := sorted_triple (h2 (c 0) h0)
  obtain rfl : a = 0 := by
    have h3 : (0 : Fin 9) ∈ clique c (c 0) := mem_clique.2 rfl
    rw [T1, mem_insert, mem_insert, mem_singleton] at h3
    rcases h3 with h3 | h3 | h3
    · exact h3.symm
    · exact absurd (h3 ▸ ab) (Fin.not_lt_zero _)
    · exact absurd (h3 ▸ ab.trans bd) (Fin.not_lt_zero _)
  obtain ⟨e, f, g, ef, fg, T2⟩ := sorted_triple (h2 l₂ (mem_of_mem_erase m2))
  obtain ⟨h, i, j, hi, ij, T3⟩ := sorted_triple (h2 l₃ (mem_of_mem_erase m3))
  have h12 := (ne_of_mem_erase m2).symm
  have h13 := (ne_of_mem_erase m3).symm
  have hne : e ≠ h := by
    rintro rfl
    exact h23 ((mem_clique.1 (show e ∈ clique c l₂ by rw [T2]; simp)).symm.trans
      (mem_clique.1 (show e ∈ clique c l₃ by rw [T3]; simp)))
  rcases lt_or_gt_of_ne hne with eh | eh
  · exact three_blocks hP h12 h13 h23 ab bd ef fg hi ij eh T1 T2 T3
  · exact three_blocks hP h13 h12 h23.symm ab bd hi ij ef fg eh T1 T3 T2

end nineagents

/-- Every profile with the printed rankings is IMB and has no RS-stable partition into three
triangles. -/
theorem nine_agents_no_stable_partition {P : Profile (Fin 9)} (hP : AsPrinted P) :
    IMB P ∧ ¬ ∃ c : Fin 9 → Fin 3, HasSizes c (fun _ => 3) ∧ Stable P RS c := by
  refine ⟨hP.imb, ?_⟩
  rintro ⟨c, hc, hs⟩
  obtain ⟨x, y, h⟩ := nine_blocks (c := c) hP fun x => hc (c x)
  exact hs x y h

/-! ### More agents -/

/-- The places of A, A', B, B', C, C', x, y, z in the order z, x, B, B', C, C', A, A', y. -/
def place : Fin 9 → ℕ := ![6, 7, 2, 3, 4, 5, 1, 8, 0]

theorem nine_rank_lt : ∀ x z, nine.rank x z < 12 := by decide +kernel

/-- The nine agents and `m` further agents `u_0, ..., u_(m-1)`. The nine rank each other as
before, then the further agents, the last one first. The further agents rank each other in
increasing order, then the nine in the order of `place`. -/
def big (m : ℕ) : Profile (Fin 9 ⊕ Fin m) where
  rank
    | .inl s, .inl z => nine.rank s z
    | .inl _, .inr j => 12 + (m - j.val)
    | .inr _, .inr j => j.val
    | .inr _, .inl z => m + place z
  inj := by
    have hp : Function.Injective place := by unfold Function.Injective; decide +kernel
    rintro (s | i) (a | a) (b | b) h
    · exact congrArg _ (nine.inj s h)
    · have := nine_rank_lt s a
      simp only at h; omega
    · have := nine_rank_lt s b
      simp only at h; omega
    · have h1 := a.isLt
      have h2 := b.isLt
      simp only at h
      exact congrArg _ (Fin.ext (by omega))
    · exact congrArg _ (hp (Nat.add_left_cancel h))
    · have := b.isLt
      simp only at h; omega
    · have := a.isLt
      simp only at h; omega
    · exact congrArg _ (Fin.ext h)

/-- The numbers of the agents in the pair order: the further agents in pairs, then the nine; if
one further agent is left, it is paired with the last one of the nine. -/
def pos (m : ℕ) : Fin 9 ⊕ Fin m → ℕ
  | .inl s => if s.val = 8 then 8 + m else 2 * (m / 2) + s.val
  | .inr j => if j.val < 2 * (m / 2) then j.val else m + 7

theorem big_imb (m : ℕ) : IMB (big m) := by
  have hlt : ∀ a, pos m a < Fintype.card (Fin 9 ⊕ Fin m) := by
    rintro (s | j) <;> simp only [pos, Fintype.card_sum, Fintype.card_fin]
    · have := s.isLt; split_ifs <;> omega
    · have := j.isLt; split_ifs <;> omega
  have hinj : Function.Injective fun a => (⟨pos m a, hlt a⟩ : Fin (Fintype.card _)) := by
    rintro (a | a) (b | b) h <;> have h' := congrArg Fin.val h <;> simp only [pos] at h' <;>
      have h1 := a.isLt <;> have h2 := b.isLt
    · exact congrArg _ (Fin.ext (by split_ifs at h' <;> omega))
    · exfalso; split_ifs at h' <;> omega
    · exfalso; split_ifs at h' <;> omega
    · exact congrArg _ (Fin.ext (by split_ifs at h' <;> omega))
  refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, by simp⟩), ?_⟩
  intro x y z hxy h1 h2
  simp only [Equiv.ofBijective_apply] at h1 h2
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp only [pos] at h1 h2 <;> have hx := x.isLt <;> have hy := y.isLt <;> have hz := z.isLt
  · have hne : x ≠ y := fun e => hxy (congrArg _ e)
    have hne' : x.val ≠ y.val := fun e => hne (Fin.ext e)
    have h3 := cls_pairs x y z hne (by split_ifs at h1 h2 <;> omega)
      (by split_ifs at h1 h2 <;> omega)
    change nine.rank x y < nine.rank x z
    simp only [nine]
    omega
  · have := nine_rank_lt x y
    change nine.rank x y < 12 + (m - z.val)
    omega
  · exfalso; split_ifs at h1 h2 <;> omega
  · exfalso; split_ifs at h1 h2 <;> omega
  · exfalso; split_ifs at h1 h2 <;> omega
  · exfalso; split_ifs at h1 h2 <;> omega
  · change y.val < m + place z
    omega
  · have hne' : x.val ≠ y.val := fun e => hxy (congrArg _ (Fin.ext e))
    change y.val < z.val
    split_ifs at h1 h2 <;> omega

/-- The table `place` as digits in base 16. -/
def lookPlace (z : Fin 9) : ℕ := 0x081543276 / 16 ^ z.val % 16

theorem lookPlace_eq : ∀ z, lookPlace z = place z := by decide +kernel

/-- `p` is a neighbour of one agent, `r` and `s` are the two others: `r` prefers `p` to `s`, and
`p` comes after `s` in the order of `place`. -/
def good (p r s : Fin 9) : Bool :=
  Nat.blt (look r p) (look r s) && Nat.blt (lookPlace s) (lookPlace p)

/-- The test of `good` for the pairs `p p'` and `r s`. -/
def good4 (p p' r s : Fin 9) : Bool := good p r s || good p s r || good p' r s || good p' s r

/-- For every third pair `f g` two of the three pairs pass the test. -/
def ThirdPair (a b d e : Fin 9) : Prop :=
  ∀ f, (lt d f && new f [a, b, d, e]) = true → ∀ g, (lt f g && new g [a, b, d, e]) = true →
    (good4 a b d e || good4 d e a b || good4 a b f g || good4 f g a b || good4 d e f g ||
      good4 f g d e) = true

instance (a b d e : Fin 9) : Decidable (ThirdPair a b d e) := by
  unfold ThirdPair; infer_instance

/-- Among three disjoint pairs `a b`, `d e`, `f g` of the nine agents with `a < d < f` two pass the
test. -/
theorem pairs_check : ∀ a b, lt a b = true → ∀ d, (lt a d && new d [a, b]) = true →
    ∀ e, (lt d e && new e [a, b]) = true → ThirdPair a b d e := by
  decide +kernel

/-- The four agents of two pairs are different. -/
def Apart (a b d e : Fin 9) : Prop := d ≠ a ∧ d ≠ b ∧ e ≠ a ∧ e ≠ b

theorem Apart.symm {a b d e : Fin 9} (h : Apart a b d e) : Apart d e a b :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- Among three disjoint pairs of the nine agents two pass the test. -/
theorem pairs_good {a b d e f g : Fin 9} (ab : a < b) (de : d < e) (fg : f < g)
    (h1 : Apart a b d e) (h2 : Apart a b f g) (h3 : Apart d e f g) :
    good4 a b d e = true ∨ good4 d e a b = true ∨ good4 a b f g = true ∨ good4 f g a b = true ∨
      good4 d e f g = true ∨ good4 f g d e = true := by
  have sorted : ∀ {a b d e f g : Fin 9}, a < b → d < e → f < g → Apart a b d e → Apart a b f g →
      Apart d e f g → a < d → d < f →
      good4 a b d e = true ∨ good4 d e a b = true ∨ good4 a b f g = true ∨ good4 f g a b = true ∨
      good4 d e f g = true ∨ good4 f g d e = true := by
    intro a b d e f g ab de fg h1 h2 h3 ad df
    have key := pairs_check a b (lt_of ab) d (and_of (lt_of ad) (new_two h1.1 h1.2.1))
      e (and_of (lt_of de) (new_two h1.2.2.1 h1.2.2.2))
      f (and_of (lt_of df) (new_four h2.1 h2.2.1 h3.1 h3.2.1))
      g (and_of (lt_of fg) (new_four h2.2.2.1 h2.2.2.2 h3.2.2.1 h3.2.2.2))
    simp only [Bool.or_eq_true] at key
    tauto
  rcases lt_or_gt_of_ne h1.1.symm with ad | ad <;> rcases lt_or_gt_of_ne h3.1.symm with df | df <;>
    rcases lt_or_gt_of_ne h2.1.symm with af | af
  · have := sorted ab de fg h1 h2 h3 ad df; tauto
  · exact absurd (ad.trans (df.trans af)) (lt_irrefl _)
  · have := sorted ab fg de h2 h1 h3.symm af df; tauto
  · have := sorted fg ab de h2.symm h3.symm h1 af ad; tauto
  · have := sorted de ab fg h1.symm h3 h2 ad af; tauto
  · have := sorted de fg ab h3 h1.symm h2.symm df af; tauto
  · exact absurd (ad.trans (af.trans df)) (lt_irrefl _)
  · have := sorted fg de ab h3.symm h2.symm h1.symm df ad; tauto

section many
variable {L : Type*} [DecidableEq L] {m : ℕ} {c : Fin 9 ⊕ Fin m → L}

theorem card_split (l : L) : #(clique c l) =
    #(clique (c ∘ Sum.inl) l) + #(clique (c ∘ Sum.inr) l) := by
  have h1 : (clique c l).toLeft = clique (c ∘ Sum.inl) l := by ext z; simp [clique]
  have h2 : (clique c l).toRight = clique (c ∘ Sum.inr) l := by ext z; simp [clique]
  rw [← h1, ← h2, card_toLeft_add_card_toRight]

theorem shape_one {l : L} (h : #(clique c l) = 3) (h1 : #(clique (c ∘ Sum.inr) l) = 1) :
    ∃ v r s, r < s ∧ clique c l = {.inr v, .inl r, .inl s} := by
  obtain ⟨v, hv⟩ := card_eq_one.1 h1
  have h2 := card_split (c := c) l
  obtain ⟨r, s, hrs, hr⟩ := card_eq_two.1 (show #(clique (c ∘ Sum.inl) l) = 2 by omega)
  have key : ∀ r s : Fin 9, clique (c ∘ Sum.inl) l = {r, s} →
      clique c l = {.inr v, .inl r, .inl s} := by
    intro r s hr
    ext z
    rcases z with z | z
    · have := Finset.ext_iff.1 hr z
      simpa [clique] using this
    · have := Finset.ext_iff.1 hv z
      simpa [clique] using this
  rcases lt_or_gt_of_ne hrs with h' | h'
  · exact ⟨v, r, s, h', key r s hr⟩
  · exact ⟨v, s, r, h', key s r (by rw [hr, pair_comm])⟩

theorem shape_two {l : L} (h : #(clique c l) = 3) (h1 : #(clique (c ∘ Sum.inr) l) = 2) :
    ∃ i j s, i < j ∧ clique c l = {.inr i, .inr j, .inl s} := by
  have h2 := card_split (c := c) l
  obtain ⟨s, hs⟩ := card_eq_one.1 (show #(clique (c ∘ Sum.inl) l) = 1 by omega)
  obtain ⟨i, j, hij, hi⟩ := card_eq_two.1 h1
  have key : ∀ i j : Fin m, clique (c ∘ Sum.inr) l = {i, j} →
      clique c l = {.inr i, .inr j, .inl s} := by
    intro i j hi
    ext z
    rcases z with z | z
    · have := Finset.ext_iff.1 hs z
      simpa [clique] using this
    · have := Finset.ext_iff.1 hi z
      simpa [clique] using this
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact ⟨i, j, s, h', key i j hi⟩
  · exact ⟨j, i, s, h', key j i (by rw [hi, pair_comm])⟩

/-- Two triangles with two further agents each block. -/
theorem two_two {l l' : L} (hl : l ≠ l') {i j i' j' : Fin m} {s s' : Fin 9} (hij : i < j)
    (hij' : i' < j') (hjj : j' < j) (h : clique c l = {.inr i, .inr j, .inl s})
    (h' : clique c l' = {.inr i', .inr j', .inl s'}) : Blocks (big m) RS c (.inr i) (.inl s') := by
  have h1 : clique c l' = {.inl s', .inr i', .inr j'} := by
    rw [h', pair_comm (Sum.inr j') _, insert_comm]
  have hj := j.isLt
  have hj' := j'.isLt
  have hi' := i'.isLt
  have a1 := nine_rank_lt s' s
  have a2 : i'.val < j'.val := hij'
  have a3 : j'.val < j.val := hjj
  refine blocks_of hl h h1 (by simpa using hij.ne) (by simp) (by simp) (by simp) (by simp)
    (by simpa using hij'.ne) (Or.inl ⟨?_, ?_⟩) (Or.inr ⟨?_, ?_⟩)
  · change i'.val < j.val; omega
  · change j'.val < m + place s; omega
  · change 12 + (m - j.val) < 12 + (m - j'.val); omega
  · change nine.rank s' s < 12 + (m - i'.val); omega

/-- A triangle with two further agents and one with one further agent block. -/
theorem two_one {l l' : L} (hl : l ≠ l') {i j v : Fin m} {s r r' : Fin 9} (hij : i < j)
    (hr : r < r') (h : clique c l = {.inr i, .inr j, .inl s})
    (h' : clique c l' = {.inr v, .inl r, .inl r'}) : Blocks (big m) RS c (.inl s) (.inr v) := by
  have h1 : clique c l = {.inl s, .inr i, .inr j} := by
    rw [h, pair_comm (Sum.inr j) _, insert_comm]
  have hi := i.isLt
  have hj := j.isLt
  have a1 := nine_rank_lt s r
  have a2 := nine_rank_lt s r'
  refine blocks_of hl h1 h' (by simp) (by simp) (by simpa using hij.ne) (by simp) (by simp)
    (by simpa using hr.ne) (Or.inl ⟨?_, ?_⟩) (Or.inl ⟨?_, ?_⟩)
  · change nine.rank s r < 12 + (m - i.val); omega
  · change nine.rank s r' < 12 + (m - j.val); omega
  · change i.val < m + place r; omega
  · change j.val < m + place r'; omega

/-- Two triangles with one further agent each block if the pairs pass the test. -/
theorem one_one {l l' : L} (hl : l ≠ l') {u v : Fin m} {p p' r s : Fin 9} (hp : p ≠ p')
    (hr : r ≠ s) (h : clique c l = {.inr u, .inl p, .inl p'})
    (h' : clique c l' = {.inr v, .inl r, .inl s}) (hg : good p r s = true) :
    Blocks (big m) RS c (.inr u) (.inl r) := by
  have h1 : clique c l' = {.inl r, .inr v, .inl s} := by rw [h', insert_comm]
  have hv := v.isLt
  simp only [good, look_eq, lookPlace_eq, Bool.and_eq_true, Nat.blt_eq] at hg
  have a1 := nine_rank_lt r p'
  have hpr : p ≠ r := by
    rintro rfl
    have e1 : c (.inl p) = l := mem_clique.1 (by rw [h]; simp)
    have e2 : c (.inl p) = l' := mem_clique.1 (by rw [h']; simp)
    exact hl (e1.symm.trans e2)
  refine blocks_of hl h h1 (by simp) (by simp) (by simpa using hp) (by simp) (by simpa using hr)
    (by simp) (Or.inr ⟨?_, ?_⟩) (Or.inr ⟨?_, ?_⟩)
  · change v.val < m + place p'; omega
  · change m + place s < m + place p; omega
  · exact nine_asPrinted r p s hpr hr.symm hg.1
  · change nine.rank r p' < 12 + (m - v.val); omega

theorem good4_blocks {l l' : L} (hl : l ≠ l') {u v : Fin m} {p p' r s : Fin 9} (hp : p ≠ p')
    (hr : r ≠ s) (h : clique c l = {.inr u, .inl p, .inl p'})
    (h' : clique c l' = {.inr v, .inl r, .inl s}) (hg : good4 p p' r s = true) :
    ∃ x y, Blocks (big m) RS c x y := by
  have h1 : clique c l = {.inr u, .inl p', .inl p} := by rw [h, pair_comm (Sum.inl p) _]
  have h2 : clique c l' = {.inr v, .inl s, .inl r} := by rw [h', pair_comm (Sum.inl r) _]
  simp only [good4, Bool.or_eq_true] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact ⟨_, _, one_one hl hp hr h h' hg⟩
  · exact ⟨_, _, one_one hl hp hr.symm h h2 hg⟩
  · exact ⟨_, _, one_one hl hp.symm hr h1 h' hg⟩
  · exact ⟨_, _, one_one hl hp.symm hr.symm h1 h2 hg⟩

/-- If the triangles of the nine agents contain no other agents, a block among the nine is a block
of the whole partition. -/
theorem lift_blocks (hin : ∀ (s : Fin 9) (j : Fin m), c (.inr j) ≠ c (.inl s)) {x y : Fin 9}
    (h : Blocks nine RS (c ∘ Sum.inl) x y) : Blocks (big m) RS c (.inl x) (.inl y) := by
  have hm : ∀ s : Fin 9, mates c (.inl s) = (mates (c ∘ Sum.inl) s).map .inl := by
    intro s
    ext z
    rcases z with z | z
    · simp [mem_mates]
    · simp [mem_mates, hin s z]
  have hR : ∀ (s : Fin 9) (N O : Finset (Fin 9)), RS nine s N O →
      RS (big m) (.inl s) (N.map .inl) (O.map .inl) := by
    intro s N O hNO b hb
    obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
    rw [filter_map, filter_map, card_map, card_map]
    exact hNO b' hb'
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · rw [hm]; exact h1.map
  · rw [hm]; exact h2.map
  · rw [hm, hm]; exact hR _ _ _ h3
  · rw [hm, hm]; exact hR _ _ _ h4

/-- If the number of further agents is divisible by three, every partition into triangles has a
block. -/
theorem big_blocks [Fintype L] (hm : 3 ∣ m) (hc : ∀ l, #(clique c l) = 3) :
    ∃ x y, Blocks (big m) RS c x y := by
  by_contra hno
  have hno' : ∀ x y, ¬ Blocks (big m) RS c x y := fun x y h => hno ⟨x, y, h⟩
  let n : L → ℕ := fun l => #(clique (c ∘ Sum.inr) l)
  have hn : ∀ l, #(clique (c ∘ Sum.inl) l) + n l = 3 := fun l => by
    rw [← hc l, card_split (c := c) l]
  have s1 : ∑ l, n l = m := by
    have := sum_card_clique (c ∘ Sum.inr)
    rwa [Fintype.card_fin] at this
  have s2 : ∑ l, #(clique (c ∘ Sum.inl) l) = 9 := by
    have := sum_card_clique (c ∘ Sum.inl)
    rwa [Fintype.card_fin] at this
  -- the numbers of triangles with one, two and three further agents
  have e1 : ∑ l, n l = #{l | n l = 1} + 2 * #{l | n l = 2} + 3 * #{l | n l = 3} := by
    simp only [card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have := hn l
    split_ifs <;> omega
  have e2 : ∑ l, #(clique (c ∘ Sum.inl) l) =
      3 * #{l | n l = 0} + 2 * #{l | n l = 1} + #{l | n l = 2} := by
    simp only [card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have := hn l
    split_ifs <;> omega
  have t2 : #{l | n l = 2} ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    by_contra hab
    obtain ⟨i, j, s, hij, h⟩ := shape_two (hc a) (mem_filter.1 ha).2
    obtain ⟨i', j', s', hij', h'⟩ := shape_two (hc b) (mem_filter.1 hb).2
    rcases lt_trichotomy j j' with hj | hj | hj
    · exact hno' _ _ (two_two (Ne.symm hab) hij' hij hj h' h)
    · subst hj
      have e1 : c (.inr j) = a := mem_clique.1 (by rw [h]; simp)
      have e2 : c (.inr j) = b := mem_clique.1 (by rw [h']; simp)
      exact hab (e1.symm.trans e2)
    · exact hno' _ _ (two_two hab hij hij' hj h h')
  have t1 : #{l | n l = 2} = 0 ∨ #{l | n l = 1} = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha⟩ := card_pos.1 (Nat.pos_of_ne_zero hcon.1)
    obtain ⟨b, hb⟩ := card_pos.1 (Nat.pos_of_ne_zero hcon.2)
    have ha' := (mem_filter.1 ha).2
    have hb' := (mem_filter.1 hb).2
    obtain ⟨i, j, s, hij, h⟩ := shape_two (hc a) ha'
    obtain ⟨v, r, r', hr, h'⟩ := shape_one (hc b) hb'
    refine hno' _ _ (two_one ?_ hij hr h h')
    rintro rfl
    omega
  have h3 : #{l | n l = 2} = 0 ∧ (#{l | n l = 1} = 0 ∨ #{l | n l = 1} = 3) := by omega
  obtain ⟨h20, h10 | h13⟩ := h3
  · -- the nine agents form three triangles
    have h0 : ∀ s : Fin 9, n (c (.inl s)) = 0 := by
      intro s
      have k1 := hn (c (.inl s))
      have k2 : 0 < #(clique (c ∘ Sum.inl) (c (.inl s))) :=
        card_pos.2 ⟨s, mem_clique.2 rfl⟩
      have k3 : n (c (.inl s)) ≠ 1 := filter_eq_empty_iff.1 (card_eq_zero.1 h10) (mem_univ _)
      have k4 : n (c (.inl s)) ≠ 2 := filter_eq_empty_iff.1 (card_eq_zero.1 h20) (mem_univ _)
      omega
    obtain ⟨x, y, h⟩ := nine_blocks (c := c ∘ Sum.inl) nine_asPrinted fun s => by
      have k1 := hn (c (.inl s))
      have k2 := h0 s
      simp only [Function.comp_apply]
      omega
    refine hno' _ _ (lift_blocks (fun s j e => ?_) h)
    have : 0 < n (c (.inl s)) := card_pos.2 ⟨j, mem_clique.2 e⟩
    have := h0 s
    omega
  · obtain ⟨l₁, l₂, l₃, h12, h13', h23, hl⟩ := card_eq_three.1 h13
    have hs : ∀ l ∈ ({l₁, l₂, l₃} : Finset L), ∃ v r s, r < s ∧
        clique c l = {.inr v, .inl r, .inl s} := by
      intro l hl'
      rw [← hl] at hl'
      exact shape_one (hc l) (mem_filter.1 hl').2
    obtain ⟨u, a, b, ab, T1⟩ := hs l₁ (by simp)
    obtain ⟨v, d, e, de, T2⟩ := hs l₂ (by simp)
    obtain ⟨w, f, g, fg, T3⟩ := hs l₃ (by simp)
    have dis : ∀ {l l' : L}, l ≠ l' → ∀ z w : Fin 9, Sum.inl z ∈ clique c l →
        Sum.inl w ∈ clique c l' → w ≠ z := by
      rintro l l' hll z w hz hw rfl
      exact hll ((mem_clique.1 hz).symm.trans (mem_clique.1 hw))
    have a1 : Sum.inl a ∈ clique c l₁ := by rw [T1]; simp
    have b1 : Sum.inl b ∈ clique c l₁ := by rw [T1]; simp
    have d2 : Sum.inl d ∈ clique c l₂ := by rw [T2]; simp
    have e2 : Sum.inl e ∈ clique c l₂ := by rw [T2]; simp
    have f3 : Sum.inl f ∈ clique c l₃ := by rw [T3]; simp
    have g3 : Sum.inl g ∈ clique c l₃ := by rw [T3]; simp
    have key := pairs_good ab de fg
      ⟨dis h12 _ _ a1 d2, dis h12 _ _ b1 d2, dis h12 _ _ a1 e2, dis h12 _ _ b1 e2⟩
      ⟨dis h13' _ _ a1 f3, dis h13' _ _ b1 f3, dis h13' _ _ a1 g3, dis h13' _ _ b1 g3⟩
      ⟨dis h23 _ _ d2 f3, dis h23 _ _ e2 f3, dis h23 _ _ d2 g3, dis h23 _ _ e2 g3⟩
    rcases key with key | key | key | key | key | key
    · exact hno (good4_blocks h12 ab.ne de.ne T1 T2 key)
    · exact hno (good4_blocks h12.symm de.ne ab.ne T2 T1 key)
    · exact hno (good4_blocks h13' ab.ne fg.ne T1 T3 key)
    · exact hno (good4_blocks h13'.symm fg.ne ab.ne T3 T1 key)
    · exact hno (good4_blocks h23 de.ne fg.ne T2 T3 key)
    · exact hno (good4_blocks h23.symm fg.ne de.ne T3 T2 key)

end many

/-- For every `k ≥ 3` there is an IMB profile on `3 k` agents that has no RS-stable partition into
`k` triangles. -/
theorem triangles_no_stable_partition (k : ℕ) (hk : 3 ≤ k) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (P : Profile A),
      Fintype.card A = 3 * k ∧ IMB P ∧
        ¬ ∃ c : A → Fin k, HasSizes c (fun _ => 3) ∧ Stable P RS c := by
  refine ⟨Fin 9 ⊕ Fin (3 * (k - 3)), inferInstance, inferInstance, big _, ?_, big_imb _, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · rintro ⟨c, hc, hs⟩
    obtain ⟨x, y, h⟩ := big_blocks (c := c) (Dvd.intro _ rfl) hc
    exact hs x y h

end Tables

#print axioms Tables.nine_asPrinted
#print axioms Tables.nine_printed
#print axioms Tables.nine_agents_no_stable_partition
#print axioms Tables.triangles_no_stable_partition
